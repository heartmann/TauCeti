/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.TwistedConj
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic

/-!
# Twisted norms of cocharacter evaluations

For a cocharacter `λ` over a splitting ring and a unit `u` fixed by `σ`, the twisted norm of
`λ(u)` is the evaluation at `u` of the sum of the translates of `λ`. At a positive period
this sum vanishes precisely when the rational average does. This gives representatives of
norm one for the classes of Newton point zero of an unramified torus.

See R. Kottwitz, *Isocrystals with additional structure* (1985), §2.
-/

public section

open Function
open scoped TensorProduct

namespace TauCeti.MultiplicativeType

variable {k L H : Type*} [CommRing k] [CommRing L] [IsDomain L] [Algebra k L] [CommRing H]
  [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)] {σ : L ≃ₐ[k] L}

/-- The twisted norm of a cocharacter evaluated at a fixed unit is the orbit sum evaluated
at that unit. The formula holds for arbitrary lengths, including zero. -/
theorem twistedNorm_pointOfCocharacter (hsplit : SplitsOver k L H) {u : Lˣ}
    (hu : Units.map (σ : L →* L) u = u) (n : ℕ) (l : CocharacterGroup k L H) :
    (AlgHom.mapValue (σ : L →ₐ[k] L)).twistedNorm n (pointOfCocharacter hsplit u (.ofAdd l)) =
      pointOfCocharacter hsplit u
        (.ofAdd (∑ i ∈ Finset.range n, (cocharacterAut H σ)^[i] l)) := by
  have h : Semiconj (fun m ↦ pointOfCocharacter hsplit u (.ofAdd m)) (cocharacterAut H σ)
      (AlgHom.mapValue (σ : L →ₐ[k] L)) := fun m ↦ by
    rw [mapValue_pointOfCocharacter, hu]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [MonoidHom.twistedNorm_succ', ih, ← (h.iterate_right n).eq, Finset.sum_range_succ,
      ofAdd_add, map_mul]

end TauCeti.MultiplicativeType
