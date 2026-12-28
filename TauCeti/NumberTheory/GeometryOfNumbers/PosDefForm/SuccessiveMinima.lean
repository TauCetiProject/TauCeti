/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Minimum

/-!
# The first successive minimum of a positive definite form

For a positive definite real form `A` of rank `n ≥ 1`, the lattice `ℤⁿ` sits in the inner
product space `FormSpace A`, whose norm is `‖x‖ = √(xᵀAx)`. Its successive minima with respect to
the closed unit ball, `ZLattice.successiveMin`, are lengths; the first of them is the least length
`√(min A)` of a nonzero lattice vector. Equivalently, the minimum `min A`, a squared length, is the
square of the first successive minimum.

This identifies the minimum of a form with the first successive minimum of geometry of numbers,
so that bounds on the successive minima of a lattice in a Euclidean space, such as Minkowski's
second theorem, bound the minimum of a form.

## Main results

* `TauCeti.PosDefForm.successiveMin_stdLattice_zero`: the first successive minimum of `ℤⁿ` in
  `FormSpace A` is `√(min A)`.
* `TauCeti.PosDefForm.sq_successiveMin_stdLattice_zero`: its square is `min A`.

## References

* J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer, 1959, Chapter VIII,
  §1.
-/

public section

open Module

namespace TauCeti

namespace PosDefForm

variable {n : ℕ} (A : PosDefForm n)

/-- **The first successive minimum of a form is `√(min A)`.** In positive rank, the first
successive minimum of the lattice `ℤⁿ` in `FormSpace A` with respect to the closed unit ball is
the least length `√(min A)` of a nonzero lattice vector. -/
theorem successiveMin_stdLattice_zero (hn : 0 < finrank ℝ (FormSpace A)) :
    ZLattice.successiveMin (stdLattice A) (ConvexBody.closedUnitBall (FormSpace A)) ⟨0, hn⟩ =
      √A.minimum := by
  have : NeZero n := ⟨by rw [finrank_formSpace] at hn; exact hn.ne'⟩
  obtain ⟨v, hv, hmin⟩ := A.exists_eval_eq_minimum
  have hv0 : (stdLatticeEquiv A v : FormSpace A) ≠ 0 := by
    simpa using (stdLatticeEquiv A).map_ne_zero_iff.2 hv
  refine le_antisymm ?_ (ZLattice.le_firstMinimum_of_forall_le_norm _
    ((stdLattice A).ne_bot_iff.2 ⟨_, (stdLatticeEquiv A v).property, hv0⟩) hn
    fun x hx hx0 ↦ A.sqrt_minimum_le_norm hx hx0)
  refine (ZLattice.firstMinimum_le_norm _ hn (stdLatticeEquiv A v).property hv0).trans_eq ?_
  rw [← hmin, ← norm_sq_stdLatticeEquiv, Real.sqrt_sq (norm_nonneg _)]

/-- **The minimum of a form is the square of its first successive minimum.** -/
theorem sq_successiveMin_stdLattice_zero (hn : 0 < finrank ℝ (FormSpace A)) :
    ZLattice.successiveMin (stdLattice A) (ConvexBody.closedUnitBall (FormSpace A)) ⟨0, hn⟩ ^ 2 =
      A.minimum := by
  rw [successiveMin_stdLattice_zero, Real.sq_sqrt A.minimum_nonneg]

end PosDefForm

end TauCeti
