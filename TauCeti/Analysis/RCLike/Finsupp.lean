/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Nonnegative combinations of quadratic functions as sums along a family

Let `N : X → ℝ` be quadratic under real scalars, `N ((t : 𝕜) • z) = t ^ 2 * N z` for `t : ℝ`,
where `𝕜` is `ℝ` or `ℂ`. A nonnegative combination `∑ r_z N z` of its values is then the sum
`∑ₘ N (wₘ)` along the finite family `wₘ = √r_z • z`, and this family depends only on the
coefficients, not on `N`. This turns inequalities between nonnegative combinations of the values
of several such functions into inequalities between sums along finite families.

## Main declarations

* `Finsupp.exists_fin_sum_eq_sum_mul`: a nonnegative combination of the values of any function
  quadratic under real scalars is its sum along one finite family.
* `TauCeti.norm_map_ofReal_smul_sq`: the squared norm `z ↦ ‖g z‖ ^ 2` of a scalar-equivariant
  map is such a function.
-/

public section

open scoped NNReal

namespace Finsupp

/-- A nonnegative combination `∑ r_z N z` of the values of a function `N` that is quadratic under
real scalars, `N ((t : 𝕜) • z) = t ^ 2 * N z`, is the sum of `N` along a finite family `w`, and
the family depends only on the coefficients `a`. -/
theorem exists_fin_sum_eq_sum_mul (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [SMul 𝕜 X]
    (a : X →₀ ℝ≥0) :
    ∃ (k : ℕ) (w : Fin k → X), ∀ N : X → ℝ, (∀ (t : ℝ) (z : X), N ((t : 𝕜) • z) = t ^ 2 * N z) →
      ∑ m, N (w m) = a.sum fun z r ↦ (r : ℝ) * N z := by
  let e := a.support.equivFin.symm
  refine ⟨a.support.card, fun m ↦ ((√(a (e m) : ℝ) : ℝ) : 𝕜) • (e m : X), fun N hN ↦ ?_⟩
  simp only [hN, Real.sq_sqrt (NNReal.coe_nonneg _)]
  rw [Finsupp.sum, ← Finset.sum_coe_sort a.support]
  exact e.sum_comp fun z : a.support ↦ (a z : ℝ) * N z

end Finsupp

namespace TauCeti

/-- The squared norm of a scalar-equivariant map is quadratic under real scalars: this is the side
condition of `Finsupp.exists_fin_sum_eq_sum_mul` for `N z = ‖g z‖ ^ 2`. -/
theorem norm_map_ofReal_smul_sq {𝕜 X Z F : Type*} [RCLike 𝕜] [SMul 𝕜 X] [Norm Z] [SMul 𝕜 Z]
    [NormSMulClass 𝕜 Z] [FunLike F X Z] [MulActionHomClass F 𝕜 X Z] (g : F) (t : ℝ) (z : X) :
    ‖g ((t : 𝕜) • z)‖ ^ 2 = t ^ 2 * ‖g z‖ ^ 2 := by
  rw [map_smul, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]

end TauCeti
