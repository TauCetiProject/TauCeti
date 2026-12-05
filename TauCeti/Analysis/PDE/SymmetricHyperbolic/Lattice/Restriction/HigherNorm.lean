/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.HigherNorm
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Restriction.Difference
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Analysis.Normed.Group.Pi

/-!
# The discrete norm of order `r` of a restriction of a smooth function

Let `f : ℝⁿ → ℝᴺ` be `C^r`, vanish outside the box `‖x‖_∞ ≤ R`, and have derivatives of order at
most `r` bounded by `M`. For `0 < h ≤ 1` the restriction `f ∘ gridPoint h` of `f` to the lattice of
mesh `h` is a finitely supported state, and its discrete norm of order `r`,
`E_r = Σ_{|α| ≤ r} ‖D₊^α (f ∘ gridPoint h)‖_h`, is bounded independently of `h`
(`higherGridNorm_ofSupportFinite_comp_gridPoint_le_of_le_one`):

    E_r(f ∘ gridPoint h) ≤ #{α : |α| ≤ r} √((2R + 2r + 1)ⁿ N M²).

For an arbitrary mesh `h > 0` the same argument gives the bound with `2R + (2r + 1) h` in place of
`2R + 2r + 1` (`higherGridNorm_ofSupportFinite_comp_gridPoint_le`).

This bounds the initial and source terms `E_r(u⁰)` and `E_r(F^m)` of the uniform bounds for
Friedrichs' scheme. The proof combines the pointwise bound on difference quotients of restrictions
(`norm_fwdQuotFunPow_comp_gridPoint_le`) with a bound on the discrete norm of a state supported in
a lattice box (`gridNormSq_le_of_abs_le`): a state vanishing outside `|jᵢ| ≤ J` with
`|v j|² ≤ M` has `‖v‖²_h ≤ (h (2J + 1))ⁿ M`. Each forward difference enlarges the box by one
(`abs_le_of_mem_support_fwdQuotPow`).

Reference: F. John, *Partial Differential Equations*, 4th ed., Springer, 1982, Ch. 5 §3 (b).
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-- **Bound for restrictions.** Let `0 < h` and `R ≥ 0`. If `f : ℝⁿ → ℝᴺ` is `C^r`, vanishes
outside the box `‖x‖_∞ ≤ R`, and `‖iteratedFDeriv ℝ k f x‖ ≤ M` for all `k ≤ r` and all `x`, then
the discrete norm of order `r` of its restriction to the lattice of mesh `h` satisfies
`E_r(f ∘ gridPoint h) ≤ #{α : |α| ≤ r} √((2R + (2r + 1) h)ⁿ N M²)`. -/
theorem higherGridNorm_ofSupportFinite_comp_gridPoint_le {h R M : ℝ} (hh : 0 < h)
    (hR : 0 ≤ R) {r : ℕ} {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) (hfr : ContDiff ℝ r f)
    (hM : ∀ k ≤ r, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M) :
    higherGridNorm h r (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)) ≤
      (multiIndicesLE (Fin n) r).card * √((2 * R + (2 * r + 1) * h) ^ n * (N * M ^ 2)) := by
  set v := Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)
  set J : ℤ := ⌊R / h⌋
  have hJ : 0 ≤ J := by positivity
  have hJh : (J : ℝ) * h ≤ R := sub_nonneg.1 (Int.sub_floor_div_mul_nonneg R hh)
  have hv := abs_le_floor_of_mem_support_ofSupportFinite_comp_gridPoint hh hf
  rw [higherGridNorm_def, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α hα ↦ ?_
  have hα' := mem_multiIndicesLE.1 hα
  have hpt (j : Fin n → ℤ) : fwdQuotPow h α v j ⬝ᵥ fwdQuotPow h α v j ≤ N * M ^ 2 := by
    refine (dotProduct_self_le_card_mul_sq_norm _).trans ?_
    rw [Fintype.card_fin]
    gcongr
    have hcoe : (v : (Fin n → ℤ) → Fin N → ℝ) = f ∘ gridPoint h := by
      ext j : 1
      simp [v]
    rw [coe_fwdQuotPow, hcoe]
    exact norm_fwdQuotFunPow_comp_gridPoint_le h α (hfr.of_le (by exact_mod_cast hα'))
      (hM _ hα') j
  have hsum : (∑ l, (α l : ℤ)) ≤ r := by exact_mod_cast hα'
  have hJ' : 0 ≤ J + ∑ l, (α l : ℤ) := add_nonneg hJ (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hbox := gridNormSq_le_of_abs_le hh.le hJ' (abs_le_of_mem_support_fwdQuotPow hv h α) hpt
  rw [gridNorm_def]
  refine Real.sqrt_le_sqrt (hbox.trans ?_)
  have hsumR : ((∑ l, (α l : ℤ) : ℤ) : ℝ) ≤ r := by exact_mod_cast hsum
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ n) (by positivity)
  have hs0 : (0 : ℝ) ≤ ((∑ l, (α l : ℤ) : ℤ) : ℝ) := by positivity
  push_cast at hsumR hs0 ⊢
  nlinarith

/-- **Mesh-independent bound for restrictions.** Let `0 < h ≤ 1` and `R ≥ 0`. If
`f : ℝⁿ → ℝᴺ` is `C^r`, vanishes outside the box `‖x‖_∞ ≤ R`, and
`‖iteratedFDeriv ℝ k f x‖ ≤ M` for all `k ≤ r` and all `x`, then the discrete norm of order `r`
of its restriction to the lattice of mesh `h` satisfies
`E_r(f ∘ gridPoint h) ≤ #{α : |α| ≤ r} √((2R + 2r + 1)ⁿ N M²)`. -/
theorem higherGridNorm_ofSupportFinite_comp_gridPoint_le_of_le_one {h R M : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hR : 0 ≤ R) {r : ℕ} {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) (hfr : ContDiff ℝ r f)
    (hM : ∀ k ≤ r, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M) :
    higherGridNorm h r (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)) ≤
      (multiIndicesLE (Fin n) r).card * √((2 * R + 2 * r + 1) ^ n * (N * M ^ 2)) := by
  refine (higherGridNorm_ofSupportFinite_comp_gridPoint_le hh hR hf hfr hM).trans ?_
  gcongr _ * √(?_ ^ n * _)
  nlinarith

end TauCeti.SymmetricHyperbolic.LatticeGrid
