/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.HigherNorm
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Restriction.Difference
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.Constructions
import TauCeti.Algebra.BigOperators.Pi

/-!
# The discrete norm of order `r` of a restriction of a smooth function

Let `f : ℝⁿ → ℝᴺ` be `C^r`, vanish outside the box `‖x‖_∞ ≤ R`, and have derivatives of order at
most `r` bounded by `M`. For `0 < h ≤ 1` the restriction `f ∘ gridPoint h` of `f` to the lattice of
mesh `h` is a finitely supported state, and its discrete norm of order `r`,
`E_r = Σ_{|α| ≤ r} ‖D₊^α (f ∘ gridPoint h)‖_h`, is bounded independently of `h`
(`higherGridNorm_ofSupportFinite_comp_gridPoint_le`):

    E_r(f ∘ gridPoint h) ≤ #{α : |α| ≤ r} √((2R + 2r + 3)ⁿ N M²).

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

/-- If `v` vanishes outside the box `|jᵢ| ≤ J`, then `D₊^α v` vanishes outside the box
`|jᵢ| ≤ J + |α|`. -/
theorem abs_le_of_mem_support_fwdQuotPow {J : ℤ} {v : State n N}
    (hv : ∀ j ∈ v.support, ∀ i, |j i| ≤ J) (h : ℝ) (α : Fin n → ℕ) :
    ∀ j ∈ (fwdQuotPow h α v).support, ∀ i, |j i| ≤ J + ∑ l, (α l : ℤ) := by
  classical
  induction α using multiIndex_induction_add_single with
  | zero => simpa using hv
  | add_single α i ih =>
    intro j hj l
    rw [fwdQuotPow_add_single] at hj
    have h1 := abs_le_of_mem_support_fwdQuot ih h (Pi.single i 1) j hj l
    have h2 : |(Pi.single i 1 : Fin n → ℤ) l| ≤ 1 := by
      by_cases hl : l = i
      · subst hl; simp
      · simp [hl]
    simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
    have h3 : ∑ x, ((Pi.single i 1 : Fin n → ℕ) x : ℤ) = 1 := by
      rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb]) (by simp)]
      simp
    omega

/-- The dot product of a vector with itself is at most `N` times the square of its sup norm. -/
theorem dotProduct_self_le_card_mul_sq_norm (x : Fin N → ℝ) : x ⬝ᵥ x ≤ N * ‖x‖ ^ 2 := by
  calc x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ _i : Fin N, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
    _ = N * ‖x‖ ^ 2 := by simp

/-- **Mesh-independent bound for restrictions.** Let `0 < h ≤ 1` and `R ≥ 0`. If
`f : ℝⁿ → ℝᴺ` is `C^r`, vanishes outside the box `‖x‖_∞ ≤ R`, and
`‖iteratedFDeriv ℝ k f x‖ ≤ M` for all `k ≤ r` and all `x`, then the discrete norm of order `r`
of its restriction to the lattice of mesh `h` satisfies
`E_r(f ∘ gridPoint h) ≤ #{α : |α| ≤ r} √((2R + 2r + 3)ⁿ N M²)`. -/
theorem higherGridNorm_ofSupportFinite_comp_gridPoint_le {h R M : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hR : 0 ≤ R) {r : ℕ} {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) (hfr : ContDiff ℝ r f)
    (hM : ∀ k ≤ r, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M) :
    higherGridNorm h r (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)) ≤
      (multiIndicesLE (Fin n) r).card * √((2 * R + 2 * r + 3) ^ n * (N * M ^ 2)) := by
  set v := Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)
  set J : ℤ := ⌊R / h⌋
  have hJ : 0 ≤ J := Int.floor_nonneg.2 (div_nonneg hR hh.le)
  have hJh : h * J ≤ R := by rw [← le_div_iff₀' hh]; exact Int.floor_le _
  have hv := abs_le_floor_of_mem_support_ofSupportFinite_comp_gridPoint hh hf
  rw [higherGridNorm_def, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α hα ↦ ?_
  have hα' := mem_multiIndicesLE.1 hα
  have hpt (j : Fin n → ℤ) : fwdQuotPow h α v j ⬝ᵥ fwdQuotPow h α v j ≤ N * M ^ 2 := by
    refine (dotProduct_self_le_card_mul_sq_norm _).trans ?_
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

end TauCeti.SymmetricHyperbolic.LatticeGrid
