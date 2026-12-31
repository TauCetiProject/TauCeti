/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.Pow.ExponentDeriv

/-!
# The relative entropy as a derivative

For a positive semidefinite `ρ` and a Hermitian `σ` the relative entropy is the limit
`D(ρ ‖ σ) = lim_{ε ↓ 0} (Tr ρ - Tr (ρ ^ (1 - ε) σ ^ ε)) / ε` in `EReal`, including the value `⊤`
when the support condition fails. The powers are the functional calculus of the real power
function, so `0 ^ ε = 0` for `ε ≠ 0` and `0 ^ 0 = 1`.

Under the support condition the limit is a two-sided derivative, and then it suffices that `ρ` and
`σ` are Hermitian: `ε ↦ Re Tr (ρ ^ (1 - ε) σ ^ ε)` has derivative `-Re Tr (ρ (log ρ - log σ))` at
`ε = 0`.

## Main results

* `Matrix.IsHermitian.hasDerivAt_re_trace_cfc_rpow_mul_cfc_rpow`: the derivative at `ε = 0` of
  `ε ↦ Re Tr (ρ ^ (1 - ε) σ ^ ε)` for Hermitian `ρ`, `σ` satisfying the support condition.
* `Matrix.PosSemidef.tendsto_relativeEntropy`: the relative entropy as a limit of difference
  quotients, for positive semidefinite `ρ` and Hermitian `σ`, without a support condition.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  Proposition 5.28 (p. 274).
-/

public section

open Filter Topology
open scoped InnerProductSpace ComplexOrder

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n 𝕜}

/-- The part of the double sum over eigenpairs for `Re Tr (ρ ^ (1 - ε) σ ^ ε)` that belongs to the
nonzero eigenvalues of `σ` is differentiable at `ε = 0`. -/
private theorem IsHermitian.hasDerivAt_sum_rpow_mul_rpow (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) :
    HasDerivAt (fun ε : ℝ ↦ ∑ i, ∑ j with hσ.eigenvalues j ≠ 0,
        hρ.eigenvalues i ^ (1 - ε) * hσ.eigenvalues j ^ ε *
          ‖⟪hρ.eigenvectorBasis i, hσ.eigenvectorBasis j⟫_𝕜‖ ^ 2)
      (∑ i, ∑ j with hσ.eigenvalues j ≠ 0, hρ.eigenvalues i *
        (Real.log (hσ.eigenvalues j) - Real.log (hρ.eigenvalues i)) *
          ‖⟪hρ.eigenvectorBasis i, hσ.eigenvectorBasis j⟫_𝕜‖ ^ 2) 0 :=
  HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun _ hj ↦
    (Real.hasDerivAt_rpow_one_sub_mul_rpow_zero (hρ.eigenvalues i)
      (Finset.mem_filter.1 hj).2).mul_const _

/-- For `ε ≠ 0` the zero eigenvalues of `σ` do not contribute to `Re Tr (ρ ^ (1 - ε) σ ^ ε)`. -/
private theorem IsHermitian.re_trace_cfc_rpow_mul_cfc_rpow_of_ne_zero (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) {ε : ℝ} (hε : ε ≠ 0) :
    RCLike.re (cfc (fun x : ℝ ↦ x ^ (1 - ε)) ρ * cfc (fun x : ℝ ↦ x ^ ε) σ).trace =
      ∑ i, ∑ j with hσ.eigenvalues j ≠ 0, hρ.eigenvalues i ^ (1 - ε) * hσ.eigenvalues j ^ ε *
        ‖⟪hρ.eigenvectorBasis i, hσ.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
  rw [hρ.re_trace_cfc_mul_cfc hσ]
  refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter_of_ne
    (p := fun j ↦ hσ.eigenvalues j ≠ 0) fun j _ h hj ↦ h ?_).symm
  rw [hj, Real.zero_rpow hε, mul_zero, zero_mul]

/-- **The relative entropy as a derivative.** For Hermitian `ρ` and `σ` with the kernel of `σ`
contained in the kernel of `ρ`, the function `ε ↦ Re Tr (ρ ^ (1 - ε) σ ^ ε)` has derivative
`-Re Tr (ρ (log ρ - log σ))` at `ε = 0`. Powers and logarithms are functional calculi of
`Real.rpow` and `Real.log`, with their values at zero and at negative numbers. -/
theorem IsHermitian.hasDerivAt_re_trace_cfc_rpow_mul_cfc_rpow (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) (h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    HasDerivAt (fun ε : ℝ ↦
        RCLike.re (cfc (fun x : ℝ ↦ x ^ (1 - ε)) ρ * cfc (fun x : ℝ ↦ x ^ ε) σ).trace)
      (-RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace) 0 := by
  -- A zero eigenvalue of `σ` overlaps only with zero eigenvalues of `ρ`.
  have hzero {i j : n} (hj : hσ.eigenvalues j = 0)
      (hij : ‖⟪hρ.eigenvectorBasis i, hσ.eigenvectorBasis j⟫_𝕜‖ ^ 2 ≠ 0) :
      hρ.eigenvalues i = 0 :=
    hρ.eigenvalues_eq_zero_of_inner_ne_zero hσ h (by simpa using hij) hj
  refine ((hρ.hasDerivAt_sum_rpow_mul_rpow hσ).congr_of_eventuallyEq
    (Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
  · rcases eq_or_ne ε 0 with rfl | hε
    · simp only [hρ.re_trace_cfc_mul_cfc hσ, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
      refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter_of_ne
        (p := fun j ↦ hσ.eigenvalues j ≠ 0) fun j _ hne hj ↦ hne ?_).symm
      rw [hzero hj (right_ne_zero_of_mul hne), zero_mul]
    · exact hρ.re_trace_cfc_rpow_mul_cfc_rpow_of_ne_zero hσ hε
  · rw [hρ.re_trace_mul_cfc_log_sub_eq_sum hσ, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter_of_ne (p := fun j ↦ hσ.eigenvalues j ≠ 0) fun j _ hne hj ↦ hne ?_,
      ← Finset.sum_neg_distrib]
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [hzero hj (right_ne_zero_of_mul hne), zero_mul, zero_mul]

/-- If the support condition fails, the nonzero eigenvalues of `σ` do not exhaust the trace of the
positive semidefinite matrix `ρ`. -/
private theorem PosSemidef.sum_eigenvalues_mul_overlap_lt (hρ : ρ.PosSemidef) (hσ : σ.IsHermitian)
    (h : ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    ∑ i, ∑ j with hσ.eigenvalues j ≠ 0, hρ.1.eigenvalues i *
      ‖⟪hρ.1.eigenvectorBasis i, hσ.eigenvectorBasis j⟫_𝕜‖ ^ 2 < RCLike.re ρ.trace := by
  rw [hρ.1.ker_mulVecLin_le_iff_forall_inner_ne_zero hσ] at h
  push Not at h
  obtain ⟨i, j, hij, hj, hi⟩ := h
  have hterm (i j : n) : 0 ≤ hρ.1.eigenvalues i *
      ‖⟪hρ.1.eigenvectorBasis i, hσ.eigenvectorBasis j⟫_𝕜‖ ^ 2 :=
    mul_nonneg (hρ.eigenvalues_nonneg i) (sq_nonneg _)
  have htr := hρ.1.re_trace_cfc_mul_cfc hσ (fun x ↦ x) (fun _ ↦ 1)
  simp only [cfc_const_one ℝ σ hσ.isSelfAdjoint, cfc_id' ℝ ρ hρ.1.isSelfAdjoint, mul_one] at htr
  rw [htr]
  refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun j _ _ ↦ hterm i j) ⟨i, Finset.mem_univ i, ?_⟩
  exact Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) (Finset.mem_univ j) (by simp [hj])
    (mul_pos ((hρ.eigenvalues_nonneg i).lt_of_ne' hi) (pow_pos (norm_pos_iff.2 hij) 2))
    fun j _ _ ↦ hterm i j

/-- **The relative entropy as a limit of difference quotients.** For a positive semidefinite `ρ`
and a Hermitian `σ`, `(Tr ρ - Tr (ρ ^ (1 - ε) σ ^ ε)) / ε` tends to `D(ρ ‖ σ)` in `EReal` as
`ε → 0⁺`. If the support condition fails, both the limit and `D(ρ ‖ σ)` are `⊤`. -/
theorem PosSemidef.tendsto_relativeEntropy (hρ : ρ.PosSemidef) (hσ : σ.IsHermitian) :
    Tendsto (fun ε : ℝ ↦ ((RCLike.re (ρ.trace -
        (cfc (fun x : ℝ ↦ x ^ (1 - ε)) ρ * cfc (fun x : ℝ ↦ x ^ ε) σ).trace) / ε : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (relativeEntropy ρ σ)) := by
  by_cases h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [relativeEntropy_of_ker_le h, EReal.tendsto_coe]
    have hF := (hρ.1.hasDerivAt_re_trace_cfc_rpow_mul_cfc_rpow hσ h).tendsto_slope_zero_right.neg
    rw [neg_neg] at hF
    refine hF.congr fun ε ↦ ?_
    simp only [zero_add, sub_zero, Real.rpow_one, Real.rpow_zero, cfc_id' ℝ ρ hρ.1.isSelfAdjoint,
      cfc_const_one ℝ σ hσ.isSelfAdjoint, mul_one, smul_eq_mul, map_sub]
    ring
  · rw [relativeEntropy_of_not_ker_le h, EReal.tendsto_coe_nhds_top_iff]
    -- The zero eigenvalues of `σ` contribute `c / ε` with `c > 0`; the rest has a finite limit.
    refine Tendsto.congr' ?_ (((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop
      (sub_pos.2 (hρ.sum_eigenvalues_mul_overlap_lt hσ h))).atTop_add
        (hρ.1.hasDerivAt_sum_rpow_mul_rpow hσ).tendsto_slope_zero_right.neg)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [map_sub, hρ.1.re_trace_cfc_rpow_mul_cfc_rpow_of_ne_zero hσ (ne_of_gt hε), zero_add,
      sub_zero, Real.rpow_one, Real.rpow_zero, mul_one, smul_eq_mul]
    ring

end Matrix
