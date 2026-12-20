/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Eigenvalues.KernelInclusion
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Regularization of the relative entropy

The relative entropy `D(ρ ‖ σ)` of positive semidefinite matrices is the limit of its values at
the positive definite references `σ + t • 1` as `t → 0⁺`, also when the support condition fails and
`D(ρ ‖ σ) = ⊤`. The regularized values never exceed `D(ρ ‖ σ)`. For a fixed positive definite
reference the relative entropy is continuous in its first argument. Inequalities between relative
entropies of positive definite matrices extend to positive semidefinite matrices by these facts.

## Main results

* `Matrix.PosSemidef.relativeEntropy_add_smul_one_le`: `D(ρ ‖ σ + t • 1) ≤ D(ρ ‖ σ)` for `t ≥ 0`.
* `Matrix.PosSemidef.tendsto_relativeEntropy_add_smul_one`: `D(ρ ‖ σ + t • 1) → D(ρ ‖ σ)` as
  `t → 0⁺`.
* `Matrix.PosDef.continuousOn_relativeEntropy_left`: `ρ ↦ D(ρ ‖ σ)` is continuous on the Hermitian
  matrices for a positive definite `σ`.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  Section 5.2.
-/

public section

open Filter Topology
open scoped InnerProductSpace ComplexOrder

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n 𝕜}

/-- The trace `Tr (ρ log (σ + t • 1))` as a double sum over eigenpairs of `ρ` and `σ`. -/
private theorem IsHermitian.re_trace_mul_cfc_log_add_smul_one (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) (t : ℝ) :
    RCLike.re (ρ * cfc Real.log (σ + t • 1)).trace =
      ∑ i, ∑ j, hρ.eigenvalues i * Real.log (hσ.eigenvalues j + t) *
        ‖⟪hρ.eigenvectorBasis i, hσ.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
  have hadd : cfc (· + t) σ = σ + t • 1 := by
    rw [cfc_add_const t (fun x ↦ x) σ, cfc_id' ℝ σ hσ.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rw [← hadd, ← cfc_comp' Real.log (· + t) σ ((σ.finite_real_spectrum.image _).continuousOn _),
    ← hρ.re_trace_cfc_mul_cfc hσ (fun x ↦ x) (fun x ↦ Real.log (x + t)),
    cfc_id' ℝ ρ hρ.isSelfAdjoint]

/-- Adding a nonnegative multiple of the identity to the reference does not increase the relative
entropy: `D(ρ ‖ σ + t • 1) ≤ D(ρ ‖ σ)` for positive semidefinite `ρ`, `σ` and `t ≥ 0`. -/
theorem PosSemidef.relativeEntropy_add_smul_one_le (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {t : ℝ}
    (ht : 0 ≤ t) : relativeEntropy ρ (σ + t • 1) ≤ relativeEntropy ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  swap
  · rw [relativeEntropy_of_not_ker_le hker]
    exact le_top
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hσt : (σ + t • 1).PosDef := PosDef.posSemidef_add hσ (PosDef.one.smul ht)
  have h₀ := hρ.1.re_trace_mul_cfc_log_add_smul_one hσ.1 0
  rw [zero_smul, add_zero] at h₀
  rw [hρ.1.relativeEntropy_eq_neg_vonNeumannEntropy_sub (hσt.ker_mulVecLin_le ρ),
    hρ.1.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, EReal.coe_le_coe_iff, h₀,
    hρ.1.re_trace_mul_cfc_log_add_smul_one hσ.1]
  refine sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) _
  by_cases hij : ⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_𝕜 = 0
  · simp [hij]
  rcases (hσ.eigenvalues_nonneg j).eq_or_lt with hb | hb
  · simp [hρ.1.eigenvalues_eq_zero_of_inner_ne_zero hσ.1 hker hij hb.symm]
  · have := hρ.eigenvalues_nonneg i
    gcongr

/-- If the support condition fails, `Tr (ρ log (σ + t • 1))` tends to `-∞` as `t → 0⁺`. -/
private theorem PosSemidef.tendsto_re_trace_mul_cfc_log_add_smul_one_atBot (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hker : ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    Tendsto (fun t : ℝ ↦ RCLike.re (ρ * cfc Real.log (σ + t • 1)).trace) (𝓝[>] 0) atBot := by
  rw [hρ.1.ker_mulVecLin_le_iff_forall_inner_ne_zero hσ.1] at hker
  push Not at hker
  obtain ⟨i, j, hij, hj, hi⟩ := hker
  set w : n → n → ℝ := fun i j ↦ ‖⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_𝕜‖ ^ 2
  set c := hρ.1.eigenvalues i * w i j
  have hc : 0 < c := mul_pos ((hρ.eigenvalues_nonneg i).lt_of_ne' hi)
    (pow_pos (norm_pos_iff.2 hij) 2)
  -- For `t < 1` every term is at most its value at `t = 1`; the term `(i, j)` is `c log t`.
  refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right _
    (RCLike.re (ρ * cfc Real.log (σ + (1 : ℝ) • 1)).trace)
    (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hc))
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [← sub_le_iff_le_add, ← neg_le_neg_iff, neg_sub]
  simp only [hρ.1.re_trace_mul_cfc_log_add_smul_one hσ.1, ← Finset.sum_sub_distrib]
  have hterm (i j : n) : 0 ≤ hρ.1.eigenvalues i * Real.log (hσ.1.eigenvalues j + 1) * w i j -
      hρ.1.eigenvalues i * Real.log (hσ.1.eigenvalues j + t) * w i j := by
    have := hρ.eigenvalues_nonneg i
    have := hσ.eigenvalues_nonneg j
    rw [sub_nonneg]
    gcongr
    · linarith [ht.1]
    · exact ht.2.le
  refine le_trans (le_of_eq ?_) ((Finset.single_le_sum (fun j _ ↦ hterm i j)
    (Finset.mem_univ j)).trans (Finset.single_le_sum
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm i j) (Finset.mem_univ i)))
  simp only [hj, zero_add, Real.log_one, c]
  ring

/-- **Regularization of the reference.** For positive semidefinite `ρ` and `σ`, the relative entropy
`D(ρ ‖ σ + t • 1)` tends to `D(ρ ‖ σ)` as `t → 0⁺`, including the value `⊤`. -/
theorem PosSemidef.tendsto_relativeEntropy_add_smul_one (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Tendsto (fun t : ℝ ↦ relativeEntropy ρ (σ + t • 1)) (𝓝[>] 0) (𝓝 (relativeEntropy ρ σ)) := by
  have heq : (fun t : ℝ ↦ ((-ρ.vonNeumannEntropy -
      RCLike.re (ρ * cfc Real.log (σ + t • 1)).trace : ℝ) : EReal)) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ relativeEntropy ρ (σ + t • 1) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hρ.1.relativeEntropy_eq_neg_vonNeumannEntropy_sub
      ((PosDef.posSemidef_add hσ (PosDef.one.smul (Set.mem_Ioi.1 ht))).ker_mulVecLin_le ρ)).symm
  refine Tendsto.congr' heq ?_
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  swap
  · rw [relativeEntropy_of_not_ker_le hker, EReal.tendsto_coe_nhds_top_iff]
    simpa only [sub_eq_add_neg, Function.comp_def] using tendsto_atTop_add_const_left _ _
      (tendsto_neg_atBot_atTop.comp
        (hρ.tendsto_re_trace_mul_cfc_log_add_smul_one_atBot hσ hker))
  rw [hρ.1.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, EReal.tendsto_coe]
  refine tendsto_const_nhds.sub ?_
  have h₀ := hρ.1.re_trace_mul_cfc_log_add_smul_one hσ.1 0
  rw [zero_smul, add_zero] at h₀
  simp only [h₀, hρ.1.re_trace_mul_cfc_log_add_smul_one hσ.1]
  refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
  by_cases hij : ⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_𝕜 = 0
  · simp [hij]
  by_cases hb : hσ.1.eigenvalues j = 0
  · simp [hρ.1.eigenvalues_eq_zero_of_inner_ne_zero hσ.1 hker hij hb]
  · have hcont : ContinuousAt (fun t : ℝ ↦ Real.log (hσ.1.eigenvalues j + t)) 0 :=
      (continuousAt_const.add continuousAt_id).log (by simpa using hb)
    exact ((hcont.tendsto.mono_left nhdsWithin_le_nhds).const_mul _).mul_const _

/-- For a positive definite `σ`, the relative entropy `ρ ↦ D(ρ ‖ σ)` is continuous on the Hermitian
matrices. -/
theorem PosDef.continuousOn_relativeEntropy_left (hσ : σ.PosDef) :
    ContinuousOn (fun ρ : Matrix n n 𝕜 ↦ relativeEntropy ρ σ) {ρ | ρ.IsHermitian} := by
  refine ContinuousOn.congr (continuous_coe_real_ereal.comp_continuousOn
    (continuousOn_vonNeumannEntropy.neg.sub ?_))
    fun ρ hρ ↦ hρ.relativeEntropy_eq_neg_vonNeumannEntropy_sub (hσ.ker_mulVecLin_le ρ)
  exact (RCLike.continuous_re.comp (continuous_id.matrix_mul continuous_const).matrix_trace)
    |>.continuousOn

end Matrix
