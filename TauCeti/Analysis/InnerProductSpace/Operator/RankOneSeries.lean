/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic
import TauCeti.Algebra.Algebra.Spectrum.Quasispectrum
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive

/-!
# Series of rank-one operators

Suppose `T = ∑ᵢ λᵢ |φᵢ⟩⟨φᵢ|` in operator norm. Nonnegative weights give a positive operator
(`HasSum.isPositive_smul_rankOne`). For unit vectors on the support and summable nonnegative
weights, `HasSum.nuclearENorm_eq_tsum_of_smul_rankOne` computes its trace norm.

If the vectors on the support are orthonormal, each nonzero weight is an eigenvalue.
For nonnegative weights, Bessel's inequality then gives `HasSum.le_one_iff_of_smul_rankOne`
and the corresponding real and complex spectrum criteria.
-/

public section

open Filter InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace HasSum

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {lam : ι → ℝ} {φ : ι → E} {T : E →L[𝕜] E}
  (hT : HasSum (fun i ↦ (lam i : 𝕜) • rankOne 𝕜 (φ i) (φ i)) T)

include hT

/-- A sum of rank-one operators with nonnegative weights is positive. -/
theorem isPositive_smul_rankOne [CompleteSpace E]
    (h₀ : ∀ i, 0 ≤ lam i) :
    T.IsPositive := by
  have hclosed : IsClosed {A : E →L[𝕜] E | A.IsPositive} :=
    ContinuousLinearMapWOT.isClosed_setOf_isPositive.preimage
      ContinuousLinearMapWOT.continuous_ofCLM
  refine hclosed.mem_of_tendsto hT (Eventually.of_forall fun s ↦ ?_)
  exact ContinuousLinearMap.isPositive_sum s fun k _ ↦
    (isPositive_rankOne_self _).smul_of_nonneg (RCLike.ofReal_nonneg.2 (h₀ k))

/-- The real part of the quadratic form is the weighted sum of squared inner products. -/
theorem hasSum_re_inner_apply_self_of_smul_rankOne
    (f : E) :
    HasSum (fun k ↦ lam k * ‖⟪f, φ k⟫_𝕜‖ ^ 2) (RCLike.re ⟪f, T f⟫_𝕜) := by
  have h := ((hT.mapL (ContinuousLinearMap.apply 𝕜 _ f)).mapL
    (innerSL 𝕜 f)).mapL RCLike.reCLM
  simp only [RCLike.reCLM_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
    smul_apply, rankOne_apply, inner_smul_right] at h
  convert h using 2 with k
  -- `⟪φₖ, f⟫ ⟪f, φₖ⟫ = |⟪f, φₖ⟫|²`, a real number
  rw [← inner_conj_symm f, RCLike.mul_conj, RCLike.norm_conj]
  norm_cast

/-- For nonnegative summable weights and vectors of norm one on the support, the trace norm
is the sum of the weights. -/
theorem nuclearENorm_eq_tsum_of_smul_rankOne [CompleteSpace E]
    (h₀ : ∀ i, 0 ≤ lam i)
    (hnorm : ∀ i, lam i * ‖φ i‖ ^ 2 = lam i) (hsumm : Summable lam) :
    T.nuclearENorm = ∑' k, ENNReal.ofReal (lam k) := by
  have huv : Summable fun k ↦ ‖φ k‖ * ‖(lam k : 𝕜) • φ k‖ := by
    refine hsumm.congr fun k ↦ ?_
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (h₀ k),
      mul_left_comm, ← sq, hnorm]
  have hs : HasSum (fun k ↦ rankOne 𝕜 ((lam k : 𝕜) • φ k) (φ k)) T := by
    simpa only [map_smul, smul_apply] using hT
  have hp := hT.isPositive_smul_rankOne h₀
  have hfin := hp.mem_traceClass_iff_positiveTrace_ne_top.1
    (mem_traceClass_of_hasSum_rankOne huv hs)
  have h := hp.trace_eq_toReal_positiveTrace.symm.trans (trace_eq_tsum_of_hasSum_rankOne huv hs)
  simp only [inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_mul, hnorm, ← RCLike.ofReal_tsum] at h
  rw [← hp.positiveTrace_eq_nuclearENorm, ← ENNReal.ofReal_toReal hfin,
    RCLike.ofReal_inj.mp h, ENNReal.ofReal_tsum_of_nonneg h₀ hsumm]

/-- Each vector with nonzero weight is an eigenvector if the vectors on the support are
orthonormal. -/
theorem apply_eq_of_smul_rankOne
    (ho : Orthonormal 𝕜 fun i : {i // lam i ≠ 0} ↦ φ i)
    {k : ι} (hk : lam k ≠ 0) :
    T (φ k) = (lam k : 𝕜) • φ k := by
  have hs := (hasSum_subtype_iff_of_support_subset (s := {k | lam k ≠ 0})
    fun k hk h0 ↦ hk (by simp [h0])).2 hT
  exact ho.apply_eq_of_hasSum_smul_rankOne
    (c := fun i ↦ (lam i : 𝕜)) (f := fun i ↦ φ i) hs ⟨k, hk⟩

/-- Each nonzero weight belongs to the real spectrum for an orthonormal family on the support. -/
theorem mem_spectrum_of_smul_rankOne [CompleteSpace E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (ho : Orthonormal 𝕜 fun i : {i // lam i ≠ 0} ↦ φ i)
    {k : ι} (hk : lam k ≠ 0) :
    lam k ∈ spectrum ℝ T := by
  have h : Module.End.HasEigenvector (T : Module.End 𝕜 E)
      (lam k : 𝕜) (φ k) :=
    ⟨Module.End.mem_eigenspace_iff.2 (hT.apply_eq_of_smul_rankOne ho hk), fun h0 ↦ by
      simpa [h0] using ho.1 ⟨k, hk⟩⟩
  have hmem := (Module.End.hasEigenvalue_of_hasEigenvector h).mem_spectrum
  rw [← ContinuousLinearMap.spectrum_eq] at hmem
  exact (spectrum.algebraMap_mem_iff 𝕜).1 hmem

/-- Bessel’s inequality bounds the operator by the identity for weights in `[0, 1]` and
vectors orthonormal on the support. -/
theorem le_one_of_smul_rankOne [CompleteSpace E]
    (h₀ : ∀ i, 0 ≤ lam i)
    (ho : Orthonormal 𝕜 fun i : {i // lam i ≠ 0} ↦ φ i)
    (h : ∀ k, lam k ≤ 1) : T ≤ 1 := by
  rw [ContinuousLinearMap.le_def]
  refine ⟨isPositive_one.isSymmetric.sub (hT.isPositive_smul_rankOne h₀).isSymmetric, fun x ↦ ?_⟩
  -- Bessel's inequality for the orthonormal eigenvectors of nonzero eigenvalue.
  have hs := (hasSum_subtype_iff_of_support_subset (s := {k | lam k ≠ 0})
    fun k hk ↦ left_ne_zero_of_mul hk).2 (hT.hasSum_re_inner_apply_self_of_smul_rankOne x)
  have hx : RCLike.re ⟪x, T x⟫_𝕜 ≤ ‖x‖ ^ 2 := by
    refine (hasSum_le (fun i ↦ ?_) hs (ho.inner_products_summable x).hasSum).trans
      (ho.tsum_inner_products_le x)
    rw [norm_inner_symm]
    exact mul_le_of_le_one_left (sq_nonneg _) (h i)
  rw [inner_re_symm] at hx
  simpa [reApplyInnerSelf_apply, inner_sub_left, inner_self_eq_norm_sq] using hx

/-- For nonnegative weights and vectors orthonormal on the support, the real spectrum lies
in `[0, 1]` exactly when each weight is at most one. -/
theorem spectrum_subset_Icc_iff_of_smul_rankOne [CompleteSpace E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (h₀ : ∀ i, 0 ≤ lam i)
    (ho : Orthonormal 𝕜 fun i : {i // lam i ≠ 0} ↦ φ i) :
    spectrum ℝ T ⊆ Set.Icc 0 1 ↔ ∀ k, lam k ≤ 1 := by
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · by_cases hk : lam k = 0
    · rw [hk]
      exact zero_le_one
    · exact (h (hT.mem_spectrum_of_smul_rankOne ho hk)).2
  refine TauCeti.spectrum_subset_Icc_of_nonneg_of_le_algebraMap
    (nonneg_iff_isPositive.2 (hT.isPositive_smul_rankOne h₀)) ?_
  rw [map_one]
  exact hT.le_one_of_smul_rankOne h₀ ho h

/-- For nonnegative weights and vectors orthonormal on the support, the operator is bounded
by the identity exactly when each weight is at most one. -/
theorem le_one_iff_of_smul_rankOne [CompleteSpace E]
    (h₀ : ∀ i, 0 ≤ lam i)
    (ho : Orthonormal 𝕜 fun i : {i // lam i ≠ 0} ↦ φ i) :
    T ≤ 1 ↔ ∀ k, lam k ≤ 1 := by
  let _ := NormedSpace.restrictScalars ℝ 𝕜 E
  let _ := IsScalarTower.restrictScalars ℝ 𝕜 E
  refine ⟨fun h ↦ (hT.spectrum_subset_Icc_iff_of_smul_rankOne h₀ ho).1 ?_,
    hT.le_one_of_smul_rankOne h₀ ho⟩
  refine TauCeti.spectrum_subset_Icc_of_nonneg_of_le_algebraMap
    (nonneg_iff_isPositive.2 (hT.isPositive_smul_rankOne h₀)) ?_
  rwa [map_one]

end HasSum

open scoped ComplexOrder

/-- For nonnegative weights and vectors orthonormal on the support, the complex spectrum lies
in `[0, 1]` exactly when each weight is at most one. -/
theorem HasSum.spectrum_complex_subset_Icc_iff_of_smul_rankOne {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {lam : ι → ℝ} {φ : ι → E} {T : E →L[ℂ] E}
    (hT : HasSum (fun i ↦ (lam i : ℂ) • rankOne ℂ (φ i) (φ i)) T)
    (h₀ : ∀ i, 0 ≤ lam i)
    (ho : Orthonormal ℂ fun i : {i // lam i ≠ 0} ↦ φ i) :
    spectrum ℂ T ⊆ Set.Icc 0 1 ↔ ∀ k, lam k ≤ 1 := by
  rw [← hT.spectrum_subset_Icc_iff_of_smul_rankOne h₀ ho,
    ← (hT.isPositive_smul_rankOne h₀).isSelfAdjoint.spectrumRestricts.algebraMap_image,
    Set.image_subset_iff]
  refine forall₂_congr fun r _ ↦ ?_
  simp only [Set.mem_preimage, Set.mem_Icc, Complex.coe_algebraMap, Complex.zero_le_real,
    ← Complex.ofReal_one, Complex.real_le_real]
