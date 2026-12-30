/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic
import TauCeti.Algebra.Algebra.Spectrum.Quasispectrum
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive

/-!
# Series of rank-one operators

Let `T` be an operator on an inner product space with `T = ∑ᵢ λᵢ |φᵢ⟩⟨φᵢ|` in operator norm, for
real weights `λᵢ` and vectors `φᵢ` indexed by any type. Then `T` is symmetric with quadratic form
`re ⟪f, T f⟫ = ∑ᵢ λᵢ |⟪f, φᵢ⟫|²`. If the weights are nonnegative, `T` is positive, and on a Hilbert
space its trace norm is `∑ᵢ λᵢ ‖φᵢ‖²`, also when this sum is infinite.

If the `φᵢ` with `λᵢ ≠ 0` are orthonormal, then each of them is an eigenvector of `T` with
eigenvalue `λᵢ`, and by Bessel's inequality `T ≤ 1` exactly when every `λᵢ ≤ 1`. The order of the
weights plays no role, in contrast to `ContinuousLinearMap.IsEigenExpansion`, where they are
nonincreasing.

## Main results

* `HasSum.isSymmetric_smul_rankOne`, `HasSum.hasSum_re_inner_apply_self_of_smul_rankOne`: symmetry
  and the quadratic form.
* `HasSum.isPositive_smul_rankOne`: nonnegative weights give a positive operator.
* `HasSum.nuclearENorm_eq_tsum_of_smul_rankOne`: the trace norm for nonnegative weights.
* `HasSum.apply_eq_of_smul_rankOne`, `HasSum.mem_spectrum_of_smul_rankOne`: nonzero weights are
  eigenvalues and lie in the real spectrum.
* `HasSum.le_one_iff_of_smul_rankOne`: `T ≤ 1` if and only if every weight is at most `1` (Bessel's
  inequality, `HasSum.le_one_of_smul_rankOne`).
* `HasSum.spectrum_subset_Icc_iff_of_smul_rankOne`,
  `HasSum.spectrum_complex_subset_Icc_iff_of_smul_rankOne`: for nonnegative weights on a Hilbert
  space, the spectrum lies in `[0, 1]` if and only if every weight is at most `1`.
-/

public section

open Filter InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace HasSum

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {lam : ι → ℝ} {φ : ι → E} {T : E →L[𝕜] E}
  (hT : HasSum (fun i ↦ (lam i : 𝕜) • rankOne 𝕜 (φ i) (φ i)) T)

include hT

/-- A sum of rank-one operators with real weights is symmetric. -/
theorem isSymmetric_smul_rankOne : (T : E →ₗ[𝕜] E).IsSymmetric := by
  refine isClosed_setOf_isSymmetric.mem_of_tendsto hT (Eventually.of_forall fun s ↦ ?_)
  rw [Set.mem_ofPred_eq, toLinearMap_sum]
  exact LinearMap.isSymmetric_sum s fun _ _ ↦
    (isSymmetric_rankOne_self _).smul (RCLike.conj_ofReal _)

/-- The real part of the quadratic form is the weighted sum of squared inner products. -/
theorem hasSum_re_inner_apply_self_of_smul_rankOne (f : E) :
    HasSum (fun k ↦ lam k * ‖⟪f, φ k⟫_𝕜‖ ^ 2) (RCLike.re ⟪f, T f⟫_𝕜) := by
  have h := ((hT.mapL (ContinuousLinearMap.apply 𝕜 _ f)).mapL (innerSL 𝕜 f)).mapL RCLike.reCLM
  simp only [RCLike.reCLM_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
    smul_apply, rankOne_apply, inner_smul_right] at h
  convert h using 2 with k
  -- `⟪φₖ, f⟫ ⟪f, φₖ⟫ = |⟪f, φₖ⟫|²`, a real number
  rw [← inner_conj_symm f, RCLike.mul_conj, RCLike.norm_conj]
  norm_cast

/-- A sum of rank-one operators with nonnegative weights is positive. -/
theorem isPositive_smul_rankOne (h₀ : ∀ i, 0 ≤ lam i) : T.IsPositive := by
  refine ⟨hT.isSymmetric_smul_rankOne, fun f ↦ ?_⟩
  rw [reApplyInnerSelf_apply, inner_re_symm]
  exact (hT.hasSum_re_inner_apply_self_of_smul_rankOne f).nonneg fun i ↦
    mul_nonneg (h₀ i) (sq_nonneg _)

/-- The extended trace norm of a nonnegatively weighted rank-one series is the sum of
the weights times the squared norms of the vectors. -/
theorem nuclearENorm_eq_tsum_of_smul_rankOne [CompleteSpace E]
    (h₀ : ∀ i, 0 ≤ lam i) :
    T.nuclearENorm = ∑' k, ENNReal.ofReal (lam k * ‖φ k‖ ^ 2) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  have hp := hT.isPositive_smul_rankOne h₀
  have hnn (k : ι) (x : E) : 0 ≤ lam k * ‖⟪x, φ k⟫_𝕜‖ ^ 2 := mul_nonneg (h₀ k) (sq_nonneg _)
  rw [hp.nuclearENorm_eq_tsum_inner b]
  -- Expand each diagonal entry, exchange the sums, and use Parseval for each vector.
  calc ∑' i, ENNReal.ofReal (RCLike.re ⟪T (b i), b i⟫_𝕜)
      = ∑' i, ∑' k, ENNReal.ofReal (lam k * ‖⟪b i, φ k⟫_𝕜‖ ^ 2) := by
        refine tsum_congr fun i ↦ ?_
        have h := hT.hasSum_re_inner_apply_self_of_smul_rankOne (b i)
        rw [inner_re_symm, ← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (hnn · (b i)) h.summable]
    _ = ∑' k, ∑' i, ENNReal.ofReal (lam k * ‖⟪b i, φ k⟫_𝕜‖ ^ 2) := tsum_comm
    _ = ∑' k, ENNReal.ofReal (lam k * ‖φ k‖ ^ 2) := by
        refine tsum_congr fun k ↦ ?_
        have h := (b.hasSum_norm_inner_sq (φ k)).mul_left (lam k)
        rw [← ENNReal.ofReal_tsum_of_nonneg (hnn k <| b ·) h.summable, h.tsum_eq]

/-- If the vectors with nonzero weight are orthonormal, then each of them is an eigenvector of `T`,
with its weight as eigenvalue. -/
theorem apply_eq_of_smul_rankOne
    (ho : Orthonormal 𝕜 fun i : {i // lam i ≠ 0} ↦ φ i)
    {k : ι} (hk : lam k ≠ 0) :
    T (φ k) = (lam k : 𝕜) • φ k := by
  have hs := (hasSum_subtype_iff_of_support_subset (s := {k | lam k ≠ 0})
    fun k hk h0 ↦ hk (by simp [h0])).2 hT
  exact ho.apply_eq_of_hasSum_smul_rankOne
    (c := fun i ↦ (lam i : 𝕜)) (f := fun i ↦ φ i) hs ⟨k, hk⟩

/-- Each nonzero weight belongs to the real spectrum for an orthonormal family on the support. -/
theorem mem_spectrum_of_smul_rankOne [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (ho : Orthonormal 𝕜 fun i : {i // lam i ≠ 0} ↦ φ i)
    {k : ι} (hk : lam k ≠ 0) :
    lam k ∈ spectrum ℝ T := by
  have h : Module.End.HasEigenvector (T : Module.End 𝕜 E) (lam k : 𝕜) (φ k) :=
    ⟨Module.End.mem_eigenspace_iff.2 (hT.apply_eq_of_smul_rankOne ho hk), fun h0 ↦ by
      simpa [h0] using ho.1 ⟨k, hk⟩⟩
  have hmem := (Module.End.hasEigenvalue_of_hasEigenvector h).mem_spectrum
  refine (spectrum.algebraMap_mem_iff 𝕜).1 fun hu ↦ hmem ?_
  -- A bounded inverse of `λₖ - T` is an inverse of the linear map.
  rw [spectrum.mem_resolventSet_iff]
  convert hu.map (toLinearMapRingHom (M₁ := E) (R₁ := 𝕜)) using 1
  ext x
  simp [Algebra.algebraMap_eq_smul_one]

/-- Bessel's inequality bounds the operator by the identity for weights at most one and
vectors orthonormal on the support. -/
theorem le_one_of_smul_rankOne
    (ho : Orthonormal 𝕜 fun i : {i // lam i ≠ 0} ↦ φ i)
    (h : ∀ k, lam k ≤ 1) : T ≤ 1 := by
  rw [ContinuousLinearMap.le_def]
  refine ⟨isPositive_one.isSymmetric.sub hT.isSymmetric_smul_rankOne, fun x ↦ ?_⟩
  -- Bessel's inequality for the orthonormal vectors with nonzero weight.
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
  exact hT.le_one_of_smul_rankOne ho h

/-- For vectors orthonormal on the support, the operator is bounded by the identity
exactly when each weight is at most one. -/
theorem le_one_iff_of_smul_rankOne
    (ho : Orthonormal 𝕜 fun i : {i // lam i ≠ 0} ↦ φ i) :
    T ≤ 1 ↔ ∀ k, lam k ≤ 1 := by
  refine ⟨fun h k ↦ ?_, hT.le_one_of_smul_rankOne ho⟩
  by_cases hk : lam k = 0
  · simp [hk]
  have hn : ‖φ k‖ = 1 := ho.1 ⟨k, hk⟩
  have hx := (ContinuousLinearMap.le_def.mp h).2 (φ k)
  simpa [reApplyInnerSelf_apply, inner_sub_left, hT.apply_eq_of_smul_rankOne ho hk,
    inner_smul_left, inner_self_eq_norm_sq_to_K, hn] using hx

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
