/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Completion
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic
import TauCeti.Algebra.Algebra.Spectrum.Quasispectrum
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.Analysis.Normed.Operator.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Completion
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive

/-!
# Series of rank-one operators

Let `T` be an operator on an inner product space with `T = ∑ᵢ λᵢ |φᵢ⟩⟨φᵢ|` pointwise, for
real weights `λᵢ` and vectors `φᵢ` indexed by any type. Then `T` is symmetric with quadratic form
`re ⟪f, T f⟫ = ∑ᵢ λᵢ |⟪f, φᵢ⟫|²`. If the weights are nonnegative, `T` is positive, and
its trace norm is `∑ᵢ λᵢ ‖φᵢ‖²`, also when this sum is infinite.

If the `φᵢ` with `λᵢ ≠ 0` are orthonormal, then each of them is an eigenvector of `T` with
eigenvalue `λᵢ`, and by Bessel's inequality `T ≤ 1` exactly when every `λᵢ ≤ 1`. The order of the
weights plays no role, in contrast to `ContinuousLinearMap.IsEigenExpansion`, where they are
nonincreasing.

## Main results

For `ContinuousLinearMap.HasRankOneExpansion`, the following lemmas give:

* `isSymmetric` and `hasSum_re_inner_apply_self`: symmetry and the quadratic form.
* `isPositive` and `nuclearENorm_eq_tsum`: positivity and the trace norm for nonnegative weights.
* `apply_eq_smul` and `mem_spectrum`: nonzero weights are eigenvalues in the real spectrum.
* `le_one` and `le_one_iff`: the operator bound by Bessel's inequality.
* `spectrum_subset_Icc_iff` and `spectrum_complex_subset_Icc_iff`: for nonnegative weights on a
  Hilbert space, the spectrum lies in `[0, 1]` if and only if every weight is at most `1`.
-/

public section

open InnerProductSpace
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A pointwise expansion of `T` as a sum of real multiples of `|φᵢ⟩⟨φᵢ|`. -/
def HasRankOneExpansion (T : E →L[𝕜] E) (lam : ι → ℝ) (φ : ι → E) : Prop :=
  ∀ x, HasSum (fun i ↦ (lam i : 𝕜) • ⟪φ i, x⟫_𝕜 • φ i) (T x)

theorem hasRankOneExpansion_def {T : E →L[𝕜] E} {lam : ι → ℝ} {φ : ι → E} :
    T.HasRankOneExpansion lam φ ↔ ∀ x, HasSum (fun i ↦ (lam i : 𝕜) • ⟪φ i, x⟫_𝕜 • φ i) (T x) :=
  Iff.rfl

namespace HasRankOneExpansion

variable {lam : ι → ℝ} {φ : ι → E} {T : E →L[𝕜] E} (hT : T.HasRankOneExpansion lam φ)

include hT

/-- Pairing the expansion of `T x` with `y` gives a scalar series for `⟪y, T x⟫`. -/
theorem hasSum_inner_apply (y x : E) :
    HasSum (fun i ↦ (lam i : 𝕜) * (⟪φ i, x⟫_𝕜 * ⟪y, φ i⟫_𝕜)) ⟪y, T x⟫_𝕜 := by
  simpa only [innerSL_apply_apply, inner_smul_right] using (hT x).mapL (innerSL 𝕜 y)

/-- A sum of rank-one operators with real weights is symmetric. -/
theorem isSymmetric : (T : E →ₗ[𝕜] E).IsSymmetric := by
  intro x y
  have h := (RCLike.hasSum_conj' 𝕜).2 (hT.hasSum_inner_apply y x)
  simp only [map_mul, RCLike.conj_ofReal, inner_conj_symm] at h
  refine h.unique ?_
  simpa only [mul_comm ⟪x, φ _⟫_𝕜, coe_coe] using hT.hasSum_inner_apply x y

/-- The real part of the quadratic form is the weighted sum of squared inner products. -/
theorem hasSum_re_inner_apply_self (f : E) :
    HasSum (fun k ↦ lam k * ‖⟪f, φ k⟫_𝕜‖ ^ 2) (RCLike.re ⟪f, T f⟫_𝕜) := by
  have h := RCLike.hasSum_re 𝕜 (hT.hasSum_inner_apply f f)
  convert h using 2 with k
  -- `⟪φₖ, f⟫ ⟪f, φₖ⟫ = |⟪f, φₖ⟫|²`, a real number
  rw [← inner_conj_symm f, RCLike.mul_conj, RCLike.norm_conj]
  norm_cast

/-- A sum of rank-one operators with nonnegative weights is positive. -/
theorem isPositive (h₀ : ∀ i, 0 ≤ lam i) : T.IsPositive := by
  refine ⟨hT.isSymmetric, fun f ↦ ?_⟩
  rw [reApplyInnerSelf_apply, inner_re_symm]
  exact (hT.hasSum_re_inner_apply_self f).nonneg fun i ↦
    mul_nonneg (h₀ i) (sq_nonneg _)

open UniformSpace Filter Topology

/-- A nonnegative rank-one expansion extends pointwise to the completion. -/
theorem completion (h₀ : ∀ i, 0 ≤ lam i) :
    T.completion.HasRankOneExpansion lam (fun i ↦ (φ i : Completion E)) := by
  let ψ : ι → Completion E := fun i ↦ φ i
  let S (s : Finset ι) := ∑ i ∈ s, (lam i : 𝕜) • rankOne 𝕜 (ψ i) (ψ i)
  have hS (s : Finset ι) : (S s).HasRankOneExpansion (fun i : s ↦ lam i) (fun i ↦ ψ i) := by
    intro x
    simpa [S, Finset.sum_attach s fun i ↦ (lam i : 𝕜) • ⟪ψ i, x⟫_𝕜 • ψ i] using
      hasSum_fintype (fun i : s ↦ (lam i : 𝕜) • ⟪ψ i, x⟫_𝕜 • ψ i)
  -- The quadratic forms of the partial sums are bounded by that of T on the dense image.
  have hb (s : Finset ι) : ‖S s‖ ≤ ‖T.completion‖ := by
    have hp := (hS s).isPositive fun i ↦ h₀ i
    apply norm_le_norm_of_nonneg_of_le (nonneg_iff_isPositive.mpr hp)
    rw [le_def]
    refine ⟨(hT.isPositive h₀).completion.isSymmetric.sub hp.isSymmetric, fun x ↦ ?_⟩
    induction x using Completion.induction_on with
    | hp => exact isClosed_le continuous_const (by unfold reApplyInnerSelf; fun_prop)
    | ih x =>
      rw [reApplyInnerSelf_apply, inner_re_symm, sub_apply, inner_sub_right, map_sub, sub_nonneg,
        ← ((hS s).hasSum_re_inner_apply_self _).tsum_eq, tsum_fintype]
      simpa [ψ, Finset.sum_attach s fun i ↦ lam i * ‖⟪x, φ i⟫_𝕜‖ ^ 2] using
        sum_le_hasSum s (fun i _ ↦ mul_nonneg (h₀ i) (sq_nonneg _))
          (hT.hasSum_re_inner_apply_self x)
  intro x
  have ht : Tendsto (fun s ↦ S s x) atTop (𝓝 (T.completion x)) := by
    refine tendsto_apply_of_dense (D := Set.range ((↑) : E → Completion E))
      (f := S) (g := T.completion) Completion.denseRange_coe (Eventually.of_forall hb) ?_ x
    rintro _ ⟨y, rfl⟩
    simpa [S, ψ, HasSum, Completion.coe_smul] using
      (hT y).mapL (Completion.toComplL : E →L[𝕜] Completion E)
  simpa [S, ψ, HasSum] using ht

/-- The extended trace norm of a nonnegatively weighted rank-one series is the sum of
the weights times the squared norms of the vectors. -/
theorem nuclearENorm_eq_tsum (h₀ : ∀ i, 0 ≤ lam i) :
    T.nuclearENorm = ∑' k, ENNReal.ofReal (lam k * ‖φ k‖ ^ 2) := by
  let ψ : ι → Completion E := fun i ↦ φ i
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 (Completion E)
  have hc := hT.completion h₀
  have hnn (k : ι) (x : Completion E) : 0 ≤ lam k * ‖⟪x, ψ k⟫_𝕜‖ ^ 2 :=
    mul_nonneg (h₀ k) (sq_nonneg _)
  have heq : T.nuclearENorm = T.completion.nuclearENorm := by
    simp [nuclearENorm_def, singularValue_completion]
  rw [heq, (hc.isPositive h₀).nuclearENorm_eq_tsum_inner b]
  -- Expand each diagonal entry, exchange the sums, and use Parseval for each vector.
  calc ∑' i, ENNReal.ofReal (RCLike.re ⟪T.completion (b i), b i⟫_𝕜)
      = ∑' i, ∑' k, ENNReal.ofReal (lam k * ‖⟪b i, ψ k⟫_𝕜‖ ^ 2) := by
        refine tsum_congr fun i ↦ ?_
        have h := hc.hasSum_re_inner_apply_self (b i)
        rw [inner_re_symm, ← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (hnn · (b i)) h.summable]
    _ = ∑' k, ∑' i, ENNReal.ofReal (lam k * ‖⟪b i, ψ k⟫_𝕜‖ ^ 2) := tsum_comm
    _ = ∑' k, ENNReal.ofReal (lam k * ‖φ k‖ ^ 2) := by
        refine tsum_congr fun k ↦ ?_
        have h := (b.hasSum_norm_inner_sq (ψ k)).mul_left (lam k)
        rw [← ENNReal.ofReal_tsum_of_nonneg (hnn k <| b ·) h.summable, h.tsum_eq,
          show ‖ψ k‖ = ‖φ k‖ from Completion.norm_coe _]

/-- If the vectors with nonzero weight are orthonormal, then each of them is an eigenvector of `T`,
with its weight as eigenvalue. -/
theorem apply_eq_smul
    (ho : Orthonormal 𝕜 fun i : {i // lam i ≠ 0} ↦ φ i)
    {k : ι} (hk : lam k ≠ 0) :
    T (φ k) = (lam k : 𝕜) • φ k := by
  refine (hT (φ k)).eq_smul_of_inner_eq_zero (ho.1 ⟨k, hk⟩) fun i hi hc ↦ ?_
  have h : lam i ≠ 0 := fun h ↦ hc (by simp [h])
  exact ho.2 (i := ⟨i, h⟩) (j := ⟨k, hk⟩) fun e ↦ hi (congrArg Subtype.val e)

/-- Each nonzero weight belongs to the real spectrum for an orthonormal family on the support. -/
theorem mem_spectrum [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (ho : Orthonormal 𝕜 fun i : {i // lam i ≠ 0} ↦ φ i)
    {k : ι} (hk : lam k ≠ 0) :
    lam k ∈ spectrum ℝ T :=
  T.mem_spectrum_of_apply_eq_algebraMap_smul (ho.ne_zero ⟨k, hk⟩) (hT.apply_eq_smul ho hk)

/-- Bessel's inequality bounds the operator by the identity for weights at most one and
vectors orthonormal on the support. -/
theorem le_one
    (ho : Orthonormal 𝕜 fun i : {i // lam i ≠ 0} ↦ φ i)
    (h : ∀ k, lam k ≤ 1) : T ≤ 1 := by
  rw [ContinuousLinearMap.le_def]
  refine ⟨isPositive_one.isSymmetric.sub hT.isSymmetric, fun x ↦ ?_⟩
  -- Bessel's inequality for the orthonormal vectors with nonzero weight.
  have hs := (hasSum_subtype_iff_of_support_subset (s := {k | lam k ≠ 0})
    fun k hk ↦ left_ne_zero_of_mul hk).2 (hT.hasSum_re_inner_apply_self x)
  have hx : RCLike.re ⟪x, T x⟫_𝕜 ≤ ‖x‖ ^ 2 := by
    refine (hasSum_le (fun i ↦ ?_) hs (ho.inner_products_summable x).hasSum).trans
      (ho.tsum_inner_products_le x)
    rw [norm_inner_symm]
    exact mul_le_of_le_one_left (sq_nonneg _) (h i)
  rw [inner_re_symm] at hx
  simpa [reApplyInnerSelf_apply, inner_sub_left, inner_self_eq_norm_sq] using hx

/-- For nonnegative weights and vectors orthonormal on the support, the real spectrum lies
in `[0, 1]` exactly when each weight is at most one. -/
theorem spectrum_subset_Icc_iff [CompleteSpace E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (h₀ : ∀ i, 0 ≤ lam i)
    (ho : Orthonormal 𝕜 fun i : {i // lam i ≠ 0} ↦ φ i) :
    spectrum ℝ T ⊆ Set.Icc 0 1 ↔ ∀ k, lam k ≤ 1 := by
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · by_cases hk : lam k = 0
    · rw [hk]
      exact zero_le_one
    · exact (h (hT.mem_spectrum ho hk)).2
  refine TauCeti.spectrum_subset_Icc_of_nonneg_of_le_algebraMap
    (nonneg_iff_isPositive.2 (hT.isPositive h₀)) ?_
  rw [map_one]
  exact hT.le_one ho h

/-- For vectors orthonormal on the support, the operator is bounded by the identity
exactly when each weight is at most one. -/
theorem le_one_iff
    (ho : Orthonormal 𝕜 fun i : {i // lam i ≠ 0} ↦ φ i) :
    T ≤ 1 ↔ ∀ k, lam k ≤ 1 := by
  refine ⟨fun h k ↦ ?_, hT.le_one ho⟩
  by_cases hk : lam k = 0
  · simp [hk]
  have hn : ‖φ k‖ = 1 := ho.1 ⟨k, hk⟩
  have hx := (ContinuousLinearMap.le_def.mp h).2 (φ k)
  simpa [reApplyInnerSelf_apply, inner_sub_left, hT.apply_eq_smul ho hk,
    inner_smul_left, inner_self_eq_norm_sq_to_K, hn] using hx

end HasRankOneExpansion

end ContinuousLinearMap

open scoped ComplexOrder

/-- For nonnegative weights and vectors orthonormal on the support, the complex spectrum lies
in `[0, 1]` exactly when each weight is at most one. -/
theorem ContinuousLinearMap.HasRankOneExpansion.spectrum_complex_subset_Icc_iff
    {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {lam : ι → ℝ} {φ : ι → E} {T : E →L[ℂ] E}
    (hT : T.HasRankOneExpansion lam φ)
    (h₀ : ∀ i, 0 ≤ lam i)
    (ho : Orthonormal ℂ fun i : {i // lam i ≠ 0} ↦ φ i) :
    spectrum ℂ T ⊆ Set.Icc 0 1 ↔ ∀ k, lam k ≤ 1 := by
  rw [← hT.spectrum_subset_Icc_iff h₀ ho,
    ← (hT.isPositive h₀).isSelfAdjoint.spectrumRestricts.algebraMap_image,
    Set.image_subset_iff]
  refine forall₂_congr fun r _ ↦ ?_
  simp only [Set.mem_preimage, Set.mem_Icc, Complex.coe_algebraMap, Complex.zero_le_real,
    ← Complex.ofReal_one, Complex.real_le_real]
