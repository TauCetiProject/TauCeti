/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.InnerProductSpace.SqrtRange
public import TauCeti.Probability.Moments.CenteredCovariance
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.DouglasFactorization
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.InformationTheory.Hellinger.DataProcessing
import TauCeti.InformationTheory.Hellinger.Gaussian
import TauCeti.InformationTheory.Hellinger.Pi
import TauCeti.Probability.Distributions.Gaussian.Marginal

/-!
# Feldman–Hájek: Gaussian measures that are not mutually singular

Let `μ` and `ν` be Gaussian measures on a separable real Hilbert space `H` that are not mutually
singular, with means `m₁`, `m₂` and covariance operators `C₁`, `C₂`. Their Hellinger affinity
`α` is positive, and data processing bounds `α` by the affinity of every pair of
finite-dimensional marginals. This file draws three consequences.

* The marginals along one vector `h` are real Gaussian laws of variances `⟪C₁ h, h⟫` and
  `⟪C₂ h, h⟫`. Their affinity is at least `α` only if the variances have a bounded ratio and
  `⟪m₁ - m₂, h⟫²` is bounded by a multiple of them. By Douglas's lemma, `C₁^{1/2}` and `C₂^{1/2}`
  have the same range, and `m₁ - m₂` lies in it.
* If `C₂^{1/2} = C₁^{1/2} S` and `h₁, …, h_N` are such that `uₖ = C₁^{1/2} hₖ` is orthonormal and
  diagonalizes `S S† - 1`, the marginal along the `hₖ` is a product of real Gaussian laws under
  both measures, with variances `1` and `1 + tₖ`, `tₖ = ⟪(S S† - 1) uₖ, uₖ⟫`. The affinity of
  these products is at most `exp (-c ∑ tₖ²)` with `c > 0` depending on `‖S‖` only, so `∑ tₖ²` is
  bounded, uniformly in `N`.
* Hence `S S† - P` is Hilbert–Schmidt, `P` the orthogonal projection onto `(ker C₁^{1/2})ᗮ`, when
  `S` takes its values in that subspace.

## Main results

* `ProbabilityTheory.IsGaussian.sqrtRange_le_sqrtRange_of_not_mutuallySingular`: the inclusion of
  the ranges of the square roots of the covariances.
* `ProbabilityTheory.IsGaussian.integral_sub_integral_mem_sqrtRange_of_not_mutuallySingular`: the
  difference of the means lies in the common range.
* `ProbabilityTheory.IsGaussian.hilbertSchmidtEnergy_ne_top_of_not_mutuallySingular`: the
  Hilbert–Schmidt condition.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  Theorem 6.13, p. 531.
* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Texts in Applied Mathematics 63,
  Springer, 2015, Theorem 2.51, p. 28.
-/

public section

open MeasureTheory TauCeti ContinuousLinearMap Module
open scoped RealInnerProductSpace NNReal ENNReal

namespace ProbabilityTheory.IsGaussian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-! ### Affinities of marginals -/

/-- The covariance form of a Gaussian measure is the form of its centered covariance operator. -/
private theorem covarianceBilin_eq (μ : Measure H) [IsGaussian μ] (x y : H) :
    covarianceBilin μ x y = ⟪centeredCovariance μ id x, y⟫ := by
  rw [inner_centeredCovariance_eq_covarianceBilin μ aemeasurable_id, Measure.map_id]

/-- The affinity of two Gaussian measures is at most the product of the affinities of their
marginals along finitely many vectors that are orthogonal for both covariances. -/
private theorem hellingerAffinity_le_prod (μ ν : Measure H) [IsGaussian μ] [IsGaussian ν]
    {κ : Type*} [Fintype κ] {h : κ → H}
    (hμ : Pairwise fun k l ↦ covarianceBilin μ (h k) (h l) = 0)
    (hν : Pairwise fun k l ↦ covarianceBilin ν (h k) (h l) = 0) :
    hellingerAffinity μ ν ≤ ∏ k, hellingerAffinity
      (gaussianReal ⟪h k, ∫ x, x ∂μ⟫ (covarianceBilin μ (h k) (h k)).toNNReal)
      (gaussianReal ⟪h k, ∫ x, x ∂ν⟫ (covarianceBilin ν (h k) (h k)).toNNReal) := by
  have hg : Measurable fun (x : H) k ↦ ⟪h k, x⟫ := by fun_prop
  refine (hellingerAffinity_le_hellingerAffinity_map hg.aemeasurable hg.aemeasurable).trans_eq ?_
  rw [map_inner_pi μ hμ, map_inner_pi ν hν, hellingerAffinity_pi]

/-- A positive lower bound `α` for the affinity of `N(a, v)` and `N(b, w)` bounds `v` by a
multiple of `w`. -/
private theorem pow_four_mul_le_of_le_hellingerAffinity {α : ℝ} (hα : 0 < α) {a b : ℝ} {v w : ℝ≥0}
    (h : α ≤ hellingerAffinity (gaussianReal a v) (gaussianReal b w)) :
    (v : ℝ) ≤ 4 / α ^ 4 * w := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [NNReal.coe_zero]
    positivity
  have hv' : 0 < (v : ℝ) := by positivity
  rw [hellingerAffinity_gaussianReal_gaussianReal a b (.inl hv)] at h
  have h1 : α ≤ √(2 * √((v : ℝ) * w) / (v + w)) := by
    refine h.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.2 ?_))
    rw [neg_div]
    exact neg_nonpos.2 (by positivity)
  have h2 := (Real.le_sqrt' hα).1 h1
  rw [le_div_iff₀ (by positivity)] at h2
  -- Squaring `α² (v + w) ≤ 2 √(v w)` gives `α⁴ v² ≤ 4 v w`.
  have h3 : (α ^ 2 * v) ^ 2 ≤ 4 * ((v : ℝ) * w) := by
    calc (α ^ 2 * (v : ℝ)) ^ 2 ≤ (2 * √((v : ℝ) * w)) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) (le_trans ?_ h2) 2
          gcongr
          exact le_add_of_nonneg_right w.coe_nonneg
      _ = 4 * ((v : ℝ) * w) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hv'
  linarith [show (v : ℝ) * (v * α ^ 4) = (α ^ 2 * v) ^ 2 by ring]

/-- A positive lower bound `α` for the affinity of `N(a, v)` and `N(b, w)` bounds `(a - b)²` by a
multiple of `v + w`. -/
private theorem sq_sub_le_of_le_hellingerAffinity {α : ℝ} (hα : 0 < α) {a b : ℝ} {v w : ℝ≥0}
    (h : α ≤ hellingerAffinity (gaussianReal a v) (gaussianReal b w)) :
    (a - b) ^ 2 ≤ -Real.log α * (4 * (v + w)) := by
  by_cases hvw : v ≠ 0 ∨ w ≠ 0
  · have hpos : 0 < (v : ℝ) + w := by
      rcases hvw with hv | hw <;> positivity
    rw [hellingerAffinity_gaussianReal_gaussianReal a b hvw] at h
    have h1 : √(2 * √((v : ℝ) * w) / (v + w)) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one hpos]
      have := Real.sq_sqrt (mul_nonneg v.coe_nonneg w.coe_nonneg)
      exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ((v : ℝ) - w)]) hpos.le |>.2
    have h2 := (Real.log_le_iff_le_exp hα).2
      (h.trans (mul_le_of_le_one_left (Real.exp_pos _).le h1))
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  · obtain ⟨rfl, rfl⟩ : v = 0 ∧ w = 0 := by simpa [not_or] using hvw
    -- Two point masses with positive affinity are equal.
    rcases eq_or_ne a b with rfl | hab
    · simp
    · rw [gaussianReal_zero_var, gaussianReal_zero_var, hellingerAffinity_eq_zero_iff.2] at h
      · exact absurd h hα.not_ge
      · rw [mutuallySingular_dirac_iff, Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (by simpa using hab.symm)]

section Marginal

variable {μ ν : Measure H} [IsGaussian μ] [IsGaussian ν]

/-- The affinity of two Gaussian measures is at most the affinity of their marginals along one
vector. -/
private theorem hellingerAffinity_le_marginal (h : H) :
    hellingerAffinity μ ν ≤ hellingerAffinity
      (gaussianReal ⟪h, ∫ x, x ∂μ⟫ (covarianceBilin μ h h).toNNReal)
      (gaussianReal ⟪h, ∫ x, x ∂ν⟫ (covarianceBilin ν h h).toNNReal) := by
  simpa using hellingerAffinity_le_prod μ ν (κ := Unit) (h := fun _ ↦ h)
    (fun _ _ h ↦ absurd rfl h) fun _ _ h ↦ absurd rfl h

/-! ### The Cameron–Martin spaces and the means -/

/-- If two Gaussian measures are not mutually singular, the range of the square root of the
covariance of one is contained in that of the other; by symmetry the two ranges agree. -/
theorem sqrtRange_le_sqrtRange_of_not_mutuallySingular (h : ¬ μ ⟂ₘ ν) :
    (centeredCovariance μ id).sqrtRange ≤ (centeredCovariance ν id).sqrtRange := by
  rw [(isPositive_centeredCovariance μ id).sqrtRange_le_sqrtRange_iff
    (isPositive_centeredCovariance ν id)]
  refine ⟨4 / hellingerAffinity μ ν ^ 4, fun x ↦ ?_⟩
  have := pow_four_mul_le_of_le_hellingerAffinity (hellingerAffinity_pos_iff.2 h)
    (hellingerAffinity_le_marginal x)
  rwa [Real.coe_toNNReal _ (covarianceBilin_self_nonneg x),
    Real.coe_toNNReal _ (covarianceBilin_self_nonneg x), covarianceBilin_eq,
    covarianceBilin_eq] at this

/-- If two Gaussian measures are not mutually singular, the difference of their means lies in the
range of the square root of the covariance. -/
theorem integral_sub_integral_mem_sqrtRange_of_not_mutuallySingular (h : ¬ μ ⟂ₘ ν) :
    ∫ x, x ∂μ - ∫ x, x ∂ν ∈ (centeredCovariance μ id).sqrtRange := by
  rw [(isPositive_centeredCovariance μ id).mem_sqrtRange_iff_exists_sq_norm_inner_le]
  have hα := hellingerAffinity_pos_iff.2 h
  set α := hellingerAffinity μ ν
  have hlog : 0 ≤ -Real.log α :=
    neg_nonneg.2 (Real.log_nonpos hα.le (hellingerAffinity_le_one μ ν))
  refine ⟨-Real.log α * (4 * (1 + 4 / α ^ 4)), fun x ↦ ?_⟩
  have hx := hellingerAffinity_le_marginal (μ := μ) (ν := ν) x
  have h1 := sq_sub_le_of_le_hellingerAffinity hα hx
  have h2 := pow_four_mul_le_of_le_hellingerAffinity hα
    ((hellingerAffinity_comm _ _).trans_ge hx)
  rw [Real.coe_toNNReal _ (covarianceBilin_self_nonneg x),
    Real.coe_toNNReal _ (covarianceBilin_self_nonneg x), covarianceBilin_eq,
    covarianceBilin_eq] at h1 h2
  rw [← inner_sub_right, real_inner_comm] at h1
  rw [Real.norm_eq_abs, sq_abs, RCLike.re_to_real]
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hlog
  linarith

end Marginal

/-! ### The Hilbert–Schmidt condition -/

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
/-- A bound for the diagonal sums `∑ ⟪T uₖ, uₖ⟫²` over the finite orthonormal families `u` in a
subspace `W` that diagonalize the symmetric operator `T` bounds `∑ᵢ ∑ⱼ ⟪b j, T (b i)⟫²` for every
finite orthonormal family `b` in `W`: compress `T` to the span of `b` and diagonalize. -/
private theorem sum_sum_sq_inner_le {T : H →L[ℝ] H} (hT : (T : H →ₗ[ℝ] H).IsSymmetric)
    {W : Submodule ℝ H} {K : ℝ}
    (hK : ∀ (n : ℕ) (u : Fin n → H), Orthonormal ℝ u → (∀ k, u k ∈ W) →
      (Pairwise fun k l ↦ ⟪T (u k), u l⟫ = 0) → ∑ k, ⟪T (u k), u k⟫ ^ 2 ≤ K)
    {κ : Type*} [Fintype κ] {b : κ → H} (hb : Orthonormal ℝ b) (hbW : ∀ i, b i ∈ W) :
    ∑ i, ∑ j, ⟪b j, T (b i)⟫ ^ 2 ≤ K := by
  let V : Submodule ℝ H := Submodule.span ℝ (Set.range b)
  have hVW : V ≤ W := Submodule.span_le.2 (Set.range_subset_iff.2 hbW)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let c : OrthonormalBasis κ ℝ V :=
    .mk (v := fun i ↦ ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩)
      (hb.codRestrict V fun i ↦ Submodule.subset_span ⟨i, rfl⟩) (by
        rw [← Submodule.map_le_map_iff_of_injective V.injective_subtype, Submodule.map_span,
          ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
        exact le_rfl)
  have hc (i : κ) : (c i : H) = b i :=
    congrArg Subtype.val (congrFun (OrthonormalBasis.coe_mk _ _) i)
  -- The compression of `T` to the span `V` of the family, and an orthonormal eigenbasis of it.
  let A : V →ₗ[ℝ] V := (adjoint V.subtypeL ∘L T ∘L V.subtypeL : V →L[ℝ] V)
  have hA (x y : V) : ⟪y, A x⟫ = ⟪(y : H), T x⟫ := adjoint_inner_right V.subtypeL y (T x)
  have hAs : A.IsSymmetric := fun x y ↦ by
    rw [hA, real_inner_comm, hA, real_inner_comm]
    exact hT x y
  let u := hAs.eigenvectorBasis rfl
  have hAu (k l : Fin (finrank ℝ V)) :
      ⟪T (u k : H), u l⟫ = hAs.eigenvalues rfl k * ⟪u k, u l⟫ := by
    rw [real_inner_comm, ← hA, hAs.apply_eigenvectorBasis, real_inner_smul_right, real_inner_comm]
    rfl
  -- Both sides are the squared Frobenius norm of the compression.
  calc ∑ i, ∑ j, ⟪b j, T (b i)⟫ ^ 2 = UnitarilyInvariantSeminorm.frobenius ℝ V V A ^ 2 := by
        rw [UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq c c]
        simp only [hA, hc, Real.norm_eq_abs, sq_abs]
    _ = ∑ k, ⟪T (u k : H), u k⟫ ^ 2 := by
        rw [UnitarilyInvariantSeminorm.sq_frobenius_apply u]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hAu, real_inner_self_eq_norm_sq, hAs.apply_eigenvectorBasis, norm_smul,
          u.orthonormal.1 k]
        simp
    _ ≤ K := hK _ (fun k ↦ (u k : H)) (u.orthonormal.comp_linearIsometry V.subtypeₗᵢ)
        (fun k ↦ hVW (u k).property) fun k l hkl ↦
          (hAu k l).trans (by rw [u.orthonormal.2 hkl, mul_zero])

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
/-- Under the bound of `sum_sum_sq_inner_le`, a symmetric operator `T` is Hilbert–Schmidt if some
Hilbert basis consists of vectors in the kernel of `T` and vectors in the subspace `W`. -/
private theorem hilbertSchmidtEnergy_ne_top_of_sum_sq_inner_le {T : H →L[ℝ] H}
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) {W : Submodule ℝ H} {K : ℝ}
    (hK : ∀ (n : ℕ) (u : Fin n → H), Orthonormal ℝ u → (∀ k, u k ∈ W) →
      (Pairwise fun k l ↦ ⟪T (u k), u l⟫ = 0) → ∑ k, ⟪T (u k), u k⟫ ^ 2 ≤ K)
    {ι : Type*} (e : HilbertBasis ι ℝ H) (he : ∀ i, T (e i) = 0 ∨ e i ∈ W) :
    T.hilbertSchmidtEnergy e ≠ ∞ := by
  classical
  rw [hilbertSchmidtEnergy_ne_top_iff_summable]
  refine summable_of_sum_le (c := K) (fun _ ↦ sq_nonneg _) fun F ↦ ?_
  have hsum : HasSum (fun j ↦ ∑ i ∈ F, ⟪e j, T (e i)⟫ ^ 2) (∑ i ∈ F, ‖T (e i)‖ ^ 2) :=
    hasSum_sum fun i _ ↦ by
      simpa only [real_inner_comm (e _), ← sq, real_inner_self_eq_norm_sq] using
        e.hasSum_inner_mul_inner (T (e i)) (T (e i))
  refine hasSum_le_of_sum_le hsum fun G ↦ ?_
  -- Enlarge both index sets to their union, and drop the indices of the kernel.
  set U := (F ∪ G).filter fun i ↦ T (e i) ≠ 0
  have hzero (i : ι) (hi : i ∈ F ∪ G) (hiU : i ∉ U) : T (e i) = 0 := by
    simpa [U, Finset.mem_union.1 hi] using hiU
  calc ∑ j ∈ G, ∑ i ∈ F, ⟪e j, T (e i)⟫ ^ 2
      ≤ ∑ j ∈ G, ∑ i ∈ F ∪ G, ⟪e j, T (e i)⟫ ^ 2 := by
        gcongr
        exact Finset.subset_union_left
    _ ≤ ∑ j ∈ F ∪ G, ∑ i ∈ F ∪ G, ⟪e j, T (e i)⟫ ^ 2 := by
        gcongr
        exact Finset.subset_union_right
    _ = ∑ i ∈ F ∪ G, ∑ j ∈ F ∪ G, ⟪e j, T (e i)⟫ ^ 2 := Finset.sum_comm
    _ = ∑ i ∈ U, ∑ j ∈ F ∪ G, ⟪e j, T (e i)⟫ ^ 2 :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hiU ↦ by
          simp [hzero i hi hiU]).symm
    _ = ∑ i ∈ U, ∑ j ∈ U, ⟪e j, T (e i)⟫ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦
          (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjU ↦ by
            have h := hT (e j) (e i)
            rw [coe_coe, hzero j hj hjU, inner_zero_left] at h
            rw [← h, sq, zero_mul]).symm
    _ = ∑ i : U, ∑ j : U, ⟪e j, T (e i)⟫ ^ 2 := by
        rw [← Finset.sum_coe_sort U]
        exact Finset.sum_congr rfl fun i _ ↦
          (Finset.sum_coe_sort U fun j ↦ ⟪e j, T (e i)⟫ ^ 2).symm
    _ ≤ K := sum_sum_sq_inner_le hT hK (b := fun i : U ↦ e i)
        (e.orthonormal.comp _ Subtype.val_injective)
        fun i ↦ (he i).resolve_left (Finset.mem_filter.1 i.property).2

/-- **The diagonal estimate.** Let `R₂ = R₁ S`, where `R₁` and `R₂` are the square roots of the
covariances of the Gaussian measures `μ` and `ν`. If `u₁, …, u_N` is an orthonormal family in the
range of `R₁` that diagonalizes `S S† - P`, `P` the orthogonal projection onto `(ker R₁)ᗮ`, then
`∑ ⟪(S S† - P) uₖ, uₖ⟫²` is at most a constant that depends on the affinity of `μ` and `ν` and on
`‖S‖` only. -/
private theorem sum_sq_inner_le {μ ν : Measure H} [IsGaussian μ] [IsGaussian ν] (h : ¬ μ ⟂ₘ ν)
    {S : H →L[ℝ] H} (hS : cfc Real.sqrt (centeredCovariance ν id) =
      cfc Real.sqrt (centeredCovariance μ id) ∘L S)
    {n : ℕ} {u : Fin n → H} (hu : Orthonormal ℝ u)
    (huR : ∀ k, u k ∈ (centeredCovariance μ id).sqrtRange)
    (hdiag : Pairwise fun k l ↦ ⟪(S ∘L adjoint S -
      (cfc Real.sqrt (centeredCovariance μ id)).kerᗮ.starProjection) (u k), u l⟫ = 0) :
    ∑ k, ⟪(S ∘L adjoint S -
      (cfc Real.sqrt (centeredCovariance μ id)).kerᗮ.starProjection) (u k), u k⟫ ^ 2 ≤
        -Real.log (hellingerAffinity μ ν) * (4 * (1 + ‖S‖ ^ 2) ^ 2) := by
  have hC₁ := isPositive_centeredCovariance μ (id : H → H)
  have hC₂ := isPositive_centeredCovariance ν (id : H → H)
  set R₁ := cfc Real.sqrt (centeredCovariance μ id)
  set R₂ := cfc Real.sqrt (centeredCovariance ν id)
  have hR₁ : adjoint R₁ = R₁ := IsSelfAdjoint.cfc.adjoint_eq
  have hR₂ : adjoint R₂ = R₂ := IsSelfAdjoint.cfc.adjoint_eq
  set T := S ∘L adjoint S - R₁.kerᗮ.starProjection
  choose a ha using fun k ↦ mem_sqrtRange_iff.1 (huR k)
  -- On the range of `R₁` the projection is the identity.
  have hP (k : Fin n) : R₁.kerᗮ.starProjection (u k) = u k :=
    Submodule.starProjection_eq_self_iff.2 (sqrtRange_le_orthogonal_ker _ (huR k))
  have hSu (k l : Fin n) : ⟪adjoint S (u k), adjoint S (u l)⟫ = ⟪T (u k), u l⟫ + ⟪u k, u l⟫ := by
    rw [adjoint_inner_right, sub_apply, hP, inner_sub_left, sub_add_cancel, comp_apply]
  have hR₂a (k : Fin n) : R₂ (a k) = adjoint S (u k) := by
    rw [← hR₂, hS, adjoint_comp, hR₁, comp_apply, ha]
  have hμ (k l : Fin n) : covarianceBilin μ (a k) (a l) = ⟪u k, u l⟫ := by
    rw [covarianceBilin_eq, ← hC₁.inner_cfc_sqrt_apply_cfc_sqrt_apply, ha, ha]
  have hν (k l : Fin n) : covarianceBilin ν (a k) (a l) = ⟪T (u k), u l⟫ + ⟪u k, u l⟫ := by
    rw [covarianceBilin_eq, ← hC₂.inner_cfc_sqrt_apply_cfc_sqrt_apply, ← hSu, ← hR₂a, ← hR₂a]
  have hprod := hellingerAffinity_le_prod μ ν (h := a)
    (fun k l hkl ↦ (hμ k l).trans (hu.2 hkl))
    fun k l hkl ↦ (hν k l).trans (by rw [hdiag hkl, hu.2 hkl, add_zero])
  -- Each factor is at most `exp (-tₖ² / (4 (1 + ‖S‖²)²))`, `tₖ = ⟪T uₖ, uₖ⟫`.
  have hfac (k : Fin n) : hellingerAffinity
      (gaussianReal ⟪a k, ∫ x, x ∂μ⟫ (covarianceBilin μ (a k) (a k)).toNNReal)
      (gaussianReal ⟪a k, ∫ x, x ∂ν⟫ (covarianceBilin ν (a k) (a k)).toNNReal) ≤
        Real.exp (-(⟪T (u k), u k⟫ ^ 2 / (4 * (1 + ‖S‖ ^ 2) ^ 2))) := by
    have huu : ⟪u k, u k⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu.1 k, one_pow]
    have hw : ⟪T (u k), u k⟫ + 1 = ‖adjoint S (u k)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hSu, huu]
    have hwS : ⟪T (u k), u k⟫ + 1 ≤ ‖S‖ ^ 2 := by
      rw [hw, ← LinearIsometryEquiv.norm_map adjoint S]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by simpa only [hu.1 k, mul_one] using (adjoint S).le_opNorm (u k)) 2
    rw [hμ, hν, huu, Real.toNNReal_one]
    refine (hellingerAffinity_gaussianReal_one_le_exp _ _ _).trans (Real.exp_le_exp.2 ?_)
    have hw0 : 0 ≤ ⟪T (u k), u k⟫ + 1 := hw ▸ sq_nonneg _
    rw [Real.coe_toNNReal _ hw0, add_sub_cancel_right, neg_div, neg_le_neg_iff]
    gcongr
  have hle := hprod.trans (Finset.prod_le_prod₀ (fun k _ ↦ hellingerAffinity_nonneg _ _)
    fun k _ ↦ hfac k)
  rw [← Real.exp_sum, ← Real.log_le_iff_le_exp (hellingerAffinity_pos_iff.2 h),
    Finset.sum_neg_distrib, ← Finset.sum_div, le_neg, div_le_iff₀ (by positivity)] at hle
  exact hle

/-- **Feldman–Hájek, the Hilbert–Schmidt condition.** Let `R₁` and `R₂` be the square roots of the
covariances of two Gaussian measures that are not mutually singular, and let `R₂ = R₁ S` with a
bounded operator `S` with range in `(ker R₁)ᗮ`. Then `S S† - P` is a Hilbert–Schmidt operator, `P`
the orthogonal projection onto `(ker R₁)ᗮ`. -/
theorem hilbertSchmidtEnergy_ne_top_of_not_mutuallySingular {μ ν : Measure H} [IsGaussian μ]
    [IsGaussian ν] (h : ¬ μ ⟂ₘ ν) {S : H →L[ℝ] H}
    (hS : cfc Real.sqrt (centeredCovariance ν id) =
      cfc Real.sqrt (centeredCovariance μ id) ∘L S)
    (hSker : ∀ x, S x ∈ (cfc Real.sqrt (centeredCovariance μ id)).kerᗮ)
    {ι : Type*} (b : HilbertBasis ι ℝ H) :
    (S ∘L adjoint S - (cfc Real.sqrt (centeredCovariance μ id)).kerᗮ.starProjection :
      H →L[ℝ] H).hilbertSchmidtEnergy b ≠ ∞ := by
  have hK := fun (n : ℕ) (u : Fin n → H) ↦ sum_sq_inner_le h hS (u := u)
  have hC := isPositive_centeredCovariance μ (id : H → H)
  set C := centeredCovariance μ id
  set R := cfc Real.sqrt C
  set T := S ∘L adjoint S - R.kerᗮ.starProjection
  set K := -Real.log (hellingerAffinity μ ν) * (4 * (1 + ‖S‖ ^ 2) ^ 2)
  have hT : (T : H →ₗ[ℝ] H).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.1 ((IsSelfAdjoint.mul_star_self S).sub
      (isSelfAdjoint_starProjection _))
  -- An orthonormal basis of eigenvectors of `C`: each lies in the range or in the kernel of `R`.
  obtain ⟨s, e, lam, hes, he⟩ := exists_hilbertBasis_forall_hasEigenvector
    (isCompactOperator_centeredCovariance μ id) hC.isSymmetric
  have he (i : s) : C (e i) = lam i • e i := by
    rw [hes]
    exact Module.End.mem_eigenspace_iff.1 (he i).1
  have hRR (x : H) : R (R x) = C x := by
    have hR : adjoint R = R := IsSelfAdjoint.cfc.adjoint_eq
    have := DFunLike.congr_fun hC.adjoint_comp_cfc_sqrt x
    rwa [hR] at this
  have hrange (i : s) (hi : lam i ≠ 0) : e i ∈ C.sqrtRange :=
    mem_sqrtRange_iff.2 ⟨R ((lam i)⁻¹ • e i), by
      rw [hRR, map_smul, he, smul_smul, inv_mul_cancel₀ hi, one_smul]⟩
  have hker (i : s) (hi : lam i = 0) : T (e i) = 0 := by
    have hRe : R (e i) = 0 := by
      have := hC.sq_norm_cfc_sqrt_apply (e i)
      rw [he, hi, zero_smul, inner_zero_left, map_zero] at this
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have hSe : adjoint S (e i) = 0 := ext_inner_right ℝ fun y ↦ by
      rw [adjoint_inner_left, inner_zero_left]
      exact Submodule.inner_right_of_mem_orthogonal (K := R.ker) hRe (hSker y)
    rw [sub_apply, comp_apply, hSe, map_zero, zero_sub, neg_eq_zero,
      Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
    exact fun y hy ↦ Submodule.inner_right_of_mem_orthogonal (K := R.ker) hRe hy
  rw [T.hilbertSchmidtEnergy_indep b e]
  exact hilbertSchmidtEnergy_ne_top_of_sum_sq_inner_le hT hK e fun i ↦
    (eq_or_ne (lam i) 0).imp (hker i) (hrange i)

end ProbabilityTheory.IsGaussian
