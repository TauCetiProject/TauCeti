/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import TauCeti.Probability.Moments.SubGaussian.Maximum
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real

/-!
# Gaussian widths

The *Gaussian width* of a set `K` in a finite-dimensional real inner product space `E` is
`w(K) = E sup_{u ∈ K} ⟪g, u⟫` for a standard Gaussian vector `g` of `E`
(`TauCeti.Probability.gaussianWidth`). The supremum is over the subtype `K`. It is used for
nonempty sets in the unit sphere or ball, where it is bounded; for empty `K` the width is `0`.

The mean `a(k) = E ‖g‖` of the chi law with `k ≥ 1` degrees of freedom lies strictly between
`√(k - 1)` and `√k`. The upper bound holds because the chi variance `k - a(k)²` is positive: the
chi law has a density. The lower bound is the Gamma-function bound `k / √(k + 1) ≤ a(k)`
(`TauCeti.Probability.mul_div_sqrt_add_one_le_integral_id_chiMeasure`) together with
`(k - 1) (k + 1) < k²`.

For a subspace `L`, the supremum of `⟪g, u⟫` over the unit sphere of `L` is the length of the
orthogonal projection of `g` onto `L`, a standard Gaussian vector of `L`, so the width is
`a(dim L)`. For a finite set in the unit ball, each `⟪g, u⟫` is centred Gaussian with variance
`‖u‖² ≤ 1`, and the maximal inequality for sub-Gaussian variables
(`TauCeti.Probability.integral_sup'_le_of_hasSubgaussianMGF`) bounds the width by
`√(2 log #K)`.

## Main results

* `TauCeti.Probability.gaussianWidth`: the Gaussian width.
* `TauCeti.Probability.integral_norm_stdGaussian_mem_Ioo`: `√(k - 1) < E ‖g‖ < √k` for
  `k = dim E ≥ 1`.
* `TauCeti.Probability.gaussianWidth_inter_sphere`: the width of the unit sphere of a subspace.
* `TauCeti.Probability.gaussianWidth_le_sqrt_two_log_card`: the width of a finite set in the
  unit ball is at most `√(2 log #K)`.

## References

* P.-G. Martinsson and J. A. Tropp, Randomized numerical linear algebra: foundations and
  algorithms, *Acta Numerica* 29 (2020), 403–572, §8.4, pp. 448–449, (8.3), p. 449.
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, (9.26), p. 285, and Proposition 8.1, (8.1) and (8.2), p. 202.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Module
open scoped RealInnerProductSpace NNReal

namespace TauCeti.Probability

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On the unit sphere of a subspace `L`, the supremum of `⟪g, u⟫` is the length of the
orthogonal projection of `g` onto `L`. For `L = ⊥` both sides are `0`. -/
theorem iSup_inner_inter_sphere (L : Submodule ℝ E) [L.HasOrthogonalProjection] (g : E) :
    ⨆ u : ((L : Set E) ∩ Metric.sphere 0 1 : Set E), ⟪g, (u : E)⟫ =
      ‖L.orthogonalProjectionOnto g‖ := by
  rcases eq_or_ne L ⊥ with rfl | hL
  · have : IsEmpty (((⊥ : Submodule ℝ E) : Set E) ∩ Metric.sphere 0 1 : Set E) :=
      ⟨fun ⟨u, hu, hs⟩ ↦ by simp_all⟩
    simp
  set p := L.orthogonalProjectionOnto g
  have hinner : ∀ u ∈ L, ⟪g, u⟫ = ⟪(p : E), u⟫ := fun u hu ↦
    (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨u, hu⟩ g).symm
  -- A unit vector of `L` where the supremum is attained.
  obtain ⟨u₀, hu₀L, hu₀⟩ : ∃ u₀ ∈ L, ‖u₀‖ = 1 ∧ ⟪g, u₀⟫ = ‖p‖ := by
    by_cases hp : p = 0
    · obtain ⟨v, hvL, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
      refine ⟨‖v‖⁻¹ • v, L.smul_mem _ hvL, norm_smul_inv_norm hv, ?_⟩
      rw [hinner _ (L.smul_mem _ hvL), hp]
      simp
    · have hp' : (p : E) ≠ 0 := by simpa using hp
      refine ⟨‖(p : E)‖⁻¹ • (p : E), L.smul_mem _ p.property, norm_smul_inv_norm hp', ?_⟩
      rw [hinner _ (L.smul_mem _ p.property), inner_smul_right, real_inner_self_eq_norm_sq,
        Submodule.norm_coe]
      field_simp
  have : Nonempty ((L : Set E) ∩ Metric.sphere 0 1 : Set E) :=
    ⟨⟨u₀, hu₀L, by simpa using hu₀.1⟩⟩
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun u ↦ ?_) fun w hw ↦
    ⟨⟨u₀, hu₀L, by simpa using hu₀.1⟩, hu₀.2 ▸ hw⟩
  obtain ⟨u, huL, hu⟩ := u
  rw [hinner u huL]
  calc ⟪(p : E), u⟫ ≤ ‖(p : E)‖ * ‖u‖ := real_inner_le_norm _ _
    _ = ‖p‖ := by rw [mem_sphere_zero_iff_norm.1 hu, mul_one, Submodule.norm_coe]

end Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The *Gaussian width* `w(K) = E sup_{u ∈ K} ⟪g, u⟫` of a set `K`, for `g` a standard Gaussian
vector of `E`. The supremum is over the subtype `K`; for empty `K` it is `0`. -/
@[expose] def gaussianWidth (K : Set E) : ℝ :=
  ∫ g, ⨆ u : K, ⟪g, (u : E)⟫ ∂stdGaussian E

omit [BorelSpace E] in
/-- Unfolding `gaussianWidth`. -/
theorem gaussianWidth_def (K : Set E) :
    gaussianWidth K = ∫ g, ⨆ u : K, ⟪g, (u : E)⟫ ∂stdGaussian E :=
  (rfl)

variable (E) in
/-- The mean norm of a standard Gaussian vector is the mean of the chi law with `dim E` degrees
of freedom. -/
theorem integral_norm_stdGaussian :
    ∫ g, ‖g‖ ∂stdGaussian E = ∫ x, x ∂chiMeasure (finrank ℝ E) 1 := by
  rw [← stdGaussian_map_norm E, integral_map (by fun_prop) (by fun_prop)]

/-- **Chi means.** The mean norm `a(k)` of a standard Gaussian vector in dimension `k ≥ 1` lies
strictly between `√(k - 1)` and `√k`. -/
theorem integral_norm_stdGaussian_mem_Ioo (hE : 1 ≤ finrank ℝ E) :
    √((finrank ℝ E : ℝ) - 1) < ∫ g, ‖g‖ ∂stdGaussian E ∧
      ∫ g, ‖g‖ ∂stdGaussian E < √(finrank ℝ E : ℝ) := by
  rw [integral_norm_stdGaussian]
  set k : ℝ := (finrank ℝ E : ℝ)
  have hk : 1 ≤ k := by simpa [k] using hE
  set m := ∫ x, x ∂chiMeasure k 1
  have hm : 0 ≤ m := integral_id_chiMeasure_nonneg k 1
  constructor
  · -- `k / √(k + 1) ≤ m` and `√(k - 1) √(k + 1) = √(k² - 1) < k`.
    have h := mul_div_sqrt_add_one_le_integral_id_chiMeasure (k := k) (s := 1) (by linarith)
      zero_le_one
    rw [one_mul] at h
    refine lt_of_lt_of_le ?_ h
    rw [lt_div_iff₀ (by positivity), ← sqrt_mul (by linarith)]
    calc √((k - 1) * (k + 1)) < √(k ^ 2) := sqrt_lt_sqrt (by nlinarith) (by nlinarith)
      _ = k := sqrt_sq (by linarith)
  · -- The chi variance `k - m²` is positive, since the chi law has a density.
    have := isProbabilityMeasure_chiMeasure (k := k) (by linarith) one_pos
    have hLp : MemLp id 2 (chiMeasure k 1) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_pow_chiMeasure k 1 2)
    have hvar : variance id (chiMeasure k 1) = k - m ^ 2 := by
      rw [variance_eq_sub hLp]
      simp [integral_sq_chiMeasure (by linarith : (0 : ℝ) ≤ k) one_pos, m]
    have hnull : chiMeasure k 1 {m} = 0 := by
      rw [chiMeasure_eq_withDensity (by linarith)]
      exact withDensity_absolutelyContinuous _ _ (Real.volume_singleton)
    have hpos : 0 < variance id (chiMeasure k 1) := by
      rw [variance_eq_integral aemeasurable_id]
      refine (integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg _) ?_).2 ?_
      · exact (hLp.sub (memLp_const _)).integrable_sq
      · have hsupp : Function.support (fun x : ℝ ↦ (id x - ∫ y, id y ∂chiMeasure k 1) ^ 2) =
            {m}ᶜ := by
          ext x
          simp [sub_eq_zero, m]
        rw [hsupp, measure_compl (measurableSet_singleton m) (measure_ne_top _ _), hnull,
          measure_univ]
        simp
    rw [lt_sqrt hm]
    linarith

/-- **The width of a subspace sphere.** The Gaussian width of the unit sphere of a subspace `L` is
the mean norm of a standard Gaussian vector in dimension `dim L`. -/
theorem gaussianWidth_inter_sphere (L : Submodule ℝ E) :
    gaussianWidth ((L : Set E) ∩ Metric.sphere 0 1) =
      ∫ g, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin (finrank ℝ L))) := by
  rw [gaussianWidth_def]
  simp only [iSup_inner_inter_sphere L]
  rw [← integral_map (φ := L.orthogonalProjectionOnto) (f := fun x : L ↦ ‖x‖) (by fun_prop)
      (by fun_prop), L.map_orthogonalProjectionOnto_stdGaussian, integral_norm_stdGaussian,
    integral_norm_stdGaussian, finrank_euclideanSpace_fin]

/-- Under the standard Gaussian, `⟪g, u⟫` is sub-Gaussian with variance proxy `‖u‖²`. -/
theorem hasSubgaussianMGF_inner_stdGaussian (u : E) :
    HasSubgaussianMGF (fun g ↦ ⟪g, u⟫) (‖u‖₊ ^ 2) (stdGaussian E) :=
  HasLaw.hasSubgaussianMGF ⟨by fun_prop, map_inner_stdGaussian u⟩

/-- **The width of a finite set.** A finite set in the unit ball has Gaussian width at most
`√(2 log #K)`. -/
theorem gaussianWidth_le_sqrt_two_log_card (K : Finset E) (hK₁ : ∀ u ∈ K, ‖u‖ ≤ 1) :
    gaussianWidth (K : Set E) ≤ √(2 * Real.log K.card) := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · have : IsEmpty ((∅ : Finset E) : Set E) := ⟨fun ⟨u, hu⟩ ↦ by simp at hu⟩
    simp [gaussianWidth_def]
  have hsup : ∀ g, ⨆ u : (K : Set E), ⟪g, (u : E)⟫ = K.sup' hK fun u ↦ ⟪g, u⟫ := fun g ↦ by
    obtain ⟨u₀, hu₀, h₀⟩ := Finset.exists_mem_eq_sup' hK fun u ↦ ⟪g, u⟫
    have : Nonempty (K : Set E) := ⟨⟨u₀, hu₀⟩⟩
    exact ciSup_eq_of_forall_le_of_forall_lt_exists_gt
      (fun u ↦ Finset.le_sup' (fun u ↦ ⟪g, u⟫) u.property) fun w hw ↦ ⟨⟨u₀, hu₀⟩, h₀ ▸ hw⟩
  rw [gaussianWidth_def]
  simp only [hsup]
  have h := integral_sup'_le_of_hasSubgaussianMGF (μ := stdGaussian E) (c := 1) hK
    (Y := fun u g ↦ ⟪g, u⟫) fun u hu ↦ by
      have h := hasSubgaussianMGF_inner_stdGaussian u
      refine ⟨h.integrable_exp_mul, fun t ↦ (h.mgf_le t).trans (exp_le_exp.2 ?_)⟩
      have : ‖u‖₊ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        simpa using hK₁ u hu)
      gcongr
  simpa using h

end TauCeti.Probability
