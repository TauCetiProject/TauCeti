/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Convex.SupportFunction.Integrable
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.Gram.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.DualNorm
import TauCeti.Analysis.Matrix.EuclideanLin.Rows
import TauCeti.Data.Finset.Lattice.Fold
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.FiniteExtrema
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Gaussian.SudakovMinoration
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Moments.SubGaussian.Maximum
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Multivariate

/-!
# Gaussian widths

The *Gaussian width* of a bounded set `K` in a finite-dimensional real inner product space `E` is
`w(K) = E sup_{u ∈ K} ⟪g, u⟫` for a standard Gaussian vector `g` of `E`
(`Set.gaussianWidth`). The supremum is over the subtype `K`. It is used for
nonempty sets in the unit sphere or ball, where it is bounded; for empty `K` the width is `0`.

The mean `a(k) = E ‖g‖` of the chi law with `k ≥ 1` degrees of freedom lies strictly between
`√(k - 1)` and `√k` (`TauCeti.Probability.integral_norm_stdGaussian_mem_Ioo`, in
`TauCeti.Probability.Distributions.Chi.Gaussian`).

For a subspace `L`, the supremum of `⟪g, u⟫` over the unit sphere of `L` is the length of the
orthogonal projection of `g` onto `L` (`Submodule.iSup_inner_inter_sphere`), a standard Gaussian
vector of `L`, so the width is `a(dim L)`. For a finite set in the closed ball of radius `R`,
`g` is a sub-Gaussian vector with variance proxy `1`
(`ProbabilityTheory.HasLaw.isSubgaussianVector_stdGaussian`), so each `⟪g, u⟫` is centred with
variance proxy `‖u‖² ≤ R²`, and the maximal inequality for sub-Gaussian variables
(`TauCeti.integral_sup'_le_of_hasSubgaussianMGF`), which needs no independence, bounds the width
by `R √(2 log #K)`. The unit-ball bound `√(2 log #K)` is the case `R = 1`. Conversely, if the
points of a finite set are pairwise at distance at least `ε`, the Gaussian vector
`(⟪g, u⟫)_{u ∈ K}` has increments `‖u - v‖² ≥ ε²`, and Sudakov's minoration bounds the width below
by a multiple of `ε √(log #K)`.

## Main results

* `Set.gaussianWidth`: the Gaussian width.
* `Set.gaussianWidth_empty`, `Set.gaussianWidth_singleton`: the empty set and a singleton have
  width `0`.
* `Set.gaussianWidth_convexHull`, `Set.gaussianWidth_closure`: the width does not change under
  convex hull and closure.
* `DenseRange.tendsto_integral_sup'_inner_gaussianWidth`: finite samples of a dense sequence
  recover the width of a bounded set.
* `Submodule.gaussianWidth_inter_sphere`, `Set.gaussianWidth_sphere`: the width of the unit sphere
  of a subspace and of the whole space.
* `Submodule.gaussianWidth_inter_sphere_le_sqrt_finrank`: the width of the unit sphere of a
  subspace `L` is at most `√(dim L)`.
* `Finset.gaussianWidth_le_mul_sqrt_two_log_card`: the width of a finite set in the closed ball
  of radius `R` is at most `R √(2 log #K)`; in the unit ball
  (`Finset.gaussianWidth_le_sqrt_two_log_card`) it is at most `√(2 log #K)`.
* `Finset.mul_sqrt_log_card_div_le_gaussianWidth`: the width of a finite set with points pairwise
  at distance at least `ε` is at least `ε √(log #K) / 156`.

## References

* P.-G. Martinsson and J. A. Tropp, Randomized numerical linear algebra: foundations and
  algorithms, *Acta Numerica* 29 (2020), 403–572, §8.4, pp. 448–449, (8.3), p. 449.
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, (9.26), p. 285, and Proposition 8.1, (8.1) and (8.2), p. 202.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, Theorem 7.4.1
  (Sudakov's minoration).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Module TauCeti TauCeti.Probability
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace Set

/-- The *Gaussian width* `w(K) = E sup_{u ∈ K} ⟪g, u⟫` of a bounded set `K`, for `g` a standard
Gaussian vector of `E`. The empty set has width zero. For unbounded `K`, the real support function
returns zero in directions with infinite supremum, and the integral returns zero for a
nonintegrable integrand. The resulting value does not represent the Gaussian width. -/
def gaussianWidth (K : Set E) : ℝ :=
  ∫ g, K.realSupportFunction g ∂stdGaussian E

omit [BorelSpace E] in
/-- Gaussian width is the expected support function evaluated at a standard Gaussian vector. -/
theorem gaussianWidth_eq_integral_realSupportFunction (K : Set E) :
    K.gaussianWidth = ∫ g, K.realSupportFunction g ∂stdGaussian E := (rfl)

omit [BorelSpace E] in
/-- Gaussian width as the expected supremum of inner products. -/
theorem gaussianWidth_def (K : Set E) :
    K.gaussianWidth = ∫ g, ⨆ u : K, ⟪g, (u : E)⟫ ∂stdGaussian E := by
  rw [gaussianWidth_eq_integral_realSupportFunction]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  rw [realSupportFunction_eq_sSup, sSup_image']
  simp_rw [real_inner_comm g]

omit [BorelSpace E] in
/-- The Gaussian width of the empty set is `0`. -/
@[simp]
theorem gaussianWidth_empty : gaussianWidth (∅ : Set E) = 0 := by
  simp [gaussianWidth_eq_integral_realSupportFunction]

/-- A singleton has Gaussian width `0`: the integrand `⟪x, g⟫` is a centred Gaussian. -/
@[simp]
theorem gaussianWidth_singleton (x : E) : ({x} : Set E).gaussianWidth = 0 := by
  simpa [gaussianWidth_eq_integral_realSupportFunction] using
    integral_strongDual_stdGaussian (innerSL ℝ x)

/-- A bounded set has nonnegative Gaussian width: each of its points gives a centred
linear functional below the support function. -/
theorem gaussianWidth_nonneg {K : Set E} (hK : Bornology.IsBounded K) : 0 ≤ K.gaussianWidth := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  rw [gaussianWidth_eq_integral_realSupportFunction]
  have hz : ∫ g, ⟪a, g⟫ ∂stdGaussian E = 0 := integral_strongDual_stdGaussian (innerSL ℝ a)
  rw [← hz]
  exact integral_mono (IsGaussian.integrable_id.const_inner a)
    (IsGaussian.integrable_id.realSupportFunction hK) fun g ↦
      le_realSupportFunction ha (hK.image_inner g).bddAbove

omit [BorelSpace E] in
/-- Taking the convex hull of a set does not change its Gaussian width. -/
@[simp]
theorem gaussianWidth_convexHull (K : Set E) :
    (convexHull ℝ K).gaussianWidth = K.gaussianWidth := by
  simp only [gaussianWidth_eq_integral_realSupportFunction, realSupportFunction_convexHull]

omit [BorelSpace E] in
/-- Taking the closure of a set does not change its Gaussian width. -/
@[simp]
theorem gaussianWidth_closure (K : Set E) : (closure K).gaussianWidth = K.gaussianWidth := by
  simp only [gaussianWidth_eq_integral_realSupportFunction, realSupportFunction_closure]

end Set

open Filter Finset Topology in
/-- For a dense sequence in a bounded set, the expected maxima of the first `k + 1` inner
products with a standard Gaussian vector converge to the Gaussian width of the set. -/
theorem DenseRange.tendsto_integral_sup'_inner_gaussianWidth {K : Set E} {u : ℕ → K}
    (hu : DenseRange u) (hK : Bornology.IsBounded K) :
    Tendsto (fun k : ℕ ↦ ∫ g, univ.sup' univ_nonempty (fun i : Fin (k + 1) ↦ ⟪(u i).val, g⟫)
      ∂stdGaussian E) atTop (𝓝 K.gaussianWidth) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  simp only [Set.gaussianWidth_eq_integral_realSupportFunction, Set.realSupportFunction_eq_sSup,
    sSup_image']
  refine hu.tendsto_integral_sup'_ciSup (f := fun g a ↦ ⟪a.val, g⟫) (fun _ ↦ by fun_prop)
    (.of_forall fun _ ↦ by fun_prop) (IsGaussian.integrable_id.norm.const_mul R)
    (.of_forall fun g a ↦ ?_)
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hR _ a.property) (norm_nonneg _))

/-- **The width of a subspace sphere.** The Gaussian width of the unit sphere of a subspace `L` is
the mean norm of a standard Gaussian vector in dimension `dim L`. -/
theorem Submodule.gaussianWidth_inter_sphere (L : Submodule ℝ E) :
    ((L : Set E) ∩ Metric.sphere 0 1).gaussianWidth =
      ∫ g, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin (finrank ℝ L))) := by
  rw [Set.gaussianWidth_def]
  simp only [L.iSup_inner_inter_sphere]
  rw [← integral_map (φ := L.orthogonalProjectionOnto) (f := fun x : L ↦ ‖x‖) (by fun_prop)
      (by fun_prop), L.map_orthogonalProjectionOnto_stdGaussian, integral_norm_stdGaussian,
    integral_norm_stdGaussian, finrank_euclideanSpace_fin]

/-- The Gaussian width of the unit sphere of a subspace `L` is at most `√(dim L)`. -/
theorem Submodule.gaussianWidth_inter_sphere_le_sqrt_finrank (L : Submodule ℝ E) :
    ((L : Set E) ∩ Metric.sphere 0 1).gaussianWidth ≤ √(finrank ℝ L : ℝ) := by
  rw [L.gaussianWidth_inter_sphere]
  simpa using integral_norm_stdGaussian_le (EuclideanSpace ℝ (Fin (finrank ℝ L)))

omit [BorelSpace E] in
/-- The Gaussian width of the unit sphere of `E` is the mean norm of a standard Gaussian vector
of `E`. -/
theorem Set.gaussianWidth_sphere :
    (Metric.sphere (0 : E) 1).gaussianWidth = ∫ g, ‖g‖ ∂stdGaussian E := by
  rw [Set.gaussianWidth_def]
  exact integral_congr_ae (ae_of_all _ TauCeti.iSup_sphere_inner_eq_norm)

omit [BorelSpace E] in
/-- The Gaussian width of a nonempty finite set is the expected maximum of the inner products of
its points with a standard Gaussian vector. -/
theorem Finset.gaussianWidth_eq_integral_sup' {K : Finset E} (hK : K.Nonempty) :
    (K : Set E).gaussianWidth = ∫ g, K.sup' hK (fun u ↦ ⟪u, g⟫) ∂stdGaussian E := by
  simp only [Set.gaussianWidth_eq_integral_realSupportFunction, Set.realSupportFunction_eq_sSup,
    Finset.sup'_eq_csSup_image]

/-- **The width of a finite set.** A finite set in the closed ball of radius `R` has Gaussian
width at most `R √(2 log #K)`. -/
theorem Finset.gaussianWidth_le_mul_sqrt_two_log_card (K : Finset E) {R : ℝ}
    (hR : ∀ u ∈ K, ‖u‖ ≤ R) :
    (K : Set E).gaussianWidth ≤ R * √(2 * Real.log K.card) := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans (hR _ hK.choose_spec)
  rw [gaussianWidth_eq_integral_sup' hK]
  have hg := (HasLaw.id (μ := stdGaussian E)).isSubgaussianVector_stdGaussian
  -- Each coordinate `⟪u, g⟫` is sub-Gaussian with variance proxy `R²`.
  set c : NNReal := ⟨R ^ 2, sq_nonneg R⟩
  have hc : (c : ℝ) = R ^ 2 := NNReal.coe_mk _ _
  have hsub (u : E) (hu : u ∈ K) : HasSubgaussianMGF (fun g ↦ ⟪u, g⟫) c (stdGaussian E) := by
    refine (hg.hasSubgaussianMGF_inner u).mono ?_
    rw [one_mul, ← NNReal.coe_le_coe, NNReal.coe_pow, coe_nnNorm, hc]
    exact pow_le_pow_left₀ (norm_nonneg u) (hR u hu) 2
  refine (integral_sup'_le_of_hasSubgaussianMGF hK hsub).trans_eq ?_
  rw [hc, show 2 * R ^ 2 * Real.log K.card = R ^ 2 * (2 * Real.log K.card) by ring,
    Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR₀]

/-- **The width of a finite set in the unit ball.** A finite set in the unit ball has Gaussian
width at most `√(2 log #K)`, the case `R = 1` of
`Finset.gaussianWidth_le_mul_sqrt_two_log_card`. -/
theorem Finset.gaussianWidth_le_sqrt_two_log_card (K : Finset E) (hK₁ : ∀ u ∈ K, ‖u‖ ≤ 1) :
    (K : Set E).gaussianWidth ≤ √(2 * Real.log K.card) :=
  (K.gaussianWidth_le_mul_sqrt_two_log_card hK₁).trans_eq (one_mul _)

/-- **Sudakov's minoration for the width of a finite set.** If the points of a finite set `K` are
pairwise at distance at least `ε`, the Gaussian width of `K` is at least `ε √(log #K) / 156`. -/
theorem Finset.mul_sqrt_log_card_div_le_gaussianWidth (K : Finset E) {ε : ℝ}
    (hε : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ε ≤ ‖u - v‖) :
    ε * √(Real.log K.card) / 156 ≤ (K : Set E).gaussianWidth := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp
  have : Nonempty K := hK.to_subtype
  let b := stdOrthonormalBasis ℝ E
  let u (p : K) : EuclideanSpace ℝ (Fin (finrank ℝ E)) := b.repr p
  -- Minoration applies to the Gram matrix of `K` with the nonnegative separation `max ε 0`.
  have key := (Matrix.posSemidef_gram ℝ u).sudakov_minoration (ε := max ε 0) fun p q hpq ↦ by
    have hle : max ε 0 ≤ ‖(p : E) - q‖ :=
      max_le (hε p p.property q q.property (Subtype.coe_ne_coe.2 hpq)) (norm_nonneg _)
    have hsq := pow_le_pow_left₀ (le_max_right ε 0) hle 2
    rw [norm_sub_sq_real] at hsq
    simp only [Matrix.gram_apply, u, LinearIsometryEquiv.inner_map_map, real_inner_self_eq_norm_sq]
    linarith
  have hwidth : ∫ x, univ.sup' univ_nonempty (fun p ↦ x p)
      ∂multivariateGaussian 0 (Matrix.gram ℝ u) = (K : Set E).gaussianWidth := by
    rw [gaussianWidth_eq_integral_sup' hK, ← Matrix.of_mul_transpose_of_eq_gram,
      ← Matrix.integral_comp_toEuclideanLin_stdGaussian _
        IsGaussian.integrable_id.sup'_eval_piLp.aestronglyMeasurable,
      ← b.repr.integral_comp_stdGaussian]
    simp only [Matrix.toEuclideanLin_of_apply, u, LinearIsometryEquiv.inner_map_map]
    exact integral_congr_ae (ae_of_all _ fun g ↦ sup'_coe_sort hK fun p ↦ ⟪p, g⟫)
  rw [hwidth, Fintype.card_coe] at key
  have hle : ε * √(Real.log K.card) ≤ max ε 0 * √(Real.log K.card) := by
    gcongr
    exact le_max_left ε 0
  linarith [mul_nonneg (le_max_right ε 0) (sqrt_nonneg (Real.log K.card))]
