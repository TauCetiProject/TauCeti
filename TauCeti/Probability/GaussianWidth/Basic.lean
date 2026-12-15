/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.InnerProductSpace.Projection.DualNorm
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real
import TauCeti.Probability.Moments.SubGaussian.Maximum

/-!
# Gaussian width

The Gaussian width of a set `K` in a finite-dimensional real inner product space `E` is

`w(K) = 𝔼 sup_{u ∈ K} ⟪g, u⟫`

for a standard Gaussian vector `g` of `E` (`TauCeti.Probability.gaussianWidth`). It measures the
size of `K` as seen from a random direction. It is the parameter in Gordon's comparison
inequalities for the restricted singular values of a Gaussian matrix over `K`, and through them in
Gaussian subspace embeddings (where `K` is the unit sphere of a subspace) and in the
Johnson–Lindenstrauss embedding of a finite set (where `K` is a finite set of unit vectors).

The supremum is over the subtype of `K`. It is meaningful for nonempty bounded `K`, the case of
every result below; for empty `K` the supremum, and hence the width, is the junk value `0`.

## Main results

* `TauCeti.Probability.gaussianWidth_inter_sphere`: the width of the unit sphere of a
  subspace `L` is the mean norm of a standard Gaussian vector of `L`, the chi mean with `dim L`
  degrees of freedom. With `TauCeti.Probability.integral_norm_stdGaussian_mem_Ioo` it lies
  strictly between `√(dim L - 1)` and `√(dim L)` when `L ≠ ⊥`.
* `TauCeti.Probability.gaussianWidth_le_mul_sqrt_two_log_card`: a finite set in the
  closed ball of radius `R` has width at most `R √(2 log #K)`.
* `TauCeti.Probability.gaussianWidth_empty`, `TauCeti.Probability.gaussianWidth_singleton`.

The subspace formula rests on the identification of the supremum of `⟪g, u⟫` over the unit
sphere of `L` with `‖P_L g‖` (`Submodule.iSup_inner_inter_sphere_eq_norm_starProjection`) and
on the projection of a standard Gaussian onto `L` being standard Gaussian on `L`. The finite-set
bound is the maximal inequality for finitely many sub-Gaussian variables, `⟪g, u⟫` being centred
Gaussian with variance `‖u‖²`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013: (9.26), p. 285, and Proposition 8.1, p. 202.
* P.-G. Martinsson and J. A. Tropp, Randomized numerical linear algebra: foundations and
  algorithms, *Acta Numerica* 29 (2020), §8.4, pp. 448–449, and §8.6, p. 451.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- The **Gaussian width** `w(K) = 𝔼 sup_{u ∈ K} ⟪g, u⟫` of a set `K`, for `g` a standard
Gaussian vector of `E`. The supremum is over the subtype of `K`; it is meaningful for nonempty
bounded `K`, and the width of the empty set is `0`. -/
def gaussianWidth (K : Set E) : ℝ :=
  ∫ g, ⨆ u : K, ⟪g, (u : E)⟫ ∂stdGaussian E

/-- Unfolding lemma for `TauCeti.Probability.gaussianWidth`. -/
theorem gaussianWidth_def (K : Set E) :
    gaussianWidth K = ∫ g, ⨆ u : K, ⟪g, (u : E)⟫ ∂stdGaussian E :=
  (rfl)

/-- The Gaussian width of the empty set is the junk value `0`. -/
@[simp]
theorem gaussianWidth_empty : gaussianWidth (∅ : Set E) = 0 := by
  simp [gaussianWidth_def]

variable [BorelSpace E]

/-- A single point has Gaussian width `0`, since `⟪g, v⟫` is centred. -/
@[simp]
theorem gaussianWidth_singleton (v : E) : gaussianWidth ({v} : Set E) = 0 := by
  simp_rw [gaussianWidth_def, ciSup_unique, Set.default_coe_singleton, real_inner_comm v]
  exact integral_inner_stdGaussian v

/-- The Gaussian width of the unit sphere of a subspace `L` is the mean norm of a standard
Gaussian vector of `L`, the chi mean with `dim L` degrees of freedom
(`TauCeti.Probability.integral_norm_stdGaussian`). For `L = ⊥` both sides are `0`. -/
theorem gaussianWidth_inter_sphere (L : Submodule ℝ E) :
    gaussianWidth ((L : Set E) ∩ Metric.sphere 0 1) = ∫ h, ‖h‖ ∂stdGaussian L := by
  simp_rw [gaussianWidth_def, L.iSup_inner_inter_sphere_eq_norm_starProjection,
    Submodule.starProjection_apply, Submodule.norm_coe]
  rw [← L.map_orthogonalProjectionOnto_stdGaussian,
    integral_map (by fun_prop) continuous_norm.aestronglyMeasurable]

/-- A finite set in the closed ball of radius `R` has Gaussian width at most `R √(2 log #K)`. No
independence of the coordinates `⟪g, u⟫` is needed: each is centred Gaussian with variance at most
`R²`, and the bound is the maximal inequality for sub-Gaussian variables. For the empty set both
sides are `0`. -/
theorem gaussianWidth_le_mul_sqrt_two_log_card (K : Finset E) {R : ℝ} (hR : ∀ u ∈ K, ‖u‖ ≤ R) :
    gaussianWidth (K : Set E) ≤ R * √(2 * Real.log K.card) := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans (hR _ hK.choose_spec)
  -- Each coordinate `⟪g, u⟫` is sub-Gaussian with variance proxy `R²`.
  set c : ℝ≥0 := ⟨R ^ 2, sq_nonneg R⟩
  have hc : (c : ℝ) = R ^ 2 := rfl
  have hsub : ∀ u ∈ K, HasSubgaussianMGF (fun g : E ↦ ⟪g, u⟫) c (stdGaussian E) := fun u hu ↦ by
    have h := HasLaw.hasSubgaussianMGF (μ := stdGaussian E) (X := fun g : E ↦ ⟪g, u⟫)
      ⟨by fun_prop, map_inner_stdGaussian u⟩
    refine ⟨h.integrable_exp_mul, fun t ↦ (h.mgf_le t).trans (Real.exp_le_exp.2 ?_)⟩
    have hu' : ‖u‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg u) (hR u hu) 2
    rw [NNReal.coe_pow, coe_nnNorm, hc]
    gcongr
  have hsup : ∀ g : E, ⨆ u : (K : Set E), ⟪g, (u : E)⟫ = K.sup' hK fun u ↦ ⟪g, u⟫ := fun g ↦ by
    rw [Finset.sup'_eq_csSup_image, Set.image_eq_range, sSup_range]
  simp_rw [gaussianWidth_def, hsup]
  refine (integral_sup'_le_of_hasSubgaussianMGF hK hsub).trans_eq ?_
  rw [hc, show 2 * R ^ 2 * Real.log K.card = R ^ 2 * (2 * Real.log K.card) by ring,
    Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR₀]

end TauCeti.Probability
