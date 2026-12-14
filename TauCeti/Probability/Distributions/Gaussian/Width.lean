/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.InnerProductSpace.Projection.DualNorm
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Moments.SubGaussian.Maximum
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Multivariate

/-!
# Gaussian widths

The *Gaussian width* of a set `K` in a finite-dimensional real inner product space `E` is
`w(K) = E sup_{u ∈ K} ⟪g, u⟫` for a standard Gaussian vector `g` of `E`
(`TauCeti.Probability.gaussianWidth`). The supremum is over the subtype `K`. It is used for
nonempty sets in the unit sphere or ball, where it is bounded; for empty `K` the width is `0`.

The mean `a(k) = E ‖g‖` of the chi law with `k ≥ 1` degrees of freedom lies strictly between
`√(k - 1)` and `√k` (`TauCeti.Probability.integral_norm_stdGaussian_mem_Ioo`, in
`TauCeti.Probability.Distributions.Chi.Gaussian`).

For a subspace `L`, the supremum of `⟪g, u⟫` over the unit sphere of `L` is the length of the
orthogonal projection of `g` onto `L` (`Submodule.iSup_inner_inter_sphere`), a standard Gaussian
vector of `L`, so the width is `a(dim L)`. For a finite set in the unit ball, `g` is a
sub-Gaussian vector with variance proxy `1`
(`ProbabilityTheory.HasLaw.isSubgaussianVector_stdGaussian`), so each `⟪g, u⟫` has variance proxy
`‖u‖² ≤ 1`, and the maximal inequality for sub-Gaussian variables
(`TauCeti.Probability.integral_sup'_le_of_hasSubgaussianMGF`) bounds the width by
`√(2 log #K)`.

## Main results

* `TauCeti.Probability.gaussianWidth`: the Gaussian width.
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
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The *Gaussian width* `w(K) = E sup_{u ∈ K} ⟪g, u⟫` of a set `K`, for `g` a standard Gaussian
vector of `E`. The supremum is over the subtype `K`; for empty `K` it is `0`. -/
def gaussianWidth (K : Set E) : ℝ :=
  ∫ g, ⨆ u : K, ⟪g, (u : E)⟫ ∂stdGaussian E

omit [BorelSpace E] in
/-- Unfolding `gaussianWidth`. -/
theorem gaussianWidth_def (K : Set E) :
    gaussianWidth K = ∫ g, ⨆ u : K, ⟪g, (u : E)⟫ ∂stdGaussian E :=
  (rfl)

omit [BorelSpace E] in
/-- The Gaussian width of the empty set is `0`. -/
@[simp]
theorem gaussianWidth_empty : gaussianWidth (∅ : Set E) = 0 := by
  simp [gaussianWidth_def]

/-- **The width of a subspace sphere.** The Gaussian width of the unit sphere of a subspace `L` is
the mean norm of a standard Gaussian vector in dimension `dim L`. -/
theorem gaussianWidth_inter_sphere (L : Submodule ℝ E) :
    gaussianWidth ((L : Set E) ∩ Metric.sphere 0 1) =
      ∫ g, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin (finrank ℝ L))) := by
  rw [gaussianWidth_def]
  simp only [L.iSup_inner_inter_sphere]
  rw [← integral_map (φ := L.orthogonalProjectionOnto) (f := fun x : L ↦ ‖x‖) (by fun_prop)
      (by fun_prop), L.map_orthogonalProjectionOnto_stdGaussian, integral_norm_stdGaussian,
    integral_norm_stdGaussian, finrank_euclideanSpace_fin]

/-- **The width of a finite set.** A finite set in the unit ball has Gaussian width at most
`√(2 log #K)`. -/
theorem gaussianWidth_le_sqrt_two_log_card (K : Finset E) (hK₁ : ∀ u ∈ K, ‖u‖ ≤ 1) :
    gaussianWidth (K : Set E) ≤ √(2 * Real.log K.card) := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp
  have hsup : ∀ g, ⨆ u : (K : Set E), ⟪g, (u : E)⟫ = K.sup' hK fun u ↦ ⟪g, u⟫ := fun g ↦ by
    obtain ⟨u₀, hu₀, h₀⟩ := Finset.exists_mem_eq_sup' hK fun u ↦ ⟪g, u⟫
    have : Nonempty (K : Set E) := ⟨⟨u₀, hu₀⟩⟩
    exact ciSup_eq_of_forall_le_of_forall_lt_exists_gt
      (fun u ↦ Finset.le_sup' (fun u ↦ ⟪g, u⟫) u.property) fun w hw ↦ ⟨⟨u₀, hu₀⟩, h₀ ▸ hw⟩
  rw [gaussianWidth_def]
  simp only [hsup]
  have hg := (HasLaw.id (μ := stdGaussian E)).isSubgaussianVector_stdGaussian
  have h := integral_sup'_le_of_hasSubgaussianMGF (μ := stdGaussian E) (c := 1) hK
    (Y := fun u g ↦ ⟪g, u⟫) fun u hu ↦ by
      refine ((hg.hasSubgaussianMGF_inner u).congr
        (ae_of_all _ fun g ↦ real_inner_comm g u)).mono ?_
      rw [one_mul]
      refine pow_le_one₀ (by positivity) ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      simpa using hK₁ u hu
  simpa using h

end TauCeti.Probability
