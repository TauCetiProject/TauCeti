/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Integrable

/-!
# Topological support of Gaussian measures

This file identifies the support of `ProbabilityTheory.gaussianReal` at every variance. A
nondegenerate real Gaussian has full support, while the zero-variance law is supported at its
mean. At every variance, a real Gaussian almost surely avoids each point other than its mean.

On a separable Banach space the support of a centred Gaussian measure `μ` is a closed linear
subspace, `ProbabilityTheory.IsGaussian.supportSubmodule`, because the product of two copies of `μ`
is invariant under rotations. It is the closed linear span of the covariance vectors
`∫ x, L x • x ∂μ`, for `L` in the dual space. In particular every open set that meets this
subspace has positive measure, which gives lower bounds for the laws of continuous Gaussian
processes without computing the probability of any tube of paths.

## Main results

* `TauCeti.Probability.support_gaussianReal`: the support of `gaussianReal m v`.
* `TauCeti.Probability.interior_convexHull_support_gaussianReal`: at positive variance, the convex
  hull of the support of `gaussianReal m v` has interior `univ`.
* `ProbabilityTheory.IsGaussian.support_eq_univ_iff`: a real Gaussian has full support exactly
  when its support contains two distinct points.
* `TauCeti.Probability.ae_gaussianReal_ne`: `y ≠ x` for almost every `y` under
  `gaussianReal m v` when `x ≠ m`.
* `ProbabilityTheory.IsGaussian.supportSubmodule`: the support of a centred Gaussian measure on a
  separable Banach space, as a linear subspace.
* `ProbabilityTheory.IsGaussian.integral_dual_smul_id_mem_support`: the covariance vectors lie in
  the support.
* `ProbabilityTheory.IsGaussian.supportSubmodule_eq`: the support is the closed linear span of the
  covariance vectors.

## References

* N. N. Vakhania, *The topological support of Gaussian measure in Banach space*, Nagoya Math. J.
  57 (1975), 59–63.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti.Probability

/-- The support of `gaussianReal m v` is all of `ℝ` at nonzero variance and the singleton
containing its mean at zero variance. -/
@[simp]
theorem support_gaussianReal (m : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).support = if v = 0 then {m} else univ := by
  by_cases hv : v = 0
  · subst v
    simp [gaussianReal_zero_var, Measure.support_dirac]
  · simp only [hv, ite_false]
    exact Measure.support_eq_univ_of_strictMono_cdf _ (strictMono_cdf_gaussianReal m hv)

/-- The interior of the convex hull of the support of a real Gaussian law with positive variance is
all of `ℝ`. -/
theorem interior_convexHull_support_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    interior (convexHull ℝ (gaussianReal m v).support) = univ := by
  rw [support_gaussianReal, ite_eq_right hv.ne', convexHull_univ, interior_univ]

/-- A real Gaussian almost surely avoids every point `x` other than its mean, at every variance
(at variance `0` it is the Dirac mass at the mean). -/
theorem ae_gaussianReal_ne {m x : ℝ} (hx : x ≠ m) (v : ℝ≥0) :
    ∀ᵐ y ∂gaussianReal m v, y ≠ x := by
  by_cases hv : v = 0
  · subst v
    rw [gaussianReal_zero_var]
    exact (ae_dirac_iff (measurableSet_singleton x).compl).mpr hx.symm
  · exact (gaussianReal_absolutelyContinuous m hv).ae_le (ae_iff.mpr (by simp))

end TauCeti.Probability

namespace ProbabilityTheory.IsGaussian

/-- A real Gaussian measure has full support if and only if its support contains two distinct
points. This distinguishes nondegenerate Gaussians from point masses without computing moments. -/
theorem support_eq_univ_iff {μ : Measure ℝ} (hμ : IsGaussian μ) :
    μ.support = univ ↔ μ.support.Nontrivial := by
  rw [hμ.eq_gaussianReal μ, TauCeti.Probability.support_gaussianReal]
  split
  · exact iff_of_false nontrivial_univ.ne_singleton.symm not_nontrivial_singleton
  · exact iff_of_true rfl nontrivial_univ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]

/-- The support of a centred Gaussian measure is stable under the combinations
`cos θ • x + sin θ • y`, because the product of two copies of the measure is invariant under
rotations. -/
private lemma cos_smul_add_sin_smul_mem_support (hμ : μ[id] = 0) {x y : E} (hx : x ∈ μ.support)
    (hy : y ∈ μ.support) (θ : ℝ) : Real.cos θ • x + Real.sin θ • y ∈ μ.support := by
  have hcont : Continuous fun p : E × E ↦ (ContinuousLinearMap.rotation θ p).1 := by fun_prop
  have hmap : (μ.prod μ).map (fun p ↦ (ContinuousLinearMap.rotation θ p).1) = μ := by
    have h := congrArg (Measure.map Prod.fst) (map_rotation_eq_self hμ θ)
    rwa [Measure.map_map measurable_fst (by fun_prop), Measure.map_fst_prod, measure_univ,
      one_smul] at h
  have hxy : (x, y) ∈ (μ.prod μ).support := by
    rw [Measure.support_prod]
    exact ⟨hx, hy⟩
  have h := Measure.mem_support_map_of_continuousAt hcont.measurable.aemeasurable
    hcont.continuousAt hxy
  rwa [hmap, ContinuousLinearMap.rotation_apply] at h

/-- The mean of a centred Gaussian measure lies in its support. -/
theorem zero_mem_support (hμ : μ[id] = 0) : (0 : E) ∈ μ.support := by
  obtain ⟨x, hx⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have h := cos_smul_add_sin_smul_mem_support hμ hx hx (Real.pi - Real.pi / 4)
  rwa [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, neg_smul,
    neg_add_cancel] at h

/-- The support of a centred Gaussian measure is stable under addition. -/
theorem add_mem_support (hμ : μ[id] = 0) {x y : E} (hx : x ∈ μ.support) (hy : y ∈ μ.support) :
    x + y ∈ μ.support := by
  have h {u v : E} (hu : u ∈ μ.support) (hv : v ∈ μ.support) :
      (√2 / 2) • (u + v) ∈ μ.support := by
    simpa only [Real.cos_pi_div_four, Real.sin_pi_div_four, ← smul_add] using
      cos_smul_add_sin_smul_mem_support hμ hu hv (Real.pi / 4)
  have h2 : √2 / 2 * 2 * (√2 / 2) = 1 := by
    linear_combination (1 / 2 : ℝ) * Real.mul_self_sqrt (zero_le_two (α := ℝ))
  have h' := h (h hx hy) (h hx hy)
  rwa [← two_smul ℝ ((√2 / 2) • (x + y)), smul_smul, smul_smul, h2, one_smul] at h'

/-- The support of a centred Gaussian measure is stable under multiplication by scalars. -/
theorem smul_mem_support (hμ : μ[id] = 0) (c : ℝ) {x : E} (hx : x ∈ μ.support) :
    c • x ∈ μ.support := by
  -- Multiplication by `c / n` with `|c| ≤ n` is a rotation; adding up `n` copies gives `c`.
  let S : AddSubmonoid E := ⟨⟨μ.support, add_mem_support hμ⟩, zero_mem_support hμ⟩
  obtain ⟨n, hn⟩ := exists_nat_gt |c|
  have hn0 : (0 : ℝ) < n := (abs_nonneg c).trans_lt hn
  have hc : |c / n| ≤ 1 := by
    rw [abs_div, Nat.abs_cast]
    exact (div_le_one hn0).2 hn.le
  have hmem : (c / n) • x ∈ S := by
    have h := cos_smul_add_sin_smul_mem_support hμ hx (zero_mem_support hμ) (Real.arccos (c / n))
    rwa [Real.cos_arccos (abs_le.1 hc).1 (abs_le.1 hc).2, smul_zero, add_zero] at h
  have h := S.nsmul_mem hmem n
  rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ c hn0.ne'] at h

/-- The support of a centred Gaussian measure on a separable Banach space, as a linear subspace.
It is closed, being a support, and `ProbabilityTheory.IsGaussian.supportSubmodule_eq` describes it
through the covariance of the measure. -/
def supportSubmodule (hμ : μ[id] = 0) : Submodule ℝ E where
  carrier := μ.support
  add_mem' := add_mem_support hμ
  zero_mem' := zero_mem_support hμ
  smul_mem' c _ := smul_mem_support hμ c

@[simp]
theorem coe_supportSubmodule (hμ : μ[id] = 0) : (supportSubmodule hμ : Set E) = μ.support := (rfl)

@[simp]
theorem mem_supportSubmodule (hμ : μ[id] = 0) {x : E} :
    x ∈ supportSubmodule hμ ↔ x ∈ μ.support := Iff.rfl

/-- The support of a centred Gaussian measure contains the covariance vectors
`∫ x, L x • x ∂μ` of the continuous linear functionals `L`. -/
theorem integral_dual_smul_id_mem_support (hμ : μ[id] = 0) (L : StrongDual ℝ E) :
    ∫ x, L x • x ∂μ ∈ μ.support :=
  (supportSubmodule hμ).convex.integral_mem Measure.isClosed_support
    (Filter.mem_of_superset Measure.support_mem_ae fun _ hx ↦ smul_mem_support hμ _ hx)
    (integrable_dual_smul_id μ L)

/-- **The support of a centred Gaussian measure** on a separable Banach space is the closed linear
span of its covariance vectors `∫ x, L x • x ∂μ`, for `L` in the dual space. -/
theorem supportSubmodule_eq (hμ : μ[id] = 0) :
    supportSubmodule hμ =
      (Submodule.span ℝ (range fun L : StrongDual ℝ E ↦ ∫ x, L x • x ∂μ)).topologicalClosure := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 (range_subset_iff.2 (integral_dual_smul_id_mem_support hμ)))
    Measure.isClosed_support)
  set C := (Submodule.span ℝ
    (range fun L : StrongDual ℝ E ↦ ∫ x, L x • x ∂μ)).topologicalClosure
  have hCc : IsClosed (C : Set E) := Submodule.isClosed_topologicalClosure _
  by_contra hxC
  -- A functional `L` vanishing on `C` has variance `L (∫ y, L y • y ∂μ) = 0`, so it vanishes on
  -- the support.
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (x := C.mkQL x)
    (by simpa using hxC)
  let L : StrongDual ℝ E := g.comp C.mkQL
  have hLC : ∀ y ∈ C, L y = 0 := fun y hy ↦ by
    simp [L, (Submodule.Quotient.mk_eq_zero C).2 hy]
  have hsq : ∫ y, L y ^ 2 ∂μ = 0 := by
    have h := hLC _ (Submodule.le_topologicalClosure _
      (Submodule.subset_span (mem_range_self L)))
    rw [← L.integral_comp_comm (integrable_dual_smul_id μ L)] at h
    simpa only [map_smul, smul_eq_mul, ← sq] using h
  have hae : ∀ᵐ y ∂μ, L y = 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg (L y))
      (memLp_dual μ L 2 (by simp)).integrable_sq).1 hsq] with y hy
    simpa using hy
  exact hg (Measure.eqOn_support_of_ae_eq L.continuous continuous_zero hae hx)

end ProbabilityTheory.IsGaussian
