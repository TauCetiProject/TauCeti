/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Analysis.Convex.MeanWidth

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Planar mean width and angular support integrals

On the unit circle `S¹` of the complex plane `ℂ`, Tau Ceti's uniform sphere law
`TauCeti.Probability.uniformSphereMeasure ℂ` is the pushforward of Haar probability on
`AddCircle (2 * π)` under `θ ↦ exp (θ * I)`
(`TauCeti.Probability.map_homeomorphCircle'_haarAddCircle`). Consequently, for every normed
space `G`, every function `f : ℂ → G`, and every base angle `a : ℝ`, the spherical average of `f`
equals `(2 * π)⁻¹ • ∫ θ in a..a + 2 * π, f (exp (θ * I))`
(`TauCeti.Probability.integral_uniformSphereMeasure_complex`), and in particular Mathlib's
`Real.circleAverage f 0 1`. Through `Complex.isometryOfOrthonormal`, the same angular formula
extends to every two-dimensional real inner product space equipped with an orthonormal basis
(`TauCeti.Probability.integral_uniformSphereMeasure_orthonormalBasis`), including
`EuclideanSpace ℝ (Fin 2)`.

For any set `K` in a real inner product space `E`, `Set.realSupportFunction K` and
`Set.widthFunction K` are Borel measurable (`Set.measurable_realSupportFunction`,
`Set.measurable_widthFunction`). In finite dimension, the directions in which `K` is bounded both
positively and negatively form a linear subspace; whenever `K` is unbounded this subspace is proper
and hence spherical-null, so almost every unit direction vanishes in either `h_K(u)` or `h_K(-u)`.
Thus `widthFunction K` is sphere-integrable if and only if `realSupportFunction K` is
(`Set.integrable_widthFunction_uniformSphereMeasure_iff`), and the planar mean width formula

`meanWidth K = (1 / π) * ∫ θ in 0..2 * π, realSupportFunction K (exp (θ * I))`

holds unconditionally for every set `K : Set ℂ` (`Set.meanWidth_eq_integral_exp`), with no
compactness or boundedness hypothesis. Rewritten as
`π * meanWidth K = ∫ θ in 0..2 * π, realSupportFunction K (exp (θ * I))`
(`Set.pi_mul_meanWidth_eq_integral_exp`), this links mean width directly to the Cauchy perimeter
integral on `S¹`.

## Main declarations

* `TauCeti.Probability.integral_uniformSphereMeasure_complex`,
  `TauCeti.Probability.integral_uniformSphereMeasure_complex_eq_circleAverage`,
  `TauCeti.Probability.integral_uniformSphereMeasure_complex_of_even`: angular and circle-average
  formulas for `uniformSphereMeasure ℂ`.
* `TauCeti.Probability.integral_uniformSphereMeasure_orthonormalBasis`,
  `TauCeti.Probability.integral_uniformSphereMeasure_fin_two`: angular averages in any
  two-dimensional real inner product space with an orthonormal basis and in `ℝ²`.
* `Set.measurable_realSupportFunction`, `Set.measurable_widthFunction`, and
  `Set.integrable_widthFunction_uniformSphereMeasure_iff`: Borel measurability and sphere
  integrability equivalence for arbitrary sets.
* `Set.meanWidth_eq_integral_exp`, `Set.meanWidth_eq_integral_exp_period`,
  `Set.pi_mul_meanWidth_eq_integral_exp`: planar mean width and Cauchy angular integral formulas.
* `Set.meanWidth_eq_circleAverage_widthFunction`,
  `Set.meanWidth_eq_two_mul_circleAverage_realSupportFunction`,
  `Set.meanWidth_eq_integral_widthFunction_exp`,
  `Set.meanWidth_eq_two_div_pi_mul_integral_exp_half_period`: circle-average and half-period forms.
* `Set.meanWidth_eq_integral_orthonormalBasis`,
  `Set.meanWidth_eq_integral_widthFunction_orthonormalBasis`,
  `Set.meanWidth_eq_integral_fin_two`: planar mean width in general two-dimensional spaces and `ℝ²`.
* `Set.intervalIntegrable_realSupportFunction_exp`, `Set.integral_realSupportFunction_exp_nonneg`,
  `Set.integral_realSupportFunction_exp_vadd`, `Set.meanWidth_eq_of_widthFunction_exp_eq`,
  `Set.integral_realSupportFunction_exp_closedBall`, `Set.meanWidth_complex_segment`,
  `Set.meanWidth_complex_rectangle`: regularity, constant-width, and explicit planar evaluations.

## References

* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University
  Press, 2014, Section 1.7 and Section 4.2.
* H. L. Resnikoff, *On Curves and Surfaces of Constant Width*, arXiv:1504.06733, Section 2.2.2.
-/

public section

noncomputable section

open Bornology MeasureTheory Metric Real Set
open scoped EuclideanSpace Pointwise RealInnerProductSpace

/-! ### Uniform spherical integrals on circles and Euclidean planes -/

namespace TauCeti.Probability

private local instance instFactTwoPiPosPlanar : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

private theorem intervalIntegral_add_two_mul_of_periodic {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : ℝ → G} {T : ℝ} (hT : 0 < T) (hg : Function.Periodic g T) (a : ℝ) :
    ∫ x in a..a + 2 * T, g x = (2 : ℝ) • ∫ x in a..a + T, g x := by
  by_cases hint : IntervalIntegrable g volume a (a + T)
  · have h1 : IntervalIntegrable g volume (a + T) (a + T + T) := by
      simpa only [add_assoc] using (hg.intervalIntegrable_iff (t₁ := a) (t₂ := a + T)).mp hint
    have hsplit : a + 2 * T = a + T + T := by ring
    rw [hsplit, ← intervalIntegral.integral_add_adjacent_intervals hint h1,
      hg.intervalIntegral_add_eq (a + T) a, ← one_add_one_eq_two, add_smul, one_smul]
  · have hsub : Set.uIcc a (a + T) ⊆ Set.uIcc a (a + 2 * T) := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_right (by linarith)
    have hnot : ¬ IntervalIntegrable g volume a (a + 2 * T) := fun h ↦ hint (h.mono_set hsub)
    rw [intervalIntegral.integral_undef hnot, intervalIntegral.integral_undef hint, smul_zero]

/-- **Spherical average on the complex unit circle.** For any normed space `G`, any function
`f : ℂ → G`, and any base angle `a : ℝ`, the average of `f` against `uniformSphereMeasure ℂ` is
the normalized angular integral over `[a, a + 2 * π]`. No measurability or integrability
hypothesis is needed on `f`. -/
theorem integral_uniformSphereMeasure_complex {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℂ → G) (a : ℝ) :
    ∫ u : sphere (0 : ℂ) 1, f u ∂uniformSphereMeasure ℂ =
      (2 * π)⁻¹ • ∫ θ in a..a + 2 * π, f (Complex.exp (θ * Complex.I)) := by
  let h : AddCircle (2 * π) ≃ₜ sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
  have hh : AddCircle.haarAddCircle.map h = uniformSphereMeasure ℂ :=
    map_homeomorphCircle'_haarAddCircle
  rw [← hh]
  change ∫ u, f u ∂AddCircle.haarAddCircle.map h.toMeasurableEquiv = _
  rw [integral_map_equiv h.toMeasurableEquiv, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * π) a]
  congr 1

/-- The uniform spherical average of a function `f : ℂ → G` over the complex unit circle equals
Mathlib's `Real.circleAverage f 0 1`. -/
theorem integral_uniformSphereMeasure_complex_eq_circleAverage {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f : ℂ → G) :
    ∫ u : sphere (0 : ℂ) 1, f u ∂uniformSphereMeasure ℂ = Real.circleAverage f 0 1 := by
  rw [integral_uniformSphereMeasure_complex f 0, zero_add, Real.circleAverage_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp [circleMap]

/-- **Half-period spherical average for even functions on `S¹`.** If `f : ℂ → G` is even on the unit
circle, then its average against `uniformSphereMeasure ℂ` is the normalized angular integral over
any half-period `[a, a + π]`. -/
theorem integral_uniformSphereMeasure_complex_of_even {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : ℂ → G} (hf : ∀ z ∈ sphere (0 : ℂ) 1, f (-z) = f z) (a : ℝ) :
    ∫ u : sphere (0 : ℂ) 1, f u ∂uniformSphereMeasure ℂ =
      π⁻¹ • ∫ θ in a..a + π, f (Complex.exp (θ * Complex.I)) := by
  have hper : Function.Periodic (fun θ : ℝ ↦ f (Complex.exp (θ * Complex.I))) π := fun θ ↦ by
    dsimp only
    have hmem : Complex.exp (θ * Complex.I) ∈ sphere (0 : ℂ) 1 := by
      simp [Complex.norm_exp_ofReal_mul_I]
    have hexp : Complex.exp (((θ + π : ℝ) : ℂ) * Complex.I) = -Complex.exp (θ * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    rw [hexp, hf _ hmem]
  rw [integral_uniformSphereMeasure_complex f a,
    intervalIntegral_add_two_mul_of_periodic pi_pos hper a, smul_smul]
  congr 1
  field_simp [pi_ne_zero]

/-- **Spherical average in any two-dimensional Euclidean plane.** Given an orthonormal basis `b`
of a two-dimensional real inner product space `E`, the average of `f : E → G` against
`uniformSphereMeasure E` is the angular integral over `[a, a + 2 * π]` along
`θ ↦ cos θ • b 0 + sin θ • b 1`. -/
theorem integral_uniformSphereMeasure_orthonormalBasis {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (b : OrthonormalBasis (Fin 2) ℝ E) (f : E → G)
    (a : ℝ) :
    ∫ u : sphere (0 : E) 1, f u ∂uniformSphereMeasure E =
      (2 * π)⁻¹ • ∫ θ in a..a + 2 * π, f (cos θ • b 0 + sin θ • b 1) := by
  let Φ : ℂ ≃ₗᵢ[ℝ] E := Complex.isometryOfOrthonormal b
  rw [← Φ.integral_comp_uniformSphereMeasure f,
    integral_uniformSphereMeasure_complex (fun z ↦ f (Φ z)) a]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [Φ, Complex.isometryOfOrthonormal_apply, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- **Spherical average in `ℝ²`.** The average of `f : EuclideanSpace ℝ (Fin 2) → G` against
`uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))` is the normalized angular integral along
`θ ↦ !₂[cos θ, sin θ]` over `[a, a + 2 * π]`. -/
theorem integral_uniformSphereMeasure_fin_two {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : EuclideanSpace ℝ (Fin 2) → G) (a : ℝ) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f u
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (2 * π)⁻¹ • ∫ θ in a..a + 2 * π, f !₂[cos θ, sin θ] := by
  rw [integral_uniformSphereMeasure_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ) f a]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 1
  ext i
  fin_cases i <;> simp

end TauCeti.Probability

/-! ### Measurability and unconditional spherical-average identity -/

namespace Set

open TauCeti.Probability

section Measurable

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The real support function of any set `K` is Borel measurable, with no compactness, boundedness,
or measurability assumption on `K`. -/
theorem measurable_realSupportFunction (K : Set E) : Measurable (realSupportFunction K) := by
  rw [show realSupportFunction K = fun u ↦ (TauCeti.supportFunction (innerₗ E) K u).toReal from
    funext (realSupportFunction_def K)]
  exact (TauCeti.lowerSemicontinuous_supportFunction (innerₗ E)
    TauCeti.continuous_innerₗ_apply K).measurable.ereal_toReal

/-- The width function of any set `K` is Borel measurable. -/
theorem measurable_widthFunction (K : Set E) : Measurable (widthFunction K) := by
  rw [show widthFunction K = fun u ↦ realSupportFunction K u + realSupportFunction K (-u) from
    funext (widthFunction_def K)]
  exact (measurable_realSupportFunction K).add
    ((measurable_realSupportFunction K).comp measurable_neg)

end Measurable

section UnconditionalMeanWidth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The linear subspace of directions `u` in which `⟪·, u⟫` is bounded both above and below on
`K`. -/
private def boundedDirections (K : Set E) : Submodule ℝ E where
  carrier := {u | BddAbove ((fun x ↦ ⟪x, u⟫) '' K) ∧ BddAbove ((fun x ↦ ⟪x, -u⟫) '' K)}
  zero_mem' := ⟨⟨0, forall_mem_image.2 fun _ _ ↦ by simp⟩,
    ⟨0, forall_mem_image.2 fun _ _ ↦ by simp⟩⟩
  add_mem' := by
    rintro u v ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩ ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩
    exact ⟨⟨a + b, forall_mem_image.2 fun x hx ↦ by
        rw [inner_add_right]; exact add_le_add (ha ⟨x, hx, rfl⟩) (hb ⟨x, hx, rfl⟩)⟩,
      ⟨a' + b', forall_mem_image.2 fun x hx ↦ by
        rw [neg_add, inner_add_right]; exact add_le_add (ha' ⟨x, hx, rfl⟩) (hb' ⟨x, hx, rfl⟩)⟩⟩
  smul_mem' := by
    rintro c u ⟨h1, h2⟩
    have hpos {r : ℝ} (hr : 0 ≤ r) {v : E} (hv : BddAbove ((fun x ↦ ⟪x, v⟫) '' K)) :
        BddAbove ((fun x ↦ ⟪x, r • v⟫) '' K) :=
      let ⟨a, ha⟩ := hv
      ⟨r * a, forall_mem_image.2 fun x hx ↦ by
        rw [real_inner_smul_right]; exact mul_le_mul_of_nonneg_left (ha ⟨x, hx, rfl⟩) hr⟩
    rcases le_total 0 c with hc | hc
    · exact ⟨hpos hc h1, by rw [← smul_neg]; exact hpos hc h2⟩
    · have hnc : 0 ≤ -c := neg_nonneg.2 hc
      exact ⟨by rw [show c • u = (-c) • (-u) by simp]; exact hpos hnc h2,
        by rw [show -(c • u) = (-c) • u by simp]; exact hpos hnc h1⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem isBounded_of_boundedDirections_eq_top {K : Set E}
    (hK : boundedDirections K = ⊤) : IsBounded K := by
  let b := stdOrthonormalBasis ℝ E
  have hmem : ∀ i, ∃ M : ℝ, ∀ x ∈ K, |⟪b i, x⟫| ≤ M := fun i ↦ by
    have hi : b i ∈ boundedDirections K := hK.symm ▸ Submodule.mem_top
    rcases hi with ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩
    refine ⟨max a a', fun x hx ↦ abs_le.2 ⟨?_, ?_⟩⟩
    · have h1 := ha' (mem_image_of_mem _ hx)
      rw [inner_neg_right, real_inner_comm] at h1
      linarith [le_max_right a a']
    · have h1 := ha (mem_image_of_mem _ hx)
      rw [real_inner_comm] at h1
      linarith [le_max_left a a']
  choose M hM using hmem
  refine (isBounded_iff_subset_closedBall 0).2 ⟨√(∑ i, M i ^ 2), fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  refine le_sqrt_of_sq_le ?_
  rw [← b.sum_sq_inner_right x]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i x hx) 2

private theorem uniformSphereMeasure_preimage_submodule_eq_zero {W : Submodule ℝ E}
    (hW : W ≠ ⊤) : uniformSphereMeasure E ((↑) ⁻¹' (W : Set E)) = 0 := by
  have : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hW (Submodule.eq_top_iff'.2 fun x ↦ by simp [Subsingleton.elim x 0])
  have hmeas : MeasurableSet (W : Set E) := W.isClosed_of_finiteDimensional.measurableSet
  have hcone : ∀ x ∈ (W : Set E), ∀ c : ℝ, 0 < c → c • x ∈ (W : Set E) :=
    fun _ hx c _ ↦ W.smul_mem c hx
  rw [← stdGaussian_eq_uniformSphereMeasure_of_smul_mem hmeas hcone,
    stdGaussian_eq_withDensity_norm E]
  exact withDensity_absolutelyContinuous _ _ (Measure.addHaar_submodule volume W hW)

private theorem integrable_realSupportFunction_neg_iff (K : Set E) :
    Integrable (fun u : sphere (0 : E) 1 ↦ realSupportFunction K (-u)) (uniformSphereMeasure E) ↔
      Integrable (fun u : sphere (0 : E) 1 ↦ realSupportFunction K u) (uniformSphereMeasure E) := by
  let e : sphere (0 : E) 1 ≃ᵐ sphere (0 : E) 1 :=
    ((LinearIsometryEquiv.neg ℝ (E := E)).toHomeomorph.subtype fun x ↦ by simp).toMeasurableEquiv
  have hmap : (uniformSphereMeasure E).map e = uniformSphereMeasure E :=
    (LinearIsometryEquiv.neg ℝ (E := E)).map_uniformSphereMeasure
  have hcomp : (fun u : sphere (0 : E) 1 ↦ realSupportFunction K (-u)) =
      (fun u : sphere (0 : E) 1 ↦ realSupportFunction K u) ∘ e := rfl
  conv_rhs => rw [← hmap]
  rw [hcomp, integrable_map_equiv e]

/-- On the unit sphere of a finite-dimensional real inner product space, the width function of an
arbitrary set `K` is integrable against `uniformSphereMeasure E` if and only if its real support
function is. -/
theorem integrable_widthFunction_uniformSphereMeasure_iff (K : Set E) :
    Integrable (fun u : sphere (0 : E) 1 ↦ widthFunction K u) (uniformSphereMeasure E) ↔
      Integrable (fun u : sphere (0 : E) 1 ↦ realSupportFunction K u)
        (uniformSphereMeasure E) := by
  constructor
  · intro hw
    by_cases htop : boundedDirections K = ⊤
    · exact integrable_realSupportFunction_uniformSphereMeasure
        (isBounded_of_boundedDirections_eq_top htop)
    · have hnull : uniformSphereMeasure E ((↑) ⁻¹' (boundedDirections K : Set E)) = 0 :=
        uniformSphereMeasure_preimage_submodule_eq_zero htop
      have hmeas : AEStronglyMeasurable
          (fun u : sphere (0 : E) 1 ↦ realSupportFunction K u) (uniformSphereMeasure E) :=
        ((measurable_realSupportFunction K).comp measurable_subtypeVal).aestronglyMeasurable
      refine hw.mono hmeas ?_
      filter_upwards [compl_mem_ae_iff.2 hnull] with u hu
      have hnot : ¬ (BddAbove ((fun x ↦ ⟪x, (u : E)⟫) '' K) ∧
          BddAbove ((fun x ↦ ⟪x, -(u : E)⟫) '' K)) := hu
      rw [not_and_or] at hnot
      rcases hnot with h1 | h2
      · rw [realSupportFunction_eq_sSup, Real.sSup_of_not_bddAbove h1, norm_zero]
        exact norm_nonneg _
      · have h0 : realSupportFunction K (-(u : E)) = 0 := by
          rw [realSupportFunction_eq_sSup, Real.sSup_of_not_bddAbove h2]
        rw [widthFunction_def, h0, add_zero]
  · intro h
    have hneg := (integrable_realSupportFunction_neg_iff K).2 h
    exact (h.add hneg).congr (Filter.Eventually.of_forall fun u ↦ by
      rw [Pi.add_apply, ← widthFunction_def])

private theorem meanWidth_eq_two_mul_integral_realSupportFunction_any (K : Set E) :
    meanWidth K =
      2 * ∫ u : sphere (0 : E) 1, realSupportFunction K u ∂uniformSphereMeasure E := by
  by_cases hint : Integrable (fun u : sphere (0 : E) 1 ↦ realSupportFunction K u)
      (uniformSphereMeasure E)
  · have hneg_int := (integrable_realSupportFunction_neg_iff K).2 hint
    have hneg : ∫ u : sphere (0 : E) 1, realSupportFunction K (-u) ∂uniformSphereMeasure E =
        ∫ u : sphere (0 : E) 1, realSupportFunction K u ∂uniformSphereMeasure E :=
      (LinearIsometryEquiv.neg ℝ).integral_comp_uniformSphereMeasure (realSupportFunction K)
    rw [meanWidth_def]
    simp only [widthFunction_def]
    rw [integral_add hint hneg_int, hneg, two_mul]
  · have hwnot : ¬ Integrable (fun u : sphere (0 : E) 1 ↦ widthFunction K u)
        (uniformSphereMeasure E) := by
      rwa [integrable_widthFunction_uniformSphereMeasure_iff]
    rw [meanWidth_def, integral_undef hwnot, integral_undef hint, mul_zero]

end UnconditionalMeanWidth

/-! ### Planar mean width formulas -/

section PlanarFormulas

/-- **Planar mean width formula over any period `[a, a + 2 * π]`.** In the complex plane, the mean
width of any set `K` is `(1 / π) * ∫ θ in a..a + 2 * π, h_K(exp (θ * I))`. No compactness or
boundedness hypothesis is needed on `K`. -/
theorem meanWidth_eq_integral_exp_period (K : Set ℂ) (a : ℝ) :
    meanWidth K = (1 / π) *
      ∫ θ in a..a + 2 * π, realSupportFunction K (Complex.exp (θ * Complex.I)) := by
  rw [meanWidth_eq_two_mul_integral_realSupportFunction_any K,
    integral_uniformSphereMeasure_complex (realSupportFunction K) a, smul_eq_mul, ← mul_assoc]
  congr 1
  field_simp [pi_ne_zero]

/-- **Planar mean width formula.** In the complex plane, the mean width of any set `K` is
`(1 / π) * ∫ θ in 0..2 * π, h_K(exp (θ * I))`. No compactness or boundedness hypothesis is needed
on `K`. -/
theorem meanWidth_eq_integral_exp (K : Set ℂ) :
    meanWidth K = (1 / π) *
      ∫ θ in (0 : ℝ)..(2 * π), realSupportFunction K (Complex.exp (θ * Complex.I)) := by
  simpa only [zero_add] using meanWidth_eq_integral_exp_period K 0

/-- **Cauchy angular integral identity.** For every set `K : Set ℂ`, `π * meanWidth K` equals the
angular support integral `∫ θ in 0..2 * π, h_K(exp (θ * I))`. -/
theorem pi_mul_meanWidth_eq_integral_exp (K : Set ℂ) :
    π * meanWidth K =
      ∫ θ in (0 : ℝ)..(2 * π), realSupportFunction K (Complex.exp (θ * Complex.I)) := by
  rw [meanWidth_eq_integral_exp K, ← mul_assoc, mul_one_div_cancel pi_ne_zero, one_mul]

/-- The mean width of a set `K : Set ℂ` is the circle average of its width function on the unit
circle. -/
theorem meanWidth_eq_circleAverage_widthFunction (K : Set ℂ) :
    meanWidth K = Real.circleAverage (widthFunction K) 0 1 := by
  rw [meanWidth_def]
  exact integral_uniformSphereMeasure_complex_eq_circleAverage (widthFunction K)

/-- The mean width of a set `K : Set ℂ` is twice the circle average of its support function on the
unit circle. -/
theorem meanWidth_eq_two_mul_circleAverage_realSupportFunction (K : Set ℂ) :
    meanWidth K = 2 * Real.circleAverage (realSupportFunction K) 0 1 := by
  rw [meanWidth_eq_two_mul_integral_realSupportFunction_any K,
    integral_uniformSphereMeasure_complex_eq_circleAverage]

/-- The mean width of `K : Set ℂ` is the normalized full-period integral of its width function. -/
theorem meanWidth_eq_integral_widthFunction_exp_period (K : Set ℂ) (a : ℝ) :
    meanWidth K = (1 / (2 * π)) *
      ∫ θ in a..a + 2 * π, widthFunction K (Complex.exp (θ * Complex.I)) := by
  rw [meanWidth_def, integral_uniformSphereMeasure_complex (widthFunction K) a, smul_eq_mul,
    one_div]

/-- **Half-period width formula.** Since the width function is even, the mean width of `K : Set ℂ`
equals `(1 / π) * ∫ θ in a..a + π, w_K(exp (θ * I))` over any half-period `[a, a + π]`. -/
theorem meanWidth_eq_integral_widthFunction_exp_half_period (K : Set ℂ) (a : ℝ) :
    meanWidth K = (1 / π) *
      ∫ θ in a..a + π, widthFunction K (Complex.exp (θ * Complex.I)) := by
  rw [meanWidth_def, integral_uniformSphereMeasure_complex_of_even
    (fun z _ ↦ widthFunction_neg K z) a, smul_eq_mul, one_div]

/-- The mean width of `K : Set ℂ` equals `(1 / π) * ∫ θ in 0..π, w_K(exp (θ * I))`. -/
theorem meanWidth_eq_integral_widthFunction_exp (K : Set ℂ) :
    meanWidth K = (1 / π) *
      ∫ θ in (0 : ℝ)..π, widthFunction K (Complex.exp (θ * Complex.I)) := by
  simpa only [zero_add] using meanWidth_eq_integral_widthFunction_exp_half_period K 0

/-- For an origin-symmetric set `-K = K` in `ℂ`, the support function is even, so its mean width
equals `(2 / π) * ∫ θ in a..a + π, h_K(exp (θ * I))` over any half-period `[a, a + π]`. -/
theorem meanWidth_eq_two_div_pi_mul_integral_exp_half_period {K : Set ℂ} (hK : -K = K) (a : ℝ) :
    meanWidth K = (2 / π) *
      ∫ θ in a..a + π, realSupportFunction K (Complex.exp (θ * Complex.I)) := by
  have heven : ∀ z ∈ sphere (0 : ℂ) 1,
      realSupportFunction K (-z) = realSupportFunction K z := fun z _ ↦ by
    rw [← realSupportFunction_neg, hK]
  rw [meanWidth_eq_two_mul_integral_realSupportFunction_any K,
    integral_uniformSphereMeasure_complex_of_even heven a, smul_eq_mul, ← mul_assoc, div_eq_mul_inv]

/-- **Planar mean width in an arbitrary two-dimensional real inner product space.** Given an
orthonormal basis `b : OrthonormalBasis (Fin 2) ℝ E`, the mean width of any `K : Set E` is
`(1 / π) * ∫ θ in a..a + 2 * π, h_K(cos θ • b 0 + sin θ • b 1)`. -/
theorem meanWidth_eq_integral_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis (Fin 2) ℝ E) (K : Set E) (a : ℝ) :
    meanWidth K = (1 / π) *
      ∫ θ in a..a + 2 * π, realSupportFunction K (cos θ • b 0 + sin θ • b 1) := by
  rw [meanWidth_eq_two_mul_integral_realSupportFunction_any K,
    integral_uniformSphereMeasure_orthonormalBasis b (realSupportFunction K) a, smul_eq_mul,
    ← mul_assoc]
  congr 1
  field_simp [pi_ne_zero]

/-- **Half-period width formula in an arbitrary two-dimensional real inner product space.** Given
an orthonormal basis `b : OrthonormalBasis (Fin 2) ℝ E`, the mean width of any `K : Set E` is
`(1 / π) * ∫ θ in a..a + π, w_K(cos θ • b 0 + sin θ • b 1)`. -/
theorem meanWidth_eq_integral_widthFunction_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis (Fin 2) ℝ E) (K : Set E) (a : ℝ) :
    meanWidth K = (1 / π) *
      ∫ θ in a..a + π, widthFunction K (cos θ • b 0 + sin θ • b 1) := by
  let Φ : ℂ ≃ₗᵢ[ℝ] E := Complex.isometryOfOrthonormal b
  have hK : meanWidth K = meanWidth (Φ.symm '' K) := by rw [meanWidth_image_linearIsometryEquiv]
  rw [hK, meanWidth_eq_integral_widthFunction_exp_half_period _ a]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [widthFunction_image_linearIsometryEquiv, LinearIsometryEquiv.symm_symm]
  simp only [Φ, Complex.isometryOfOrthonormal_apply, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- **Planar mean width in `ℝ²`.** For any set `K : Set (EuclideanSpace ℝ (Fin 2))` and base angle
`a : ℝ`, `meanWidth K = (1 / π) * ∫ θ in a..a + 2 * π, h_K(!₂[cos θ, sin θ])`. -/
theorem meanWidth_eq_integral_fin_two (K : Set (EuclideanSpace ℝ (Fin 2))) (a : ℝ) :
    meanWidth K = (1 / π) *
      ∫ θ in a..a + 2 * π, realSupportFunction K !₂[cos θ, sin θ] := by
  rw [meanWidth_eq_two_mul_integral_realSupportFunction_any K,
    integral_uniformSphereMeasure_fin_two (realSupportFunction K) a, smul_eq_mul, ← mul_assoc]
  congr 1
  field_simp [pi_ne_zero]

end PlanarFormulas

/-! ### Regularity, constant width, and explicit planar evaluations -/

section Applications

private theorem complex_inner_exp (z : ℂ) (θ : ℝ) :
    ⟪z, Complex.exp (θ * Complex.I)⟫ = z.re * cos θ + z.im * sin θ := by
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- For a bounded set `K : Set ℂ`, `θ ↦ h_K(exp (θ * I))` is interval integrable on every interval
`[a, b]`. -/
theorem intervalIntegrable_realSupportFunction_exp {K : Set ℂ} (hK : IsBounded K) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ realSupportFunction K (Complex.exp (θ * Complex.I)))
      volume a b :=
  ((continuous_realSupportFunction hK).comp (by fun_prop)).intervalIntegrable a b

/-- For a bounded set `K : Set ℂ`, `θ ↦ w_K(exp (θ * I))` is interval integrable on every interval
`[a, b]`. -/
theorem intervalIntegrable_widthFunction_exp {K : Set ℂ} (hK : IsBounded K) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ widthFunction K (Complex.exp (θ * Complex.I)))
      volume a b :=
  ((continuous_widthFunction hK).comp (by fun_prop)).intervalIntegrable a b

/-- The planar Cauchy integral `∫ θ in 0..2 * π, h_K(exp (θ * I))` of a bounded set is
nonnegative. -/
theorem integral_realSupportFunction_exp_nonneg {K : Set ℂ} (hK : IsBounded K) :
    0 ≤ ∫ θ in (0 : ℝ)..(2 * π), realSupportFunction K (Complex.exp (θ * Complex.I)) := by
  rw [← pi_mul_meanWidth_eq_integral_exp]
  exact mul_nonneg pi_pos.le (meanWidth_nonneg hK)

/-- The planar Cauchy integral `∫ θ in 0..2 * π, h_K(exp (θ * I))` of a bounded set is invariant
under translation. -/
theorem integral_realSupportFunction_exp_vadd {K : Set ℂ} (hK : IsBounded K) (a : ℂ) :
    ∫ θ in (0 : ℝ)..(2 * π), realSupportFunction (a +ᵥ K) (Complex.exp (θ * Complex.I)) =
      ∫ θ in (0 : ℝ)..(2 * π), realSupportFunction K (Complex.exp (θ * Complex.I)) := by
  rw [← pi_mul_meanWidth_eq_integral_exp, ← pi_mul_meanWidth_eq_integral_exp, meanWidth_vadd hK]

/-- A planar set of constant width `w` along `θ ∈ [0, π]` has mean width `w`. -/
theorem meanWidth_eq_of_widthFunction_exp_eq {K : Set ℂ} {w : ℝ}
    (hw : ∀ θ ∈ Icc (0 : ℝ) π, widthFunction K (Complex.exp (θ * Complex.I)) = w) :
    meanWidth K = w := by
  rw [meanWidth_eq_integral_widthFunction_exp K,
    intervalIntegral.integral_congr (g := fun _ ↦ w) (fun θ hθ ↦ hw θ (by
      rwa [uIcc_of_le pi_pos.le] at hθ))]
  simp [pi_ne_zero]

/-- **Barbier's angular integral.** A planar set of constant width `w` along `θ ∈ [0, π]` satisfies
`∫ θ in 0..2 * π, h_K(exp (θ * I)) = π * w`. -/
theorem integral_realSupportFunction_exp_eq_of_widthFunction_exp_eq {K : Set ℂ} {w : ℝ}
    (hw : ∀ θ ∈ Icc (0 : ℝ) π, widthFunction K (Complex.exp (θ * Complex.I)) = w) :
    ∫ θ in (0 : ℝ)..(2 * π), realSupportFunction K (Complex.exp (θ * Complex.I)) = π * w := by
  rw [← pi_mul_meanWidth_eq_integral_exp, meanWidth_eq_of_widthFunction_exp_eq hw]

/-- A closed disc of radius `r ≥ 0` has angular support integral `2 * π * r` (its circumference). -/
theorem integral_realSupportFunction_exp_closedBall (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ θ in (0 : ℝ)..(2 * π),
      realSupportFunction (closedBall c r) (Complex.exp (θ * Complex.I)) = 2 * π * r := by
  rw [← pi_mul_meanWidth_eq_integral_exp, meanWidth_closedBall c hr]
  ring

private theorem integral_abs_cos_sub (φ : ℝ) : ∫ θ in (0 : ℝ)..π, |cos (θ - φ)| = 2 := by
  have hper : Function.Periodic (fun t : ℝ ↦ |cos t|) π := fun t ↦ by
    dsimp only
    rw [cos_add_pi, abs_neg]
  have hshift : ∫ θ in (0 : ℝ)..π, |cos (θ - φ)| = ∫ t in (-(π / 2))..(π / 2), |cos t| := by
    have h1 := intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ |cos t|) φ (a := 0) (b := π)
    rw [zero_sub, sub_eq_add_neg, add_comm π (-φ)] at h1
    rw [h1, hper.intervalIntegral_add_eq (-φ) (-(π / 2))]
    congr 1
    ring
  rw [hshift, intervalIntegral.integral_congr (g := cos) fun t ht ↦ ?_, integral_cos]
  · simp [sin_pi_div_two]
    norm_num
  · rw [uIcc_of_le (by linarith [pi_pos])] at ht
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc ht)

/-- A complex segment `[z, w]` has mean width `(2 / π) * ‖z - w‖`. -/
theorem meanWidth_complex_segment (z w : ℂ) :
    meanWidth (segment ℝ z w) = (2 / π) * ‖z - w‖ := by
  rw [meanWidth_eq_integral_widthFunction_exp]
  have hval (θ : ℝ) :
      widthFunction (segment ℝ z w) (Complex.exp (θ * Complex.I)) =
        ‖z - w‖ * |cos (θ - Complex.arg (z - w))| := by
    rw [widthFunction_segment]
    have hinner : ⟪z - w, Complex.exp (θ * Complex.I)⟫ =
        ‖z - w‖ * cos (θ - Complex.arg (z - w)) := by
      rw [complex_inner_exp, ← Complex.norm_mul_cos_arg (z - w),
        ← Complex.norm_mul_sin_arg (z - w), cos_sub]
      ring
    rw [hinner, abs_mul, abs_of_nonneg (norm_nonneg _)]
  simp_rw [hval, intervalIntegral.integral_const_mul, integral_abs_cos_sub]
  ring

/-- The angular support integral of a complex segment `[z, w]` is `2 * ‖z - w‖`. -/
theorem integral_realSupportFunction_exp_segment (z w : ℂ) :
    ∫ θ in (0 : ℝ)..(2 * π),
      realSupportFunction (segment ℝ z w) (Complex.exp (θ * Complex.I)) = 2 * ‖z - w‖ := by
  rw [← pi_mul_meanWidth_eq_integral_exp, meanWidth_complex_segment]
  field_simp [pi_ne_zero]

private theorem complex_rectangle_eq_segment_add {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    {z : ℂ | x₁ ≤ z.re ∧ z.re ≤ x₂ ∧ y₁ ≤ z.im ∧ z.im ≤ y₂} =
      segment ℝ (x₁ : ℂ) (x₂ : ℂ) +
        segment ℝ ((y₁ : ℂ) * Complex.I) ((y₂ : ℂ) * Complex.I) := by
  let fR : ℝ →ₗ[ℝ] ℂ := LinearMap.smulRight (LinearMap.id (R := ℝ) (M := ℝ)) 1
  have h1 : segment ℝ (x₁ : ℂ) (x₂ : ℂ) = Complex.ofReal '' Icc x₁ x₂ := by
    rw [← segment_eq_Icc hx]
    simpa [fR, Complex.real_smul] using (image_segment ℝ fR.toAffineMap x₁ x₂).symm
  let fI : ℝ →ₗ[ℝ] ℂ := LinearMap.smulRight (LinearMap.id (R := ℝ) (M := ℝ)) Complex.I
  have h2 : segment ℝ ((y₁ : ℂ) * Complex.I) ((y₂ : ℂ) * Complex.I) =
      (fun y : ℝ ↦ (y : ℂ) * Complex.I) '' Icc y₁ y₂ := by
    rw [← segment_eq_Icc hy]
    simpa [fI, Complex.real_smul] using (image_segment ℝ fI.toAffineMap y₁ y₂).symm
  rw [h1, h2]
  ext z
  simp only [mem_ofPred_eq, mem_add, mem_image, mem_Icc]
  refine ⟨fun ⟨hx1, hx2, hy1, hy2⟩ ↦ ⟨(z.re : ℂ), ⟨z.re, ⟨hx1, hx2⟩, rfl⟩,
    (z.im : ℂ) * Complex.I, ⟨z.im, ⟨hy1, hy2⟩, rfl⟩, Complex.re_add_im z⟩, ?_⟩
  rintro ⟨_, ⟨x, hx', rfl⟩, _, ⟨y, hy', rfl⟩, rfl⟩
  simp [hx'.left, hx'.right, hy'.left, hy'.right]

/-- An axis-aligned rectangle `[x₁, x₂] × [y₁, y₂]` in `ℂ` (with `x₁ ≤ x₂`, `y₁ ≤ y₂`) has mean
width `(2 / π) * ((x₂ - x₁) + (y₂ - y₁))`. -/
theorem meanWidth_complex_rectangle {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    meanWidth {z : ℂ | x₁ ≤ z.re ∧ z.re ≤ x₂ ∧ y₁ ≤ z.im ∧ z.im ≤ y₂} =
      (2 / π) * ((x₂ - x₁) + (y₂ - y₁)) := by
  rw [complex_rectangle_eq_segment_add hx hy,
    meanWidth_add ⟨(x₁ : ℂ), left_mem_segment ℝ _ _⟩
      ⟨(y₁ : ℂ) * Complex.I, left_mem_segment ℝ _ _⟩
      (Metric.isBounded_closedBall.subset (segment_subset_closedBall_left _ _))
      (Metric.isBounded_closedBall.subset (segment_subset_closedBall_left _ _)),
    meanWidth_complex_segment, meanWidth_complex_segment]
  have h1 : ‖(x₁ : ℂ) - (x₂ : ℂ)‖ = x₂ - x₁ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hx)]
  have h2 : ‖(y₁ : ℂ) * Complex.I - (y₂ : ℂ) * Complex.I‖ = y₂ - y₁ := by
    rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hy)]
  rw [h1, h2]; ring

/-- The angular support integral of an axis-aligned rectangle `[x₁, x₂] × [y₁, y₂]` in `ℂ` is
its perimeter `2 * ((x₂ - x₁) + (y₂ - y₁))`. -/
theorem integral_realSupportFunction_exp_rectangle {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    ∫ θ in (0 : ℝ)..(2 * π),
      realSupportFunction {z : ℂ | x₁ ≤ z.re ∧ z.re ≤ x₂ ∧ y₁ ≤ z.im ∧ z.im ≤ y₂}
        (Complex.exp (θ * Complex.I)) = 2 * ((x₂ - x₁) + (y₂ - y₁)) := by
  rw [← pi_mul_meanWidth_eq_integral_exp, meanWidth_complex_rectangle hx hy]
  field_simp [pi_ne_zero]

end Applications

/-! ### Worked evaluations and sharpness examples -/

section Examples

/-- Check: the unit disc in `ℂ` has angular support integral `2 * π` and mean width `2`. -/
example :
    ∫ θ in (0 : ℝ)..(2 * π),
      realSupportFunction (closedBall (0 : ℂ) 1) (Complex.exp (θ * Complex.I)) = 2 * π ∧
      meanWidth (closedBall (0 : ℂ) 1) = 2 :=
  ⟨by simpa using integral_realSupportFunction_exp_closedBall (0 : ℂ) zero_le_one,
    by simpa using meanWidth_closedBall (0 : ℂ) zero_le_one⟩

/-- Check: the square `[-1, 1] × [-1, 1]` in `ℂ` has angular support integral `8` and mean width
`8 / π`, agreeing with the zonotope formula `2 * 2 * (2 / π) = 8 / π`. -/
example :
    ∫ θ in (0 : ℝ)..(2 * π),
      realSupportFunction {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1} (Complex.exp (θ * Complex.I)) = 8 ∧
      meanWidth {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1} = 8 / π := by
  have hsq : {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1} =
      {z : ℂ | -1 ≤ z.re ∧ z.re ≤ 1 ∧ -1 ≤ z.im ∧ z.im ≤ 1} := by
    ext z; simp only [mem_ofPred_eq, abs_le, and_assoc]
  rw [hsq, integral_realSupportFunction_exp_rectangle (by norm_num) (by norm_num),
    meanWidth_complex_rectangle (by norm_num) (by norm_num)]
  constructor <;> ring

/-- Sharpness of evenness in `TauCeti.Probability.integral_uniformSphereMeasure_complex_of_even`:
`f z = z.im` has spherical average `0`, whereas its half-period average over `[0, π]` is
`2 / π ≠ 0`. -/
example :
    ∫ u : sphere (0 : ℂ) 1, (u : ℂ).im ∂uniformSphereMeasure ℂ ≠
      π⁻¹ • ∫ θ in (0 : ℝ)..π, (Complex.exp (θ * Complex.I)).im := by
  have hlhs : ∫ u : sphere (0 : ℂ) 1, (u : ℂ).im ∂uniformSphereMeasure ℂ = 0 := by
    rw [integral_uniformSphereMeasure_complex (fun z : ℂ ↦ z.im) 0, zero_add]
    simp only [Complex.exp_ofReal_mul_I_im, integral_sin, cos_two_pi, cos_zero, sub_self, smul_zero]
  have hrhs : π⁻¹ • ∫ θ in (0 : ℝ)..π, (Complex.exp (θ * Complex.I)).im = 2 / π := by
    simp only [Complex.exp_ofReal_mul_I_im, integral_sin, cos_pi, cos_zero, smul_eq_mul]; ring
  rw [hlhs, hrhs]
  exact (div_pos two_pos pi_pos).ne

/-- Sharpness of origin symmetry `-K = K` in
`Set.meanWidth_eq_two_div_pi_mul_integral_exp_half_period`: the singleton `{I}` has mean width `0`,
whereas `(2 / π) * ∫ θ in 0..π, h_{I}(exp (θ * I)) = 4 / π ≠ 0`. -/
example :
    meanWidth ({Complex.I} : Set ℂ) ≠
      (2 / π) * ∫ θ in (0 : ℝ)..π, realSupportFunction ({Complex.I} : Set ℂ)
        (Complex.exp (θ * Complex.I)) := by
  have hinner (θ : ℝ) : ⟪Complex.I, Complex.exp (θ * Complex.I)⟫ = sin θ := by
    rw [complex_inner_exp, Complex.I_re, Complex.I_im]; ring
  simp only [meanWidth_singleton, realSupportFunction_singleton, hinner, integral_sin, cos_pi,
    cos_zero]
  exact (show (0 : ℝ) < (2 / π) * (1 - -1) by positivity).ne

private theorem intervalIntegral_eq_of_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : EqOn f g (Ioo a b)) : ∫ θ in a..b, f θ = ∫ θ in a..b, g θ := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton b)] with θ hθ hmem
  rw [uIoc_of_le hab] at hmem
  exact h ⟨hmem.left, lt_of_le_of_ne hmem.right (by simpa using hθ)⟩

private theorem realSupportFunction_quadrant_eq {c : ℝ} (θ : ℝ) :
    realSupportFunction {z : ℂ | c ≤ z.re ∧ c ≤ z.im} (Complex.exp (θ * Complex.I)) =
      if cos θ ≤ 0 ∧ sin θ ≤ 0 then c * (cos θ + sin θ) else 0 := by
  set Q : Set ℂ := {z : ℂ | c ≤ z.re ∧ c ≤ z.im}
  split_ifs with hle
  · rcases hle with ⟨hcos, hsin⟩
    have hmem : (⟨c, c⟩ : ℂ) ∈ Q := ⟨le_rfl, le_rfl⟩
    have hbdd : BddAbove ((fun x ↦ ⟪x, Complex.exp (θ * Complex.I)⟫) '' Q) :=
      ⟨c * (cos θ + sin θ), forall_mem_image.2 fun z hz ↦ by
        rw [complex_inner_exp]; nlinarith [hz.left, hz.right]⟩
    refine le_antisymm ((realSupportFunction_le_iff ⟨_, hmem⟩ hbdd).2 fun z hz ↦ by
      rw [complex_inner_exp]; nlinarith [hz.left, hz.right]) ?_
    have hlow := le_realSupportFunction hmem hbdd
    rw [complex_inner_exp] at hlow
    linarith
  · rw [realSupportFunction_eq_sSup]
    refine Real.sSup_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
    rw [not_and_or, not_le, not_le] at hle
    rcases hle with hcos | hsin
    · let t : ℝ := max c ((M - c * sin θ + 1) / cos θ)
      have hle' := hM (mem_image_of_mem _ (show (⟨t, c⟩ : ℂ) ∈ Q from ⟨le_max_left _ _, le_rfl⟩))
      rw [complex_inner_exp] at hle'
      linarith [(div_le_iff₀ hcos).1 (le_max_right c ((M - c * sin θ + 1) / cos θ))]
    · let t : ℝ := max c ((M - c * cos θ + 1) / sin θ)
      have hle' := hM (mem_image_of_mem _ (show (⟨c, t⟩ : ℂ) ∈ Q from ⟨le_rfl, le_max_left _ _⟩))
      rw [complex_inner_exp] at hle'
      linarith [(div_le_iff₀ hsin).1 (le_max_right c ((M - c * cos θ + 1) / sin θ))]

private theorem intervalIntegrable_quadrant_integrand (c a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ if cos θ ≤ 0 ∧ sin θ ≤ 0 then c * (cos θ + sin θ) else 0)
      volume a b := by
  have hmeas : Measurable (fun θ : ℝ ↦ if cos θ ≤ 0 ∧ sin θ ≤ 0 then c * (cos θ + sin θ) else 0) :=
    Measurable.ite
      ((measurableSet_Iic.preimage continuous_cos.measurable).inter
        (measurableSet_Iic.preimage continuous_sin.measurable))
      (by fun_prop) measurable_const
  refine (intervalIntegrable_const (c := |c| * 2)).mono_fun' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (by linarith [abs_cos_le_one θ, abs_sin_le_one θ])) (abs_nonneg c)
  · rw [norm_zero]; positivity

private theorem integral_realSupportFunction_exp_quadrant (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π),
      realSupportFunction {z : ℂ | c ≤ z.re ∧ c ≤ z.im} (Complex.exp (θ * Complex.I)) =
        -2 * c := by
  let f : ℝ → ℝ := fun θ ↦ if cos θ ≤ 0 ∧ sin θ ≤ 0 then c * (cos θ + sin θ) else 0
  simp_rw [realSupportFunction_quadrant_eq]
  have hI1 : ∫ θ in (0 : ℝ)..π, f θ = 0 := by
    rw [intervalIntegral_eq_of_eqOn_Ioo pi_pos.le (g := fun _ ↦ 0) fun θ hθ ↦ by
      simp [f, not_le.2 (sin_pos_of_pos_of_lt_pi hθ.left hθ.right)],
      intervalIntegral.integral_zero]
  have hI2 : ∫ θ in π..(3 * π / 2), f θ = -2 * c := by
    rw [intervalIntegral_eq_of_eqOn_Ioo (by linarith [pi_pos]) (g := fun θ ↦ c * (cos θ + sin θ))
      fun θ hθ ↦ by
        have hcos : cos θ ≤ 0 := by
          simpa [cos_sub_pi] using neg_nonpos.2 (cos_nonneg_of_mem_Icc (x := θ - π)
            ⟨by linarith [hθ.left, pi_pos], by linarith [hθ.right]⟩)
        have hsin : sin θ ≤ 0 := by
          simpa [sin_sub_pi] using neg_nonpos.2 (sin_nonneg_of_nonneg_of_le_pi (x := θ - π)
            (by linarith [hθ.left]) (by linarith [hθ.right, pi_pos]))
        simp [f, hcos, hsin],
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (continuous_cos.intervalIntegrable _ _)
        (continuous_sin.intervalIntegrable _ _), integral_cos, integral_sin,
      show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, cos_add_pi, sin_pi_div_two,
      cos_pi_div_two, sin_pi, cos_pi]
    ring
  have hI3 : ∫ θ in (3 * π / 2)..(2 * π), f θ = 0 := by
    rw [intervalIntegral_eq_of_eqOn_Ioo (by linarith [pi_pos]) (g := fun _ ↦ 0) fun θ hθ ↦ by
      have hcos : 0 < cos θ := by
        simpa [cos_two_pi_sub] using cos_pos_of_mem_Ioo (x := 2 * π - θ)
          ⟨by linarith [hθ.right, pi_pos], by linarith [hθ.left]⟩
      simp [f, not_le.2 hcos], intervalIntegral.integral_zero]
  have hint := intervalIntegrable_quadrant_integrand c
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 π) (hint π (2 * π)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint π (3 * π / 2))
      (hint (3 * π / 2) (2 * π)), hI1, hI2, hI3, zero_add, add_zero]

/-- Sharpness of `IsBounded K` in `Set.integral_realSupportFunction_exp_nonneg` and
`Set.integral_realSupportFunction_exp_vadd`: the unbounded shifted quadrant
`K = (1 + I) +ᵥ {z | 0 ≤ z.re ∧ 0 ≤ z.im}` has negative angular support integral `-2 < 0`
(and mean width `-2 / π < 0`), while the unshifted quadrant has integral `0`. -/
example :
    let K₀ : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im}
    let K₁ : Set ℂ := {z : ℂ | 1 ≤ z.re ∧ 1 ≤ z.im}
    (1 + Complex.I) +ᵥ K₀ = K₁ ∧
      (∫ θ in (0 : ℝ)..(2 * π), realSupportFunction K₁ (Complex.exp (θ * Complex.I)) < 0) ∧
      (∫ θ in (0 : ℝ)..(2 * π), realSupportFunction ((1 + Complex.I) +ᵥ K₀)
          (Complex.exp (θ * Complex.I)) ≠
        ∫ θ in (0 : ℝ)..(2 * π), realSupportFunction K₀ (Complex.exp (θ * Complex.I))) := by
  intro K₀ K₁
  have hvadd : (1 + Complex.I) +ᵥ K₀ = K₁ := by
    ext z; simp only [mem_vadd_set, vadd_eq_add, mem_ofPred_eq, K₀, K₁]
    exact ⟨fun ⟨w, ⟨hw1, hw2⟩, h⟩ ↦ h ▸ ⟨by simp; linarith [hw1], by simp; linarith [hw2]⟩,
      fun ⟨hz1, hz2⟩ ↦ ⟨z - (1 + Complex.I), ⟨by simp; linarith [hz1], by simp; linarith [hz2]⟩,
        add_sub_cancel _ _⟩⟩
  have h0 := integral_realSupportFunction_exp_quadrant 0
  have h1 := integral_realSupportFunction_exp_quadrant 1
  refine ⟨hvadd, by simpa [K₁] using h1.trans_lt (by norm_num : (-2 : ℝ) * 1 < 0), ?_⟩
  rw [hvadd]; simp [K₀, K₁, h0, h1]

private theorem realSupportFunction_parabola_eq {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) (3 * π / 4)) :
    realSupportFunction {z : ℂ | z.im ^ 2 / 4 ≤ z.re} (Complex.exp (θ * Complex.I)) =
      sin θ ^ 2 / (-cos θ) := by
  set P : Set ℂ := {z : ℂ | z.im ^ 2 / 4 ≤ z.re}
  have hcos : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ.left (by linarith [hθ.right, pi_pos])
  have hle_val (z : ℂ) (hz : z ∈ P) :
      ⟪z, Complex.exp (θ * Complex.I)⟫ ≤ sin θ ^ 2 / (-cos θ) := by
    rw [complex_inner_exp]
    have h1 : z.re * cos θ ≤ (z.im ^ 2 / 4) * cos θ := mul_le_mul_of_nonpos_right hz hcos.le
    have h2 : (z.im ^ 2 / 4) * cos θ + z.im * sin θ - sin θ ^ 2 / (-cos θ) =
        (cos θ / 4) * (z.im + 2 * sin θ / cos θ) ^ 2 := by field_simp [hcos.ne]; ring
    have h3 : (cos θ / 4) * (z.im + 2 * sin θ / cos θ) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hbdd : BddAbove ((fun x ↦ ⟪x, Complex.exp (θ * Complex.I)⟫) '' P) :=
    ⟨sin θ ^ 2 / (-cos θ), forall_mem_image.2 hle_val⟩
  let y : ℝ := -2 * sin θ / cos θ
  have hy_mem : (⟨y ^ 2 / 4, y⟩ : ℂ) ∈ P := by simp [P]
  refine le_antisymm ((realSupportFunction_le_iff ⟨_, hy_mem⟩ hbdd).2 hle_val) ?_
  have hlow := le_realSupportFunction hy_mem hbdd
  rw [complex_inner_exp] at hlow
  have heq : y ^ 2 / 4 * cos θ + y * sin θ = sin θ ^ 2 / (-cos θ) := by
    dsimp only [y]; field_simp [hcos.ne]; ring
  linarith

private theorem half_inv_le_realSupportFunction_parabola {θ : ℝ}
    (hθ : θ ∈ Ioo (π / 2) (3 * π / 4)) :
    ‖(1 / 2 : ℝ) * (θ - π / 2)⁻¹‖ ≤
      ‖realSupportFunction {z : ℂ | z.im ^ 2 / 4 ≤ z.re} (Complex.exp (θ * Complex.I))‖ := by
  rw [realSupportFunction_parabola_eq hθ, Real.norm_eq_abs, Real.norm_eq_abs]
  have ht0 : 0 < θ - π / 2 := sub_pos.2 hθ.left
  have hnegcos : -cos θ = sin (θ - π / 2) := by rw [sin_sub_pi_div_two]
  have hsin_pos : 0 < sin (θ - π / 2) :=
    sin_pos_of_pos_of_lt_pi ht0 (by linarith [hθ.right, pi_pos])
  have hcos_ge : √2 / 2 ≤ cos (θ - π / 2) := by
    rw [← cos_pi_div_four]
    exact cos_le_cos_of_nonneg_of_le_pi ht0.le (by linarith [pi_pos]) (by linarith [hθ.right])
  have hsq_ge : (1 / 2 : ℝ) ≤ sin θ ^ 2 := by
    rw [← cos_sub_pi_div_two]
    have h := pow_le_pow_left₀ (by positivity) hcos_ge 2
    rw [div_pow, sq_sqrt two_pos.le] at h
    linarith
  rw [hnegcos, abs_of_pos (mul_pos (by norm_num) (inv_pos.2 ht0)),
    abs_of_nonneg (div_nonneg (sq_nonneg _) hsin_pos.le), div_eq_mul_inv]
  exact mul_le_mul hsq_ge (inv_anti₀ hsin_pos (sin_lt ht0).le) (inv_nonneg.2 ht0.le) (sq_nonneg _)

/-- Sharpness of `IsBounded K` in `Set.intervalIntegrable_realSupportFunction_exp` and
`Set.intervalIntegrable_widthFunction_exp`: for the unbounded convex parabola
`P = {z : ℂ | z.im ^ 2 / 4 ≤ z.re}`, `h_P(exp (θ * I)) = sin θ ^ 2 / (-cos θ)` on
`(π / 2, 3 * π / 4)` and fails to be interval integrable on `[0, 2 * π]`. -/
example :
    ¬ IntervalIntegrable
        (fun θ : ℝ ↦ realSupportFunction {z : ℂ | z.im ^ 2 / 4 ≤ z.re}
          (Complex.exp (θ * Complex.I))) volume 0 (2 * π) := by
  intro hint
  have hsub : IntervalIntegrable
      (fun θ : ℝ ↦ realSupportFunction {z : ℂ | z.im ^ 2 / 4 ≤ z.re}
        (Complex.exp (θ * Complex.I))) volume (π / 2) (3 * π / 4) :=
    hint.mono_set (by
      rw [uIcc_of_le (by linarith [pi_pos]), uIcc_of_le two_pi_pos.le]
      exact Icc_subset_Icc (by positivity) (by linarith [pi_pos]))
  have hdom : IntervalIntegrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * (θ - π / 2)⁻¹)
      volume (π / 2) (3 * π / 4) := by
    refine hsub.mono_fun (by fun_prop) ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (3 * π / 4))),
      ae_restrict_mem measurableSet_uIoc] with θ hθ hmem
    rw [uIoc_of_le (by linarith [pi_pos])] at hmem
    exact half_inv_le_realSupportFunction_parabola
      ⟨hmem.left, lt_of_le_of_ne hmem.right (by simpa using hθ)⟩
  have h3 : IntervalIntegrable (fun θ : ℝ ↦ (θ - π / 2)⁻¹) volume (π / 2) (3 * π / 4) := by
    simpa [← mul_assoc] using hdom.const_mul 2
  have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 (π / 4) := by
    simpa [show 3 * π / 4 - π / 2 = π / 4 by ring] using h3.comp_add_right (π / 2)
  rcases (intervalIntegrable_inv_iff (a := 0) (b := π / 4)).1 hinv with h0 | hmem
  · linarith [pi_pos]
  · exact hmem left_mem_uIcc

/-- Sharpness of `0 ≤ r` in `Set.integral_realSupportFunction_exp_closedBall`: for `r = -1`, the
closed ball is empty with integral `0 ≠ 2 * π * (-1)`. -/
example :
    ∫ θ in (0 : ℝ)..(2 * π),
      realSupportFunction (closedBall (0 : ℂ) (-1)) (Complex.exp (θ * Complex.I)) ≠
        2 * π * (-1) := by
  rw [closedBall_eq_empty.2 (by norm_num)]
  simp only [realSupportFunction_empty, intervalIntegral.integral_zero]
  linarith [pi_pos]

/-- Sharpness of `x₁ ≤ x₂` in `Set.meanWidth_complex_rectangle` and
`Set.integral_realSupportFunction_exp_rectangle`: when `x₁ = 2 > 0 = x₂`, the set is empty with
mean width `0 ≠ (2 / π) * ((0 - 2) + (1 - 0))`. -/
example :
    meanWidth {z : ℂ | (2 : ℝ) ≤ z.re ∧ z.re ≤ 0 ∧ 0 ≤ z.im ∧ z.im ≤ 1} ≠
      (2 / π) * ((0 - 2) + (1 - 0)) := by
  rw [show {z : ℂ | (2 : ℝ) ≤ z.re ∧ z.re ≤ 0 ∧ 0 ≤ z.im ∧ z.im ≤ 1} = ∅ from
    eq_empty_iff_forall_notMem.2 fun _ ⟨h1, h2, _⟩ ↦ by linarith, meanWidth_empty]
  have : 0 < 2 / π := div_pos two_pos pi_pos
  linarith

/-- Sharpness of constant width along `[0, π]` in `Set.meanWidth_eq_of_widthFunction_exp_eq`:
the segment `[0, 1]` has width `1` at `θ = 0`, yet `meanWidth = 2 / π ≠ 1`. -/
example :
    widthFunction (segment ℝ (0 : ℂ) 1) (Complex.exp ((0 : ℝ) * Complex.I)) = 1 ∧
      meanWidth (segment ℝ (0 : ℂ) 1) ≠ 1 := by
  refine ⟨by simp, fun h ↦ ?_⟩
  rw [meanWidth_complex_segment] at h
  simp only [zero_sub, norm_neg, norm_one, mul_one] at h
  have := congrArg (· * π) h
  field_simp [pi_ne_zero] at this
  linarith [pi_gt_three]

end Examples

end Set
