/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Euclidean.Metric
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace

/-!
# Euclidean reduced volume

The variational Euclidean reduced length determines the actual reduced-volume integral.
In every finite-dimensional real inner-product space its unnormalized value is
`(4 π t)^(dim / 2)` and its normalized value is one at each positive backward time.
This includes dimension zero and arbitrary basepoints. Gaussian integration is reused from
Mathlib; the reduced-length formula comes from minimization of the backward action.
At positive backward times on admissible time slabs, the native reduced volume of the static
standard metric agrees with `euclideanReducedVolume` and equals one.

The normalization follows J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*
(2007), Chapters 6–7, with the additional factor `(4 π)^(-dim / 2)`. Related formalizations:
https://github.com/frenzymath/lean-eval-submissions and
https://github.com/frenzymath/PoincareConjecture.
-/

public noncomputable section

open Bundle MeasureTheory Real Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti.ReducedGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The normalized reduced-volume integral of the static Euclidean metric. -/
def euclideanReducedVolume (p : E) (t : ℝ) : ℝ :=
  (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    ∫ q : E, exp (-euclideanReducedLength p q t)

/-- The integral formula for normalized Euclidean reduced volume. -/
theorem euclideanReducedVolume_eq_integral (p : E) (t : ℝ) :
    euclideanReducedVolume p t =
      (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ q : E, exp (-euclideanReducedLength p q t) := by rfl

/-- The integral determined by the variational reduced length is exactly the Gaussian mass. -/
theorem integral_exp_neg_euclideanReducedLength (p : E) {t : ℝ} (ht : 0 ≤ t) :
    (∫ q : E, exp (-euclideanReducedLength p q t)) =
      (4 * π * t) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  rcases ht.eq_or_lt with rfl | ht
  · by_cases hE : Module.finrank ℝ E = 0
    · have : Subsingleton E := Module.finrank_zero_iff.mp hE
      have hnorm : ∀ q : E, ‖q‖ = 0 := fun q ↦ by rw [Subsingleton.elim q 0, norm_zero]
      simpa [hE, hnorm] using
        (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := 1) zero_lt_one)
    · have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hE)
      simp [measure_univ_of_isAddLeftInvariant, measureReal_def,
        Real.zero_rpow (by positivity : (Module.finrank ℝ E : ℝ) / 2 ≠ 0)]
  have hfun : (fun q : E ↦ exp (-euclideanReducedLength p q t)) =
      fun q ↦ exp (-(4 * t)⁻¹ * ‖q - p‖ ^ 2) := by
    funext q
    rw [euclideanReducedLength_eq p q ht.le]
    congr 1
    ring
  rw [hfun]
  rw [integral_sub_right_eq_self (fun v : E ↦ exp (-(4 * t)⁻¹ * ‖v‖ ^ 2)) p]
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E)
    (b := (4 * t)⁻¹) (by positivity)
  convert h using 1
  congr 1
  field_simp

/-- The Euclidean reduced-volume kernel is integrable at every positive backward time. -/
theorem integrable_exp_neg_euclideanReducedLength (p : E) {t : ℝ} (ht : 0 < t) :
    Integrable (fun q : E ↦ exp (-euclideanReducedLength p q t)) := by
  by_contra h
  have hi := integral_exp_neg_euclideanReducedLength p ht.le
  rw [integral_undef h] at hi
  exact (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)) hi.symm

/-- Static Euclidean space has normalized reduced volume one at every positive backward time. -/
@[simp] theorem euclideanReducedVolume_eq_one (p : E) {t : ℝ} (ht : 0 < t) :
    euclideanReducedVolume p t = 1 := by
  rw [euclideanReducedVolume_eq_integral, integral_exp_neg_euclideanReducedLength p ht.le,
    neg_div, Real.rpow_neg (by positivity)]
  exact inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _))

/-- Removing the dimensional factor gives Morgan–Tian's unnormalized Euclidean reduced volume. -/
theorem rpow_mul_integral_exp_neg_euclideanReducedLength (p : E) {t : ℝ} (ht : 0 < t) :
    t ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      (∫ q : E, exp (-euclideanReducedLength p q t)) =
        (4 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  rw [integral_exp_neg_euclideanReducedLength p ht.le,
    Real.mul_rpow (by positivity : 0 ≤ 4 * π) ht.le,
    neg_div, Real.rpow_neg ht.le]
  have hpow : t ^ ((Module.finrank ℝ E : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos ht _)
  field_simp

/-- With the standard flat metric, the general integral agrees with `euclideanReducedVolume`. -/
theorem reducedVolume_eq_euclideanReducedVolume (p : E) {τ : ℝ} (hτ : 0 < τ)
    {S : Set ℝ} {T : ℝ} (hS : Icc (T - τ) T ⊆ S) :
    Manifold.reducedVolume 𝓘(ℝ, E)
        (fun _ ↦ (riemannianMetricVectorSpace E).ofLE le_top) S T p τ =
      ENNReal.ofReal (euclideanReducedVolume p τ) := by
  let g := (riemannianMetricVectorSpace E).ofLE (m := ∞) le_top
  have hemb : MeasurableEmbedding (WithMetric.ofWithMetric : WithMetric g → E) := by
    simpa only [WithMetric.coe_homeomorph] using (WithMetric.homeomorph g).measurableEmbedding
  have hvol := WithMetric.measurePreserving_ofWithMetric g
  rw [Manifold.reducedVolume_def]
  simp_rw [reducedDistance_eq_euclideanReducedLength _ _ hτ hS,
    ← EReal.coe_neg, EReal.exp_coe]
  have hmass := hvol.lintegral_comp_emb hemb
    (fun q : E ↦ ENNReal.ofReal (exp (-euclideanReducedLength p q τ)))
  rw [hmass, riemannianVolume_riemannianMetricVectorSpace_ofLE le_top,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_euclideanReducedLength p hτ)
      (Filter.Eventually.of_forall fun _ ↦ (exp_pos _).le),
    ← ENNReal.ofReal_mul (by positivity), euclideanReducedVolume_eq_integral]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The standard static Euclidean reduced-volume weight is measurable on the earlier
metric copy. On an invalid slab the weight is identically zero. -/
theorem measurable_exp_neg_reducedDistance_euclidean (p : E) {S : Set ℝ} {T τ : ℝ} :
    Measurable (fun q : WithMetric ((riemannianMetricVectorSpace E).ofLE (m := ∞) le_top) ↦
      EReal.exp (-Manifold.reducedDistance 𝓘(ℝ, E)
        (fun _ ↦ (riemannianMetricVectorSpace E).ofLE le_top) S T p q.ofWithMetric τ)) := by
  by_cases hs : 0 < τ ∧ Icc (T - τ) T ⊆ S
  swap
  · simp only [Manifold.reducedDistance_eq_top_of_invalid_slab hs, EReal.neg_top, EReal.exp_bot]
    exact measurable_const
  simp_rw [reducedDistance_eq_euclideanReducedLength _ _ hs.1 hs.2, ← EReal.coe_neg,
    EReal.exp_coe, euclideanReducedLength_eq _ _ hs.1.le]
  exact ENNReal.continuous_ofReal.measurable.comp
    (((WithMetric.continuous_ofWithMetric.sub continuous_const).norm.pow 2).div_const
      (4 * τ)).neg.rexp.measurable

omit [MeasurableSpace E] [BorelSpace E] in
/-- The normalized reduced volume of the standard static Euclidean flow is one. -/
@[simp]
theorem reducedVolume_euclidean_eq_one (p : E) {τ : ℝ} (hτ : 0 < τ)
    {S : Set ℝ} {T : ℝ} (hS : Icc (T - τ) T ⊆ S) :
    Manifold.reducedVolume 𝓘(ℝ, E)
        (fun _ ↦ (riemannianMetricVectorSpace E).ofLE le_top) S T p τ = 1 := by
  borelize E
  rw [reducedVolume_eq_euclideanReducedVolume p hτ hS,
    euclideanReducedVolume_eq_one p hτ, ENNReal.ofReal_one]

end TauCeti.ReducedGeometry
