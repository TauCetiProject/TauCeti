/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
public import TauCeti.Probability.Distributions.Gibbs.Potential
import Mathlib.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.UniformConvex
import TauCeti.Probability.Concentration.Poincare.CompactSupport
import TauCeti.Probability.Moments.Convex
import TauCeti.Probability.Moments.Variance.MGF

/-!
# The Poincaré inequality for strongly log-concave measures

Let `V` be a `κ`-strongly convex potential with `κ > 0` on a finite-dimensional real normed space.
Its Gibbs law, with density proportional to `exp (-V)`, satisfies the Poincaré inequality with
constant `κ⁻¹` (`StrongConvexOn.poincareInequality_gibbsMeasure`): for every smooth `f` with `f`
and `‖∇f‖` square-integrable, `Var(f) ≤ κ⁻¹ ∫ ‖∇f‖²`. No smoothness of `V` is assumed. The potential
may also be strongly convex on a convex set only, the law being restricted to that set
(`StrongConvexOn.poincareInequality_tilted_restrict`).

The proof uses the Prékopa–Leindler inequality at weight `1 / 2` and no logarithmic Sobolev
inequality. By strong convexity, functions `u`, `v` and `w` with
`(u x + v y) / 2 ≤ w ((x + y) / 2) + κ / 8 ‖x - y‖²` satisfy
`(∫ exp u) (∫ exp v) ≤ (∫ exp w)²` under the Gibbs law
(`UniformConvexOn.integral_exp_rpow_mul_integral_exp_rpow_le`). For a smooth `f` with compact
support and a small `t > 0` this applies to `u = t f`, `v = -t f` and
`w = t² (‖∇f‖ + η)² / (2 κ)`, and the second-order terms in `t` give the variance bound. The
argument is stated for any reference measure with the Prékopa–Leindler property at weight `1 / 2`
(`StrongConvexOn.poincareInequality_tilted`).

The constant is optimal: `V x = ‖x‖² / 2` on a Euclidean space gives the standard Gaussian law, for
which `κ⁻¹ = 1` is the smallest possible constant
(`TauCeti.Probability.poincareInequality_stdGaussian_iff`).

## References

* S. G. Bobkov and M. Ledoux, *From Brunn–Minkowski to Brascamp–Lieb and to logarithmic Sobolev
  inequalities*, Geometric and Functional Analysis **10** (2000), 1028–1052.
* H. J. Brascamp and E. H. Lieb, *On extensions of the Brunn–Minkowski and Prékopa–Leindler
  theorems, including inequalities for log concave functions, and with an application to the
  diffusion equation*, Journal of Functional Analysis **22** (1976), 366–389.

The proof is adapted from LML (https://github.com/anhhuyalex/LML at commit
17b73482f81dcb13d3aa15f20212dd7fcdfef6e2), file
`LeanMachineLearning/ForMathlib/Probability/Moments/LogConcave/Poincare.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {κ : ℝ} {V : E → ℝ}

/-- For a differentiable `f` whose derivative is bounded by `L` and varies by less than `η` at
distance less than `δ`, and for small `t`, the increment `t (f x - f y)` is at most a term of order
`t²` in the derivative at the midpoint, up to `κ / 4 ‖x - y‖²`. -/
private theorem Differentiable.mul_sub_le_of_dist_fderiv_lt {f : E → ℝ} (hf : Differentiable ℝ f)
    {L η δ κ t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t)
    (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L)
    (hδ : ∀ x y, dist x y < δ → dist (fderiv ℝ f x) (fderiv ℝ f y) < η)
    (htδ : 2 * (t * L) ≤ κ * δ) (x y : E) :
    t * (f x - f y) ≤
      t ^ 2 * ((‖fderiv ℝ f (midpoint ℝ x y)‖ + η) ^ 2 / κ)
        + κ / 4 * ‖x - y‖ ^ 2 := by
  set m := midpoint ℝ x y with hm
  have hxm : dist x m = ‖x - y‖ / 2 := by
    rw [hm, dist_left_midpoint, dist_eq_norm, Real.norm_two, inv_mul_eq_div]
  have hym : dist y m = ‖x - y‖ / 2 := by
    rw [hm, dist_right_midpoint, dist_eq_norm, Real.norm_two, inv_mul_eq_div]
  rcases lt_or_ge (‖x - y‖) (2 * δ) with hlt | hge
  · -- Nearby points: the derivative on the segment is within `η` of its value at the midpoint.
    have hb : ‖f x - f y‖ ≤ (‖fderiv ℝ f m‖ + η) * ‖x - y‖ := by
      refine (convex_ball m δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z _ ↦ hf z) (fun z hz ↦ ?_) (Metric.mem_ball.2 ?_) (Metric.mem_ball.2 ?_)
      · have h₁ := (hδ z m hz).le
        rw [dist_eq_norm] at h₁
        linarith [norm_le_norm_add_norm_sub' (fderiv ℝ f z) (fderiv ℝ f m)]
      · rw [hym]; linarith
      · rw [hxm]; linarith
    have hd := (le_abs_self _).trans hb
    refine (mul_le_mul_of_nonneg_left hd ht).trans ?_
    have hsq : 0 ≤ (κ / 2 * ‖x - y‖ - t * (‖fderiv ℝ f m‖ + η)) ^ 2 / κ := by positivity
    have heq : t ^ 2 * ((‖fderiv ℝ f m‖ + η) ^ 2 / κ) + κ / 4 * ‖x - y‖ ^ 2 -
        t * ((‖fderiv ℝ f m‖ + η) * ‖x - y‖) =
        (κ / 2 * ‖x - y‖ - t * (‖fderiv ℝ f m‖ + η)) ^ 2 / κ := by
      field_simp
      ring
    linarith
  · -- Distant points: the quadratic term dominates the Lipschitz bound.
    have hb : ‖f x - f y‖ ≤ L * ‖x - y‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z _ ↦ hf z) (fun z _ ↦ hL z) (mem_univ _) (mem_univ _)
    have hd := (le_abs_self _).trans hb
    refine (mul_le_mul_of_nonneg_left hd ht).trans ?_
    have h₁ : t * L ≤ κ / 4 * ‖x - y‖ := by nlinarith
    have h₂ : t * (L * ‖x - y‖) ≤ κ / 4 * ‖x - y‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h₁ (norm_nonneg (x - y))]
    have h₃ : 0 ≤ t ^ 2 * ((‖fderiv ℝ f m‖ + η) ^ 2 / κ) := by positivity
    linarith

namespace StrongConvexOn

section OpensMeasurableSpace

variable [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The Poincaré inequality for a smooth function with compact support, with `‖∇f‖` enlarged by a
positive constant `η`. -/
private theorem variance_le_integral_norm_fderiv_add_sq {ν : Measure E}
    (hV : StrongConvexOn s κ V) (hκ : 0 < κ) (hν : ν.HasPrekopaLeindler (1 / 2))
    (hs : ∀ᵐ x ∂ν, x ∈ s) [IsProbabilityMeasure (ν.tilted fun x ↦ -V x)] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {η : ℝ} (hη : 0 < η) :
    variance f (ν.tilted fun x ↦ -V x) ≤
      κ⁻¹ * ∫ x, (‖fderiv ℝ f x‖ + η) ^ 2 ∂ν.tilted fun x ↦ -V x := by
  have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨L, hL⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hf'
  obtain ⟨δ, hδ₀, hδ⟩ := Metric.uniformContinuous_iff.1
    ((hc.fderiv ℝ).uniformContinuous_of_continuous hf') η hη
  have hGc : Continuous fun x ↦ (‖fderiv ℝ f x‖ + η) ^ 2 / (2 * κ) := by fun_prop
  have hGB (x : E) : |(‖fderiv ℝ f x‖ + η) ^ 2 / (2 * κ)| ≤ (L + η) ^ 2 / (2 * κ) := by
    rw [abs_of_nonneg (by positivity)]
    gcongr
    exact hL x
  have hexpint {g : E → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) (t : ℝ) :
      Integrable (fun x ↦ Real.exp (t * g x)) (ν.tilted fun x ↦ -V x) :=
    integrable_exp_mul_of_mem_Icc hg.aemeasurable (.of_forall fun x ↦ abs_le.1 (hC x))
  have hset : integrableExpSet f (ν.tilted fun x ↦ -V x) = univ :=
    eq_univ_of_forall (hexpint hf.continuous hM)
  have hderiv := ((hasDerivWithinAt_mgf_zero
    (.of_bound hGc.aestronglyMeasurable _ (.of_forall hGB)) one_pos
    (hexpint hGc hGB 1)).mono Ioi_subset_Ici_self).fun_pow 2
  refine (variance_le_of_mgf_mul_mgf_neg_le (by simp [hset]) (by simp)
    hderiv (Eventually.frequently ?_)).trans_eq ?_
  · have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * (t * L) < κ * δ := by
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_)
      simpa using mul_pos hκ hδ₀
    filter_upwards [hev, self_mem_nhdsWithin] with t ht ht₀
    have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    have hPL := hV.integral_exp_rpow_mul_integral_exp_rpow_le hν (by norm_num) (by norm_num) hs
      (u := fun x ↦ t * f x) (v := fun x ↦ -t * f x) (hexpint hGc hGB (t ^ 2)) fun x _ y _ ↦ by
        have hxy := (hf.differentiable (by simp)).mul_sub_le_of_dist_fderiv_lt hκ
          (mem_Ioi.1 ht₀).le hL (fun x y ↦ @hδ x y) ht.le x y
        have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = midpoint ℝ x y := by
          rw [midpoint_eq_smul_add, smul_add, invOf_eq_inv, one_div]
        have heq (a : ℝ) : t ^ 2 * (a / (2 * κ)) = t ^ 2 * (a / κ) / 2 := by ring
        rw [hhalf, hmid, heq]
        linarith
    rw [hhalf, ← Real.mul_rpow (integral_nonneg fun _ ↦ Real.exp_nonneg _)
      (integral_nonneg fun _ ↦ Real.exp_nonneg _), ← Real.sqrt_eq_rpow] at hPL
    exact (Real.sqrt_le_left (integral_nonneg fun _ ↦ Real.exp_nonneg _)).1 hPL
  · simp only [mgf_zero, one_pow, mul_one, integral_div]
    field_simp
    push_cast
    ring

variable [FiniteDimensional ℝ E]

/-- **The Poincaré inequality for a strongly log-concave measure**, relative to a reference measure
`ν` with the Prékopa–Leindler property at weight `1 / 2`: if `ν` is carried by `s` and `V` is
`κ`-strongly convex on `s` with `κ > 0`, then the tilted measure with density proportional to
`exp (-V)` satisfies the Poincaré inequality with constant `κ⁻¹`. The function `exp (-V)` is not
assumed to be integrable: if it is not, the tilted measure is zero. -/
theorem poincareInequality_tilted {ν : Measure E} (hV : StrongConvexOn s κ V) (hκ : 0 < κ)
    (hν : ν.HasPrekopaLeindler (1 / 2)) (hs : ∀ᵐ x ∂ν, x ∈ s) :
    (ν.tilted fun x ↦ -V x).PoincareInequality κ⁻¹ := by
  rcases eq_zero_or_isProbabilityMeasure (ν.tilted fun x ↦ -V x) with h0 | hprob
  · rw [h0, Measure.PoincareInequality_def]
    simp
  rw [Measure.poincareInequality_iff_forall_hasCompactSupport]
  intro f hf hc
  have hf' : Continuous fun x ↦ ‖fderiv ℝ f x‖ := (hf.continuous_fderiv (by simp)).norm
  have hL : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 (ν.tilted fun x ↦ -V x) :=
    hf'.memLp_of_hasCompactSupport (hc.fderiv ℝ).norm
  -- Let the enlargement `η` of the gradient tend to zero.
  have hexp (η : ℝ) : ∫ x, (‖fderiv ℝ f x‖ + η) ^ 2 ∂ν.tilted (fun x ↦ -V x) =
      ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂ν.tilted (fun x ↦ -V x) +
        2 * η * ∫ x, ‖fderiv ℝ f x‖ ∂ν.tilted (fun x ↦ -V x) + η ^ 2 := by
    have hint := (hL.integrable one_le_two).const_mul (2 * η)
    have hsum : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2 + 2 * η * ‖fderiv ℝ f x‖)
        (ν.tilted fun x ↦ -V x) := hL.integrable_sq.add hint
    calc ∫ x, (‖fderiv ℝ f x‖ + η) ^ 2 ∂ν.tilted (fun x ↦ -V x)
        = ∫ x, (‖fderiv ℝ f x‖ ^ 2 + 2 * η * ‖fderiv ℝ f x‖ + η ^ 2) ∂ν.tilted (fun x ↦ -V x) := by
          congr with x
          ring
      _ = _ := by
          rw [integral_add hsum (integrable_const _),
            integral_add hL.integrable_sq hint, integral_const_mul]
          simp
  have hlim : Tendsto (fun η : ℝ ↦ κ⁻¹ * ∫ x, (‖fderiv ℝ f x‖ + η) ^ 2 ∂ν.tilted fun x ↦ -V x)
      (𝓝[>] 0) (𝓝 (κ⁻¹ * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂ν.tilted fun x ↦ -V x)) := by
    simp_rw [hexp]
    exact (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
    using variance_le_integral_norm_fderiv_add_sq hV hκ hν hs hf hc hη

end OpensMeasurableSpace

/-- **The Poincaré inequality for a strongly convex potential on a convex set.** If `V` is
`κ`-strongly convex on `s` with `κ > 0`, then the probability measure on `s` with density
proportional to `exp (-V)` satisfies the Poincaré inequality with constant `κ⁻¹`. When `s` is null
this measure is zero. -/
theorem poincareInequality_tilted_restrict [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hV : StrongConvexOn s κ V) (hκ : 0 < κ) (ρ : Measure E) [ρ.IsAddHaarMeasure] :
    ((ρ.restrict s).tilted fun x ↦ -V x).PoincareInequality κ⁻¹ := by
  -- A convex set differs from its interior by a null set.
  have hs : (interior s : Set E) =ᵐ[ρ] s :=
    interior_ae_eq_of_null_frontier (hV.1.addHaar_frontier ρ)
  rw [← Measure.restrict_congr_set hs]
  refine hV.poincareInequality_tilted hκ ?_ ?_
  · exact (Measure.hasPrekopaLeindler_of_isAddHaarMeasure ρ (by norm_num) (by norm_num)).restrict
      (by norm_num) (by norm_num) measurableSet_interior hV.1.interior
  · exact (ae_restrict_mem measurableSet_interior).mono fun x hx ↦ interior_subset hx

end StrongConvexOn

/-- **The Poincaré inequality for a strongly log-concave law.** The Gibbs law of a `κ`-strongly
convex potential with `κ > 0` satisfies the Poincaré inequality with constant `κ⁻¹`. -/
theorem StrongConvexOn.poincareInequality_gibbsMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {κ : ℝ} {V : E → ℝ}
    (hV : StrongConvexOn univ κ V) (hκ : 0 < κ) :
    (gibbsMeasure V).PoincareInequality κ⁻¹ := by
  simpa only [Measure.restrict_univ, gibbsMeasure_def] using
    hV.poincareInequality_tilted_restrict hκ volume
