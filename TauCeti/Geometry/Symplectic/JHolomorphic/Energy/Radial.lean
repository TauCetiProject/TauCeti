/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Disc
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Calculus.PowerGrowth
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.Analysis.Complex.ReImTopology

/-!
# Radial derivative of energy on a punctured disc

The real-direction energy used in the mean-value and boundary-energy estimates has
radial derivative equal to the circle integral of its density. Only `C¹` regularity
away from the puncture and square integrability of the full differential are required.
In particular, neither a holomorphic equation nor an extension at the puncture is
assumed. The formula supplies the boundary density in radial energy-decay arguments.

At a boundary puncture `x₀` on the real axis, the energy `∫ ‖∂ₛu‖²` of the closed half-disc
`{0 ≤ im z} ∩ B_t(x₀)`, with derivatives taken within the closed upper half-plane, has radial
derivative equal to the integral of its density over the upper half-circle
(`TauCeti.hasDerivAt_integral_norm_fderivWithin_one_sq_inter_ball`). For finite energy, the energies
of small half-discs tend to zero and the radial derivative is finite, so some radius below any
given one has both small energy and small boundary density
(`TauCeti.exists_mem_Ioo_integral_norm_fderivWithin_one_sq_lt_and_mul_lt`): this is how the inner
boundary terms of a Stokes argument on punctured half-discs are removed. The energy of a half-disc
splits over a smaller half-disc and the half-annulus between them
(`TauCeti.integral_norm_fderivWithin_one_sq_inter_ball_le_add_upperHalfAnnulus`).

Together these turn a bound on half-annuli by both boundary densities into a bound on punctured
half-discs by the outer one
(`TauCeti.mul_integral_norm_fderivWithin_one_sq_inter_ball_le_of_upperHalfAnnulus`), and an Euler
inequality `c E(t) ≤ K t E'(t)` for the half-disc energy into power decay
`E(r) ≤ E(b) (r / b)^(c / K)`
(`TauCeti.integral_norm_fderivWithin_one_sq_inter_ball_le_rpow_of_mul_le_mul_deriv`). Both
boundary decay estimates, for a linear Lagrangian and for a curved totally real boundary, use them.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  Section 4.5.
-/

public section

open Complex MeasureTheory Metric Set
open scoped Real

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The real-direction energy of a `C¹` map on a punctured disc has radial derivative
equal to the boundary integral of `‖∂ₛu‖²`. Square integrability of the operator norm
ensures that this is a genuine finite energy, including at the puncture. -/
theorem hasDerivAt_integral_norm_fderiv_one_sq_ball {u : ℂ → V} {z₀ : ℂ} {R r : ℝ}
    (hu : ContDiffOn ℝ 1 u (ball z₀ R \ {z₀}))
    (henergy : IntegrableOn (fun z ↦ ‖fderiv ℝ u z‖ ^ 2) (ball z₀ R))
    (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun t ↦ ∫ z in ball z₀ t, ‖fderiv ℝ u z 1‖ ^ 2)
      (r * ∫ θ in -π..π, ‖fderiv ℝ u (circleMap z₀ r θ) 1‖ ^ 2) r := by
  have hDu := hu.continuousOn_fderiv_of_isOpen
    (isOpen_ball.sdiff isClosed_singleton) le_rfl
  have hcont : ContinuousOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) (ball z₀ R \ {z₀}) :=
    (hDu.clm_apply continuousOn_const).norm.pow 2
  have hint : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) (ball z₀ R) := by
    refine henergy.mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · rw [← Measure.restrict_congr_set (sdiff_null_ae_eq_self (s := ball z₀ R)
        (measure_singleton z₀))]
      exact hcont.aestronglyMeasurable (measurableSet_ball.diff (measurableSet_singleton _))
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h := (fderiv ℝ u z).le_opNorm (1 : ℂ)
      simp only [norm_one, mul_one] at h
      gcongr
  exact hint.hasDerivAt_integral_ball hcont hr

/-- The energy `∫_{{0 ≤ im z} ∩ B_t(x₀)} ‖∂ₛu‖²` of the half-disc of radius `t` about a point `x₀`
of the real axis, with derivatives taken within the closed upper half-plane, has radial derivative
`t ∫₀^π ‖∂ₛu(x₀ + t e^{iθ})‖² dθ`. Only `C¹` regularity on the punctured half-disc and finite
energy are required; nothing is assumed at the puncture. -/
theorem hasDerivAt_integral_norm_fderivWithin_one_sq_inter_ball {u : ℂ → V} {x₀ : ℂ} {R r : ℝ}
    (hx₀ : x₀.im = 0) (hu : ContDiffOn ℝ 1 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun t ↦ ∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ t,
        ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      (r * ∫ θ in 0..π, ‖fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ r θ) 1‖ ^ 2) r := by
  have hcont : ContinuousOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) :=
    ((hu.continuousOn_fderivWithin_of_inter (uniqueDiffOn_setOfPred_le_im 0)
      (isOpen_ball.sdiff isClosed_singleton) le_rfl).clm_apply continuousOn_const).norm.pow 2
  have hH : {z : ℂ | 0 ≤ z.im} = {z | x₀.im ≤ z.im} := by rw [hx₀]
  rw [hH] at hcont henergy ⊢
  simpa only [smul_eq_mul] using henergy.hasDerivAt_integral_inter_ball hcont hr

/-- Let `u` be `C¹` with finite energy on the punctured half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}`
about a point `x₀` of the real axis, with derivatives taken within the closed upper half-plane.
Below every radius `r ∈ (0, R)` there is a radius `a` at which both the half-disc energy and its
boundary density `a (a ∫₀^π ‖∂ₛu(x₀ + a e^{iθ})‖² dθ)` are below any given `δ > 0`. -/
theorem exists_mem_Ioo_integral_norm_fderivWithin_one_sq_lt_and_mul_lt {u : ℂ → V} {x₀ : ℂ}
    {R : ℝ} (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 1 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    {r δ : ℝ} (hr : r ∈ Ioo 0 R) (hδ : 0 < δ) :
    ∃ a ∈ Ioo 0 r,
      (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ a, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) < δ ∧
      a * (a * ∫ θ in 0..π, ‖fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ a θ) 1‖ ^ 2) < δ := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  have hH : MeasurableSet H := (Complex.isClosed_setOfPred_le_im 0).measurableSet
  -- The energies of small half-discs tend to zero.
  obtain ⟨a₁, ha₁, hsmall⟩ := Metric.tendsto_nhds_nhds.1
    (henergy.tendsto_setIntegral_ball_nhds_zero x₀) δ hδ
  -- Below `a₁` some radius has small boundary density, since the energy is nonnegative.
  obtain ⟨a, ha, hah⟩ := exists_mem_Ioo_mul_lt_of_hasDerivAt (lt_min ha₁ hr.1) hδ
    (fun t ht ↦ hasDerivAt_integral_norm_fderivWithin_one_sq_inter_ball hx₀ hu henergy
      ⟨ht.1, ht.2.trans (min_lt_of_right_lt hr.2)⟩)
    fun t _ ↦ setIntegral_nonneg (hH.inter measurableSet_ball) fun _ _ ↦ sq_nonneg _
  refine ⟨a, ⟨ha.1, ha.2.trans_le (min_le_right _ _)⟩, ?_, hah⟩
  have h := hsmall (x := a) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha.1]; exact ha.2.trans_le (min_le_left _ _))
  -- The half-disc of radius `a < R` is the ball of radius `a` within the half-disc of radius `R`.
  have hset : ball x₀ a ∩ (H ∩ ball x₀ R) = H ∩ ball x₀ a := by
    rw [inter_left_comm,
      inter_eq_left.2 (ball_subset_ball (ha.2.trans (min_lt_of_right_lt hr.2)).le)]
  rw [Real.dist_eq, sub_zero, Measure.restrict_restrict measurableSet_ball, hset] at h
  exact (le_abs_self _).trans_lt h

/-- For a map of finite energy on the half-disc of radius `R` about a point `x₀` of the real axis,
and `a ≤ r < R`, the energy of the half-disc of radius `r` is at most that of the half-disc of
radius `a` plus that of the closed half-annulus between them. -/
theorem integral_norm_fderivWithin_one_sq_inter_ball_le_add_upperHalfAnnulus {u : ℂ → V}
    {x₀ : ℂ} {R : ℝ} (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    {a r : ℝ} (har : a ≤ r) (hr : r < R) :
    (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
      (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ a, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) +
        ∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r},
          ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2 := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  have hH : MeasurableSet H := (Complex.isClosed_setOfPred_le_im 0).measurableSet
  have hdiff := setIntegral_sdiff (hH.inter measurableSet_ball)
    (henergy.mono_set (inter_subset_inter_right _ (ball_subset_ball hr.le)))
    (inter_subset_inter_right _ (ball_subset_ball har))
  -- The points of the larger half-disc outside the smaller one lie in the half-annulus.
  have hmono := setIntegral_mono_set (μ := volume)
    (s := (H ∩ ball x₀ r) \ (H ∩ ball x₀ a))
    (t := {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r})
    (henergy.mono_set fun z hz ↦ ⟨hz.1, mem_ball_iff_norm.2 (hz.2.2.trans_lt hr)⟩)
    (ae_of_all _ fun _ ↦ sq_nonneg _)
    (Filter.Eventually.of_forall fun z hz ↦ ⟨hz.1.1,
      not_lt.1 fun h ↦ hz.2 ⟨hz.1.1, mem_ball_iff_norm.2 h⟩,
      (mem_ball_iff_norm.1 hz.1.2).le⟩)
  linarith

/-- **Boundary control from half-annuli.** Let `u` be `C¹` with finite energy on the punctured
half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}` about a point `x₀` of the real axis, with derivatives
taken within the closed upper half-plane, and let `0 < r < R` and `K ≥ 0`. Suppose that for every
`a ∈ (0, r)`, `c` times the energy of the closed half-annulus between `a` and `r` is at most `K`
times the sum of the boundary densities `t (t ∫₀^π ‖∂ₛu(x₀ + t e^{iθ})‖² dθ)` of its two
half-circles. Then `c` times the energy of the half-disc of radius `r` is at most `K` times the
boundary density of its outer half-circle alone: the inner terms vanish as `a → 0`. -/
theorem mul_integral_norm_fderivWithin_one_sq_inter_ball_le_of_upperHalfAnnulus {u : ℂ → V}
    {x₀ : ℂ} {R : ℝ} (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 1 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    {c K r : ℝ} (hK : 0 ≤ K) (hr : r ∈ Ioo 0 R)
    (hannulus : ∀ a ∈ Ioo 0 r,
      c * (∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r},
          ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
        K * (r * (r * ∫ θ in 0..π,
            ‖fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ r θ) 1‖ ^ 2) +
          a * (a * ∫ θ in 0..π,
            ‖fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ a θ) 1‖ ^ 2))) :
    c * (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
      K * (r * (r * ∫ θ in 0..π,
        ‖fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ r θ) 1‖ ^ 2)) := by
  rcases le_or_gt c 0 with hc | hc
  · -- For `c ≤ 0` the left side is nonpositive and the right side nonnegative.
    have hE : 0 ≤ ∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r,
        ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hb : 0 ≤ ∫ θ in 0..π, ‖fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ r θ) 1‖ ^ 2 :=
      intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ sq_nonneg _
    have hrhs := mul_nonneg hK (mul_nonneg hr.1.le (mul_nonneg hr.1.le hb))
    nlinarith
  have hden : 0 < c + K := add_pos_of_pos_of_nonneg hc hK
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- Choose a small radius `a` where both the energy and the boundary density are small.
  obtain ⟨a, ha, hEa, hah⟩ :=
    exists_mem_Ioo_integral_norm_fderivWithin_one_sq_lt_and_mul_lt hx₀ hu henergy hr
      (div_pos hε hden)
  have hann := hannulus a ha
  have hsplit :=
    integral_norm_fderivWithin_one_sq_inter_ball_le_add_upperHalfAnnulus henergy ha.2.le hr.2
  have hδε : (c + K) * (ε / (c + K)) = ε := mul_div_cancel₀ _ hden.ne'
  nlinarith [mul_le_mul_of_nonneg_left hah.le hK]

/-- **Power decay from the Euler inequality.** Let `u` be `C¹` with finite energy on the punctured
half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}` about a point `x₀` of the real axis, with derivatives
taken within the closed upper half-plane. If the energy `E(t)` of the half-disc of radius `t`
satisfies the Euler inequality `c E(t) ≤ K t E'(t)` for `0 < t < R`, with `K ≥ 0`, then
`E(r) ≤ E(b) (r / b)^(c / K)` for `0 < r ≤ b < R`. For `K = 0` the exponent is `0` and this is
the monotonicity of `E`. -/
theorem integral_norm_fderivWithin_one_sq_inter_ball_le_rpow_of_mul_le_mul_deriv {u : ℂ → V}
    {x₀ : ℂ} {R : ℝ} (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 1 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    {c K : ℝ} (hK : 0 ≤ K)
    (heuler : ∀ t ∈ Ioo 0 R,
      c * (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ t, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
        K * t * deriv (fun s ↦ ∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ s,
          ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) t)
    {r b : ℝ} (hr : 0 < r) (hrb : r ≤ b) (hb : b < R) :
    (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
      (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ b, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) *
        (r / b) ^ (c / K) := by
  set E : ℝ → ℝ := fun t ↦ ∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ t,
    ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2
  have hbpos := hr.trans_le hrb
  rcases hK.eq_or_lt with rfl | hK
  · -- For `K = 0` the exponent is `0`, and the energy is monotone in the radius.
    rw [div_zero, Real.rpow_zero, mul_one]
    exact setIntegral_mono_set
      (henergy.mono_set (inter_subset_inter_right _ (ball_subset_ball hb.le)))
      (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall (inter_subset_inter_right _ (ball_subset_ball hrb)))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 R) :=
    hasDerivAt_integral_norm_fderivWithin_one_sq_inter_ball hx₀ hu henergy ht
  have hmono := monotoneOn_div_rpow_of_mul_le_mul_deriv (f := E) (α := c / K)
    (convex_Ioo 0 R) (fun t ht ↦ ht.1) (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (interior_subset ht)) fun t ht ↦ by
      have h := heuler t (interior_subset ht)
      rw [(hd t (interior_subset ht)).deriv] at h
      rw [div_mul_eq_mul_div, div_le_iff₀ hK]
      nlinarith
  have h := hmono ⟨hr, hrb.trans_lt hb⟩ ⟨hbpos, hb⟩ hrb
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hbpos _)] at h
  simpa only [Real.div_rpow hr.le hbpos.le, ← mul_div_assoc] using
    (le_div_iff₀ (Real.rpow_pos_of_pos hbpos _)).mpr h

end TauCeti
