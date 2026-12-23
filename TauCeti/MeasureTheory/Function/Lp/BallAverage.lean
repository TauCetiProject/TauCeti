/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Function.Lp.Translation
public import TauCeti.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.Equicontinuity
-- `Mathlib.MeasureTheory.Group.Integral` is imported privately: translation invariance of the
-- Bochner integral is used only inside the proofs below.
import Mathlib.MeasureTheory.Group.Integral
-- `Mathlib.MeasureTheory.Measure.Prod` is imported privately: Tonelli's theorem
-- appears only inside the proof of `TauCeti.eLpNorm_ballAverage_sub_le`.
import Mathlib.MeasureTheory.Measure.Prod
-- The measure of large balls is used only in the proof of `TauCeti.tendsto_ballAverage_atTop`.
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
-- Integrals over translated balls are used only in the proof of
-- `TauCeti.lintegral_enorm_ballAverage_add_sub_ballAverage_le`.
import TauCeti.MeasureTheory.Group.Integral
-- `Mathlib.MeasureTheory.Integral.Prod` is imported privately: measurability of an integral in a
-- parameter appears only inside the proof of `TauCeti.stronglyMeasurable_ballAverage`.
import Mathlib.MeasureTheory.Integral.Prod
-- Tightness of finite measures and the escape of balls to infinity are used only inside the
-- proof of `TauCeti.tendsto_ballAverage_cocompact`.
import Mathlib.MeasureTheory.Measure.Tight
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables

/-!
# The ball average of an `Lᵖ` function

The **ball average** of `f` at scale `r` is

`A_r f x = ⨍ y in Metric.ball x r, f y ∂μ`,

the mean of `f` over the ball of radius `r` centred at `x`. It is the mollification of `f` by the
normalized indicator of a ball, and it is the smoothing operator behind the Fréchet--Kolmogorov
compactness criterion in `Lᵖ`, hence behind the Rellich--Kondrachov theorem.

Four estimates are proved here, for an additive Haar measure `μ` on a proper normed additive
group, the first two for `1 ≤ p ≤ ∞` and the last two for `1 ≤ p < ∞`. Writing
`V = μ (Metric.ball 0 r)` for the volume of the ball, they are

`‖A_r f x‖ ≤ V ^ (-1/p) ‖f‖_p`,
`‖A_r f (x + e) - A_r f x‖ ≤ V ^ (-1/p) ‖f(· + e) - f‖_p`,
`‖A_r f‖_p ≤ ‖f‖_p`,
`‖A_r f - f‖_p ≤ C` whenever `‖f(· + e) - f‖_p ≤ C` for every `e` in the ball of radius `r`.

For each fixed positive `r`, these estimates send a family bounded in `Lᵖ` with uniformly small
`Lᵖ` translation increments to a uniformly bounded and uniformly equicontinuous family of ball
averages. The equicontinuity bound includes the scale-dependent factor `V ^ (-1/p)`; its
remaining modulus is the original family's uniform `Lᵖ` translation modulus. This is exactly the
trade-off that the Fréchet--Kolmogorov criterion exploits: a family of functions whose
translates move little in `Lᵖ` is uniformly close to a family of uniformly equicontinuous ones.

The first two estimates come from a single Hölder bound,
`TauCeti.enorm_setAverage_le`: the average of `g` over a set `s` of finite positive measure is at
most `μ s ^ (-1/p) ‖g‖_p`. For the first, apply it to `g = f`; for the second, apply it to
`g = f(· + e) - f`, using that the ball average commutes with translation.

The last two are Hölder again, now in the translation variable, followed by Tonelli's theorem;
they share the analytic core `lintegral_enorm_setAverage_rpow_le`. For the contraction, apply it
to `G x e = f (x + e)` and use translation invariance on each slice. For the approximation
estimate, write the deviation as an average,

`A_r f x - f x = ⨍ e in Metric.ball 0 r, (f (x + e) - f x) ∂μ`,

so that its `p`-th power is bounded by `V⁻¹ ∫⁻ e in Metric.ball 0 r, ‖f (x + e) - f x‖ₑ ^ p ∂μ`.
Integrating in `x` and exchanging the two integrations, the inner integral becomes
`‖f(· + e) - f‖_p ^ p`, uniformly at most `C ^ p`, and the factor `V⁻¹` cancels against the
measure of the ball the translation ranges over.

The definition and the first three estimates require a real normed target; the approximation
estimate additionally requires completeness. The domain is assumed proper, which makes balls
have finite measure; finite-dimensional real normed spaces are an important special case.

Two further estimates, for `p = 1`, need no control on the translation increments of `f` and so
hold uniformly over every family bounded in `L¹`. The ball average has `L¹` translation modulus

`∫ ‖A_r f (x + h) - A_r f x‖ ≤ (μ (B(h, r) ∆ B(0, r)) / V) ∫ ‖f‖`,

which tends to zero with `h`; and against a bounded `L`-Lipschitz weight `ψ`,
`|∫ ψ A_r g - ∫ ψ g| ≤ L r ∫ |g|`. For a function with `g ≤ A_r g`, such as a function with the
sub-mean-value property, the second estimate bounds `∫ ψ |A_r g - g|`, which is how families of
such functions are shown to be compact in `L¹_loc`.

The ball average is also symmetric as an integral operator with the kernel
`1_{dist x y < r} / V`: for integrable real `f` and `g`, `∫ g · A_r f = ∫ f · A_r g`.

The averages appearing here are the ones the Hardy--Littlewood maximal function
`TauCeti.maximalFunction` takes a supremum of, so `‖A_r f x‖ ≤ M f x` for every `r > 0`. The two
are put to opposite uses: the maximal function discards `r` to get a pointwise majorant of `f`,
while `A_r f` keeps `r` as a smoothing scale and is compared with `f` itself. Nothing below needs
the maximal inequality, so the two developments are kept apart.

## Main declarations

* `TauCeti.ballAverage`: the ball average, with `TauCeti.ballAverage_congr_ae` and
  `TauCeti.ballAverage_eq_setAverage_ball_zero` as its basic interface.
* `TauCeti.ballAverage_const`: the ball average of a constant is that constant, so the
  normalization is the intended one.
* `TauCeti.stronglyMeasurable_ballAverage`: `A_r f` is strongly measurable when `f` is.
* `TauCeti.enorm_ballAverage_le`: the `L^∞` bound on `A_r f`.
* `TauCeti.eLpNorm_ballAverage_le`: `A_r` is an `Lᵖ` contraction.
* `TauCeti.ballAverage_comp_add`, `TauCeti.ballAverage_sub_ballAverage`: the ball average
  commutes with translation, and its increment is the ball average of the increment.
* `TauCeti.ballAverage_comp_add_smul`: on a finite-dimensional real normed space, the ball average
  commutes with the homotheties `y ↦ c + t • y`, which multiply the radius by `‖t‖`.
* `TauCeti.enorm_ballAverage_add_sub_ballAverage_le`: the equicontinuity estimate, with modulus
  the `Lᵖ` modulus of continuity of `f` itself.
* `TauCeti.uniformEquicontinuous_ballAverage`: equicontinuity of the ball averages of a family.
* `TauCeti.continuous_ballAverage`, `TauCeti.memLp_ballAverage`,
  `TauCeti.integrable_ballAverage`: a ball average is continuous and remains in `Lᵖ`;
  `TauCeti.continuousAt_ballAverage_of_integrableOn` gives continuity at a point for a function
  integrable only near it.
* `TauCeti.tendsto_ballAverage_cocompact`: at every fixed scale the ball average of an `Lᵖ`
  function tends to zero at infinity, since `‖f‖ ^ p` has vanishing mass on far balls.
* `TauCeti.tendsto_ballAverage_atTop`: at every fixed centre the ball average of an `Lᵖ` function
  on a finite-dimensional real normed space tends to zero as the radius tends to infinity.
* `TauCeti.ballAverage_sub_self`, `TauCeti.eLpNorm_ballAverage_sub_le`: the deviation of `f` from
  its ball average as an average of increments, and the `Lᵖ` approximation estimate.
* `TauCeti.lintegral_enorm_ballAverage_add_sub_ballAverage_le`: the `L¹` translation modulus of
  a ball average, uniform over a family bounded in `L¹`; it tends to zero with the translation by
  `MeasureTheory.Measure.tendsto_addHaar_ball_symmDiff_ball`.
* `TauCeti.abs_integral_mul_ballAverage_sub_integral_mul_le`: against an `L`-Lipschitz weight,
  pairing with the ball average at scale `r` moves the pairing by at most `L r ∫ |g|`.
* `TauCeti.continuous_ballAverage_of_integrable`: the ball average of an integrable function is
  continuous.
* `TauCeti.integral_mul_ballAverage_comm`: the ball average is symmetric.

## References

H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
Theorem 4.26 and Lemma 4.3; H. Hanche-Olsen, H. Holden,
*The Kolmogorov--Riesz compactness theorem*, Expo. Math. 28 (2010).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal NNReal symmDiff

section Defs

variable {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {mu : Measure E} {f : E → F} {r : ℝ}

/-- The **ball average** of `f` at scale `r`: the mean of `f` over the ball of radius `r`
centred at the point. -/
def ballAverage (mu : Measure E) (r : ℝ) (f : E → F) (x : E) : F := ⨍ y in ball x r, f y ∂mu

/-- The defining equation of the ball average. -/
theorem ballAverage_apply (mu : Measure E) (r : ℝ) (f : E → F) (x : E) :
    ballAverage mu r f x = ⨍ y in ball x r, f y ∂mu := by rw [ballAverage]

/-- The ball average of the zero function is zero. -/
@[simp]
theorem ballAverage_zero (mu : Measure E) (r : ℝ) (x : E) :
    ballAverage mu r (0 : E → F) x = 0 :=
  average_zero (mu.restrict (ball x r))

/-- For `r ≤ 0` the balls are empty and the ball average is the zero function. -/
@[simp]
theorem ballAverage_eq_zero_of_nonpos (hr : r ≤ 0) : ballAverage mu r f = 0 :=
  funext fun x => by simp [ballAverage, Metric.ball_eq_empty.2 hr]

/-- The ball average commutes with addition when both summands are integrable on the ball. -/
theorem ballAverage_add {g : E → F} {x : E} (hf : IntegrableOn f (ball x r) mu)
    (hg : IntegrableOn g (ball x r) mu) :
    ballAverage mu r (f + g) x = ballAverage mu r f x + ballAverage mu r g x :=
  setAverage_add hf hg

/-- The ball average commutes with subtraction when both terms are integrable on the ball. -/
theorem ballAverage_sub {g : E → F} {x : E} (hf : IntegrableOn f (ball x r) mu)
    (hg : IntegrableOn g (ball x r) mu) :
    ballAverage mu r (f - g) x = ballAverage mu r f x - ballAverage mu r g x :=
  setAverage_sub hf hg

/-- The ball average commutes with scalar multiplication. -/
theorem ballAverage_smul (c : ℝ) (x : E) :
    ballAverage mu r (c • f) x = c • ballAverage mu r f x :=
  average_const_smul (mu.restrict (ball x r)) c f

/-- The ball average depends on `f` only through its almost-everywhere class. -/
theorem ballAverage_congr_ae {g : E → F} (h : f =ᵐ[mu] g) :
    ballAverage mu r f = ballAverage mu r g :=
  funext fun _ => average_congr h.restrict

/-- The ball average of a constant is that constant: the normalization is the intended one. -/
@[simp]
theorem ballAverage_const [ProperSpace E] [IsFiniteMeasureOnCompacts mu] [mu.IsOpenPosMeasure]
    [CompleteSpace F] (hr : 0 < r) (c : F) (x : E) :
    ballAverage mu r (fun _ => c) x = c :=
  setAverage_const (measure_ball_pos mu x hr).ne' measure_ball_lt_top.ne c

end Defs

section Translation

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E} [mu.IsAddHaarMeasure] {f : E → F}
  {r : ℝ}

/-- All balls of radius `r` have the measure of the ball about the origin, so the ball average is
a fixed multiple of the integral of `f` over the ball. -/
theorem ballAverage_eq_smul_integral_indicator (x : E) :
    ballAverage mu r f x = (mu.real (ball (0 : E) r))⁻¹ • ∫ y, (ball x r).indicator f y ∂mu := by
  rw [ballAverage_apply, setAverage_eq, Measure.addHaar_real_ball_center,
    integral_indicator measurableSet_ball]

/-- Recentring the ball at the origin: the ball average is the average of `f` over the
translates of the point by the vectors of the ball of radius `r`. -/
theorem ballAverage_eq_setAverage_ball_zero (x : E) :
    ballAverage mu r f x = ⨍ e in ball (0 : E) r, f (x + e) ∂mu := by
  have hset : ∀ e : E, (ball (0 : E) r).indicator (fun e => f (x + e)) e =
      (ball x r).indicator f (x + e) := by
    intro e
    by_cases he : e ∈ ball (0 : E) r
    · rw [indicator_of_mem he, indicator_of_mem (by simpa [dist_eq_norm] using he)]
    · rw [indicator_of_notMem he, indicator_of_notMem (by simpa [dist_eq_norm] using he)]
  rw [ballAverage_eq_smul_integral_indicator, setAverage_eq,
    ← integral_indicator measurableSet_ball]
  congr 1
  rw [integral_congr_ae (Filter.Eventually.of_forall hset), integral_add_left_eq_self]

/-- The ball average commutes with translation. -/
theorem ballAverage_comp_add (e x : E) :
    ballAverage mu r (fun y => f (y + e)) x = ballAverage mu r f (x + e) := by
  rw [ballAverage_eq_setAverage_ball_zero, ballAverage_eq_setAverage_ball_zero]
  exact setAverage_congr_fun measurableSet_ball
    (Filter.Eventually.of_forall fun y _ => by rw [add_right_comm])

end Translation

section Homothety

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {mu : Measure E} [mu.IsAddHaarMeasure]

/-- The ball average commutes with the homothety `y ↦ c + t • y`, `t ≠ 0`, which maps the ball of
radius `r` about `x` onto the ball of radius `‖t‖ * r` about `c + t • x`. -/
theorem ballAverage_comp_add_smul (f : E → F) (c : E) {t : ℝ} (ht : t ≠ 0) (r : ℝ) (x : E) :
    ballAverage mu r (fun y ↦ f (c + t • y)) x = ballAverage mu (‖t‖ * r) f (c + t • x) := by
  -- Dilate by `t`, which rescales `mu` by a constant, then translate by `c`, which preserves it.
  have htr := setAverage_comp_preimage_of_map_eq_smul
    (e := MeasurableEquiv.addLeft c) (a := 1) (by simpa using map_add_left_eq_self mu c)
    one_ne_zero ENNReal.one_ne_top f (ball (c + t • x) (‖t‖ * r))
  have hdil := setAverage_comp_preimage_of_map_eq_smul
    (e := MeasurableEquiv.smul₀ t ht) (Measure.map_addHaar_smul mu ht) (by simp [ht])
    ENNReal.ofReal_ne_top (fun y ↦ f (c + y)) (ball (t • x) (‖t‖ * r))
  simp only [MeasurableEquiv.coe_addLeft, preimage_add_left_ball, neg_add_cancel_left] at htr
  simp only [MeasurableEquiv.coe_smul₀, preimage_smul_ball_smul_norm x (norm_pos_iff.2 ht) r]
    at hdil
  rw [ballAverage_apply, ballAverage_apply, hdil, htr]

end Homothety

section Estimates

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E} [mu.IsAddHaarMeasure]
  {f : E → F} {p : ℝ≥0∞} {r : ℝ}

/-- The analytic core shared by the two `Lᵖ` estimates below: after Hölder's inequality in the
translation variable and Tonelli's theorem, an integral of averages over the ball of radius `r`
becomes an average, over the translations of size less than `r`, of integrals. -/
private theorem lintegral_enorm_setAverage_rpow_le {q : ℝ} (hq : 1 ≤ q) {G : E → E → F}
    (hG : StronglyMeasurable (Function.uncurry G)) (hr : 0 < r) :
    ∫⁻ x, ‖⨍ e in ball (0 : E) r, G x e ∂mu‖ₑ ^ q ∂mu ≤
      (mu (ball (0 : E) r))⁻¹ * ∫⁻ e in ball (0 : E) r, ∫⁻ x, ‖G x e‖ₑ ^ q ∂mu ∂mu := by
  have hV0 : mu (ball (0 : E) r) ≠ 0 := (measure_ball_pos mu 0 hr).ne'
  have hjoint : Measurable fun z : E × E => ‖G z.1 z.2‖ₑ ^ q :=
    ENNReal.continuous_rpow_const.measurable.comp hG.eNorm
  calc ∫⁻ x, ‖⨍ e in ball (0 : E) r, G x e ∂mu‖ₑ ^ q ∂mu
      ≤ ∫⁻ x, (mu (ball (0 : E) r))⁻¹ * ∫⁻ e in ball (0 : E) r, ‖G x e‖ₑ ^ q ∂mu ∂mu :=
        lintegral_mono fun x => enorm_setAverage_rpow_le hq
    _ = (mu (ball (0 : E) r))⁻¹ *
          ∫⁻ x, ∫⁻ e in ball (0 : E) r, ‖G x e‖ₑ ^ q ∂mu ∂mu :=
        lintegral_const_mul' _ _ (by finiteness)
    _ = (mu (ball (0 : E) r))⁻¹ *
          ∫⁻ e in ball (0 : E) r, ∫⁻ x, ‖G x e‖ₑ ^ q ∂mu ∂mu := by
        rw [lintegral_lintegral_swap hjoint.aemeasurable]

variable [BorelSpace E]

/-- The ball average of a strongly measurable function is strongly measurable: recentred at the
origin it is a constant multiple of an integral in the translation variable. -/
theorem stronglyMeasurable_ballAverage (hf : StronglyMeasurable f) :
    StronglyMeasurable (ballAverage mu r f) := by
  have : IsFiniteMeasure (mu.restrict (ball (0 : E) r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have heq : ballAverage mu r f =
      fun x => (mu.real (ball (0 : E) r))⁻¹ • ∫ e in ball (0 : E) r, f (x + e) ∂mu :=
    funext fun x => by rw [ballAverage_eq_setAverage_ball_zero, setAverage_eq]
  have hj : StronglyMeasurable fun z : E × E => f (z.1 + z.2) :=
    hf.comp_measurable (measurable_fst.add measurable_snd)
  rw [heq]
  exact (StronglyMeasurable.integral_prod_right' hj).const_smul _

omit [ProperSpace E] in
/-- The `L^∞` bound on the ball average: it is controlled by the `Lᵖ` seminorm of `f`, at the
cost of the scale-dependent volume factor `μ (ball 0 r) ^ (-1/p)`. No measurability hypothesis
on `f` is needed. -/
theorem enorm_ballAverage_le (hp : 1 ≤ p) (x : E) :
    ‖ballAverage mu r f x‖ₑ ≤ mu (ball (0 : E) r) ^ (-(p.toReal)⁻¹) * eLpNorm f p mu := by
  have hball : mu (ball x r) = mu (ball (0 : E) r) := Measure.addHaar_ball_center mu x r
  rw [ballAverage_apply, ← hball]
  refine (enorm_setAverage_le hp).trans ?_
  exact mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- The increment of the ball average is the ball average of the increment. -/
theorem ballAverage_sub_ballAverage (hp : 1 ≤ p) (hf : MemLp f p mu) (e x : E) :
    ballAverage mu r f (x + e) - ballAverage mu r f x =
      ballAverage mu r (fun y => f (y + e) - f y) x := by
  have : IsFiniteMeasure (mu.restrict (ball x r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hshift : MemLp (fun y => f (y + e)) p mu :=
    hf.comp_measurePreserving (measurePreserving_add_right mu e)
  rw [← ballAverage_comp_add, ← ballAverage_sub ((hshift.restrict _).integrable hp)
    ((hf.restrict _).integrable hp)]
  rfl

/-- **The equicontinuity estimate**: the ball average moves by at most the `Lᵖ` modulus of
continuity of `f` itself, up to the scale-dependent volume factor
`μ (ball 0 r) ^ (-1/p)`. Thus, at each fixed positive `r`, a family whose translates move
uniformly little in `Lᵖ` has uniformly equicontinuous ball averages. -/
theorem enorm_ballAverage_add_sub_ballAverage_le (hp : 1 ≤ p) (hf : MemLp f p mu) (e x : E) :
    ‖ballAverage mu r f (x + e) - ballAverage mu r f x‖ₑ ≤
      mu (ball (0 : E) r) ^ (-(p.toReal)⁻¹) * eLpNorm (fun y => f (y + e) - f y) p mu := by
  rw [ballAverage_sub_ballAverage hp hf]
  exact enorm_ballAverage_le hp x

/-- The ball averages of a family of `Lᵖ` functions whose translation
increments are uniformly small in `Lᵖ` form a uniformly equicontinuous family. For `r ≤ 0` the
balls are empty and every ball average is zero. -/
theorem uniformEquicontinuous_ballAverage {ι : Type*} {u : ι → E → F}
    (hp : 1 ≤ p) (hu : ∀ i, MemLp (u i) p mu)
    (htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ i, ∀ h : E, ‖h‖ < δ →
      eLpNorm (fun x => u i (x + h) - u i x) p mu ≤ ε) :
    UniformEquicontinuous fun i => ballAverage mu r (u i) := by
  rcases le_or_gt r 0 with hr | hr
  · simp only [ballAverage_eq_zero_of_nonpos hr]
    rw [Metric.uniformEquicontinuous_iff]
    exact fun c hc => ⟨1, one_pos, fun x y _ _ => by simpa using hc⟩
  set V : ℝ≥0∞ := mu (ball (0 : E) r)
  have hV0 : V ≠ 0 := (measure_ball_pos mu 0 hr).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have hVinv : V ^ (p.toReal)⁻¹ ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVt).ne'
  have hVinvt : V ^ (p.toReal)⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hV0 hVt
  have hcancel : ∀ c : ℝ≥0∞, V ^ (-(p.toReal)⁻¹) * (c * V ^ (p.toReal)⁻¹) = c := fun c => by
    rw [ENNReal.rpow_neg, mul_comm c, ← mul_assoc, ENNReal.inv_mul_cancel hVinv hVinvt, one_mul]
  rw [Metric.uniformEquicontinuous_iff]
  intro c hc
  obtain ⟨δ, hδ, hδS⟩ := htrans (ENNReal.ofReal (c / 2) * V ^ (p.toReal)⁻¹)
    (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith)).ne' hVinv)
  refine ⟨δ, hδ, fun x y hxy i => ?_⟩
  have hyx : ‖y - x‖ < δ := by rwa [← dist_eq_norm, dist_comm]
  have hbound := enorm_ballAverage_add_sub_ballAverage_le (mu := mu) (r := r) hp (hu i) (y - x) x
  rw [add_sub_cancel] at hbound
  have hb2 := hbound.trans (mul_le_mul' (le_refl (V ^ (-(p.toReal)⁻¹))) (hδS i _ hyx))
  rw [hcancel] at hb2
  have hb3 : ‖ballAverage mu r (u i) y - ballAverage mu r (u i) x‖ ≤ c / 2 := by
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hb2
  rw [dist_eq_norm, ← norm_neg, neg_sub]
  linarith

/-- The ball average of an `Lᵖ` function is continuous. For `r ≤ 0` the balls are empty and the
ball average is zero. -/
theorem continuous_ballAverage (hp : 1 ≤ p) (hp' : p ≠ ∞) (hf : MemLp f p mu) :
    Continuous (ballAverage mu r f) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ballAverage_eq_zero_of_nonpos hr]
    exact continuous_const
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
  have hsub : Filter.Tendsto (fun y : E => y - x) (nhds x) (nhds 0) := by
    simpa only [sub_self] using (continuous_sub_right x).tendsto x
  have htrans := (hf.tendsto_eLpNorm_comp_add_sub hp').comp hsub
  have hfactor : mu (ball (0 : E) r) ^ (-(p.toReal)⁻¹) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos mu 0 hr).ne' measure_ball_lt_top.ne
  have hupper_zero : Filter.Tendsto
      (fun y => mu (ball (0 : E) r) ^ (-(p.toReal)⁻¹) *
        eLpNorm (fun z => f (z + (y - x)) - f z) p mu) (nhds x) (nhds 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ENNReal.Tendsto.const_mul htrans (Or.inr hfactor)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_zero
    (fun _ => bot_le) fun y => ?_
  rw [eDist_eq_eNorm_sub]
  have hbound := enorm_ballAverage_add_sub_ballAverage_le (r := r) hp hf (y - x) x
  rwa [add_sub_cancel] at hbound

/-- A ball average is continuous at `x` as soon as `f` is integrable on a closed ball about `x`
of larger radius: near `x` the averages only read `f` on that ball. -/
theorem continuousAt_ballAverage_of_integrableOn {R : ℝ} (hrR : r < R) {x : E}
    (hf : IntegrableOn f (closedBall x R) mu) : ContinuousAt (ballAverage mu r f) x := by
  have hg : MemLp ((closedBall x R).indicator f) 1 mu :=
    memLp_one_iff_integrable.2 (hf.integrable_indicator measurableSet_closedBall)
  refine (continuous_ballAverage (r := r) le_rfl ENNReal.one_ne_top hg).continuousAt.congr ?_
  filter_upwards [ball_mem_nhds x (sub_pos.2 hrR)] with y hy
  simp only [ballAverage_apply]
  refine setAverage_congr_fun measurableSet_ball (.of_forall fun z hz => indicator_of_mem ?_ f)
  refine closedBall_subset_closedBall' ?_ (ball_subset_closedBall hz)
  rw [mem_ball] at hy
  linarith

/-- **The ball average is an `Lᵖ` contraction**, for `1 ≤ p < ∞` (for `r ≤ 0` it is zero).
This is Minkowski's integral inequality for the normalized indicator of a ball; it is the reason
the smoothing operator does not have to be undone quantitatively. -/
theorem eLpNorm_ballAverage_le (hp : 1 ≤ p) (hp' : p ≠ ∞) (hf : AEStronglyMeasurable f mu)
    : eLpNorm (ballAverage mu r f) p mu ≤ eLpNorm f p mu := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ballAverage_eq_zero_of_nonpos hr, eLpNorm_zero]
    exact zero_le
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hV0 : mu (ball (0 : E) r) ≠ 0 := (measure_ball_pos mu 0 hr).ne'
  have hVt : mu (ball (0 : E) r) ≠ ∞ := measure_ball_lt_top.ne
  rw [ballAverage_congr_ae hf.ae_eq_mk, eLpNorm_congr_ae hf.ae_eq_mk]
  set g := hf.mk f
  have hgm : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hcore := lintegral_enorm_setAverage_rpow_le (mu := mu) (q := p.toReal) hq
    (G := fun x e => g (x + e)) (hgm.comp_measurable (measurable_fst.add measurable_snd)) hr
  simp only [← ballAverage_eq_setAverage_ball_zero] at hcore
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'
      (stronglyMeasurable_ballAverage hgm).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hgm.aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow (hcore.trans_eq ?_) (by positivity)
  have hslice : ∀ e : E, ∫⁻ x, ‖g (x + e)‖ₑ ^ p.toReal ∂mu = ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂mu :=
    fun e => lintegral_add_right_eq_self (fun y => ‖g y‖ₑ ^ p.toReal) e
  rw [setLIntegral_congr_fun measurableSet_ball fun e _ => hslice e, setLIntegral_const,
    ← mul_assoc, mul_comm (mu (ball (0 : E) r))⁻¹, mul_assoc, ENNReal.inv_mul_cancel hV0 hVt,
    mul_one]

/-- Taking the ball average preserves membership in `Lᵖ`. -/
theorem memLp_ballAverage (hf : MemLp f p mu) (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    MemLp (ballAverage mu r f) p mu :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
    (lt_of_le_of_lt (eLpNorm_ballAverage_le hp hp' hf.aestronglyMeasurable) hf.eLpNorm_lt_top)

/-- Taking the ball average preserves integrability: the case `p = 1` of
`TauCeti.memLp_ballAverage`. -/
theorem integrable_ballAverage (hf : Integrable f mu) : Integrable (ballAverage mu r f) mu :=
  memLp_one_iff_integrable.1
    (memLp_ballAverage (memLp_one_iff_integrable.2 hf) le_rfl ENNReal.one_ne_top)

/-- **Ball averages of an `Lᵖ` function vanish at infinity**, for `1 ≤ p < ∞`: at every fixed
scale, `A_r f x → 0` as `x` leaves every compact set. The `p`-th power of `‖A_r f x‖` is at most
`μ (ball 0 r)⁻¹` times the mass of `‖f‖ ^ p` on `ball x r`, and that mass tends to zero because
the finite measure with density `‖f‖ ^ p` is tight. -/
theorem tendsto_ballAverage_cocompact (hf : MemLp f p mu) (hp : 1 ≤ p) (hp' : p ≠ ∞) (r : ℝ) :
    Filter.Tendsto (ballAverage mu r f) (Filter.cocompact E) (nhds 0) := by
  rcases le_or_gt r 0 with hr | hr
  · have h0 : ballAverage mu r f = 0 :=
      funext fun x => by simp [ballAverage_apply, ball_eq_empty.2 hr]
    rw [h0]
    exact tendsto_const_nhds
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  -- The finite measure `ν` with density `‖f‖ ^ p` gives vanishing mass to far balls.
  set ν := mu.withDensity fun y => ‖f y‖ₑ ^ p.toReal
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (zero_lt_one.trans_le hp).ne' hp'
      hf.eLpNorm_lt_top).ne
  have hν : Filter.Tendsto (fun x => ν (closedBall x r)) (Filter.cocompact E) (nhds 0) := by
    have htight := isTightMeasureSet_singleton (μ := ν)
    rw [IsTightMeasureSet, iSup_singleton] at htight
    exact htight.comp (cobounded_eq_cocompact (α := E) ▸ tendsto_closedBall_cobounded_smallSets r)
  -- Hölder: `‖A_r f x‖ ^ p ≤ μ (ball 0 r)⁻¹ ν (ball x r)`.
  have hbound : ∀ x, ‖ballAverage mu r f x‖ₑ ^ p.toReal ≤
      (mu (ball (0 : E) r))⁻¹ * ν (closedBall x r) := fun x => by
    rw [ballAverage_apply, ← Measure.addHaar_ball_center mu x r]
    refine (enorm_setAverage_rpow_le hq).trans (mul_le_mul' le_rfl ?_)
    rw [withDensity_apply _ measurableSet_closedBall]
    exact lintegral_mono_set ball_subset_closedBall
  have hpow : Filter.Tendsto (fun x => ‖ballAverage mu r f x‖ₑ ^ p.toReal)
      (Filter.cocompact E) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le)
      hbound
    simpa using ENNReal.Tendsto.const_mul hν
      (Or.inr (ENNReal.inv_ne_top.2 (measure_ball_pos mu 0 hr).ne'))
  have hroot := (ENNReal.continuous_rpow_const (y := p.toReal⁻¹)).tendsto 0 |>.comp hpow
  rw [ENNReal.zero_rpow_of_pos (inv_pos.2 hq0)] at hroot
  refine tendsto_iff_edist_tendsto_0.2 (hroot.congr fun x => ?_)
  rw [Function.comp_apply, ← ENNReal.rpow_mul, mul_inv_cancel₀ hq0.ne', ENNReal.rpow_one,
    edist_zero_right]

omit [ProperSpace E] in
/-- **Averages of an `Lᵖ` function over large balls tend to zero**, for `1 ≤ p < ∞`: at every
fixed centre, `A_r f x → 0` as `r → ∞`. -/
theorem tendsto_ballAverage_atTop [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hf : MemLp f p mu) (hp : 1 ≤ p) (hp' : p ≠ ∞) (x : E) :
    Filter.Tendsto (fun r => ballAverage mu r f x) Filter.atTop (nhds 0) := by
  have hq : 0 < p.toReal⁻¹ :=
    inv_pos.2 (ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp')
  have hpow := (ENNReal.continuous_rpow_const (y := -p.toReal⁻¹)).tendsto ∞ |>.comp
    (MeasureTheory.Measure.tendsto_addHaar_ball_atTop mu (0 : E))
  rw [ENNReal.top_rpow_of_neg (neg_lt_zero.2 hq)] at hpow
  have hlim := ENNReal.Tendsto.mul_const hpow (Or.inr hf.eLpNorm_ne_top)
  rw [zero_mul] at hlim
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun _ => bot_le) fun r => ?_)
  rw [edist_zero_right]
  exact enorm_ballAverage_le hp x

omit [ProperSpace E] in
/-- Recentred at the origin, the increment of a ball average is an integral of the translates of
`f` against the difference of the indicators of two balls, whose modulus is the indicator of their
symmetric difference. -/
private theorem enorm_ballAverage_add_sub_ballAverage_le_lintegral_indicator
    (hf : Integrable f mu) (h x : E) :
    ‖ballAverage mu r f (x + h) - ballAverage mu r f x‖ₑ ≤ (mu (ball (0 : E) r))⁻¹ *
      ∫⁻ e, (ball h r ∆ ball (0 : E) r).indicator (fun e ↦ ‖f (e + x)‖ₑ) e ∂mu := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ballAverage_eq_zero_of_nonpos hr]
  set V := mu (ball (0 : E) r)
  have hV0 : V ≠ 0 := (measure_ball_pos mu 0 hr).ne'
  have hfx : Integrable (fun e ↦ f (e + x)) mu :=
    (measurePreserving_add_right mu x).integrable_comp_of_integrable hf
  have hball (y : E) : mu.real (ball y r) = V.toReal := by
    rw [measureReal_def, Measure.addHaar_ball_center]
  -- The integral over a ball about `x + c` is the integral of the translate over the ball
  -- about `c`.
  have hslice (c : E) : ∫ y in ball (x + c) r, f y ∂mu =
      ∫ e, (ball c r).indicator (fun e ↦ f (e + x)) e ∂mu := by
    rw [integral_indicator measurableSet_ball, setIntegral_ball_comp_add_right, add_comm]
  have heq : ballAverage mu r f (x + h) - ballAverage mu r f x =
      V.toReal⁻¹ • ∫ e, ((ball h r).indicator (fun e ↦ f (e + x)) e -
        (ball (0 : E) r).indicator (fun e ↦ f (e + x)) e) ∂mu := by
    rw [integral_sub (hfx.indicator measurableSet_ball) (hfx.indicator measurableSet_ball),
      ← hslice, ← hslice, add_zero, smul_sub]
    simp only [ballAverage_apply, setAverage_eq, hball]
  have hV : ‖V.toReal⁻¹‖ₑ = V⁻¹ := by
    simpa using Real.eNorm_toReal (ENNReal.inv_ne_top.2 hV0)
  rw [heq, eNorm_smul, hV]
  refine mul_le_mul' le_rfl ((eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono fun e ↦ ?_))
  by_cases h1 : e ∈ ball h r <;> by_cases h2 : e ∈ ball (0 : E) r <;>
    simp [h1, h2, Set.mem_symmDiff]

/-- **The `L¹` translation modulus of a ball average**: for an integrable `f`,

`∫ ‖A_r f (x + h) - A_r f x‖ ≤ (μ (B(h, r) ∆ B(0, r)) / μ (B(0, r))) ∫ ‖f‖`.

Unlike `TauCeti.enorm_ballAverage_add_sub_ballAverage_le`, the modulus does not involve the
translation increments of `f`: it only depends on how much the ball of radius `r` moves, so it is
uniform over every family bounded in `L¹`. -/
theorem lintegral_enorm_ballAverage_add_sub_ballAverage_le (hf : Integrable f mu) (h : E) :
    ∫⁻ x, ‖ballAverage mu r f (x + h) - ballAverage mu r f x‖ₑ ∂mu ≤
      mu (ball h r ∆ ball (0 : E) r) / mu (ball (0 : E) r) * ∫⁻ x, ‖f x‖ₑ ∂mu := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ballAverage_eq_zero_of_nonpos hr]
  have hpt (x : E) := enorm_ballAverage_add_sub_ballAverage_le_lintegral_indicator (r := r) hf h x
  set V := mu (ball (0 : E) r)
  set D := ball h r ∆ ball (0 : E) r
  have hD : MeasurableSet D := measurableSet_ball.symmDiff measurableSet_ball
  have hV0 : V ≠ 0 := (measure_ball_pos mu 0 hr).ne'
  -- Integrating in `x` and exchanging the integrations, each slice is a translate of `‖f‖`.
  have hjoint : AEMeasurable (Function.uncurry fun x e ↦ D.indicator (fun e ↦ ‖f (e + x)‖ₑ) e)
      (mu.prod mu) := by
    have hm : AEMeasurable (fun p : E × E ↦ ‖f (p.2 + p.1)‖ₑ) (mu.prod mu) :=
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_add_swap (μ := mu) (ν := mu))).eNorm
    refine (hm.indicator (MeasurableSet.univ.prod hD)).congr (.of_forall fun p ↦ ?_)
    by_cases hp : p.2 ∈ D <;> simp [hp, Set.indicator, Function.uncurry]
  calc ∫⁻ x, ‖ballAverage mu r f (x + h) - ballAverage mu r f x‖ₑ ∂mu
      ≤ ∫⁻ x, V⁻¹ * ∫⁻ e, D.indicator (fun e ↦ ‖f (e + x)‖ₑ) e ∂mu ∂mu := lintegral_mono hpt
    _ = V⁻¹ * ∫⁻ e, ∫⁻ x, D.indicator (fun e ↦ ‖f (e + x)‖ₑ) e ∂mu ∂mu := by
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hV0), lintegral_lintegral_swap hjoint]
    _ = V⁻¹ * ∫⁻ e, D.indicator (fun _ ↦ ∫⁻ x, ‖f x‖ₑ ∂mu) e ∂mu := by
      congr 1
      refine lintegral_congr fun e ↦ ?_
      by_cases he : e ∈ D
      · simp only [indicator_of_mem he]
        exact lintegral_add_left_eq_self (fun x ↦ ‖f x‖ₑ) e
      · simp [indicator_of_notMem he]
    _ = mu D / V * ∫⁻ x, ‖f x‖ₑ ∂mu := by
      rw [lintegral_indicator hD, setLIntegral_const, div_eq_mul_inv]
      ring

/-- **Ball averages against a Lipschitz weight.** For an integrable real function `g` and a
bounded `L`-Lipschitz `ψ`, pairing `ψ` with the ball average of `g` at scale `r`
differs from pairing it with `g` by at most `L r ∫ |g|`. -/
theorem abs_integral_mul_ballAverage_sub_integral_mul_le {ψ g : E → ℝ} {L : ℝ≥0} {C : ℝ}
    (hψ : LipschitzWith L ψ) (hC : ∀ x, ‖ψ x‖ ≤ C) (hg : Integrable g mu) (hr : 0 < r) :
    |∫ x, ψ x * ballAverage mu r g x ∂mu - ∫ x, ψ x * g x ∂mu| ≤ L * r * ∫ x, |g x| ∂mu := by
  -- Fubini: pairing `ψ` with the ball average averages the pairings of `g` with the translates
  -- `ψ (· - e)`, `e ∈ B`, each within `L r ∫ |g|` of the pairing of `ψ` with `g`.
  set B := ball (0 : E) r
  have : IsFiniteMeasure (mu.restrict B) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hG : Integrable (fun p : E × E ↦ ψ p.1 * g (p.1 + p.2)) (mu.prod (mu.restrict B)) :=
    ((integrable_vadd_prod hg).bdd_mul (hψ.continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun p ↦ hC p.1)).congr (ae_of_all _ fun p ↦ by simp [add_comm])
  have hB0 : mu.real B ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos mu 0 hr).ne' measure_ball_lt_top.ne).ne'
  have hψg (e : E) : Integrable (fun y ↦ ψ (y - e) * g y) mu :=
    hg.bdd_mul ((hψ.continuous.comp (continuous_sub_right e)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ hC (y - e))
  have hslice (e : E) : ∫ x, ψ x * g (x + e) ∂mu = ∫ y, ψ (y - e) * g y ∂mu := by
    simpa using integral_add_right_eq_self (fun y ↦ ψ (y - e) * g y) e
  have hpair : ∫ x, ψ x * ballAverage mu r g x ∂mu =
      (mu.real B)⁻¹ * ∫ e in B, ∫ y, ψ (y - e) * g y ∂mu ∂mu := by
    have hx (x : E) : ψ x * ballAverage mu r g x =
        (mu.real B)⁻¹ * ∫ e in B, ψ x * g (x + e) ∂mu := by
      rw [ballAverage_eq_setAverage_ball_zero, setAverage_eq, smul_eq_mul, integral_const_mul]
      ring
    rw [integral_congr_ae (ae_of_all _ hx), integral_const_mul,
      integral_integral_swap (f := fun x e ↦ ψ x * g (x + e)) hG]
    simp_rw [hslice]
  have hint : Integrable (fun e ↦ ∫ y, ψ (y - e) * g y ∂mu) (mu.restrict B) := by
    simpa only [hslice] using hG.integral_prod_right
  have hψg0 : Integrable (fun y ↦ ψ y * g y) mu := by simpa using hψg 0
  -- Each translate moves the pairing by at most `L r ∫ |g|`.
  have hshift (e : E) (he : e ∈ B) :
      ‖∫ y, ψ (y - e) * g y ∂mu - ∫ x, ψ x * g x ∂mu‖ ≤ L * r * ∫ x, |g x| ∂mu := by
    rw [← integral_sub (hψg e) hψg0, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hg.abs.const_mul _) (ae_of_all _ fun y ↦ ?_)
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have := hψ.dist_le_mul (y - e) y
    rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel_left, norm_neg] at this
    rw [mem_ball_zero_iff] at he
    exact (Real.norm_eq_abs _ ▸ this).trans (by gcongr)
  have hconst : ∫ x, ψ x * g x ∂mu =
      (mu.real B)⁻¹ * ∫ _ in B, (∫ x, ψ x * g x ∂mu) ∂mu := by
    rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hB0, one_mul]
  calc |∫ x, ψ x * ballAverage mu r g x ∂mu - ∫ x, ψ x * g x ∂mu|
      = (mu.real B)⁻¹ * ‖∫ e in B, (∫ y, ψ (y - e) * g y ∂mu - ∫ x, ψ x * g x ∂mu) ∂mu‖ := by
        conv_lhs => rw [hpair, hconst, ← mul_sub, ← integral_sub hint (integrable_const _),
          abs_mul, abs_of_nonneg (inv_nonneg.2 measureReal_nonneg), ← Real.norm_eq_abs]
    _ ≤ (mu.real B)⁻¹ * (L * r * (∫ x, |g x| ∂mu) * mu.real B) := by
        gcongr
        exact norm_setIntegral_le_of_norm_le_const measure_ball_lt_top hshift
    _ = L * r * ∫ x, |g x| ∂mu := by field_simp

variable [CompleteSpace F]

/-- Writing the deviation of `f` from its ball average as an average of increments. -/
theorem ballAverage_sub_self (hp : 1 ≤ p) (hf : MemLp f p mu) (hr : 0 < r) (x : E) :
    ballAverage mu r f x - f x = ⨍ e in ball (0 : E) r, (f (x + e) - f x) ∂mu := by
  have : IsFiniteMeasure (mu.restrict (ball (0 : E) r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hshift : MemLp (fun e => f (x + e)) p mu :=
    hf.comp_measurePreserving (measurePreserving_add_left mu x)
  rw [ballAverage_eq_setAverage_ball_zero,
    setAverage_fun_sub ((hshift.restrict _).integrable hp)
      (integrableOn_const measure_ball_lt_top.ne),
    setAverage_const (measure_ball_pos mu 0 hr).ne' measure_ball_lt_top.ne]

/-- The `Lᵖ` approximation estimate for a strongly measurable representative. -/
private theorem eLpNorm_ballAverage_sub_le_of_stronglyMeasurable (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hfm : StronglyMeasurable f) (hf : MemLp f p mu) (hr : 0 < r) {C : ℝ≥0∞}
    (hC : ∀ e ∈ ball (0 : E) r, eLpNorm (fun y => f (y + e) - f y) p mu ≤ C) :
    eLpNorm (fun x => ballAverage mu r f x - f x) p mu ≤ C := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hq0 : (0 : ℝ) < p.toReal := one_pos.trans_le hq
  have hV0 : mu (ball (0 : E) r) ≠ 0 := (measure_ball_pos mu 0 hr).ne'
  have hVt : mu (ball (0 : E) r) ≠ ∞ := measure_ball_lt_top.ne
  have hcore := lintegral_enorm_setAverage_rpow_le (mu := mu) (q := p.toReal) hq
    (G := fun x e => f (x + e) - f x)
    ((hfm.comp_measurable (measurable_fst.add measurable_snd)).sub
      (hfm.comp_measurable measurable_fst)) hr
  simp only [← ballAverage_sub_self hp hf hr] at hcore
  -- Each slice of the exchanged integral is a translation increment of `f`.
  have hinner : ∀ e ∈ ball (0 : E) r,
      ∫⁻ x, ‖f (x + e) - f x‖ₑ ^ p.toReal ∂mu ≤ C ^ p.toReal := by
    intro e he
    have h := ENNReal.rpow_le_rpow (hC e he) hq0.le
    have hsm : StronglyMeasurable fun y => f (y + e) - f y :=
      (hfm.comp_measurable (measurable_id.add_const e)).sub hfm
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hsm.aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h
  have hmain : ∫⁻ x, ‖ballAverage mu r f x - f x‖ₑ ^ p.toReal ∂mu ≤ C ^ p.toReal := by
    refine hcore.trans ?_
    calc (mu (ball (0 : E) r))⁻¹ *
            ∫⁻ e in ball (0 : E) r, ∫⁻ x, ‖f (x + e) - f x‖ₑ ^ p.toReal ∂mu ∂mu
        ≤ (mu (ball (0 : E) r))⁻¹ * ∫⁻ _e in ball (0 : E) r, C ^ p.toReal ∂mu :=
          mul_le_mul' le_rfl
            (lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono hinner))
      _ = C ^ p.toReal := by
          rw [setLIntegral_const, ← mul_assoc, mul_comm (mu (ball (0 : E) r))⁻¹,
            mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, mul_one]
  have hsub : StronglyMeasurable fun x => ballAverage mu r f x - f x :=
    (stronglyMeasurable_ballAverage hfm).sub hfm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hsub.aestronglyMeasurable]
  calc (∫⁻ x, ‖ballAverage mu r f x - f x‖ₑ ^ p.toReal ∂mu) ^ (1 / p.toReal)
      ≤ (C ^ p.toReal) ^ (1 / p.toReal) := ENNReal.rpow_le_rpow hmain (by positivity)
    _ = C := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- **The `Lᵖ` approximation estimate**: `f` is close to its ball average at scale `r` by no more
than the largest `Lᵖ` translation increment of `f` over translations of size less than `r`. This
is the half of the Fréchet--Kolmogorov criterion that pays for the smoothing: a family whose
translates move uniformly little in `Lᵖ` is uniformly close to the family of its ball
averages. -/
theorem eLpNorm_ballAverage_sub_le (hp : 1 ≤ p) (hp' : p ≠ ∞) (hf : MemLp f p mu) (hr : 0 < r)
    {C : ℝ≥0∞} (hC : ∀ e ∈ ball (0 : E) r, eLpNorm (fun y => f (y + e) - f y) p mu ≤ C) :
    eLpNorm (fun x => ballAverage mu r f x - f x) p mu ≤ C := by
  have hff' : f =ᵐ[mu] hf.aestronglyMeasurable.mk f := hf.aestronglyMeasurable.ae_eq_mk
  have hC' : ∀ e ∈ ball (0 : E) r, eLpNorm (fun y => hf.aestronglyMeasurable.mk f (y + e) -
      hf.aestronglyMeasurable.mk f y) p mu ≤ C := by
    intro e he
    have hae : (fun y => f (y + e) - f y) =ᵐ[mu]
        fun y => hf.aestronglyMeasurable.mk f (y + e) - hf.aestronglyMeasurable.mk f y :=
      Filter.EventuallyEq.sub
        ((measurePreserving_add_right mu e).quasiMeasurePreserving.ae_eq_comp hff') hff'
    rw [← eLpNorm_congr_ae hae]
    exact hC e he
  have hball : ballAverage mu r f = ballAverage mu r (hf.aestronglyMeasurable.mk f) :=
    ballAverage_congr_ae hff'
  have hgoal : (fun x => ballAverage mu r f x - f x) =ᵐ[mu]
      fun x => ballAverage mu r (hf.aestronglyMeasurable.mk f) x -
        hf.aestronglyMeasurable.mk f x := hff'.mono fun x hx => by simp only [hball, hx]
  rw [eLpNorm_congr_ae hgoal]
  exact eLpNorm_ballAverage_sub_le_of_stronglyMeasurable hp hp'
    hf.aestronglyMeasurable.stronglyMeasurable_mk (hf.ae_eq hff') hr hC'

end Estimates

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  {mu : Measure E} [mu.IsAddHaarMeasure]

/-- The ball average of an integrable function is continuous. -/
theorem continuous_ballAverage_of_integrable {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hf : Integrable f mu) (r : ℝ) :
    Continuous (ballAverage mu r f) :=
  continuous_ballAverage le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.2 hf)

/-- **The ball average is symmetric.** For integrable real functions `f` and `g`,
`∫ g · A_r f = ∫ f · A_r g`: both sides integrate `g x f y` over the pairs at distance less than
`r`, and all balls of radius `r` have the same measure. -/
theorem integral_mul_ballAverage_comm {f g : E → ℝ} (hf : Integrable f mu) (hg : Integrable g mu)
    (r : ℝ) :
    ∫ x, g x * ballAverage mu r f x ∂mu = ∫ x, f x * ballAverage mu r g x ∂mu := by
  have hm : MeasurableSet {p : E × E | dist p.2 p.1 < r} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hF : Integrable (Function.uncurry fun x y ↦ g x * (ball x r).indicator f y)
      (mu.prod mu) := by
    refine ((hg.mul_prod hf).indicator hm).congr (Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
    by_cases hp : dist y x < r <;> simp [Set.indicator, mem_ball, hp]
  have hswap : ∫ x, ∫ y, g x * (ball x r).indicator f y ∂mu ∂mu =
      ∫ y, ∫ x, f y * (ball y r).indicator g x ∂mu ∂mu := by
    rw [integral_integral_swap hF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ integral_congr_ae
      (Filter.Eventually.of_forall fun x ↦ ?_))
    by_cases hxy : dist x y < r <;> simp [Set.indicator, mem_ball, dist_comm y x, hxy, mul_comm]
  have hpull (u v : E → ℝ) : ∫ x, v x * ballAverage mu r u x ∂mu =
      (mu.real (ball (0 : E) r))⁻¹ * ∫ x, ∫ y, v x * (ball x r).indicator u y ∂mu ∂mu := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ballAverage_eq_smul_integral_indicator, smul_eq_mul, integral_const_mul]
    ring
  rw [hpull, hpull, hswap]

end Kernel

end TauCeti
