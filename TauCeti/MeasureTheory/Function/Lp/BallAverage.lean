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
-- `Mathlib.MeasureTheory.Integral.Prod` is imported privately: measurability of an integral in a
-- parameter, and Fubini's theorem, appear only inside the proofs of
-- `TauCeti.stronglyMeasurable_ballAverage` and `TauCeti.integral_smul_ballAverage`.
import Mathlib.MeasureTheory.Integral.Prod
-- Continuity of the measure of preimages under continuously varying maps is used only inside the
-- proof of `TauCeti.tendsto_measure_ball_neg_symmDiff_ball`.
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
-- The average of a Lipschitz function over a small ball is used only inside the proof of
-- `TauCeti.integral_mul_sub_ballAverage_le_of_lipschitzWith`.
import TauCeti.MeasureTheory.Integral.Average.Lipschitz
-- Tightness of finite measures and the escape of balls to infinity are used only inside the
-- proof of `TauCeti.tendsto_ballAverage_cocompact`.
import Mathlib.MeasureTheory.Measure.Tight
import TauCeti.Topology.MetricSpace.Bounded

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
* `TauCeti.enorm_ballAverage_add_sub_ballAverage_le`: the equicontinuity estimate, with modulus
  the `Lᵖ` modulus of continuity of `f` itself.
* `TauCeti.uniformEquicontinuous_ballAverage`: equicontinuity of the ball averages of a family.
* `TauCeti.continuous_ballAverage`, `TauCeti.memLp_ballAverage`: a ball average is
  continuous and remains in `Lᵖ`.
* `TauCeti.tendsto_ballAverage_cocompact`: at every fixed scale the ball average of an `Lᵖ`
  function tends to zero at infinity, since `‖f‖ ^ p` has vanishing mass on far balls.
* `TauCeti.tendsto_ballAverage_atTop`: at every fixed centre the ball average of an `Lᵖ` function
  on a finite-dimensional real normed space tends to zero as the radius tends to infinity.
* `TauCeti.ballAverage_sub_self`, `TauCeti.eLpNorm_ballAverage_sub_le`: the deviation of `f` from
  its ball average as an average of increments, and the `Lᵖ` approximation estimate.
* `TauCeti.integral_smul_ballAverage`: the ball average is self-adjoint,
  `∫ ψ • A_r f = ∫ (A_r ψ) • f` for `f` integrable and `ψ` essentially bounded.
* `TauCeti.integral_mul_sub_ballAverage_le_of_lipschitzWith`: for a bounded `L`-Lipschitz `ψ`,
  `∫ ψ (g - A_r g) ≤ L r ∫ |g|`.
* `TauCeti.lintegral_enorm_ballAverage_comp_add_sub_le`,
  `TauCeti.tendsto_measure_ball_neg_symmDiff_ball`: the `L¹` translation estimate
  `‖A_r f(· + h) - A_r f‖₁ ≤ μ(B(-h, r) ∆ B(0, r)) / μ(B(0, r)) · ‖f‖₁`, whose factor tends to
  zero with `h`: at a fixed scale, the ball averages of a bounded subset of `L¹` are uniformly
  continuous under translation in `L¹`.

## References

H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
Theorem 4.26 and Lemma 4.3; H. Hanche-Olsen, H. Holden,
*The Kolmogorov--Riesz compactness theorem*, Expo. Math. 28 (2010).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal symmDiff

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
  rw [ballAverage_apply, setAverage_eq, setAverage_eq, Measure.addHaar_real_ball_center,
    ← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  congr 1
  rw [integral_congr_ae (Filter.Eventually.of_forall hset), integral_add_left_eq_self]

/-- The ball average as a normalized integral over the whole space: the normalizing volume does
not depend on the centre. -/
theorem ballAverage_eq_smul_integral_indicator (x : E) :
    ballAverage mu r f x = (mu.real (ball (0 : E) r))⁻¹ • ∫ y, (ball x r).indicator f y ∂mu := by
  rw [ballAverage_apply, setAverage_eq, Measure.addHaar_real_ball_center,
    integral_indicator measurableSet_ball]

/-- The ball average commutes with translation. -/
theorem ballAverage_comp_add (e x : E) :
    ballAverage mu r (fun y => f (y + e)) x = ballAverage mu r f (x + e) := by
  rw [ballAverage_eq_setAverage_ball_zero, ballAverage_eq_setAverage_ball_zero]
  exact setAverage_congr_fun measurableSet_ball
    (Filter.Eventually.of_forall fun y _ => by rw [add_right_comm])

end Translation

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

/-- **The ball average is self-adjoint**: for `f` integrable and `ψ` essentially bounded,
`∫ ψ • A_r f = ∫ (A_r ψ) • f`. Both sides are the integral of `ψ x • f y` over the pairs of
points at distance less than `r`, normalized by the volume of a ball of radius `r`. -/
theorem integral_smul_ballAverage {ψ : E → ℝ} (hψ : AEStronglyMeasurable ψ mu) {C : ℝ}
    (hC : ∀ᵐ x ∂mu, |ψ x| ≤ C) (hf : Integrable f mu) :
    ∫ x, ψ x • ballAverage mu r f x ∂mu = ∫ x, ballAverage mu r ψ x • f x ∂mu := by
  set S : Set (E × E) := {p | dist p.2 p.1 < r}
  have hS : MeasurableSet S :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  -- The common integrand on `E × E`, read as a function of either variable.
  set H : E → E → F := fun x y => S.indicator (fun p => ψ p.1 • f p.2) (x, y)
  have hH₁ (x y : E) : H x y = ψ x • (ball x r).indicator f y := by
    by_cases h : dist y x < r <;> simp [H, S, indicator, mem_ball, h]
  have hH₂ (x y : E) : H x y = (ball y r).indicator ψ x • f y := by
    by_cases h : dist y x < r <;> simp [H, S, indicator, mem_ball, dist_comm x y, h]
  have hmeas : AEStronglyMeasurable (Function.uncurry H) (mu.prod mu) :=
    ((hψ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).smul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).indicator hS
  have hψB (y : E) : Integrable ((ball y r).indicator ψ) mu := by
    refine (Measure.integrableOn_of_bounded (M := C) measure_ball_lt_top.ne
      hψ ?_).integrable_indicator measurableSet_ball
    filter_upwards [ae_restrict_of_ae hC] with x hx
    rwa [Real.norm_eq_abs]
  have hbound (y : E) : ∫ x, ‖(ball y r).indicator ψ x‖ ∂mu ≤ C * mu.real (ball (0 : E) r) := by
    simp_rw [norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_ball, ← Measure.addHaar_real_ball_center mu y r]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const_ae' measure_ball_lt_top ?_
    filter_upwards [hC] with x hx _
    simpa using hx
  have hint : Integrable (Function.uncurry H) (mu.prod mu) := by
    refine (integrable_prod_iff' hmeas).2 ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
    · simpa only [Function.uncurry_apply_pair, hH₂] using (hψB y).smul_const (f y)
    · refine Integrable.mono' (hf.norm.const_mul (C * mu.real (ball (0 : E) r)))
        hmeas.norm.prod_swap.integral_prod_right' (Filter.Eventually.of_forall fun y => ?_)
      simp only [Function.uncurry_apply_pair, hH₂, norm_smul, integral_mul_const]
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hbound y) (norm_nonneg _)
  calc ∫ x, ψ x • ballAverage mu r f x ∂mu
      = (mu.real (ball (0 : E) r))⁻¹ • ∫ x, ∫ y, H x y ∂mu ∂mu := by
        simp_rw [hH₁, integral_smul, ballAverage_eq_smul_integral_indicator, smul_comm (ψ _)]
        rw [integral_smul]
    _ = (mu.real (ball (0 : E) r))⁻¹ • ∫ y, ∫ x, H x y ∂mu ∂mu := by
        rw [integral_integral_swap hint]
    _ = ∫ x, ballAverage mu r ψ x • f x ∂mu := by
        simp_rw [hH₂, integral_smul_const, ballAverage_eq_smul_integral_indicator, smul_assoc]
        rw [integral_smul]

/-- **Pairing the deviation from the ball average with a Lipschitz function.** For `g`
integrable and `ψ` bounded and `L`-Lipschitz, `∫ ψ (g - A_r g) ≤ L r ∫ |g|`: by self-adjointness
the left side is `∫ (ψ - A_r ψ) g`, and `|ψ - A_r ψ| ≤ L r`. -/
theorem integral_mul_sub_ballAverage_le_of_lipschitzWith {ψ g : E → ℝ} {L : NNReal}
    (hψ : LipschitzWith L ψ) {C : ℝ} (hC : ∀ x, |ψ x| ≤ C) (hg : Integrable g mu) (hr : 0 < r) :
    ∫ x, ψ x * (g x - ballAverage mu r g x) ∂mu ≤ L * r * ∫ x, |g x| ∂mu := by
  have hψm : AEStronglyMeasurable ψ mu := hψ.continuous.aestronglyMeasurable
  have hAψ (x : E) : ‖ballAverage mu r ψ x‖ ≤ C := by
    rw [ballAverage_apply]
    exact norm_setAverage_le_of_norm_le_const ((abs_nonneg _).trans (hC x)) fun y _ => hC y
  have hAg : Integrable (ballAverage mu r g) mu := memLp_one_iff_integrable.1
    (memLp_ballAverage (memLp_one_iff_integrable.2 hg) le_rfl ENNReal.one_ne_top)
  have hψg : Integrable (fun x => ψ x * g x) mu := hg.bdd_mul hψm (.of_forall hC)
  have hψAg : Integrable (fun x => ψ x * ballAverage mu r g x) mu :=
    hAg.bdd_mul hψm (.of_forall hC)
  have hAψg : Integrable (fun x => ballAverage mu r ψ x * g x) mu := hg.bdd_mul
    (stronglyMeasurable_ballAverage hψ.continuous.stronglyMeasurable).aestronglyMeasurable
    (.of_forall hAψ)
  have hsa := integral_smul_ballAverage (mu := mu) (r := r) hψm (.of_forall hC) hg
  simp only [smul_eq_mul] at hsa
  simp only [mul_sub]
  rw [integral_sub hψg hψAg, hsa, ← integral_sub hψg hAψg, ← integral_const_mul]
  refine integral_mono (hψg.sub hAψg) (hg.abs.const_mul _) fun x => ?_
  calc ψ x * g x - ballAverage mu r ψ x * g x ≤ |ψ x - ballAverage mu r ψ x| * |g x| := by
        rw [← sub_mul, ← abs_mul]
        exact le_abs_self _
    _ ≤ L * r * |g x| := by
        gcongr
        rw [ballAverage_apply]
        exact hψ.abs_sub_setAverage_le (measure_ball_pos mu x hr).ne' measure_ball_lt_top.ne
          ball_subset_closedBall

omit [CompleteSpace F] in
/-- **The translation estimate for the ball average in `L¹`**: translating by `h` moves the ball
average of an integrable `f` by at most `‖f‖₁` times the relative volume of the symmetric
difference of a ball and its translate by `h`. Unlike the `Lᵖ` modulus of `f` itself, this bound
is uniform over a bounded subset of `L¹`. -/
theorem lintegral_enorm_ballAverage_comp_add_sub_le (hf : Integrable f mu) (h : E) :
    ∫⁻ x, ‖ballAverage mu r f (x + h) - ballAverage mu r f x‖ₑ ∂mu ≤
      (mu (ball (0 : E) r))⁻¹ * mu (ball (-h) r ∆ ball 0 r) * ∫⁻ y, ‖f y‖ₑ ∂mu := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ballAverage_eq_zero_of_nonpos hr]
  set S : Set (E × E) := {p | dist p.2 (p.1 + h) < r} ∆ {p | dist p.2 p.1 < r}
  have hS : MeasurableSet S :=
    (measurableSet_lt (measurable_snd.dist (measurable_fst.add_const h)) measurable_const).symmDiff
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  set T : E → E → ℝ≥0∞ := fun x y => S.indicator (fun p => ‖f p.2‖ₑ) (x, y)
  -- Pointwise, the increment is bounded by the mass of `f` on a symmetric difference of balls.
  have hpt (x : E) : ‖ballAverage mu r f (x + h) - ballAverage mu r f x‖ₑ ≤
      (mu (ball (0 : E) r))⁻¹ * ∫⁻ y, T x y ∂mu := by
    have hint (z : E) : Integrable ((ball z r).indicator f) mu :=
      hf.integrableOn.integrable_indicator measurableSet_ball
    rw [ballAverage_eq_smul_integral_indicator, ballAverage_eq_smul_integral_indicator, ← smul_sub,
      ← integral_sub (hint _) (hint _), eNorm_smul, eNorm_inv (by simp [measureReal_def,
        ENNReal.toReal_eq_zero_iff, (measure_ball_pos mu 0 hr).ne', measure_ball_lt_top.ne]),
      Real.eNorm_eq_ofReal measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    gcongr
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
    by_cases h₁ : dist y (x + h) < r <;> by_cases h₂ : dist y x < r <;>
      simp [T, S, indicator, mem_ball, h₁, h₂, symmDiff_def, not_lt.1]
  -- Each section of that symmetric difference is a translate of `ball (-h) r ∆ ball 0 r`.
  have hsec (y : E) : ∫⁻ x, T x y ∂mu = ‖f y‖ₑ * mu (ball (-h) r ∆ ball 0 r) := by
    have hset : (fun x => (x, y)) ⁻¹' S = (· + -y) ⁻¹' (ball (-h) r ∆ ball 0 r) := by
      ext x
      have e₁ : dist y (x + h) = dist (x + -y) (-h) := by
        rw [dist_comm, dist_eq_norm, dist_eq_norm]
        congr 1
        abel
      have e₂ : dist y x = dist (x + -y) 0 := by
        rw [dist_comm, dist_eq_norm, dist_eq_norm, sub_zero, sub_eq_add_neg]
      simp only [S, mem_preimage, mem_symmDiff, mem_ofPred_eq, mem_ball, e₁, e₂]
    have hT : (fun x => T x y) = ((fun x => (x, y)) ⁻¹' S).indicator fun _ => ‖f y‖ₑ := by
      ext x
      by_cases hx : (x, y) ∈ S <;> simp [T, hx]
    rw [hT, lintegral_indicator_const (measurable_prodMk_right hS), hset,
      measure_preimage_add_right]
  have hmeas : AEMeasurable (Function.uncurry T) (mu.prod mu) :=
    (hf.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).indicator hS
  calc ∫⁻ x, ‖ballAverage mu r f (x + h) - ballAverage mu r f x‖ₑ ∂mu
      ≤ ∫⁻ x, (mu (ball (0 : E) r))⁻¹ * ∫⁻ y, T x y ∂mu ∂mu := lintegral_mono hpt
    _ = (mu (ball (0 : E) r))⁻¹ * ∫⁻ y, ∫⁻ x, T x y ∂mu ∂mu := by
        rw [lintegral_const_mul' _ _ (by simp [(measure_ball_pos mu 0 hr).ne']),
          lintegral_lintegral_swap hmeas]
    _ = (mu (ball (0 : E) r))⁻¹ * mu (ball (-h) r ∆ ball 0 r) * ∫⁻ y, ‖f y‖ₑ ∂mu := by
        rw [lintegral_congr hsec, lintegral_mul_const'' _ hf.aestronglyMeasurable.eNorm]
        ring

omit [CompleteSpace F] in
/-- A ball and its translate by `-h` differ by a set of measure tending to zero as `h → 0`. With
`TauCeti.lintegral_enorm_ballAverage_comp_add_sub_le`, this makes the ball averages of a bounded
subset of `L¹` uniformly continuous under translation in `L¹`. -/
theorem tendsto_measure_ball_neg_symmDiff_ball (r : ℝ) :
    Filter.Tendsto (fun h : E => mu (ball (-h) r ∆ ball 0 r)) (nhds 0) (nhds 0) := by
  let T : E → C(E, E) := fun h => ⟨(· + h), by fun_prop⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T <| by
    dsimp only [T, Function.uncurry_apply_pair, ContinuousMap.coe_mk]
    fun_prop
  have h0 : T 0 = ContinuousMap.id E := by ext; simp [T]
  have hpre (h : E) : (T h) ⁻¹' ball 0 r = ball (-h) r := by
    ext x
    simp [T, mem_ball, dist_eq_norm, sub_neg_eq_add]
  have := tendsto_measure_symmDiff_preimage_nhds_zero (μ := mu) (ν := mu)
    (s := ball (0 : E) r) (h0 ▸ hT.tendsto 0)
    (Filter.Eventually.of_forall fun h => measurePreserving_add_right mu h)
    (MeasurePreserving.id mu) measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne
  simpa only [hpre, ContinuousMap.coe_id, preimage_id] using this

end Estimates

end TauCeti
