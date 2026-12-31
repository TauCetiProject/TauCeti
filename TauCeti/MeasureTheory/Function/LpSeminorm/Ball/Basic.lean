/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Measure.Ball.Semicontinuity
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Prod.ShiftBall

/-!
# `Lᵖ` seminorms on all balls of one radius

For an additive Haar measure `μ` on a proper normed additive group, the balls `B(y, r)` of a fixed
radius cover every point equally often when `y` runs over the whole space, so that

`∫⁻ y, ∫⁻ x in B(y, r), G x ∂μ ∂μ = μ (B(0, r)) * ∫⁻ x, G x ∂μ`.

Applied to `G = ‖g‖ₑ ^ p`, the `p`-th powers of the `Lᵖ` seminorms of `g` on the balls of radius `r`
integrate to `μ (B(0, r))` times the `p`-th power of its `Lᵖ` seminorm. Consequently a local
estimate `‖g‖_{Lᵖ(B(y, r))} ≤ ‖h‖_{Lᵖ(B(y, R))}` holding at (almost) every centre `y` becomes the
global estimate

`‖g‖_{Lᵖ} ≤ (μ (B(0, R)) / μ (B(0, r))) ^ (1 / p) ‖h‖_{Lᵖ}`.

On a finite-dimensional real normed space of dimension `d` the volume ratio for `R = κ r` is
`κ ^ d`. In this setting, local estimates of the form
`‖g‖_{Lᵖ(B(y, r))} ≤ c₁ ‖f₁‖_{Lᵖ(B(y, κ r))} + c₂ ‖f₂‖_{Lᵖ(B(y, κ r))}` at almost every centre
give `‖g‖_{Lᵖ} ≤ 2 κ ^ d (c₁ ‖f₁‖_{Lᵖ} + c₂ ‖f₂‖_{Lᵖ})`, with a constant independent of `r`.

On the same balls, Hölder's inequality compares the `L^q` and `Lᵖ` seminorms for `q ≤ p`:
`μ (B(x, r)) ^ (1 / p - 1 / q) ‖f‖_{L^q(B(x, c r))} ≤ c ^ d ‖f‖_{Lᵖ(B(x, c r))}` for `c ≥ 1`, with
both sides scaling in the same way under dilations.

This is how interior estimates on balls with constants independent of the centre, such as the
Calderón–Zygmund estimates for elliptic equations, pass to estimates on the whole space. It
replaces a covering of the space by balls with bounded overlap: averaging over all centres is an
exact form of the bounded-overlap count.

## Main declarations

* `TauCeti.lintegral_setLIntegral_ball`: the identity above, also for two different measures, only
  the outer one translation invariant.
* `TauCeti.lintegral_eLpNorm_restrict_ball_rpow`: its form for `Lᵖ` seminorms, in the same
  generality.
* `TauCeti.eLpNorm_le_of_ae_eLpNorm_restrict_ball_le`: local estimates on balls of one radius give
  a global estimate, for the `Lᵖ` seminorms of any measure.
* `TauCeti.lintegral_rpow_le_of_forall_setLAverage_rpow_le`: the same for local reverse Hölder
  inequalities, whose right-hand side is a power of a mean rather than a mean.
* `TauCeti.eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add`: the same for local estimates by two
  functions on concentric balls of radii `r` and `κ r`, with the explicit constant `2 κ ^ d`.
* `TauCeti.lpNorm_le_of_ae_lpNorm_restrict_ball_le_add`: its case `κ = 2` for `lpNorm`, with the
  constant `2 ^ (d + 1)`.
* `TauCeti.eLpNorm_restrict_le_of_forall_ball_inter_nonempty`: the local form of
  `TauCeti.eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add`, an estimate on a set `V` from local
  estimates on the balls meeting `V`, whose enlargements lie in a set `T`.
* `TauCeti.eLpNorm_le_of_forall_eLpNorm_restrict_ball_le`: estimates on the balls `B(0, R/2)`
  whose error term carries a factor `μ (B(0, R)) ^ e` with `e < 0`, which vanishes as `R → ∞`,
  give a global estimate without that term.
* `MeasureTheory.Measure.measure_ball_rpow_mul_eLpNorm_restrict_ball_le`: Hölder's
  inequality on a ball, scaled by the volume of a concentric smaller ball.
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Module
open scoped ENNReal NNReal Topology

section Average

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}

/-- Let `ν` be a translation-invariant measure on a second-countable seminormed group, and `μ` any
measure. Integrating the `μ`-integrals of `G` over the balls `B(y, r)` against `ν (dy)` gives
`ν (B(0, r))` times the integral of `G`. No measurability of `G` is assumed. This is
`MeasureTheory.lintegral_measure_ball` for the measure with density `G`. -/
theorem lintegral_setLIntegral_ball [SecondCountableTopology E] (ν μ : Measure E)
    [ν.IsAddLeftInvariant] (G : E → ℝ≥0∞) (r : ℝ) :
    ∫⁻ y, ∫⁻ x in ball y r, G x ∂μ ∂ν = ν (ball (0 : E) r) * ∫⁻ x, G x ∂μ := by
  simpa only [withDensity_apply _ measurableSet_ball, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] using lintegral_measure_ball ν (μ.withDensity G) r

/-- Let `ν` be a translation-invariant measure on a second-countable seminormed group, and `μ` any
measure. The `p`-th powers of the `Lᵖ(μ)` seminorms of `g` on the balls `B(y, r)` integrate, against
`ν (dy)`, to `ν (B(0, r))` times the `p`-th power of the `Lᵖ(μ)` seminorm of `g`. -/
theorem lintegral_eLpNorm_restrict_ball_rpow [SecondCountableTopology E] (ν μ : Measure E)
    [ν.IsAddLeftInvariant] (hp0 : p ≠ 0) (hp : p ≠ ∞) {g : E → F}
    (hg : AEStronglyMeasurable g μ) (r : ℝ) :
    ∫⁻ y, eLpNorm g p (μ.restrict (ball y r)) ^ p.toReal ∂ν =
      ν (ball (0 : E) r) * eLpNorm g p μ ^ p.toReal := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hpow : ∀ κ : Measure E, AEStronglyMeasurable g κ →
      eLpNorm g p κ ^ p.toReal = ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂κ := fun κ hκ => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hκ, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  simp_rw [hpow _ hg.restrict, hpow μ hg]
  exact lintegral_setLIntegral_ball ν μ _ r

variable [ProperSpace E] {ν μ : Measure E}

/-- **Global estimates from local ones on balls of one radius.** Let `ν` be a Haar measure and `μ`
any measure. If `0 < r` and, for `ν`-almost every centre `y`, the `Lᵖ(μ)` seminorm of `g` on
`B(y, r)` is at most that of `h` on `B(y, R)`, then

`‖g‖_{Lᵖ(μ)} ≤ (ν (B(0, R)) / ν (B(0, r))) ^ (1 / p) ‖h‖_{Lᵖ(μ)}`. -/
theorem eLpNorm_le_of_ae_eLpNorm_restrict_ball_le [ν.IsAddHaarMeasure] (hp : p ≠ ∞)
    {G : Type*} [NormedAddCommGroup G] {g : E → F} {h : E → G} (hg : AEStronglyMeasurable g μ)
    (hh : AEStronglyMeasurable h μ) {r R : ℝ} (hr : 0 < r)
    (hle : ∀ᵐ y ∂ν, eLpNorm g p (μ.restrict (ball y r)) ≤ eLpNorm h p (μ.restrict (ball y R))) :
    eLpNorm g p μ ≤ (ν (ball (0 : E) R) / ν (ball (0 : E) r)) ^ p.toReal⁻¹ * eLpNorm h p μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNorm_exponent_zero hg]
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hr0 : ν (ball (0 : E) r) ≠ 0 := (measure_ball_pos ν 0 hr).ne'
  have hrtop : ν (ball (0 : E) r) ≠ ∞ := measure_ball_lt_top.ne
  -- Integrate the `p`-th power of the local estimate over all centres.
  have hint : ν (ball (0 : E) r) * eLpNorm g p μ ^ p.toReal ≤
      ν (ball (0 : E) R) * eLpNorm h p μ ^ p.toReal := by
    rw [← lintegral_eLpNorm_restrict_ball_rpow ν μ hp0 hp hg,
      ← lintegral_eLpNorm_restrict_ball_rpow ν μ hp0 hp hh]
    exact lintegral_mono_ae (hle.mono fun y hy => ENNReal.rpow_le_rpow hy hq.le)
  have hdiv : eLpNorm g p μ ^ p.toReal ≤
      ν (ball (0 : E) R) / ν (ball (0 : E) r) * eLpNorm h p μ ^ p.toReal := by
    calc eLpNorm g p μ ^ p.toReal
        = (ν (ball (0 : E) r))⁻¹ * (ν (ball (0 : E) r) * eLpNorm g p μ ^ p.toReal) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hr0 hrtop, one_mul]
      _ ≤ (ν (ball (0 : E) r))⁻¹ * (ν (ball (0 : E) R) * eLpNorm h p μ ^ p.toReal) := by
          gcongr
      _ = _ := by rw [ENNReal.div_eq_inv_mul, mul_assoc]
  calc eLpNorm g p μ = (eLpNorm g p μ ^ p.toReal) ^ p.toReal⁻¹ := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]
    _ ≤ (ν (ball (0 : E) R) / ν (ball (0 : E) r) * eLpNorm h p μ ^ p.toReal) ^ p.toReal⁻¹ :=
        ENNReal.rpow_le_rpow hdiv (inv_nonneg.2 hq.le)
    _ = (ν (ball (0 : E) R) / ν (ball (0 : E) r)) ^ p.toReal⁻¹ * eLpNorm h p μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le), ← ENNReal.rpow_mul,
          mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]

variable [μ.IsAddHaarMeasure]

/-- **Global estimates from local reverse Hölder inequalities on balls of one radius.** Let
`0 < t ≤ p` and `0 < r`, and let `g`, `k` be nonnegative functions such that at every centre `y`

`⨍_{B(y, r/2)} g^p ≤ C ((⨍_{B(y, r)} g^t)^(p/t) + ⨍_{B(y, r)} k^p)`.

Then `∫ g^p ≤ C (μ (B(0, r))^(1 - p/t) (∫ g^t)^(p/t) + ∫ k^p)`. This turns the local higher
integrability given by Gehring's lemma into a global estimate. No measurability of `g` or `k` is
assumed. -/
theorem lintegral_rpow_le_of_forall_setLAverage_rpow_le {g k : E → ℝ≥0∞} {t p r : ℝ}
    (ht : 0 < t) (htp : t ≤ p) (hr : 0 < r) {C : ℝ≥0}
    (hloc : ∀ y, ⨍⁻ x in ball y (r / 2), g x ^ p ∂μ ≤
      C * ((⨍⁻ x in ball y r, g x ^ t ∂μ) ^ (p / t) + ⨍⁻ x in ball y r, k x ^ p ∂μ)) :
    ∫⁻ x, g x ^ p ∂μ ≤
      C * ((μ (ball (0 : E) r))⁻¹ ^ (p / t - 1) * (∫⁻ x, g x ^ t ∂μ) ^ (p / t) +
        ∫⁻ x, k x ^ p ∂μ) := by
  set m := μ (ball (0 : E) (r / 2))
  set M := μ (ball (0 : E) r)
  set G := ∫⁻ x, g x ^ t ∂μ
  set e := p / t - 1 with he_def
  have he : 0 ≤ e := by rw [he_def, sub_nonneg, le_div_iff₀ ht]; linarith
  have hpt : p / t = e + 1 := by rw [he_def]; ring
  have hmtop : m ≠ ∞ := measure_ball_lt_top.ne
  have hMM : M * M⁻¹ = 1 := ENNReal.mul_inv_cancel (measure_ball_pos μ 0 hr).ne'
    measure_ball_lt_top.ne
  -- On each ball, write the means as integrals and split `(⨍ g^t)^(p/t)` as
  -- `(⨍ g^t)^e · ⨍ g^t`, the first factor bounded through `G`. What remains is linear in `g^t`
  -- and in `k^p`, so it integrates over the centres.
  have hloc' : ∀ y, ∫⁻ x in ball y (r / 2), g x ^ p ∂μ ≤
      m * C * ((M⁻¹ * G) ^ e * (M⁻¹ * ∫⁻ x in ball y r, g x ^ t ∂μ) +
        M⁻¹ * ∫⁻ x in ball y r, k x ^ p ∂μ) := fun y => by
    have hball (s : ℝ) : μ (ball y s) = μ (ball 0 s) := by
      rw [← measure_preimage_add μ y, preimage_add_ball, sub_self]
    calc ∫⁻ x in ball y (r / 2), g x ^ p ∂μ = m * ⨍⁻ x in ball y (r / 2), g x ^ p ∂μ := by
          rw [← measure_mul_setLAverage _ measure_ball_lt_top.ne, hball]
      _ ≤ m * (C * ((⨍⁻ x in ball y r, g x ^ t ∂μ) ^ (p / t) + ⨍⁻ x in ball y r, k x ^ p ∂μ)) :=
          mul_le_mul_of_nonneg_left (hloc y) zero_le
      _ = m * C * ((M⁻¹ * ∫⁻ x in ball y r, g x ^ t ∂μ) ^ e *
            (M⁻¹ * ∫⁻ x in ball y r, g x ^ t ∂μ) + M⁻¹ * ∫⁻ x in ball y r, k x ^ p ∂μ) := by
          rw [setLAverage_eq, setLAverage_eq, hball, hpt,
            ENNReal.rpow_add_of_nonneg _ _ he zero_le_one, ENNReal.rpow_one,
            ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc]
      _ ≤ m * C * ((M⁻¹ * G) ^ e * (M⁻¹ * ∫⁻ x in ball y r, g x ^ t ∂μ) +
            M⁻¹ * ∫⁻ x in ball y r, k x ^ p ∂μ) := by gcongr; exact setLIntegral_le_lintegral _ _
  -- Integrate over all centres `y` and cancel `m`.
  have hmeas (F : E → ℝ≥0∞) : Measurable fun y => ∫⁻ x in ball y r, F x ∂μ := by
    simpa only [eball_ofReal, withDensity_apply _ measurableSet_ball] using
      (Measure.lowerSemicontinuous_measure_eball (μ.withDensity F) (.ofReal r)).measurable
  have key : m * ∫⁻ x, g x ^ p ∂μ ≤ m * (C * ((M⁻¹ * G) ^ e * G + ∫⁻ x, k x ^ p ∂μ)) :=
    calc m * ∫⁻ x, g x ^ p ∂μ = ∫⁻ y, ∫⁻ x in ball y (r / 2), g x ^ p ∂μ ∂μ :=
          (lintegral_setLIntegral_ball μ μ _ _).symm
      _ ≤ ∫⁻ y, m * C * ((M⁻¹ * G) ^ e * (M⁻¹ * ∫⁻ x in ball y r, g x ^ t ∂μ) +
            M⁻¹ * ∫⁻ x in ball y r, k x ^ p ∂μ) ∂μ := lintegral_mono hloc'
      _ = m * C * ((M⁻¹ * G) ^ e * G * (M * M⁻¹) + (M * M⁻¹) * ∫⁻ x, k x ^ p ∂μ) := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hmtop ENNReal.coe_ne_top),
            lintegral_add_left (((hmeas _).const_mul _).const_mul _),
            lintegral_const_mul _ ((hmeas _).const_mul _), lintegral_const_mul _ (hmeas _),
            lintegral_const_mul _ (hmeas _), lintegral_setLIntegral_ball,
            lintegral_setLIntegral_ball]
          ring
      _ = m * (C * ((M⁻¹ * G) ^ e * G + ∫⁻ x, k x ^ p ∂μ)) := by rw [hMM]; ring
  calc ∫⁻ x, g x ^ p ∂μ ≤ C * ((M⁻¹ * G) ^ e * G + ∫⁻ x, k x ^ p ∂μ) :=
        (ENNReal.mul_le_mul_iff_right (measure_ball_pos μ 0 (by positivity)).ne' hmtop).1 key
    _ = C * (M⁻¹ ^ e * G ^ (p / t) + ∫⁻ x, k x ^ p ∂μ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ he, hpt, ENNReal.rpow_add_of_nonneg _ _ he zero_le_one,
          ENNReal.rpow_one, mul_assoc]

/-- **From balls around the origin to the whole space.** Let `μ` be an additive Haar measure on a
noncompact space, `e < 0`, and `B, C < ∞`. If for every `R > 0` the `Lᵖ` seminorm of `g` on
`B(0, R/2)` is at most `C (A + μ (B(0, R)) ^ e B)`, then `‖g‖_{Lᵖ} ≤ C A`: the factor
`μ (B(0, R)) ^ e` tends to zero as `R → ∞`, and Fatou's lemma along the balls `B(0, k + 1)` passes
the bound to the whole space. -/
theorem eLpNorm_le_of_forall_eLpNorm_restrict_ball_le [NoncompactSpace E] {g : E → F}
    (hg : AEStronglyMeasurable g μ) {e : ℝ} (he : e < 0) {A B C : ℝ≥0∞} (hB : B ≠ ∞)
    (hC : C ≠ ∞) (h : ∀ R : ℝ, 0 < R → eLpNorm g p (μ.restrict (ball 0 (R / 2))) ≤
      C * (A + μ (ball (0 : E) R) ^ e * B)) :
    eLpNorm g p μ ≤ C * A := by
  have hV : Tendsto (fun k : ℕ => μ (ball (0 : E) (2 * ((k : ℝ) + 1))) ^ e) atTop (𝓝 0) := by
    have hmono : Monotone fun k : ℕ => ball (0 : E) (2 * ((k : ℝ) + 1)) :=
      fun k l hkl => ball_subset_ball (by gcongr)
    have hunion : (⋃ k : ℕ, ball (0 : E) (2 * ((k : ℝ) + 1))) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact ⟨k, mem_ball_zero_iff.2 (by linarith)⟩
    have hvol := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hunion, measure_univ_of_isAddLeftInvariant] at hvol
    have h := (ENNReal.continuous_rpow_const (y := e)).tendsto ∞ |>.comp hvol
    rwa [Function.comp_def, ENNReal.top_rpow_of_neg he] at h
  have hlim : Tendsto (fun k : ℕ => C * (A + μ (ball (0 : E) (2 * ((k : ℝ) + 1))) ^ e * B))
      atTop (𝓝 (C * A)) := by
    have h := ENNReal.Tendsto.const_mul (a := C) ((tendsto_const_nhds (x := A)).add
      (ENNReal.Tendsto.mul_const hV (Or.inr hB))) (Or.inr hC)
    simpa only [zero_mul, add_zero] using h
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (f := fun k : ℕ => (ball (0 : E) ((k : ℝ) + 1)).indicator g)
    (fun k => hg.indicator (measurableSet_ball (x := (0 : E)) (ε := (k : ℝ) + 1))) g hg
    (ae_of_all _ fun x => ?_)).trans ?_
  · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun k hk => ?_)
    have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
    exact (Set.indicator_of_mem (mem_ball_zero_iff.2 (by linarith)) g).symm
  · rw [← hlim.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    have hk := h (2 * ((k : ℝ) + 1)) (by positivity)
    rwa [mul_div_cancel_left₀ _ two_ne_zero] at hk

end Average

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G₁ G₂ : Type*} [NormedAddCommGroup G₁]
  [NormedAddCommGroup G₂]

variable (μ) in
omit [ProperSpace E] in
/-- **Hölder's inequality on a ball, scaled by the volume of a smaller ball.** Let `μ` be an
additive Haar measure on a finite-dimensional real normed space `E`. For `1 ≤ q ≤ p`, `1 ≤ c`, a
real number `r` and any function `f`,

`μ (B(x, r)) ^ (1 / p - 1 / q) ‖f‖_{L^q(B(x, c r))} ≤ c ^ dim E ‖f‖_{Lᵖ(B(x, c r))}`.

The factor `μ (B(x, r)) ^ (1 / p - 1 / q)` makes both sides scale in the same way under dilations,
so the constant does not depend on `r`. Unlike `MeasureTheory.Measure.eLpNorm_ball_le_mul_rpow`,
which has real exponents and the real volume factor of a single ball, the exponents here are
extended, `p = ∞` included, and the constant is the dilation factor `c ^ dim E`. -/
theorem _root_.MeasureTheory.Measure.measure_ball_rpow_mul_eLpNorm_restrict_ball_le
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p)
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {c : ℝ} (hc : 1 ≤ c) (x : E) (r : ℝ)
    (f : E → ε) :
    μ (ball x r) ^ (p.toReal⁻¹ - q.toReal⁻¹) * eLpNorm f q (μ.restrict (ball x (c * r))) ≤
      ENNReal.ofReal c ^ finrank ℝ E * eLpNorm f p (μ.restrict (ball x (c * r))) := by
  -- The balls are empty for `r ≤ 0`.
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hc) hr)]
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  set V := μ (ball x (c * r))
  have hball : μ (ball x r) ^ (p.toReal⁻¹ - q.toReal⁻¹) ≤
      ENNReal.ofReal c ^ finrank ℝ E * V ^ (p.toReal⁻¹ - q.toReal⁻¹) := by
    simpa only [mul_div_cancel_left₀ r hc0.ne'] using
      μ.addHaar_ball_div_rpow_le x x (mul_pos hc0 hr) hc (e := p.toReal⁻¹ - q.toReal⁻¹)
        (by linarith [ENNReal.toReal_inv_sub_toReal_inv_le_one hq p])
  have hHolder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := f)
    (μ := μ.restrict (ball x (c * r))) hqp (zero_lt_one.trans_le hq)
  rw [Measure.restrict_apply_univ, one_div, one_div] at hHolder
  calc _ ≤ ENNReal.ofReal c ^ finrank ℝ E * V ^ (p.toReal⁻¹ - q.toReal⁻¹) *
          (eLpNorm f p (μ.restrict (ball x (c * r))) * V ^ (q.toReal⁻¹ - p.toReal⁻¹)) :=
        mul_le_mul' hball hHolder
    _ = ENNReal.ofReal c ^ finrank ℝ E * eLpNorm f p (μ.restrict (ball x (c * r))) *
          V ^ (p.toReal⁻¹ - q.toReal⁻¹ + (q.toReal⁻¹ - p.toReal⁻¹)) := by
        rw [ENNReal.rpow_add _ _ (measure_ball_pos μ x (mul_pos hc0 hr)).ne' measure_ball_lt_top.ne]
        ring
    _ = _ := by rw [sub_add_sub_cancel, sub_self, ENNReal.rpow_zero, mul_one]

/-- **Global estimates from local ones by two functions on concentric balls.** Let `μ` be an
additive Haar measure on a finite-dimensional real normed space `E`, let `1 ≤ p < ∞`, `1 ≤ κ`
and `0 < r`. If, at almost every centre `y`,

`‖g‖_{Lᵖ(B(y, r))} ≤ c₁ ‖f₁‖_{Lᵖ(B(y, κ r))} + c₂ ‖f₂‖_{Lᵖ(B(y, κ r))}`,

then `‖g‖_{Lᵖ} ≤ 2 κ ^ dim E (c₁ ‖f₁‖_{Lᵖ} + c₂ ‖f₂‖_{Lᵖ})`. The constant does not depend on `r`,
and no integrability is assumed: the seminorms may be infinite. The constants enter only through
`ENNReal.ofReal`, so a negative constant acts as `0`. -/
theorem eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add (hp1 : 1 ≤ p) (hp : p ≠ ∞) {g : E → F}
    {f₁ : E → G₁} {f₂ : E → G₂} (hg : AEStronglyMeasurable g μ)
    (hf₁ : AEStronglyMeasurable f₁ μ) (hf₂ : AEStronglyMeasurable f₂ μ) {c₁ c₂ κ r : ℝ}
    (hκ : 1 ≤ κ) (hr : 0 < r)
    (hle : ∀ᵐ y ∂μ, eLpNorm g p (μ.restrict (ball y r)) ≤
      ENNReal.ofReal c₁ * eLpNorm f₁ p (μ.restrict (ball y (κ * r))) +
        ENNReal.ofReal c₂ * eLpNorm f₂ p (μ.restrict (ball y (κ * r)))) :
    eLpNorm g p μ ≤ 2 * ENNReal.ofReal κ ^ finrank ℝ E *
      (ENNReal.ofReal c₁ * eLpNorm f₁ p μ + ENNReal.ofReal c₂ * eLpNorm f₂ p μ) := by
  -- Both terms of each local bound are dominated by the local seminorm of one function `h`.
  -- Since `ENNReal.ofReal c = ENNReal.ofReal (max c 0)`, the constants may be taken nonnegative.
  set h₁ : E → ℝ := max c₁ 0 • fun x => ‖f₁ x‖
  set h₂ : E → ℝ := max c₂ 0 • fun x => ‖f₂ x‖
  have hh₁ : AEStronglyMeasurable h₁ μ := hf₁.norm.const_smul _
  have hh₂ : AEStronglyMeasurable h₂ μ := hf₂.norm.const_smul _
  have hsmul : ∀ (ν : Measure E), AEStronglyMeasurable f₁ ν → AEStronglyMeasurable f₂ ν →
      eLpNorm h₁ p ν = ENNReal.ofReal c₁ * eLpNorm f₁ p ν ∧
        eLpNorm h₂ p ν = ENNReal.ofReal c₂ * eLpNorm f₂ p ν := fun ν h₁ν h₂ν => by
    simp only [h₁, h₂, eLpNorm_const_smul, eLpNorm_norm _ h₁ν, eLpNorm_norm _ h₂ν,
      Real.eNorm_eq_ofReal (le_max_right _ 0), ENNReal.ofReal_max, ENNReal.ofReal_zero,
      max_zero, and_self]
  have hdom : ∀ x, ‖h₁ x‖ ≤ (h₁ + h₂) x ∧ ‖h₂ x‖ ≤ (h₁ + h₂) x := fun x => by
    have h₁x : 0 ≤ h₁ x := by simp only [h₁, Pi.smul_apply, smul_eq_mul]; positivity
    have h₂x : 0 ≤ h₂ x := by simp only [h₂, Pi.smul_apply, smul_eq_mul]; positivity
    rw [Real.norm_of_nonneg h₁x, Real.norm_of_nonneg h₂x, Pi.add_apply]
    constructor <;> linarith
  have hlocal : ∀ᵐ y ∂μ, eLpNorm g p (μ.restrict (ball y r)) ≤
      eLpNorm ((2 : ℝ) • (h₁ + h₂)) p (μ.restrict (ball y (κ * r))) := hle.mono fun y hy => by
    obtain ⟨e₁, e₂⟩ := hsmul _ hf₁.restrict hf₂.restrict
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal zero_le_two, ENNReal.ofReal_ofNat, two_mul]
    rw [← e₁, ← e₂] at hy
    exact hy.trans (add_le_add (eLpNorm_mono_real hh₁.restrict fun x => (hdom x).1)
      (eLpNorm_mono_real hh₂.restrict fun x => (hdom x).2))
  -- Average the local estimates; the volume ratio of the two balls is `κ ^ dim E`.
  have hglobal := eLpNorm_le_of_ae_eLpNorm_restrict_ball_le hp hg
    ((hh₁.add hh₂).const_smul (2 : ℝ)) hr hlocal
  rw [Measure.addHaar_ball_mul_of_pos μ 0 (zero_lt_one.trans_le hκ),
    ENNReal.mul_div_cancel_right (measure_ball_pos μ 0 hr).ne' measure_ball_lt_top.ne,
    ENNReal.ofReal_pow (zero_le_one.trans hκ), eLpNorm_const_smul,
    Real.eNorm_eq_ofReal zero_le_two, ENNReal.ofReal_ofNat] at hglobal
  obtain ⟨e₁, e₂⟩ := hsmul μ hf₁ hf₂
  have hp1' : p.toReal⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp).2 hp1)
  refine hglobal.trans ?_
  rw [← e₁, ← e₂]
  calc (ENNReal.ofReal κ ^ finrank ℝ E) ^ p.toReal⁻¹ * (2 * eLpNorm (h₁ + h₂) p μ)
      ≤ ENNReal.ofReal κ ^ finrank ℝ E * (2 * (eLpNorm h₁ p μ + eLpNorm h₂ p μ)) := by
        gcongr
        · exact ENNReal.rpow_le_self_of_one_le (one_le_pow₀ (ENNReal.one_le_ofReal.2 hκ)) hp1'
        · exact eLpNorm_add_le hp1
    _ = _ := by ring

/-- **Estimates on a set from local ones on the balls meeting it.** Let `μ` be an additive Haar
measure on a finite-dimensional real normed space `E`, let `1 ≤ p < ∞`, `1 ≤ κ` and `0 < r`, and let
`V` and `T` be measurable. If every ball `B(y, r)` that meets `V` satisfies `B(y, κ r) ⊆ T` and

`‖g‖_{Lᵖ(B(y, r))} ≤ c₁ ‖f₁‖_{Lᵖ(B(y, κ r))} + c₂ ‖f₂‖_{Lᵖ(B(y, κ r))}`,

then `‖g‖_{Lᵖ(V)} ≤ 2 κ ^ dim E (c₁ ‖f₁‖_{Lᵖ(T)} + c₂ ‖f₂‖_{Lᵖ(T)})`. Nothing is assumed on the
balls that miss `V`, and the functions need only be measurable on `V` and on `T`. This is
`TauCeti.eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add` for the restriction of `g` to `V` and those
of `f₁`, `f₂` to `T`. -/
theorem eLpNorm_restrict_le_of_forall_ball_inter_nonempty (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {V T : Set E} (hV : MeasurableSet V) (hT : MeasurableSet T) {g : E → F} {f₁ : E → G₁}
    {f₂ : E → G₂} (hg : AEStronglyMeasurable g (μ.restrict V))
    (hf₁ : AEStronglyMeasurable f₁ (μ.restrict T)) (hf₂ : AEStronglyMeasurable f₂ (μ.restrict T))
    {c₁ c₂ κ r : ℝ} (hκ : 1 ≤ κ) (hr : 0 < r)
    (hle : ∀ y, (ball y r ∩ V).Nonempty → ball y (κ * r) ⊆ T ∧
      eLpNorm g p (μ.restrict (ball y r)) ≤
        ENNReal.ofReal c₁ * eLpNorm f₁ p (μ.restrict (ball y (κ * r))) +
          ENNReal.ofReal c₂ * eLpNorm f₂ p (μ.restrict (ball y (κ * r)))) :
    eLpNorm g p (μ.restrict V) ≤ 2 * ENNReal.ofReal κ ^ finrank ℝ E *
      (ENNReal.ofReal c₁ * eLpNorm f₁ p (μ.restrict T) +
        ENNReal.ofReal c₂ * eLpNorm f₂ p (μ.restrict T)) := by
  have hglobal := eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add (c₁ := c₁) (c₂ := c₂) hp1 hp
    ((aestronglyMeasurable_indicator_iff hV).2 hg) ((aestronglyMeasurable_indicator_iff hT).2 hf₁)
    ((aestronglyMeasurable_indicator_iff hT).2 hf₂) hκ hr (Filter.Eventually.of_forall fun y => ?_)
  · rwa [eLpNorm_indicator_eq_eLpNorm_restrict hV.nullMeasurableSet,
      eLpNorm_indicator_eq_eLpNorm_restrict hT.nullMeasurableSet,
      eLpNorm_indicator_eq_eLpNorm_restrict hT.nullMeasurableSet] at hglobal
  by_cases hy : (ball y r ∩ V).Nonempty
  · obtain ⟨hyT, hy⟩ := hle y hy
    -- On `B(y, κ r) ⊆ T` the functions agree with their restrictions to `T`.
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hT.nullMeasurableSet,
      eLpNorm_indicator_eq_eLpNorm_restrict hT.nullMeasurableSet, Measure.restrict_restrict hT,
      Set.inter_eq_right.2 hyT]
    exact (eLpNorm_indicator_le _ hV.nullMeasurableSet).trans hy
  · -- A ball missing `V` does not see the restriction of `g` to `V`.
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hV.nullMeasurableSet, Measure.restrict_restrict hV,
      Set.inter_comm, Set.not_nonempty_iff_eq_empty.1 hy, Measure.restrict_empty,
      eLpNorm_measure_zero]
    exact zero_le

/-- **Global estimates from local ones on concentric balls.** Let `μ` be an additive Haar measure
on a finite-dimensional real normed space `E`, let `1 ≤ p < ∞`, and let `g`, `f₁`, `f₂` be in
`Lᵖ(μ)`. If `0 < r`, `0 ≤ c₁`, `0 ≤ c₂` and, at almost every centre `y`,

`‖g‖_{Lᵖ(B(y, r))} ≤ c₁ ‖f₁‖_{Lᵖ(B(y, 2r))} + c₂ ‖f₂‖_{Lᵖ(B(y, 2r))}`,

then `‖g‖_{Lᵖ} ≤ 2 ^ (dim E + 1) (c₁ ‖f₁‖_{Lᵖ} + c₂ ‖f₂‖_{Lᵖ})`. The constant does not depend
on `r`. This is the case `κ = 2` of `eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add`. -/
theorem lpNorm_le_of_ae_lpNorm_restrict_ball_le_add (hp1 : 1 ≤ p) (hp : p ≠ ∞) {g : E → F}
    {f₁ : E → G₁} {f₂ : E → G₂} (hg : MemLp g p μ) (hf₁ : MemLp f₁ p μ) (hf₂ : MemLp f₂ p μ)
    {c₁ c₂ r : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hr : 0 < r)
    (hle : ∀ᵐ y ∂μ, lpNorm g p (μ.restrict (ball y r)) ≤
      c₁ * lpNorm f₁ p (μ.restrict (ball y (2 * r))) +
        c₂ * lpNorm f₂ p (μ.restrict (ball y (2 * r)))) :
    lpNorm g p μ ≤ 2 ^ (finrank ℝ E + 1) * (c₁ * lpNorm f₁ p μ + c₂ * lpNorm f₂ p μ) := by
  -- In terms of `eLpNorm`, both sides are `ENNReal.ofReal` of the real bounds.
  have hofReal : ∀ ν : Measure E, MemLp f₁ p ν → MemLp f₂ p ν →
      ENNReal.ofReal c₁ * eLpNorm f₁ p ν + ENNReal.ofReal c₂ * eLpNorm f₂ p ν =
        ENNReal.ofReal (c₁ * lpNorm f₁ p ν + c₂ * lpNorm f₂ p ν) := fun ν h₁ν h₂ν => by
    rw [ENNReal.ofReal_add (mul_nonneg hc₁ lpNorm_nonneg) (mul_nonneg hc₂ lpNorm_nonneg),
      ENNReal.ofReal_mul hc₁, ENNReal.ofReal_mul hc₂, ofReal_lpNorm h₁ν, ofReal_lpNorm h₂ν]
  have hglobal := eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add hp1 hp hg.aestronglyMeasurable
    hf₁.aestronglyMeasurable hf₂.aestronglyMeasurable one_le_two hr
    (hle.mono fun y hy => by
      rw [← ofReal_lpNorm (hg.restrict _), hofReal _ (hf₁.restrict _) (hf₂.restrict _)]
      exact ENNReal.ofReal_le_ofReal hy)
  rw [← ofReal_lpNorm hg, hofReal μ hf₁ hf₂, ENNReal.ofReal_ofNat] at hglobal
  have hreal := ENNReal.toReal_mono (by finiteness) hglobal
  simpa [ENNReal.toReal_ofReal lpNorm_nonneg, pow_succ', ENNReal.toReal_ofReal
    (add_nonneg (mul_nonneg hc₁ lpNorm_nonneg) (mul_nonneg hc₂ lpNorm_nonneg))] using hreal

end FiniteDimensional

end TauCeti
