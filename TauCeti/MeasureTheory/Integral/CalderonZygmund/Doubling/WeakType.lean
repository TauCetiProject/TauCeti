/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.Exists
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.DyadicSystem
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Integral.CalderonZygmund.Doubling.Hormander
import TauCeti.MeasureTheory.Integral.CalderonZygmund.WeakType

/-!
# Singular integral operators of weak type `(1, 1)` on doubling spaces

Let `μ` be a locally finite doubling measure with constant `D` on a pseudometric space `X`
(`TauCeti.IsDoubling`), and `T` a bounded linear operator on `L²(μ)` satisfying the
**cancellation condition**: for every closed ball `closedBall y r` and every `b ∈ L²` vanishing
off that ball with integral zero,

`∫_{X \ closedBall y (2r)} ‖T b‖ ≤ B ‖b‖₁`.

The **Calderón–Zygmund theorem** of Coifman and Weiss says that `T` is then of weak type `(1, 1)`,
with a constant depending only on `D`, `‖T‖` and `B`. With the dyadic system of
`TauCeti.exists_dyadicSystem` (`δ = 1 / 7`, `c₀ = 1 / 3`, `C₀ = 2`) the bound reads

`t μ{‖T f‖ > t} ≤ (4 A ‖T‖² + A' + 4 A B) ‖f‖₁`, `A = D · 84 ^ log₂ D`, `A' = D² (D · 6 ^ log₂ D)`

for every `f ∈ L²(μ)` and every `t`
(`ContinuousLinearMap.mul_measure_lt_enorm_le_of_setLIntegral_compl_closedBall_le`). By
`TauCeti.setLIntegral_compl_closedBall_enorm_le_of_hormander`, the cancellation condition holds
for an operator given off closed balls by a kernel satisfying **Hörmander's condition**
`∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ dμ(x) ≤ B`, so such operators are of weak type
`(1, 1)` (`ContinuousLinearMap.mul_measure_lt_enorm_le_of_hormander`). Hörmander's condition in
turn follows from the Calderón–Zygmund smoothness estimate measured against `μ(B(x, d(x, y)))`
(`TauCeti.IsDoubling.setLIntegral_enorm_sub_le`), which gives the weak type `(1, 1)` bound for
Calderón–Zygmund operators on doubling spaces
(`ContinuousLinearMap.mul_measure_lt_enorm_le_of_enorm_sub_mul_measure_ball_le`).

## The proof

The argument is that of the Euclidean theorem
`ContinuousLinearMap.mul_volume_lt_enorm_le_of_setLIntegral_compl_closedBall_le`, with dyadic cubes
replaced by the cubes of a dyadic system `𝒟` (`TauCeti.DyadicSystem`). If `t` is at most the
global average of `‖f‖`, then `μ(X)` is finite and `t μ(X) ≤ ‖f‖₁`. Otherwise decompose
`f = g + ∑_Q b_Q` at height `t` along `𝒟` (`TauCeti.DyadicSystem.calderonZygmundGood`). The good
part satisfies `‖g‖₂² ≤ A t ‖f‖₁`, so Chebyshev's inequality and the `L²` bound handle `T g`. Each
stopping cube `Q` with centre `z` at level `k` lies in `closedBall z (C₀ δᵏ)`; the union `Ω` of the
balls `closedBall z (2 C₀ δᵏ)` has `t μ(Ω) ≤ A' ‖f‖₁` by doubling. Off `Ω`, the cancellation
condition applied to each `b_Q` gives `∫_{X \ Ω} ‖T b‖ ≤ ∑_Q B ‖b_Q‖₁ ≤ 2 A B ‖f‖₁`, where
`‖T b‖ ≤ ∑_Q ‖T b_Q‖` almost everywhere because the `b_Q` sum to `b` in `L²`.

## Main declarations

* `TauCeti.DyadicSystem.mul_measure_lt_enorm_le_of_setLIntegral_compl_closedBall_le`: the weak type
  bound along a given dyadic system, with constants in terms of its parameters.
* `ContinuousLinearMap.mul_measure_lt_enorm_le_of_setLIntegral_compl_closedBall_le`: the weak type
  bound on a doubling space, with constants depending only on `D`, `‖T‖` and `B`.
* `ContinuousLinearMap.mul_measure_lt_enorm_le_of_hormander`: the weak type bound for an operator
  given by a kernel satisfying Hörmander's condition.
* `ContinuousLinearMap.mul_measure_lt_enorm_le_of_enorm_sub_mul_measure_ball_le`: the weak type
  bound for an operator given by a kernel satisfying the Calderón–Zygmund smoothness estimate in
  the second variable, measured against `μ(B(x, d(x, y)))`.

## References

* R. R. Coifman and G. Weiss, *Analyse harmonique non-commutative sur certains espaces
  homogènes*, Lecture Notes in Math. 242, Springer, 1971, Chapter III.
* E. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Chapter I.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.DyadicSystem

variable {X E F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {D : ℝ≥0} (𝒟 : DyadicSystem X μ)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Chebyshev's inequality for the image of the good part under an operator bounded on `L²`. -/
private theorem mul_measure_lt_enorm_calderonZygmundGood_le (hD : IsDoubling μ D)
    (T : Lp E 2 μ →L[ℝ] Lp F 2 μ) {f : X → E} (hf : Integrable f μ) {t : ℝ≥0∞}
    (ht : (⨍⁻ y, ‖f y‖ₑ ∂μ) < t) (ht' : t ≠ ∞) :
    t * μ {x | t / 2 < ‖T ((𝒟.memLp_two_calderonZygmundGood hD hf ht ht').toLp _) x‖ₑ} ≤
      4 * ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) * ‖T‖ₑ ^ 2 *
        ∫⁻ x, ‖f x‖ₑ ∂μ := by
  set A := ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D)
  set u := T ((𝒟.memLp_two_calderonZygmundGood hD hf ht ht').toLp _)
  set V := μ {x | t / 2 < ‖u x‖ₑ}
  have hs : t / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨(zero_le.trans_lt ht).ne', ENNReal.ofNat_ne_top⟩
  have hs' : t / 2 ≠ ∞ := ENNReal.div_ne_top ht' two_ne_zero
  have hcheb : (t / 2) ^ 2 * V ≤ eLpNorm u 2 μ ^ 2 := by
    have h := mul_meas_ge_le_pow_eLpNorm' (μ := μ) two_ne_zero ENNReal.ofNat_ne_top
      (f := u) (t / 2)
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h
    exact (mul_le_mul_right (measure_mono (ofPred_subset_ofPred.2 fun _ hx ↦ hx.le)) _).trans h
  have hu : eLpNorm u 2 μ ^ 2 ≤ ‖T‖ₑ ^ 2 * (A * t * ∫⁻ x, ‖f x‖ₑ ∂μ) := by
    rw [← Lp.eNorm_def]
    calc ‖u‖ₑ ^ 2 ≤ (‖T‖ₑ * ‖(𝒟.memLp_two_calderonZygmundGood hD hf ht ht').toLp _‖ₑ) ^ 2 :=
          pow_le_pow_left₀ zero_le (T.le_opENorm _) 2
      _ = ‖T‖ₑ ^ 2 * eLpNorm (𝒟.calderonZygmundGood μ f t) 2 μ ^ 2 := by
          rw [mul_pow, Lp.eNorm_toLp]
      _ ≤ _ := mul_le_mul_right (𝒟.sq_eLpNorm_calderonZygmundGood_le hD hf ht) _
  -- With `t = 2 s`, the two bounds read `s² V ≤ ‖T‖² A (2 s) ‖f‖₁`; cancel one factor of `s`.
  have ht2 : t = 2 * (t / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
  rw [← ENNReal.mul_le_mul_iff_right hs hs']
  calc t / 2 * (t * V) = 2 * ((t / 2) ^ 2 * V) := by
        nth_rewrite 2 [ht2]
        ring
    _ ≤ 2 * (‖T‖ₑ ^ 2 * (A * t * ∫⁻ x, ‖f x‖ₑ ∂μ)) := mul_le_mul_right (hcheb.trans hu) _
    _ = t / 2 * (4 * A * ‖T‖ₑ ^ 2 * ∫⁻ x, ‖f x‖ₑ ∂μ) := by
        nth_rewrite 1 [ht2]
        ring

/-- Off the closed balls of radius `2 C₀ δᵏ` about the centres of the stopping cubes, the
cancellation condition bounds the image of the sum of the bad parts in `L¹` by `2 A B ‖f‖₁`. -/
private theorem setLIntegral_compl_enorm_sub_calderonZygmundGood_le (hD : IsDoubling μ D)
    (T : Lp E 2 μ →L[ℝ] Lp F 2 μ) {B : ℝ≥0∞}
    (hT : ∀ (b : Lp E 2 μ) (y : X) (r : ℝ), (∀ᵐ x ∂μ, x ∉ closedBall y r → b x = 0) →
      ∫ x, b x ∂μ = 0 → ∫⁻ x in (closedBall y (2 * r))ᶜ, ‖T b x‖ₑ ∂μ ≤ B * ∫⁻ x, ‖b x‖ₑ ∂μ)
    (f : Lp E 2 μ) (hf : Integrable f μ) {t : ℝ≥0∞} (ht : (⨍⁻ y, ‖f y‖ₑ ∂μ) < t)
    (ht' : t ≠ ∞) :
    ∫⁻ x in (⋃ q ∈ 𝒟.calderonZygmundCubes μ (‖f ·‖ₑ) t univ,
        closedBall (q.2 : X) (2 * 𝒟.C₀ * 𝒟.δ ^ q.1))ᶜ,
        ‖T (((Lp.memLp f).sub (𝒟.memLp_two_calderonZygmundGood hD hf ht ht')).toLp _) x‖ₑ ∂μ ≤
      2 * ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) * B *
        ∫⁻ x, ‖f x‖ₑ ∂μ := by
  set A := ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D)
  set 𝒬 := 𝒟.calderonZygmundCubes μ (‖f ·‖ₑ) t univ
  set Ω := ⋃ q ∈ 𝒬, closedBall (q.2 : X) (2 * 𝒟.C₀ * 𝒟.δ ^ q.1)
  have hfg := (Lp.memLp f).sub (𝒟.memLp_two_calderonZygmundGood hD hf ht ht')
  set b : 𝒬 → Lp E 2 μ := fun q ↦
    (hfg.indicator (𝒟.measurableSet_cube q.val.1 q.val.2).nullMeasurableSet).toLp _
  have hsum := Lp.ae_enorm_le_tsum_enorm_of_hasSum <| T.hasSum <|
    𝒟.hasSum_toLp_indicator_sub_calderonZygmundGood ENNReal.ofNat_ne_top hfg
  -- Each bad part vanishes off the closed ball about its cube and has integral zero.
  have hb (q : 𝒬) : ∫⁻ x in (closedBall (q.val.2 : X) (2 * 𝒟.C₀ * 𝒟.δ ^ q.val.1))ᶜ,
      ‖T (b q) x‖ₑ ∂μ ≤ B * (2 * A * t * μ (𝒟.cube q.val.1 q.val.2)) := by
    have hcoe := (hfg.indicator (𝒟.measurableSet_cube q.val.1 q.val.2).nullMeasurableSet).coeFn_toLp
    have hq := hT (b q) q.val.2 (𝒟.C₀ * 𝒟.δ ^ q.val.1) ?_ ?_
    · rw [← mul_assoc] at hq
      refine hq.trans (mul_le_mul_right ?_ _)
      rw [lintegral_congr_ae (hcoe.mono fun x hx ↦ congrArg eNorm hx)]
      exact 𝒟.lintegral_enorm_indicator_sub_calderonZygmundGood_le hD q.property
    · filter_upwards [hcoe] with x hx hxb
      rw [hx]
      exact indicator_of_notMem
        (fun hxc ↦ hxb (ball_subset_closedBall (𝒟.cube_subset_ball _ _ hxc))) _
    · rw [integral_congr_ae hcoe]
      exact integral_indicator_sub_calderonZygmundGood q.property
  calc ∫⁻ x in Ωᶜ,
        ‖T (((Lp.memLp f).sub (𝒟.memLp_two_calderonZygmundGood hD hf ht ht')).toLp _) x‖ₑ ∂μ
      ≤ ∫⁻ x in Ωᶜ, ∑' q : 𝒬, ‖T (b q) x‖ₑ ∂μ := lintegral_mono_ae (ae_restrict_of_ae hsum)
    _ = ∑' q : 𝒬, ∫⁻ x in Ωᶜ, ‖T (b q) x‖ₑ ∂μ :=
        lintegral_tsum fun q ↦ (Lp.aestronglyMeasurable _).eNorm.restrict
    _ ≤ ∑' q : 𝒬, B * (2 * A * t * μ (𝒟.cube q.val.1 q.val.2)) :=
        tsum_le_tsum fun q ↦ (lintegral_mono_set (compl_subset_compl.2
          (subset_biUnion_of_mem (u := fun q : Σ k, 𝒟.centers k ↦
            closedBall (q.2 : X) (2 * 𝒟.C₀ * 𝒟.δ ^ q.1)) q.property))).trans (hb q)
    _ = 2 * A * B * (t * ∑' q : 𝒬, μ (𝒟.cube q.val.1 q.val.2)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        ring
    _ ≤ 2 * A * B * ∫⁻ x, ‖f x‖ₑ ∂μ :=
        mul_le_mul_right (𝒟.mul_tsum_measure_calderonZygmundCubes_le μ _ t univ) _

/-- Chebyshev's inequality for the image of the sum of the bad parts, off the closed balls of
radius `2 C₀ δᵏ` about the centres of the stopping cubes. -/
private theorem mul_measure_lt_enorm_inter_compl_sub_calderonZygmundGood_le (hD : IsDoubling μ D)
    (T : Lp E 2 μ →L[ℝ] Lp F 2 μ) {B : ℝ≥0∞}
    (hT : ∀ (b : Lp E 2 μ) (y : X) (r : ℝ), (∀ᵐ x ∂μ, x ∉ closedBall y r → b x = 0) →
      ∫ x, b x ∂μ = 0 → ∫⁻ x in (closedBall y (2 * r))ᶜ, ‖T b x‖ₑ ∂μ ≤ B * ∫⁻ x, ‖b x‖ₑ ∂μ)
    (f : Lp E 2 μ) (hf : Integrable f μ) {t : ℝ≥0∞} (ht : (⨍⁻ y, ‖f y‖ₑ ∂μ) < t)
    (ht' : t ≠ ∞) :
    t * μ ({x | t / 2 <
        ‖T (((Lp.memLp f).sub (𝒟.memLp_two_calderonZygmundGood hD hf ht ht')).toLp _) x‖ₑ} ∩
      (⋃ q ∈ 𝒟.calderonZygmundCubes μ (‖f ·‖ₑ) t univ,
        closedBall (q.2 : X) (2 * 𝒟.C₀ * 𝒟.δ ^ q.1))ᶜ) ≤
      4 * ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) * B *
        ∫⁻ x, ‖f x‖ₑ ∂μ := by
  set b := ((Lp.memLp f).sub (𝒟.memLp_two_calderonZygmundGood hD hf ht ht')).toLp _
  set Ω := ⋃ q ∈ 𝒟.calderonZygmundCubes μ (‖f ·‖ₑ) t univ,
    closedBall (q.2 : X) (2 * 𝒟.C₀ * 𝒟.δ ^ q.1)
  have (k : ℤ) := (𝒟.countable_centers k).to_subtype
  have hΩ : MeasurableSet Ω :=
    .biUnion (to_countable _) fun q _ ↦ isClosed_closedBall.measurableSet
  have ht2 : t = 2 * (t / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
  rw [← Measure.restrict_apply' hΩ.compl]
  nth_rewrite 1 [ht2]
  rw [mul_assoc]
  calc 2 * (t / 2 * μ.restrict Ωᶜ {x | t / 2 < ‖T b x‖ₑ})
      ≤ 2 * ∫⁻ x in Ωᶜ, ‖T b x‖ₑ ∂μ := mul_le_mul_right ((mul_le_mul_right
        (measure_mono (ofPred_subset_ofPred.2 fun _ hx ↦ hx.le)) _).trans
          (mul_meas_ge_le_lintegral₀ (Lp.aestronglyMeasurable _).eNorm.restrict _)) _
    _ ≤ 2 * (2 * ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) * B *
          ∫⁻ x, ‖f x‖ₑ ∂μ) :=
        mul_le_mul_right
          (𝒟.setLIntegral_compl_enorm_sub_calderonZygmundGood_le hD T hT f hf ht ht') _
    _ = _ := by ring

/-- The weak type bound above the global average of `‖f‖`, by the Calderón–Zygmund
decomposition at height `t`. -/
private theorem mul_measure_lt_enorm_le_of_laverage_lt (hD : IsDoubling μ D)
    (T : Lp E 2 μ →L[ℝ] Lp F 2 μ) {B : ℝ≥0∞}
    (hT : ∀ (b : Lp E 2 μ) (y : X) (r : ℝ), (∀ᵐ x ∂μ, x ∉ closedBall y r → b x = 0) →
      ∫ x, b x ∂μ = 0 → ∫⁻ x in (closedBall y (2 * r))ᶜ, ‖T b x‖ₑ ∂μ ≤ B * ∫⁻ x, ‖b x‖ₑ ∂μ)
    (f : Lp E 2 μ) (hf : Integrable f μ) {t : ℝ≥0∞} (ht : (⨍⁻ y, ‖f y‖ₑ ∂μ) < t)
    (ht' : t ≠ ∞) :
    t * μ {x | t < ‖T f x‖ₑ} ≤
      (4 * ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) * ‖T‖ₑ ^ 2 +
        D ^ 2 * ENNReal.ofReal (D * (𝒟.C₀ / 𝒟.c₀) ^ Real.logb 2 D) +
        4 * ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) * B) *
        ∫⁻ x, ‖f x‖ₑ ∂μ := by
  set A := ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D)
  set A' := (D : ℝ≥0∞) ^ 2 * ENNReal.ofReal (D * (𝒟.C₀ / 𝒟.c₀) ^ Real.logb 2 D)
  have hg := 𝒟.memLp_two_calderonZygmundGood hD hf ht ht'
  set g := hg.toLp _
  set b := ((Lp.memLp f).sub hg).toLp _
  set Ω := ⋃ q ∈ 𝒟.calderonZygmundCubes μ (‖f ·‖ₑ) t univ,
    closedBall (q.2 : X) (2 * 𝒟.C₀ * 𝒟.δ ^ q.1)
  -- `T f = T g + T b`, so where `‖T f‖ > t` either `‖T g‖ > t / 2`, or `‖T b‖ > t / 2`, the latter
  -- either in `Ω` or off it.
  have hfgb : f = g + b := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add g b, hg.coeFn_toLp, ((Lp.memLp f).sub hg).coeFn_toLp]
      with x hx hgx hbx
    rw [hx, Pi.add_apply, hgx, hbx, Pi.sub_apply, add_sub_cancel]
  have hsub : {x | t < ‖T f x‖ₑ} ≤ᵐ[μ]
      {x | t / 2 < ‖T g x‖ₑ} ∪ Ω ∪ ({x | t / 2 < ‖T b x‖ₑ} ∩ Ωᶜ) := by
    filter_upwards [Lp.coeFn_add (T g) (T b)] with x hx hxt
    by_contra hnot
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, not_or, not_and,
      not_not, not_lt] at hnot hxt
    obtain ⟨⟨hgx, hxΩ⟩, hbx⟩ := hnot
    refine (hxt.trans_le ?_).false
    rw [hfgb, map_add, hx, Pi.add_apply, ← ENNReal.add_halves t]
    exact (eNorm_add_le _ _).trans (add_le_add hgx (not_lt.1 fun h ↦ hxΩ (hbx h)))
  calc t * μ {x | t < ‖T f x‖ₑ}
      ≤ t * μ {x | t / 2 < ‖T g x‖ₑ} + t * μ Ω + t * μ ({x | t / 2 < ‖T b x‖ₑ} ∩ Ωᶜ) := by
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_right ((measure_mono_ae hsub).trans <| (measure_union_le _ _).trans <|
          add_le_add_left (measure_union_le _ _) _) _
    _ ≤ 4 * A * ‖T‖ₑ ^ 2 * (∫⁻ x, ‖f x‖ₑ ∂μ) + A' * (∫⁻ x, ‖f x‖ₑ ∂μ) +
          4 * A * B * ∫⁻ x, ‖f x‖ₑ ∂μ :=
        add_le_add (add_le_add (𝒟.mul_measure_lt_enorm_calderonZygmundGood_le hD T hf ht ht')
          (𝒟.mul_measure_biUnion_closedBall_calderonZygmundCubes_le hD))
          (𝒟.mul_measure_lt_enorm_inter_compl_sub_calderonZygmundGood_le hD T hT f hf ht ht')
    _ = (4 * A * ‖T‖ₑ ^ 2 + A' + 4 * A * B) * ∫⁻ x, ‖f x‖ₑ ∂μ := by ring

omit [BorelSpace X] in
/-- For a nonzero locally finite doubling measure, the constant of
`TauCeti.DyadicSystem.mul_measure_biUnion_closedBall_calderonZygmundCubes_le` is at least `1`. -/
private theorem one_le_sq_mul_ofReal_mul_rpow (hD : IsDoubling μ D)
    (hμ : μ ≠ 0) :
    1 ≤ (D : ℝ≥0∞) ^ 2 * ENNReal.ofReal (D * (𝒟.C₀ / 𝒟.c₀) ^ Real.logb 2 D) := by
  have hD1 : 1 ≤ (D : ℝ) := by exact_mod_cast hD.one_le hμ
  have hr : 1 ≤ 𝒟.C₀ / 𝒟.c₀ := (one_le_div 𝒟.c₀_pos).2 𝒟.c₀_le_C₀
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hD.one_le hμ))
    (ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le hD1
      (Real.one_le_rpow hr (Real.logb_nonneg one_lt_two hD1))))

/-- **The Calderón–Zygmund theorem on a doubling space**, weak type `(1, 1)`, along a dyadic
system `𝒟`. Let `μ` be a locally finite doubling measure with constant `D` and `T` a bounded
linear operator on `L²(μ)` satisfying the cancellation condition: for every `b ∈ L²` vanishing off
a closed ball `closedBall y r` with integral zero, `∫_{X \ closedBall y (2 r)} ‖T b‖ ≤ B ‖b‖₁`.
Then for every `f ∈ L²` and every `t`,

`t μ{‖T f‖ > t} ≤ (4 A ‖T‖² + A' + 4 A B) ‖f‖₁`,

where `A = D (2 C₀ / (c₀ δ)) ^ log₂ D` bounds the good part of the Calderón–Zygmund
decomposition along `𝒟` and `A' = D² (D (C₀ / c₀) ^ log₂ D)` bounds the measure of the enlarged
balls about its cubes. The bound is vacuous unless `f` is also integrable. -/
theorem mul_measure_lt_enorm_le_of_setLIntegral_compl_closedBall_le (hD : IsDoubling μ D)
    (T : Lp E 2 μ →L[ℝ] Lp F 2 μ) {B : ℝ≥0∞}
    (hT : ∀ (b : Lp E 2 μ) (y : X) (r : ℝ), (∀ᵐ x ∂μ, x ∉ closedBall y r → b x = 0) →
      ∫ x, b x ∂μ = 0 → ∫⁻ x in (closedBall y (2 * r))ᶜ, ‖T b x‖ₑ ∂μ ≤ B * ∫⁻ x, ‖b x‖ₑ ∂μ)
    (f : Lp E 2 μ) (t : ℝ≥0∞) :
    t * μ {x | t < ‖T f x‖ₑ} ≤
      (4 * ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) * ‖T‖ₑ ^ 2 +
        D ^ 2 * ENNReal.ofReal (D * (𝒟.C₀ / 𝒟.c₀) ^ Real.logb 2 D) +
        4 * ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) * B) *
        ∫⁻ x, ‖f x‖ₑ ∂μ := by
  set A := ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D)
  set A' := (D : ℝ≥0∞) ^ 2 * ENNReal.ofReal (D * (𝒟.C₀ / 𝒟.c₀) ^ Real.logb 2 D)
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have hC : 1 ≤ 4 * A * ‖T‖ₑ ^ 2 + A' + 4 * A * B :=
    (𝒟.one_le_sq_mul_ofReal_mul_rpow hD hμ).trans (le_add_right le_add_self)
  rcases eq_or_ne (∫⁻ x, ‖f x‖ₑ ∂μ) ∞ with hI | hI
  · rw [hI, ENNReal.mul_top (one_pos.trans_le hC).ne']
    exact le_top
  rcases eq_or_ne t ∞ with rfl | ht'
  · simp
  have hf : Integrable f μ :=
    ⟨Lp.aestronglyMeasurable f, hasFiniteIntegral_iff_eNorm.2 hI.lt_top⟩
  rcases le_or_gt t (⨍⁻ y, ‖f y‖ₑ ∂μ) with ht | ht
  · -- At heights up to the global average, `μ(X)` is finite and `t μ(X) ≤ ‖f‖₁`.
    rw [laverage_eq, ENNReal.le_div_iff_mul_le (.inl (Measure.measure_univ_ne_zero.2 hμ))
      (.inr hI)] at ht
    exact (mul_le_mul_right (measure_mono (subset_univ _)) _).trans
      (ht.trans (le_mul_of_one_le_left zero_le hC))
  exact 𝒟.mul_measure_lt_enorm_le_of_laverage_lt hD T hT f hf ht ht'

end TauCeti.DyadicSystem

namespace ContinuousLinearMap

open TauCeti

variable {X E F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {D : ℝ≥0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The Calderón–Zygmund theorem on a doubling space**, weak type `(1, 1)` (Coifman–Weiss). Let
`μ` be a locally finite doubling measure with constant `D` and `T` a bounded linear operator on
`L²(μ)` satisfying the cancellation condition: for every `b ∈ L²` vanishing off a closed ball
`closedBall y r` with integral zero, `∫_{X \ closedBall y (2 r)} ‖T b‖ ≤ B ‖b‖₁`. Then for every
`f ∈ L²` and every `t`,

`t μ{‖T f‖ > t} ≤ (4 A ‖T‖² + A' + 4 A B) ‖f‖₁`, `A = D · 84 ^ log₂ D`, `A' = D² (D · 6 ^ log₂ D)`.

The constant depends only on `D`, `‖T‖` and `B`. The bound is vacuous unless `f` is also
integrable. -/
theorem mul_measure_lt_enorm_le_of_setLIntegral_compl_closedBall_le (hD : IsDoubling μ D)
    (T : Lp E 2 μ →L[ℝ] Lp F 2 μ) {B : ℝ≥0∞}
    (hT : ∀ (b : Lp E 2 μ) (y : X) (r : ℝ), (∀ᵐ x ∂μ, x ∉ closedBall y r → b x = 0) →
      ∫ x, b x ∂μ = 0 → ∫⁻ x in (closedBall y (2 * r))ᶜ, ‖T b x‖ₑ ∂μ ≤ B * ∫⁻ x, ‖b x‖ₑ ∂μ)
    (f : Lp E 2 μ) (t : ℝ≥0∞) :
    t * μ {x | t < ‖T f x‖ₑ} ≤
      (4 * ENNReal.ofReal (D * 84 ^ Real.logb 2 D) * ‖T‖ₑ ^ 2 +
        D ^ 2 * ENNReal.ofReal (D * 6 ^ Real.logb 2 D) +
        4 * ENNReal.ofReal (D * 84 ^ Real.logb 2 D) * B) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have := hD.isOpenPosMeasure hμ
  obtain ⟨𝒟, hδ, hc₀, hC₀, -, -⟩ := exists_dyadicSystem hD (δ := 1 / 7) (by norm_num) le_rfl
  have h := 𝒟.mul_measure_lt_enorm_le_of_setLIntegral_compl_closedBall_le hD T hT f t
  have h84 : 2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ) = 84 := by rw [hδ, hc₀, hC₀]; norm_num
  have h6 : 𝒟.C₀ / 𝒟.c₀ = 6 := by rw [hc₀, hC₀]; norm_num
  rwa [h84, h6] at h

/-- **The Calderón–Zygmund theorem on a doubling space** for an operator given by a kernel. Let
`μ` be a locally finite doubling measure with constant `D` and `T` a bounded linear operator on
`L²(μ)` such that `T b x = ∫ K x y (b y) dμ(y)` for almost every `x` off any closed ball outside
which `b` vanishes, where the strongly measurable kernel `K` satisfies Hörmander's condition
`∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ dμ(x) ≤ B` for all `y`, `y'`. Then for every `f ∈ L²`
and every `t`,

`t μ{‖T f‖ > t} ≤ (4 A ‖T‖² + A' + 4 A B) ‖f‖₁`,

where `A = D · 84 ^ log₂ D` and `A' = D² (D · 6 ^ log₂ D)`. -/
theorem mul_measure_lt_enorm_le_of_hormander [CompleteSpace E] (hD : IsDoubling μ D)
    (T : Lp E 2 μ →L[ℝ] Lp F 2 μ) {K : X → X → E →L[ℝ] F}
    (hK : StronglyMeasurable (Function.uncurry K)) {B : ℝ≥0∞}
    (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤ B)
    (hrep : ∀ (b : Lp E 2 μ) (y : X) (r : ℝ), (∀ᵐ x ∂μ, x ∉ closedBall y r → b x = 0) →
      ∀ᵐ x ∂μ, x ∉ closedBall y r → T b x = ∫ z, K x z (b z) ∂μ)
    (f : Lp E 2 μ) (t : ℝ≥0∞) :
    t * μ {x | t < ‖T f x‖ₑ} ≤
      (4 * ENNReal.ofReal (D * 84 ^ Real.logb 2 D) * ‖T‖ₑ ^ 2 +
        D ^ 2 * ENNReal.ofReal (D * 6 ^ Real.logb 2 D) +
        4 * ENNReal.ofReal (D * 84 ^ Real.logb 2 D) * B) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  refine T.mul_measure_lt_enorm_le_of_setLIntegral_compl_closedBall_le hD
    (fun b y r hsupp hmean ↦ ?_) f t
  have : SigmaFinite μ := hD.sigmaFinite_of_measure_ball_ne_top one_pos (hD.measure_ball_ne_top y 1)
  -- A function in `L²` vanishing off a closed ball is integrable.
  have hb : Integrable b μ := (Lp.memLp b).integrable_of_ae_notMem_eq_zero one_le_two
    (measure_ne_top_of_subset (closedBall_subset_ball (lt_add_one r))
      (hD.measure_ball_ne_top y (r + 1))) hsupp
  exact setLIntegral_compl_closedBall_enorm_le_of_hormander hK hB hb hsupp hmean (hrep b y r hsupp)

/-- **Calderón–Zygmund operators on a doubling space are of weak type `(1, 1)`** (Coifman–Weiss).
Let `μ` be a locally finite doubling measure with constant `D` and `T` a bounded linear operator on
`L²(μ)` such that `T b x = ∫ K x y (b y) dμ(y)` for almost every `x` off any closed ball outside
which `b` vanishes, where the strongly measurable kernel `K` satisfies the smoothness estimate

`‖K x y - K x y'‖ μ(B(x, d(x, y))) ≤ C (d(y, y') / d(x, y)) ^ ε` whenever `2 d(y, y') ≤ d(x, y)`.

Then for every `f ∈ L²` and every `t`,

`t μ{‖T f‖ > t} ≤ (4 A ‖T‖² + A' + 4 A B) ‖f‖₁`, `A = D · 84 ^ log₂ D`, `A' = D² (D · 6 ^ log₂ D)`,

where `B = D² C / (1 - 2 ^ (-ε))` is the Hörmander constant of
`TauCeti.IsDoubling.setLIntegral_enorm_sub_le`, finite when `ε > 0`. No size estimate on `K` is
needed for this bound. -/
theorem mul_measure_lt_enorm_le_of_enorm_sub_mul_measure_ball_le [CompleteSpace E]
    (hD : IsDoubling μ D) (T : Lp E 2 μ →L[ℝ] Lp F 2 μ) {K : X → X → E →L[ℝ] F}
    (hKm : StronglyMeasurable (Function.uncurry K)) {C : ℝ≥0∞} {ε : ℝ}
    (hK : ∀ x y y', 2 * dist y y' ≤ dist x y →
      ‖K x y - K x y'‖ₑ * μ (ball x (dist x y)) ≤ C * ENNReal.ofReal ((dist y y' / dist x y) ^ ε))
    (hrep : ∀ (b : Lp E 2 μ) (y : X) (r : ℝ), (∀ᵐ x ∂μ, x ∉ closedBall y r → b x = 0) →
      ∀ᵐ x ∂μ, x ∉ closedBall y r → T b x = ∫ z, K x z (b z) ∂μ)
    (f : Lp E 2 μ) (t : ℝ≥0∞) :
    t * μ {x | t < ‖T f x‖ₑ} ≤
      (4 * ENNReal.ofReal (D * 84 ^ Real.logb 2 D) * ‖T‖ₑ ^ 2 +
        D ^ 2 * ENNReal.ofReal (D * 6 ^ Real.logb 2 D) +
        4 * ENNReal.ofReal (D * 84 ^ Real.logb 2 D) *
          (D ^ 2 * C * (1 - ENNReal.ofReal (2 ^ (-ε)))⁻¹)) * ∫⁻ x, ‖f x‖ₑ ∂μ :=
  T.mul_measure_lt_enorm_le_of_hormander hD hKm (hD.setLIntegral_enorm_sub_le hK) hrep f t

end ContinuousLinearMap
