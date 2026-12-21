/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling.Strong
public import TauCeti.MeasureTheory.Integral.SharpMaximalFunction
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Integral.JohnNirenberg.Doubling

/-!
# The Fefferman–Stein sharp maximal inequality on spaces of homogeneous type

Let `(X, μ)` be a pseudometric space with a locally finite, open-positive doubling measure `μ`
with doubling constant `D` (`TauCeti.IsDoubling μ D`), and let `f : X → F` take values in a real
Banach space `F` (`[CompleteSpace F]`).

This file generalizes the Fefferman–Stein sharp maximal inequality from Euclidean space to
arbitrary spaces of homogeneous type, without requiring a dyadic cube system:

* **Pointwise comparison**: on any pseudometric space, `f^# ≤ 2 M_u f` for every function
  integrable on balls (`TauCeti.sharpMaximalFunction_le_two_mul_uncenteredMaximalFunction`).

* **Whitney-ball good-`λ` inequality**
  (`TauCeti.measure_lt_uncenteredMaximalFunction_inter_sharpMaximalFunction_le`): for any `f`
  integrable on balls, any `0 < t < ∞` such that `Ω = {M_u f > t}` has finite measure and
  nonempty complement, and any `γ : ℝ≥0∞`,
  `μ({(D² + 2) t < M_u f} ∩ {f^# ≤ γ t}) ≤ D⁷ γ μ({t < M_u f})`.

  The proof covers `Ω` by Vitali balls `B(x, r(x))` of radius `r(x) = infDist(x, Ωᶜ) / 10`,
  whose `4`-dilates cover `Ω` and whose `11`-dilates meet `Ωᶜ` at a point `y` with
  `M_u f y ≤ t`. On each ball `B(x, 4 r)` that meets `{f^# ≤ γ t}`, balls of radius `≥ 12 r`
  have average `≤ D² t`, while smaller balls lie inside `B(x, 32 r)`, so subtracting the mean
  `f_{B(x, 32 r)}` and applying the weak type `(1, 1)` inequality for `M_u` yields the bound.

* **Fefferman–Stein inequality on infinite-measure doubling spaces**
  (`TauCeti.lintegral_uncenteredMaximalFunction_rpow_le_lintegral_sharpMaximalFunction_rpow`,
  `TauCeti.eLpNorm_uncenteredMaximalFunction_le_eLpNorm_sharpMaximalFunction_of_isDoubling`,
  `TauCeti.eLpNorm_le_eLpNorm_sharpMaximalFunction_of_isDoubling`): for `μ univ = ∞`,
  `1 ≤ p₀ ≤ p`, `1 < p < ∞`, and `f ∈ L^{p₀}(μ)`,
  `‖f‖_p ≤ ‖M_u f‖_p ≤ C(D, p) ‖f^#‖_p`.

* **Fefferman–Stein inequality on finite-measure doubling spaces**
  (`TauCeti.lintegral_uncenteredMaximalFunction_sub_average_rpow_le`): for `μ univ < ∞`,
  `1 < p < ∞`, and `f ∈ L¹(μ)`,
  `∫⁻ (M_u (f - ⨍ f))^p ≤ C(D, p) ∫⁻ (f^#)^p`.

## References

* C. Fefferman and E. M. Stein, *`Hᵖ` spaces of several variables*, Acta Math. 129 (1972),
  137–193.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press (1993), Chapter IV, §2.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal

namespace TauCeti

section Pointwise

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {μ : Measure X}

/-- On any pseudometric space, the sharp maximal function is pointwise bounded by twice the
uncentered Hardy–Littlewood maximal function: `f^# x ≤ 2 M_u f x`. -/
theorem sharpMaximalFunction_le_two_mul_uncenteredMaximalFunction [CompleteSpace F] {f : X → F}
    (hf : ∀ (c : X) (r : ℝ), IntegrableOn f (ball c r) μ) (x : X) :
    sharpMaximalFunction μ f x ≤ 2 * uncenteredMaximalFunction μ f x := by
  refine sharpMaximalFunction_le fun c r hx ↦ ?_
  calc ⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ∂μ
      ≤ 2 * ⨍⁻ y in ball c r, ‖f y - 0‖ₑ ∂μ := setLAverage_enorm_sub_setAverage_le (hf c r) 0
    _ ≤ 2 * uncenteredMaximalFunction μ f x := by
        simp only [sub_zero]
        exact mul_le_mul_right (setLAverage_le_uncenteredMaximalFunction μ f hx) 2

end Pointwise

section GoodLambda

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure X} {D : ℝ≥0}

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- Localization on a Whitney ball `B(x, 4 r)`: if `y ∈ B(x, 11 r)` has `M_u f y ≤ t` and
`cstar = f_{B(x, 32 r)}`, then every `w ∈ B(x, 4 r)` with `(D² + 2) t < M_u f w` satisfies
`t < M_u ((f - cstar) 1_{B(x, 32 r)}) w`. -/
private theorem ball_four_mul_inter_lt_uncenteredMaximalFunction_subset
    [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D) {f : X → F}
    {x y : X} {r : ℝ} (hr : 0 < r) {t : ℝ≥0∞}
    (hy_dist : dist x y < 11 * r) (hy : uncenteredMaximalFunction μ f y ≤ t)
    {cstar : F} (hcstar : ‖cstar‖ₑ ≤ t) :
    ball x (4 * r) ∩ {w | ((D : ℝ≥0∞) ^ 2 + 2) * t < uncenteredMaximalFunction μ f w} ⊆
      {w | t < uncenteredMaximalFunction μ
        ((ball x (32 * r)).indicator fun q ↦ f q - cstar) w} := by
  set Bstar := ball x (32 * r)
  set g : X → F := Bstar.indicator fun w ↦ f w - cstar
  rintro w ⟨hw4, hwt⟩
  obtain ⟨v, s, hwv, hs⟩ := lt_uncenteredMaximalFunction_iff.1 hwt
  have hs_lt : s < 12 * r := by
    by_contra! hs_ge
    have hy4s : y ∈ ball v (4 * s) := by
      rw [mem_ball] at hw4 hwv ⊢
      linarith [dist_triangle y x w, dist_triangle y w v, dist_comm y x, dist_comm w x]
    have hμ4s : μ (ball v (4 * s)) ≤ (D : ℝ≥0∞) ^ 2 * μ (ball v s) := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      simpa [h4] using hD.measure_ball_two_pow_mul_le v s 2
    have hle : ⨍⁻ q in ball v s, ‖f q‖ₑ ∂μ ≤ (D : ℝ≥0∞) ^ 2 * t := by
      calc ⨍⁻ q in ball v s, ‖f q‖ₑ ∂μ
          ≤ (D : ℝ≥0∞) ^ 2 * ⨍⁻ q in ball v (4 * s), ‖f q‖ₑ ∂μ := by
            simpa only [ENNReal.rpow_one] using
              rpow_setLAverage_le_mul_rpow_setLAverage_of_subset (g := fun q ↦ ‖f q‖ₑ)
                zero_le_one (ball_subset_ball (by linarith [pos_of_mem_ball hwv]))
                (hD.measure_ball_ne_top _ _) hμ4s
        _ ≤ (D : ℝ≥0∞) ^ 2 * uncenteredMaximalFunction μ f y :=
            mul_le_mul_right (setLAverage_le_uncenteredMaximalFunction μ f hy4s) _
        _ ≤ (D : ℝ≥0∞) ^ 2 * t := mul_le_mul_right hy _
    exact (hs.trans_le (hle.trans (mul_le_mul_left le_self_add t))).false
  have hvs_sub : ball v s ⊆ Bstar := fun q hq ↦ by
    rw [mem_ball] at hw4 hwv hq ⊢
    linarith [dist_triangle q v w, dist_triangle q w x, dist_comm v w]
  have havg : ⨍⁻ q in ball v s, ‖f q‖ₑ ∂μ ≤ uncenteredMaximalFunction μ g w + t := by
    calc ⨍⁻ q in ball v s, ‖f q‖ₑ ∂μ
        = ⨍⁻ q in ball v s, ‖f q - 0‖ₑ ∂μ := by simp
      _ ≤ (⨍⁻ q in ball v s, ‖f q - cstar‖ₑ ∂μ) + ‖cstar - 0‖ₑ :=
          setLAverage_enorm_sub_le_add_enorm_sub (hD.measure_ball_ne_top _ _) 0 cstar
      _ = (⨍⁻ q in ball v s, ‖g q‖ₑ ∂μ) + ‖cstar‖ₑ := by
          rw [sub_zero]; congr 1
          exact setLAverage_congr_fun measurableSet_ball fun q hq ↦ by
            simp [g, indicator_of_mem (hvs_sub hq)]
      _ ≤ uncenteredMaximalFunction μ g w + t :=
          add_le_add (setLAverage_le_uncenteredMaximalFunction μ g hwv) hcstar
  simp only [mem_ofPred_eq]
  by_contra! hle_t
  have hbound : ⨍⁻ q in ball v s, ‖f q‖ₑ ∂μ ≤ 2 * t := by
    calc ⨍⁻ q in ball v s, ‖f q‖ₑ ∂μ ≤ t + t := havg.trans (add_le_add_left hle_t t)
      _ = 2 * t := (two_mul t).symm
  have h2le : 2 * t ≤ ((D : ℝ≥0∞) ^ 2 + 2) * t := mul_le_mul_left le_add_self t
  exact (hs.trans_le (hbound.trans h2le)).false

/-- Single-ball estimate for the Whitney-ball good-`λ` inequality: if `y ∈ B(x, 11 r)` has
`M_u f y ≤ t` and `z₀ ∈ B(x, 4 r)` has `f^# z₀ ≤ γ t`, then
`μ(B(x, 4 r) ∩ {(D² + 2) t < M_u f}) ≤ D⁷ γ μ(B(x, r))`. -/
private theorem measure_ball_four_mul_inter_lt_uncenteredMaximalFunction_le
    [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D) {f : X → F}
    (hf : ∀ (c : X) (s : ℝ), IntegrableOn f (ball c s) μ) {x y z₀ : X} {r : ℝ} (hr : 0 < r)
    {t γ : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ∞) (hy_dist : dist x y < 11 * r)
    (hy : uncenteredMaximalFunction μ f y ≤ t) (hz₀ : z₀ ∈ ball x (4 * r))
    (hz₀_sharp : sharpMaximalFunction μ f z₀ ≤ γ * t) :
    μ (ball x (4 * r) ∩ {w | ((D : ℝ≥0∞) ^ 2 + 2) * t < uncenteredMaximalFunction μ f w}) ≤
      (D : ℝ≥0∞) ^ 7 * γ * μ (ball x r) := by
  set Bstar := ball x (32 * r)
  set cstar := ⨍ w in Bstar, f w ∂μ
  have hy_star : y ∈ Bstar := by rw [mem_ball, dist_comm]; linarith
  have hz_star : z₀ ∈ Bstar := ball_subset_ball (by linarith) hz₀
  have hcstar : ‖cstar‖ₑ ≤ t := by
    rcases eq_or_ne (μ Bstar) 0 with h0 | h0
    · simp [cstar, setAverage_eq, h0]
    calc ‖cstar‖ₑ = ‖(⨍ w in Bstar, f w ∂μ) - 0‖ₑ := by simp [cstar]
      _ ≤ ⨍⁻ w in Bstar, ‖f w - 0‖ₑ ∂μ :=
          enorm_setAverage_sub_le_setLAverage_enorm_sub (hf x (32 * r)) h0
            (hD.measure_ball_ne_top _ _) 0
      _ ≤ uncenteredMaximalFunction μ f y := by
          simpa using setLAverage_le_uncenteredMaximalFunction μ f hy_star
      _ ≤ t := hy
  set g : X → F := Bstar.indicator fun w ↦ f w - cstar
  have hsub := ball_four_mul_inter_lt_uncenteredMaximalFunction_subset hD hr hy_dist hy hcstar
  have hweak := mul_meas_lt_uncenteredMaximalFunction_le hD g t
  have hμ32 : μ Bstar ≤ (D : ℝ≥0∞) ^ 5 * μ (ball x r) := by
    have h32 : (32 : ℝ) = 2 ^ 5 := by norm_num
    simpa [Bstar, h32] using hD.measure_ball_two_pow_mul_le x r 5
  have hg_int : ∫⁻ w, ‖g w‖ₑ ∂μ ≤ (D : ℝ≥0∞) ^ 5 * (γ * t) * μ (ball x r) := by
    calc ∫⁻ w, ‖g w‖ₑ ∂μ
        = ∫⁻ w in Bstar, ‖f w - cstar‖ₑ ∂μ := by
            rw [← lintegral_indicator measurableSet_ball]
            refine lintegral_congr fun w ↦ ?_
            by_cases hw : w ∈ Bstar <;> simp [g, Bstar, hw]
      _ = μ Bstar * ⨍⁻ w in Bstar, ‖f w - cstar‖ₑ ∂μ :=
          (measure_mul_setLAverage _ (hD.measure_ball_ne_top _ _)).symm
      _ ≤ ((D : ℝ≥0∞) ^ 5 * μ (ball x r)) * (γ * t) :=
          mul_le_mul' hμ32
            ((setLAverage_enorm_sub_setAverage_le_sharpMaximalFunction μ f hz_star).trans hz₀_sharp)
      _ = (D : ℝ≥0∞) ^ 5 * (γ * t) * μ (ball x r) := by ring
  refine (ENNReal.mul_le_mul_iff_right ht0 httop).1 ?_
  calc t * μ (ball x (4 * r) ∩ {w | ((D : ℝ≥0∞) ^ 2 + 2) * t < uncenteredMaximalFunction μ f w})
      ≤ t * μ {w | t < uncenteredMaximalFunction μ g w} := mul_le_mul_right (measure_mono hsub) t
    _ ≤ (D : ℝ≥0∞) ^ 2 * ∫⁻ w, ‖g w‖ₑ ∂μ := hweak
    _ ≤ (D : ℝ≥0∞) ^ 2 * ((D : ℝ≥0∞) ^ 5 * (γ * t) * μ (ball x r)) := mul_le_mul_right hg_int _
    _ = t * ((D : ℝ≥0∞) ^ 7 * γ * μ (ball x r)) := by ring

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] in
/-- Vitali covering of `ΩR = {x ∈ Ω | infDist x Ωᶜ / 10 ≤ R}` by countable pairwise disjoint
Whitney balls `B(x, r(x)) ⊆ Ω` whose `4`-dilates cover `ΩR`. -/
private theorem exists_whitney_vitali_balls [OpensMeasurableSpace X] [μ.IsOpenPosMeasure]
    {Ω : Set X} (hΩ_open : IsOpen Ω) (hΩ_fin : μ Ω ≠ ∞) (hΩ_ne : Ωᶜ.Nonempty) (R : ℕ) :
    let rfun : X → ℝ := fun x ↦ infDist x Ωᶜ / 10
    let ΩR : Set X := {x ∈ Ω | rfun x ≤ R}
    ∃ u ⊆ ΩR, u.Countable ∧ ΩR ⊆ ⋃ x ∈ u, ball x (4 * rfun x) ∧
      (∀ x ∈ u, 0 < rfun x) ∧ ∑' x : u, μ (ball (x : X) (rfun x)) ≤ μ Ω := by
  intro rfun ΩR
  have hΩc_closed : IsClosed Ωᶜ := hΩ_open.isClosed_compl
  have hrpos (x : X) (hx : x ∈ ΩR) : 0 < rfun x :=
    div_pos ((hΩc_closed.notMem_iff_infDist_pos hΩ_ne).1 (by simpa using hx.1)) (by norm_num)
  have hne (x : X) (hx : x ∈ ΩR) : (ball x (rfun x)).Nonempty := ⟨x, mem_ball_self (hrpos x hx)⟩
  obtain ⟨u, huΩ, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun x ↦ ball x (rfun x)) ΩR rfun (3 / 2) (by norm_num)
    (fun x hx ↦ (hrpos x hx).le) (R : ℝ) (fun x hx ↦ hx.2) hne
  have hsub4 : ΩR ⊆ ⋃ x ∈ u, ball x (4 * rfun x) := fun w hw ↦ by
    obtain ⟨x, hx, ⟨z, hz1, hz2⟩, hδ⟩ := hcov w hw
    refine mem_biUnion hx (mem_ball.2 ?_)
    simp only [mem_ball] at hz1 hz2
    have hrx : 0 < rfun x := hrpos x (huΩ hx)
    linarith [dist_triangle w z x, dist_comm w z]
  have hball_sub (x : u) : ball (x : X) (rfun x) ⊆ Ω := fun z hz ↦ by
    by_contra hzΩ
    have hle : infDist (x : X) Ωᶜ ≤ dist (x : X) z := infDist_le_dist_of_mem hzΩ
    rw [mem_ball, dist_comm] at hz
    have hrx : 0 < rfun x := hrpos x (huΩ x.property)
    simp only [rfun] at hz hrx
    linarith
  have hsum : ∑' x : u, μ (ball (x : X) (rfun x)) ≤ μ Ω := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    rw [← measure_biUnion_finset
      (fun (a : u) _ (b : u) _ hab ↦ hdisj a.property b.property (Subtype.coe_injective.ne hab))
      (fun _ _ ↦ measurableSet_ball)]
    exact measure_mono (iUnion₂_subset fun x _ ↦ hball_sub x)
  have hu_cnt : u.Countable := by
    have hc := Summable.countable_support_ennreal (ne_top_of_le_ne_top hΩ_fin hsum)
    rw [Function.support_eq_univ fun x : u ↦
      (isOpen_ball.measure_pos μ (hne x (huΩ x.property))).ne'] at hc
    exact countable_coe_iff.1 (countable_univ_iff.1 hc)
  exact ⟨u, huΩ, hu_cnt, hsub4, fun x hx ↦ hrpos x (huΩ hx), hsum⟩

/-- Fixed-radius exhaustion step for the Whitney-ball good-`λ` inequality: on
`ΩR = {x ∈ Ω | infDist x Ωᶜ / 10 ≤ R}`,
`μ(ΩR ∩ {(D² + 2) t < M_u f} ∩ {f^# ≤ γ t}) ≤ D⁷ γ μ Ω`. -/
private theorem measure_whitney_exhaustion_le
    [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {f : X → F}
    (hf : ∀ (c : X) (s : ℝ), IntegrableOn f (ball c s) μ) {t : ℝ≥0∞} (ht0 : t ≠ 0)
    (httop : t ≠ ∞) (hΩ_fin : μ {x | t < uncenteredMaximalFunction μ f x} ≠ ∞)
    (hΩ_ne : {x | t < uncenteredMaximalFunction μ f x}ᶜ.Nonempty) (γ : ℝ≥0∞) (R : ℕ) :
    let Ω := {x | t < uncenteredMaximalFunction μ f x}
    μ ({x ∈ Ω | infDist x Ωᶜ / 10 ≤ R} ∩
        {x | ((D : ℝ≥0∞) ^ 2 + 2) * t < uncenteredMaximalFunction μ f x} ∩
        {x | sharpMaximalFunction μ f x ≤ γ * t}) ≤
      (D : ℝ≥0∞) ^ 7 * γ * μ Ω := by
  intro Ω
  set rfun : X → ℝ := fun x ↦ infDist x Ωᶜ / 10
  set ΩR : Set X := {x ∈ Ω | rfun x ≤ R}
  obtain ⟨u, _, hu_cnt, hsub4, hpos, hsum⟩ := exists_whitney_vitali_balls
    ((lowerSemicontinuous_uncenteredMaximalFunction μ f).isOpen_preimage t) hΩ_fin hΩ_ne R
  have hterm (x : u) : μ (ball (x : X) (4 * rfun x) ∩
      {w | ((D : ℝ≥0∞) ^ 2 + 2) * t < uncenteredMaximalFunction μ f w} ∩
      {w | sharpMaximalFunction μ f w ≤ γ * t}) ≤
      (D : ℝ≥0∞) ^ 7 * γ * μ (ball (x : X) (rfun x)) := by
    by_cases hex : ∃ z₀ ∈ ball (x : X) (4 * rfun x), sharpMaximalFunction μ f z₀ ≤ γ * t
    · obtain ⟨z₀, hz₀, hz₀s⟩ := hex
      have hrx : 0 < rfun x := hpos x x.property
      have hinf : infDist (x : X) Ωᶜ < 11 * rfun x := by simp only [rfun] at hrx ⊢; linarith
      obtain ⟨y, hyΩc, hydist⟩ := (infDist_lt_iff hΩ_ne).1 hinf
      exact (measure_mono Set.inter_subset_left).trans
        (measure_ball_four_mul_inter_lt_uncenteredMaximalFunction_le hD hf hrx ht0 httop
          hydist (not_lt.1 hyΩc) hz₀ hz₀s)
    · push Not at hex
      have hemp : ball (x : X) (4 * rfun x) ∩
          {w | ((D : ℝ≥0∞) ^ 2 + 2) * t < uncenteredMaximalFunction μ f w} ∩
          {w | sharpMaximalFunction μ f w ≤ γ * t} = ∅ :=
        eq_empty_iff_forall_notMem.2 fun w ⟨⟨hw4, _⟩, hws⟩ ↦ (hex w hw4).not_ge hws
      simp [hemp]
  calc μ (ΩR ∩ {x | ((D : ℝ≥0∞) ^ 2 + 2) * t < uncenteredMaximalFunction μ f x} ∩
          {x | sharpMaximalFunction μ f x ≤ γ * t})
      ≤ μ (⋃ x ∈ u, ball x (4 * rfun x) ∩
          {w | ((D : ℝ≥0∞) ^ 2 + 2) * t < uncenteredMaximalFunction μ f w} ∩
          {w | sharpMaximalFunction μ f w ≤ γ * t}) := by
        refine measure_mono fun w ⟨⟨hwR, hwm⟩, hws⟩ ↦ ?_
        obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 (hsub4 hwR)
        exact mem_iUnion₂.2 ⟨x, hx, ⟨hwx, hwm⟩, hws⟩
    _ ≤ ∑' x : u, μ (ball (x : X) (4 * rfun x) ∩
          {w | ((D : ℝ≥0∞) ^ 2 + 2) * t < uncenteredMaximalFunction μ f w} ∩
          {w | sharpMaximalFunction μ f w ≤ γ * t}) := measure_biUnion_le μ hu_cnt _
    _ ≤ ∑' x : u, ((D : ℝ≥0∞) ^ 7 * γ) * μ (ball (x : X) (rfun x)) := tsum_le_tsum hterm
    _ = ((D : ℝ≥0∞) ^ 7 * γ) * ∑' x : u, μ (ball (x : X) (rfun x)) := ENNReal.tsum_mul_left
    _ ≤ (D : ℝ≥0∞) ^ 7 * γ * μ Ω := mul_le_mul_right hsum _

/-- **Whitney-ball good-`λ` inequality** on a space of homogeneous type: for any `f` integrable
on balls, any `0 < t < ∞` with `μ({t < M_u f}) < ∞` and `{t < M_u f}ᶜ` nonempty, and any
`γ : ℝ≥0∞`,
`μ({(D² + 2) t < M_u f} ∩ {f^# ≤ γ t}) ≤ D⁷ γ μ({t < M_u f})`. -/
theorem measure_lt_uncenteredMaximalFunction_inter_sharpMaximalFunction_le
    [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {f : X → F}
    (hf : ∀ (c : X) (s : ℝ), IntegrableOn f (ball c s) μ) {t : ℝ≥0∞} (ht0 : t ≠ 0)
    (httop : t ≠ ∞) (hΩ_fin : μ {x | t < uncenteredMaximalFunction μ f x} ≠ ∞)
    (hΩ_ne : {x | t < uncenteredMaximalFunction μ f x}ᶜ.Nonempty) (γ : ℝ≥0∞) :
    μ ({x | ((D : ℝ≥0∞) ^ 2 + 2) * t < uncenteredMaximalFunction μ f x} ∩
        {x | sharpMaximalFunction μ f x ≤ γ * t}) ≤
      (D : ℝ≥0∞) ^ 7 * γ * μ {x | t < uncenteredMaximalFunction μ f x} := by
  set Ω : Set X := {x | t < uncenteredMaximalFunction μ f x}
  set ΩR : ℕ → Set X := fun R ↦ {x ∈ Ω | infDist x Ωᶜ / 10 ≤ R}
  have hmono : Monotone ΩR := fun m n hmn x hx ↦ ⟨hx.1, hx.2.trans (by exact_mod_cast hmn)⟩
  have hcover : {x | ((D : ℝ≥0∞) ^ 2 + 2) * t < uncenteredMaximalFunction μ f x} ∩
      {x | sharpMaximalFunction μ f x ≤ γ * t} ⊆
      ⋃ R : ℕ, ΩR R ∩ {x | ((D : ℝ≥0∞) ^ 2 + 2) * t < uncenteredMaximalFunction μ f x} ∩
        {x | sharpMaximalFunction μ f x ≤ γ * t} := fun x ⟨hxm, hxs⟩ ↦ by
    have hxΩ : x ∈ Ω := lt_of_le_of_lt (by
      have h1 : (1 : ℝ≥0∞) ≤ (D : ℝ≥0∞) ^ 2 + 2 := le_trans one_le_two le_add_self
      simpa using mul_le_mul_left h1 t) hxm
    obtain ⟨R, hR⟩ := exists_nat_ge (infDist x Ωᶜ / 10)
    exact mem_iUnion.2 ⟨R, ⟨⟨hxΩ, hR⟩, hxm⟩, hxs⟩
  have hmono' : Monotone fun R : ℕ ↦
      ΩR R ∩ {x | ((D : ℝ≥0∞) ^ 2 + 2) * t < uncenteredMaximalFunction μ f x} ∩
        {x | sharpMaximalFunction μ f x ≤ γ * t} := fun m n hmn ↦
    inter_subset_inter_left _ (inter_subset_inter_left _ (hmono hmn))
  calc μ ({x | ((D : ℝ≥0∞) ^ 2 + 2) * t < uncenteredMaximalFunction μ f x} ∩
          {x | sharpMaximalFunction μ f x ≤ γ * t})
      ≤ μ (⋃ R : ℕ, ΩR R ∩ {x | ((D : ℝ≥0∞) ^ 2 + 2) * t < uncenteredMaximalFunction μ f x} ∩
          {x | sharpMaximalFunction μ f x ≤ γ * t}) := measure_mono hcover
    _ = ⨆ R : ℕ, μ (ΩR R ∩ {x | ((D : ℝ≥0∞) ^ 2 + 2) * t < uncenteredMaximalFunction μ f x} ∩
          {x | sharpMaximalFunction μ f x ≤ γ * t}) := hmono'.measure_iUnion
    _ ≤ (D : ℝ≥0∞) ^ 7 * γ * μ Ω :=
        iSup_le (measure_whitney_exhaustion_le hD hf ht0 httop hΩ_fin hΩ_ne γ)

end GoodLambda

section FeffermanStein

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure X} {D : ℝ≥0}

omit [BorelSpace X] [NormedSpace ℝ F] [CompleteSpace F] in
/-- A function with `∫⁻ ‖f‖ₑ ^ p₀ < ∞` (`1 ≤ p₀`) is integrable on every finite-measure ball of
a doubling space. -/
private theorem integrableOn_ball_of_lintegral_rpow_ne_top [IsLocallyFiniteMeasure μ]
    (hD : IsDoubling μ D) {f : X → F} (hf : AEStronglyMeasurable f μ) {p₀ : ℝ} (hp₀ : 1 ≤ p₀)
    (hfp₀ : ∫⁻ x, ‖f x‖ₑ ^ p₀ ∂μ ≠ ∞) (c : X) (r : ℝ) : IntegrableOn f (ball c r) μ := by
  have : IsFiniteMeasure (μ.restrict (ball c r)) :=
    isFiniteMeasure_restrict.2 (hD.measure_ball_ne_top c r)
  have hp₀0 : ENNReal.ofReal p₀ ≠ 0 := (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hp₀)).ne'
  have hmem : MemLp f (ENNReal.ofReal p₀) (μ.restrict (ball c r)) := by
    refine (memLp_iff_lintegral_rpow_eNorm_lt_top hp₀0 ENNReal.ofReal_ne_top hf.restrict).2 ?_
    rw [ENNReal.toReal_ofReal (zero_le_one.trans hp₀)]
    exact (setLIntegral_le_lintegral _ _).trans_lt hfp₀.lt_top
  exact memLp_one_iff_integrable.1 (hmem.mono_exponent (ENNReal.one_le_ofReal.2 hp₀))

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- Truncated layer-cake finiteness of `M_u f` when `f ∈ L¹(μ)` (`p₀ = 1 < p`). -/
private theorem setLIntegral_meas_lt_uncenteredMaximalFunction_ne_top_one
    [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D) {f : X → F} {p : ℝ} (hp : 1 < p)
    (hf1 : ∫⁻ x, ‖f x‖ₑ ∂μ ≠ ∞) {N : ℝ} (hN : 0 ≤ N) :
    ∫⁻ t in Ioo 0 N, μ {x | ENNReal.ofReal t < uncenteredMaximalFunction μ f x} *
      ENNReal.ofReal (t ^ (p - 1)) ≠ ∞ := by
  have hbound : ∫⁻ t in Ioo 0 N, μ {x | ENNReal.ofReal t < uncenteredMaximalFunction μ f x} *
      ENNReal.ofReal (t ^ (p - 1)) ≤
      ((D : ℝ≥0∞) ^ 2 * ∫⁻ x, ‖f x‖ₑ ∂μ) * ∫⁻ t in Ioo 0 N, ENNReal.ofReal (t ^ (p - 2)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    have hwk := mul_meas_lt_uncenteredMaximalFunction_le hD f (ENNReal.ofReal t)
    have hpow : ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal t * ENNReal.ofReal (t ^ (p - 2)) := by
      rw [← ENNReal.ofReal_mul ht.1.le, ← Real.rpow_one_add' ht.1.le (by linarith)]
      congr 2; ring
    rw [hpow, ← mul_assoc, mul_comm (μ _)]
    exact mul_le_mul_left hwk _
  refine ne_top_of_le_ne_top ?_ hbound
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) hf1) ?_
  rw [lintegral_ofReal_rpow_Ioo (by linarith : (-1 : ℝ) < p - 2) hN]
  exact ENNReal.ofReal_ne_top

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- On a doubling space, for `f` with `∫⁻ ‖f‖ₑ ^ p₀ < ∞` (`1 ≤ p₀ ≤ p`, `1 < p`), the truncated
layer-cake integral of `M_u f` over `(0, N)` is finite. -/
private theorem setLIntegral_meas_lt_uncenteredMaximalFunction_ne_top
    [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D) {f : X → F}
    (hf : AEStronglyMeasurable f μ) {p₀ p : ℝ} (hp₀ : 1 ≤ p₀)
    (hp₀p : p₀ ≤ p) (hp : 1 < p) (hfp₀ : ∫⁻ x, ‖f x‖ₑ ^ p₀ ∂μ ≠ ∞) {N : ℝ} (hN : 0 ≤ N) :
    ∫⁻ t in Ioo 0 N, μ {x | ENNReal.ofReal t < uncenteredMaximalFunction μ f x} *
      ENNReal.ofReal (t ^ (p - 1)) ≠ ∞ := by
  rcases hp₀.eq_or_lt with rfl | hp₀_lt
  · exact setLIntegral_meas_lt_uncenteredMaximalFunction_ne_top_one hD hp (by simpa using hfp₀) hN
  have hMp₀ : ∫⁻ x, uncenteredMaximalFunction μ f x ^ p₀ ∂μ ≠ ∞ := by
    have hst := eLpNorm_uncenteredMaximalFunction_le_of_isDoubling hD f
      (ENNReal.one_lt_ofReal.2 hp₀_lt) ENNReal.ofReal_ne_top
    have hfp : eLpNorm f (ENNReal.ofReal p₀) μ < ∞ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hf,
        ENNReal.toReal_ofReal (zero_le_one.trans hp₀)]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfp₀
    have hMlt : eLpNorm (uncenteredMaximalFunction μ f) (ENNReal.ofReal p₀) μ < ∞ :=
      hst.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp)
    have hM_aesm : AEStronglyMeasurable (uncenteredMaximalFunction μ f) μ :=
      (lowerSemicontinuous_uncenteredMaximalFunction μ f).measurable.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hM_aesm,
      ENNReal.toReal_ofReal (zero_le_one.trans hp₀)] at hMlt
    simp only [eNorm_eq_self] at hMlt
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 (zero_lt_one.trans hp₀_lt))] at hMlt
    exact lt_irrefl ∞ hMlt
  have hJ : ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < uncenteredMaximalFunction μ f x} *
      ENNReal.ofReal (t ^ (p₀ - 1)) ≠ ∞ := by
    have hlc := lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ
      (measurable_uncenteredMaximalFunction μ f).aemeasurable (zero_lt_one.trans hp₀_lt)
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (zero_lt_one.trans hp₀_lt)).ne'] at hlc
    exact hMp₀ hlc
  have hbound : ∫⁻ t in Ioo 0 N, μ {x | ENNReal.ofReal t < uncenteredMaximalFunction μ f x} *
      ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (N ^ (p - p₀)) *
        ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < uncenteredMaximalFunction μ f x} *
          ENNReal.ofReal (t ^ (p₀ - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_).trans
      (lintegral_mono_set Ioo_subset_Ioi_self)
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hN _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc t ^ (p - 1) = t ^ (p - p₀) * t ^ (p₀ - 1) := by
          rw [← Real.rpow_add ht.1]; congr 1; ring
      _ ≤ N ^ (p - p₀) * t ^ (p₀ - 1) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.1.le ht.2.le (sub_nonneg.2 hp₀p))
            (Real.rpow_nonneg ht.1.le _)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ) hbound

/-- Integrating the good-`λ` level-set inequality `m (A s) ≤ K γ m s + σ (γ s)` against
`t ^ (p - 1)` over `(s₀, N)` when `A^p K γ = 1/2`. -/
private theorem setLIntegral_Ioo_mul_rpow_le_half_add {m σ : ℝ → ℝ≥0∞} {A γ p s₀ N : ℝ}
    (hA1 : 1 ≤ A) (hγ : 0 < γ) (hs₀ : 0 ≤ s₀) (hN : s₀ ≤ N) {K : ℝ≥0∞}
    (hσ : Measurable σ)
    (hlevel : ∀ s : ℝ, s₀ / A < s → m (A * s) ≤ K * ENNReal.ofReal γ * m s + σ (γ * s))
    (hconst : ENNReal.ofReal (A ^ p) * (K * ENNReal.ofReal γ) = 2⁻¹) :
    ∫⁻ t in Ioo s₀ N, m t * ENNReal.ofReal (t ^ (p - 1)) ≤
      2⁻¹ * (∫⁻ t in Ioo 0 N, m t * ENNReal.ofReal (t ^ (p - 1))) +
        ENNReal.ofReal (A ^ p) * (ENNReal.ofReal (γ ^ (-p)) *
          ∫⁻ t in Ioi (0 : ℝ), σ t * ENNReal.ofReal (t ^ (p - 1))) := by
  have hA : 0 < A := zero_lt_one.trans_le hA1
  set w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (p - 1))
  -- Rescale the left integral by `t = A s` and the right integral by `t = γ s`.
  have hscale : ∫⁻ t in Ioo s₀ N, m t * w t =
      ENNReal.ofReal (A ^ p) * ∫⁻ s in Ioo (s₀ / A) (N / A), m (A * s) * w s := by
    have h := setLIntegral_comp_mul_left_mul_rpow m hA measurableSet_Ioo (S := Ioo s₀ N)
      (fun s ↦ by
        simp only [mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(div_lt_iff₀' hA).1 h1, (lt_div_iff₀' hA).1 h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨(div_lt_iff₀' hA).2 h1, (lt_div_iff₀' hA).2 h2⟩⟩)
      (fun _ hs ↦ (div_nonneg hs₀ hA.le).trans hs.1.le) (p - 1)
    rw [sub_add_cancel] at h
    rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _),
      ← Real.rpow_add hA, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have hJ : ∫⁻ s in Ioi (0 : ℝ), σ (γ * s) * w s =
      ENNReal.ofReal (γ ^ (-p)) * ∫⁻ t in Ioi (0 : ℝ), σ t * w t := by
    rw [setLIntegral_comp_mul_left_mul_rpow σ hγ measurableSet_Ioi (S := Ioi 0)
      (fun s ↦ (mul_pos_iff_of_pos_left hγ).symm) Ioi_subset_Ici_self, sub_add_cancel]
  have hsubIoo : Ioo (s₀ / A) (N / A) ⊆ Ioo 0 N := fun s hs ↦
    ⟨(div_nonneg hs₀ hA.le).trans_lt hs.1, hs.2.trans_le (div_le_self (hs₀.trans hN) hA1)⟩
  have hσm : Measurable fun s ↦ σ (γ * s) * w s :=
    (hσ.comp (measurable_const.mul measurable_id)).mul (by fun_prop)
  -- Apply the level-set inequality pointwise, pull out `K γ`, and enlarge the integration domains.
  calc ∫⁻ t in Ioo s₀ N, m t * w t
      = ENNReal.ofReal (A ^ p) * ∫⁻ s in Ioo (s₀ / A) (N / A), m (A * s) * w s := hscale
    _ ≤ ENNReal.ofReal (A ^ p) * ∫⁻ s in Ioo (s₀ / A) (N / A),
          ((K * ENNReal.ofReal γ) * (m s * w s) + σ (γ * s) * w s) := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_) _
        calc m (A * s) * w s ≤ (K * ENNReal.ofReal γ * m s + σ (γ * s)) * w s :=
              mul_le_mul_left (hlevel s hs.1) _
          _ = (K * ENNReal.ofReal γ) * (m s * w s) + σ (γ * s) * w s := by ring
    _ = ENNReal.ofReal (A ^ p) * ((K * ENNReal.ofReal γ) *
          (∫⁻ s in Ioo (s₀ / A) (N / A), m s * w s) +
          ∫⁻ s in Ioo (s₀ / A) (N / A), σ (γ * s) * w s) := by
        rw [lintegral_add_right _ hσm, lintegral_const_mul' _ _ (by
          refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
          intro htop
          rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.2 hγ).ne',
            ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hA _)).ne'] at hconst
          exact ENNReal.inv_ne_top.2 two_ne_zero hconst.symm)]
    _ ≤ ENNReal.ofReal (A ^ p) * ((K * ENNReal.ofReal γ) *
          (∫⁻ s in Ioo 0 N, m s * w s) + ∫⁻ s in Ioi (0 : ℝ), σ (γ * s) * w s) :=
        mul_le_mul_right (add_le_add (mul_le_mul_right (lintegral_mono_set hsubIoo) _)
          (lintegral_mono_set (hsubIoo.trans Ioo_subset_Ioi_self))) _
    _ = 2⁻¹ * (∫⁻ s in Ioo 0 N, m s * w s) +
          ENNReal.ofReal (A ^ p) * (ENNReal.ofReal (γ ^ (-p)) *
            ∫⁻ t in Ioi (0 : ℝ), σ t * w t) := by
        rw [mul_add, ← mul_assoc, hconst, hJ]

/-- Simplifies `A^p * ((2 * A^p * D^7)⁻¹)^(-p)` to `A^p * (2 * A^p * D^7)^p` in `ℝ≥0∞`. -/
private theorem ofReal_rpow_mul_inv_rpow_neg {A D p : ℝ} (hA : 0 < A) (hD : 0 < D) :
    ENNReal.ofReal (A ^ p) * ENNReal.ofReal (((2 * A ^ p * D ^ 7)⁻¹) ^ (-p)) =
      ENNReal.ofReal (A ^ p * (2 * A ^ p * D ^ 7) ^ p) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv]

/-- The good-`λ` constant identity `(D² + 2)^p * (D⁷ * (2 (D² + 2)^p D⁷)⁻¹) = 2⁻¹`. -/
private theorem feffermanStein_const_eq_inv_two {D : ℝ≥0} (hD0 : D ≠ 0) (p : ℝ) :
    ENNReal.ofReal (((D : ℝ) ^ 2 + 2) ^ p) *
      ((D : ℝ≥0∞) ^ 7 * ENNReal.ofReal ((2 * ((D : ℝ) ^ 2 + 2) ^ p * (D : ℝ) ^ 7)⁻¹)) = 2⁻¹ := by
  have hDpos : 0 < (D : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hD0)
  have hD7 : (D : ℝ≥0∞) ^ 7 = ENNReal.ofReal ((D : ℝ) ^ 7) := by
    rw [ENNReal.ofReal_pow hDpos.le, ENNReal.ofReal_coe_nnreal]
  rw [hD7,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos]
  congr 1
  field_simp

/-- If `a ≠ ∞` and `a ≤ 2⁻¹ * a + b`, then `a ≤ 2 * b`. -/
private theorem le_two_mul_of_le_inv_two_mul_add {a b : ℝ≥0∞} (ha : a ≠ ∞)
    (h : a ≤ 2⁻¹ * a + b) : a ≤ 2 * b := by
  have hhalf : (2⁻¹ : ℝ≥0∞) * a ≠ ∞ := ENNReal.mul_ne_top (by finiteness) ha
  have hIeq : a = 2⁻¹ * a + 2⁻¹ * a := by
    rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero (by finiteness), one_mul]
  have hsub : 2⁻¹ * a ≤ b := (ENNReal.add_le_add_iff_left hhalf).1 (hIeq.symm.le.trans h)
  calc a = 2 * (2⁻¹ * a) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero (by finiteness), one_mul]
    _ ≤ 2 * b := mul_le_mul_right hsub _

/-- Exhausting `∫⁻ t in Ioi 0, m t * t^(p-1)` by `Ioo 0 N` for an antitone function `m`. -/
private theorem setLIntegral_Ioi_mul_rpow_eq_iSup {m : ℝ → ℝ≥0∞} (hm : Antitone m) (p : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), m t * ENNReal.ofReal (t ^ (p - 1)) =
      ⨆ N : ℕ, ∫⁻ t in Ioo (0 : ℝ) (N : ℝ), m t * ENNReal.ofReal (t ^ (p - 1)) := by
  set w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (p - 1))
  have hU : Ioi (0 : ℝ) = ⋃ N : ℕ, Ioo (0 : ℝ) (N : ℝ) := by
    ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun ht ↦ let ⟨N, hN⟩ := exists_nat_gt t; ⟨N, ht, hN⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  rw [hU, ← lintegral_indicator (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)]
  simp_rw [← lintegral_indicator measurableSet_Ioo]
  rw [← lintegral_iSup]
  · congr 1; ext t
    by_cases ht : t ∈ ⋃ N : ℕ, Ioo (0 : ℝ) (N : ℝ)
    · rw [indicator_of_mem ht]
      refine le_antisymm ?_ (iSup_le fun N ↦ indicator_le_self _ _ t)
      obtain ⟨N, hN⟩ := mem_iUnion.1 ht
      exact le_iSup_of_le N (by rw [indicator_of_mem hN])
    · rw [indicator_of_notMem ht]
      have h0 : ∀ N : ℕ, indicator (Ioo (0 : ℝ) (N : ℝ)) (fun t ↦ m t * w t) t = 0 :=
        fun N ↦ indicator_of_notMem (fun hN ↦ ht (mem_iUnion.2 ⟨N, hN⟩)) _
      exact le_antisymm zero_le (iSup_le fun N ↦ (h0 N).le)
  · exact fun _ ↦ (hm.measurable.mul (by fun_prop)).indicator measurableSet_Ioo
  · exact fun _ _ hab t ↦ indicator_le_indicator_of_subset
      (Ioo_subset_Ioo_right (Nat.cast_le.2 hab)) (fun _ ↦ zero_le) t

/-- Splitting `∫⁻_{Ioo 0 N}` at `s₀ ∈ [0, N]` (the singleton `{s₀}` has Lebesgue measure zero). -/
private theorem setLIntegral_Ioo_split_le (F : ℝ → ℝ≥0∞) {s₀ N : ℝ} :
    ∫⁻ t in Ioo (0 : ℝ) N, F t ≤
      (∫⁻ t in Ioo (0 : ℝ) s₀, F t) + ∫⁻ t in Ioo s₀ N, F t := by
  have hsub : Ioo (0 : ℝ) N ⊆ Ioo (0 : ℝ) s₀ ∪ {s₀} ∪ Ioo s₀ N := fun t ht ↦ by
    rcases lt_trichotomy t s₀ with h | rfl | h
    · exact Or.inl (Or.inl ⟨ht.1, h⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨h, ht.2⟩
  calc ∫⁻ t in Ioo (0 : ℝ) N, F t
      ≤ ∫⁻ t in Ioo (0 : ℝ) s₀ ∪ {s₀} ∪ Ioo s₀ N, F t := lintegral_mono_set hsub
    _ ≤ (∫⁻ t in Ioo (0 : ℝ) s₀ ∪ {s₀}, F t) + ∫⁻ t in Ioo s₀ N, F t := lintegral_union_le _ _ _
    _ ≤ (∫⁻ t in Ioo (0 : ℝ) s₀, F t) + (∫⁻ t in ({s₀} : Set ℝ), F t) +
          ∫⁻ t in Ioo s₀ N, F t := add_le_add_left (lintegral_union_le _ _ _) _
    _ = (∫⁻ t in Ioo (0 : ℝ) s₀, F t) + ∫⁻ t in Ioo s₀ N, F t := by
        rw [setLIntegral_measure_zero ({s₀} : Set ℝ) _ (by simp), add_zero]

/-- Good-`λ` level-set step for `m(A s) ≤ D⁷ γ m(s) + σ(γ s)` at height `s > 0`. -/
private theorem goodLambda_level_step [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {g f : X → F}
    (hg_ball : ∀ (c : X) (r : ℝ), IntegrableOn g (ball c r) μ)
    (hg_sharp : sharpMaximalFunction μ g = sharpMaximalFunction μ f)
    {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    (hΩ_fin : μ {x | ENNReal.ofReal s < uncenteredMaximalFunction μ g x} ≠ ∞)
    (hΩ_ne : {x | ENNReal.ofReal s < uncenteredMaximalFunction μ g x}ᶜ.Nonempty) :
    μ {x | ENNReal.ofReal (((D : ℝ) ^ 2 + 2) * s) < uncenteredMaximalFunction μ g x} ≤
      (D : ℝ≥0∞) ^ 7 * ENNReal.ofReal γ *
        μ {x | ENNReal.ofReal s < uncenteredMaximalFunction μ g x} +
      μ {x | ENNReal.ofReal (γ * s) < sharpMaximalFunction μ f x} := by
  have hgood := measure_lt_uncenteredMaximalFunction_inter_sharpMaximalFunction_le hD hg_ball
    (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top hΩ_fin hΩ_ne (ENNReal.ofReal γ)
  have hAs : ((D : ℝ≥0∞) ^ 2 + 2) * ENNReal.ofReal s =
      ENNReal.ofReal (((D : ℝ) ^ 2 + 2) * s) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) zero_le_two,
      ENNReal.ofReal_pow (NNReal.coe_nonneg D), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
  have hγs : ENNReal.ofReal γ * ENNReal.ofReal s = ENNReal.ofReal (γ * s) :=
    (ENNReal.ofReal_mul hγ.le).symm
  have hsub : {x | ENNReal.ofReal (((D : ℝ) ^ 2 + 2) * s) < uncenteredMaximalFunction μ g x} ⊆
      ({x | ENNReal.ofReal (((D : ℝ) ^ 2 + 2) * s) < uncenteredMaximalFunction μ g x} ∩
        {x | sharpMaximalFunction μ g x ≤ ENNReal.ofReal (γ * s)}) ∪
      {x | ENNReal.ofReal (γ * s) < sharpMaximalFunction μ f x} := fun x hx ↦ by
    by_cases hsx : sharpMaximalFunction μ g x ≤ ENNReal.ofReal (γ * s)
    · exact Or.inl ⟨hx, hsx⟩
    · exact Or.inr (by rw [← hg_sharp]; exact lt_of_not_ge hsx)
  calc μ {x | ENNReal.ofReal (((D : ℝ) ^ 2 + 2) * s) < uncenteredMaximalFunction μ g x}
      ≤ μ ({x | ENNReal.ofReal (((D : ℝ) ^ 2 + 2) * s) < uncenteredMaximalFunction μ g x} ∩
          {x | sharpMaximalFunction μ g x ≤ ENNReal.ofReal (γ * s)}) +
        μ {x | ENNReal.ofReal (γ * s) < sharpMaximalFunction μ f x} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ (D : ℝ≥0∞) ^ 7 * ENNReal.ofReal γ *
          μ {x | ENNReal.ofReal s < uncenteredMaximalFunction μ g x} +
        μ {x | ENNReal.ofReal (γ * s) < sharpMaximalFunction μ f x} := by
        rw [← hAs, ← hγs]; exact add_le_add_left hgood _

/-- If an antitone function `m : ℝ → ℝ≥0∞` has finite integral against `t ^ (p - 1)` on `(0, s)`
for `s > 0`, then `m s ≠ ∞`. -/
private theorem ne_top_of_antitone_setLIntegral_Ioo_ne_top {m : ℝ → ℝ≥0∞} (hm : Antitone m)
    {p s : ℝ} (hs : 0 < s)
    (hI : ∫⁻ t in Ioo (0 : ℝ) s, m t * ENNReal.ofReal (t ^ (p - 1)) ≠ ∞) : m s ≠ ∞ := by
  by_contra htop
  have hge : ∀ t ∈ Ioo (s / 2) s, ∞ ≤ m t * ENNReal.ofReal (t ^ (p - 1)) := fun t ht ↦ by
    have hmt : m t = ∞ := top_unique (htop ▸ hm ht.2.le)
    rw [hmt, ENNReal.top_mul
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ((half_pos hs).trans ht.1) _)).ne']
  have hpos : 0 < volume (Ioo (s / 2) s) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)
  have hinf : ∫⁻ t in Ioo (s / 2) s, m t * ENNReal.ofReal (t ^ (p - 1)) = ∞ :=
    top_unique ((ENNReal.top_mul hpos.ne').symm.trans_le
      ((setLIntegral_const (Ioo (s / 2) s) ∞).symm.trans_le
        (setLIntegral_mono' measurableSet_Ioo hge)))
  exact hI (top_unique (hinf ▸ lintegral_mono_set
    (fun t ht ↦ ⟨(half_pos hs).trans ht.1, ht.2⟩)))

/-- **The Fefferman–Stein inequality on an infinite-measure doubling space**, in `lintegral` form:
for `μ univ = ∞`, `1 ≤ p₀ ≤ p`, `1 < p < ∞`, and `f` with `∫⁻ ‖f‖ₑ ^ p₀ < ∞`,
`∫⁻ (M_u f)^p ≤ C(D, p) ∫⁻ (f^#)^p`. -/
theorem lintegral_uncenteredMaximalFunction_rpow_le_lintegral_sharpMaximalFunction_rpow
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    (huniv : μ univ = ∞) {f : X → F} (hf : AEStronglyMeasurable f μ) {p₀ p : ℝ} (hp₀ : 1 ≤ p₀)
    (hp₀p : p₀ ≤ p) (hp : 1 < p) (hfp₀ : ∫⁻ x, ‖f x‖ₑ ^ p₀ ∂μ ≠ ∞) :
    ∫⁻ x, uncenteredMaximalFunction μ f x ^ p ∂μ ≤
      ENNReal.ofReal (2 * ((D : ℝ) ^ 2 + 2) ^ p *
        (2 * ((D : ℝ) ^ 2 + 2) ^ p * (D : ℝ) ^ 7) ^ p) *
        ∫⁻ x, sharpMaximalFunction μ f x ^ p ∂μ := by
  rcases eq_or_ne D 0 with rfl | hD0
  · simp [uncenteredMaximalFunction_eq_zero_of_isDoubling_zero hD f,
      ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hDpos : 0 < (D : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hD0)
  set A : ℝ := (D : ℝ) ^ 2 + 2
  have hA1 : 1 ≤ A := by simp only [A]; nlinarith
  set γ : ℝ := (2 * A ^ p * (D : ℝ) ^ 7)⁻¹
  have hγ : 0 < γ := by positivity
  set m : ℝ → ℝ≥0∞ := fun t ↦ μ {x | ENNReal.ofReal t < uncenteredMaximalFunction μ f x}
  set σ : ℝ → ℝ≥0∞ := fun t ↦ μ {x | ENNReal.ofReal t < sharpMaximalFunction μ f x}
  set w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (p - 1))
  set J := ∫⁻ t in Ioi (0 : ℝ), σ t * w t
  have hm : Antitone m := fun s t hst ↦ measure_mono fun x hx ↦
    (ENNReal.ofReal_le_ofReal hst).trans_lt hx
  have hσ : Antitone σ := fun s t hst ↦ measure_mono fun x hx ↦
    (ENNReal.ofReal_le_ofReal hst).trans_lt hx
  -- Good-`λ` at every height `s > 0`: `m s < ∞ = μ univ`, so `{M_u f > s}ᶜ` is nonempty.
  have hlevel : ∀ s : ℝ, 0 / A < s →
      m (A * s) ≤ (D : ℝ≥0∞) ^ 7 * ENNReal.ofReal γ * m s + σ (γ * s) := by
    intro s hs; rw [zero_div] at hs
    have hΩ_fin : m s ≠ ∞ := ne_top_of_antitone_setLIntegral_Ioo_ne_top hm hs
      (setLIntegral_meas_lt_uncenteredMaximalFunction_ne_top hD hf hp₀ hp₀p hp hfp₀ hs.le)
    have hΩ_ne : {x | ENNReal.ofReal s < uncenteredMaximalFunction μ f x}ᶜ.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
      exact hΩ_fin (by simp [m, hemp, huniv])
    exact goodLambda_level_step hD (integrableOn_ball_of_lintegral_rpow_ne_top hD hf hp₀ hfp₀)
      rfl hs hγ hΩ_fin hΩ_ne
  have htrunc (N : ℕ) : ∫⁻ t in Ioo (0 : ℝ) (N : ℝ), m t * w t ≤
      2 * (ENNReal.ofReal (A ^ p) * (ENNReal.ofReal (γ ^ (-p)) * J)) :=
    le_two_mul_of_le_inv_two_mul_add
      (setLIntegral_meas_lt_uncenteredMaximalFunction_ne_top hD hf hp₀ hp₀p hp hfp₀
        (Nat.cast_nonneg N))
      (setLIntegral_Ioo_mul_rpow_le_half_add hA1 hγ le_rfl (Nat.cast_nonneg N) hσ.measurable
        hlevel (feffermanStein_const_eq_inv_two hD0 p))
  rw [lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ
      (measurable_uncenteredMaximalFunction μ f).aemeasurable hp0,
    lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ
      (measurable_sharpMaximalFunction μ f).aemeasurable hp0]
  have hconst : 2 * (ENNReal.ofReal (A ^ p) * ENNReal.ofReal (γ ^ (-p))) =
      ENNReal.ofReal (2 * A ^ p * (2 * A ^ p * (D : ℝ) ^ 7) ^ p) := by
    rw [ofReal_rpow_mul_inv_rpow_neg (zero_lt_one.trans_le hA1) hDpos,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, ← mul_assoc]
  calc ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), m t * w t
      ≤ ENNReal.ofReal p * (2 * (ENNReal.ofReal (A ^ p) * (ENNReal.ofReal (γ ^ (-p)) * J))) :=
        mul_le_mul_right (by rw [setLIntegral_Ioi_mul_rpow_eq_iSup hm p]; exact iSup_le htrunc) _
    _ = ENNReal.ofReal (2 * A ^ p * (2 * A ^ p * (D : ℝ) ^ 7) ^ p) * (ENNReal.ofReal p * J) := by
        rw [← hconst]; ring

/-- **The Fefferman–Stein inequality for `M_u f` in `eLpNorm` form** on an infinite-measure
doubling space. -/
theorem eLpNorm_uncenteredMaximalFunction_le_eLpNorm_sharpMaximalFunction_of_isDoubling
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    (huniv : μ univ = ∞) {f : X → F} {p₀ p : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₀p : p₀ ≤ p)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hf : MemLp f p₀ μ) :
    eLpNorm (uncenteredMaximalFunction μ f) p μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ p.toReal⁻¹ * ((D : ℝ) ^ 2 + 2) *
        (2 * ((D : ℝ) ^ 2 + 2) ^ p.toReal * (D : ℝ) ^ 7)) *
        eLpNorm (sharpMaximalFunction μ f) p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hp₀_top : p₀ ≠ ∞ := ne_top_of_le_ne_top hp_top hp₀p
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hp₀r : 1 ≤ p₀.toReal := by simpa using ENNReal.toReal_mono hp₀_top hp₀
  have hp₀pr : p₀.toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hp₀p
  have hfp₀ : ∫⁻ x, ‖f x‖ₑ ^ p₀.toReal ∂μ ≠ ∞ :=
    ((memLp_iff_lintegral_rpow_eNorm_lt_top hp₀0 hp₀_top hf.aestronglyMeasurable).1 hf).ne
  have h := lintegral_uncenteredMaximalFunction_rpow_le_lintegral_sharpMaximalFunction_rpow hD
    huniv hf.aestronglyMeasurable hp₀r hp₀pr hpr hfp₀
  have hM_aesm : AEStronglyMeasurable (uncenteredMaximalFunction μ f) μ :=
    (lowerSemicontinuous_uncenteredMaximalFunction μ f).measurable.aestronglyMeasurable
  have hS_aesm : AEStronglyMeasurable (sharpMaximalFunction μ f) μ :=
    (lowerSemicontinuous_sharpMaximalFunction μ f).measurable.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hM_aesm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hS_aesm]
  simp only [eNorm_eq_self, one_div]
  calc (∫⁻ x, uncenteredMaximalFunction μ f x ^ p.toReal ∂μ) ^ p.toReal⁻¹
      ≤ (ENNReal.ofReal (2 * ((D : ℝ) ^ 2 + 2) ^ p.toReal *
          (2 * ((D : ℝ) ^ 2 + 2) ^ p.toReal * (D : ℝ) ^ 7) ^ p.toReal) *
          ∫⁻ x, sharpMaximalFunction μ f x ^ p.toReal ∂μ) ^ p.toReal⁻¹ :=
        ENNReal.rpow_le_rpow h (inv_nonneg.2 (zero_le_one.trans hpr.le))
    _ = ENNReal.ofReal ((2 : ℝ) ^ p.toReal⁻¹ * ((D : ℝ) ^ 2 + 2) *
          (2 * ((D : ℝ) ^ 2 + 2) ^ p.toReal * (D : ℝ) ^ 7)) *
          (∫⁻ x, sharpMaximalFunction μ f x ^ p.toReal ∂μ) ^ p.toReal⁻¹ := by
        have hpos : 0 < p.toReal := zero_lt_one.trans hpr
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hpos.le),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.2 hpos.le),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          mul_inv_cancel₀ hpos.ne', Real.rpow_one, Real.rpow_one]

/-- **The Fefferman–Stein inequality on an infinite-measure doubling space**, in `eLpNorm` form:
for `1 < p < ∞` and `f ∈ L^{p₀}(μ)` (`1 ≤ p₀ ≤ p`), `‖f‖_p ≤ C(D, p) ‖f^#‖_p`. -/
theorem eLpNorm_le_eLpNorm_sharpMaximalFunction_of_isDoubling
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    (huniv : μ univ = ∞) {f : X → F} {p₀ p : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₀p : p₀ ≤ p)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hf : MemLp f p₀ μ) :
    eLpNorm f p μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ p.toReal⁻¹ * ((D : ℝ) ^ 2 + 2) *
        (2 * ((D : ℝ) ^ 2 + 2) ^ p.toReal * (D : ℝ) ^ 7)) *
        eLpNorm (sharpMaximalFunction μ f) p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp₀_top : p₀ ≠ ∞ := ne_top_of_le_ne_top hp_top hp₀p
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hp₀r : 1 ≤ p₀.toReal := by simpa using ENNReal.toReal_mono hp₀_top hp₀
  have hfp₀ : ∫⁻ x, ‖f x‖ₑ ^ p₀.toReal ∂μ ≠ ∞ :=
    ((memLp_iff_lintegral_rpow_eNorm_lt_top hp₀0 hp₀_top hf.aestronglyMeasurable).1 hf).ne
  have hloc : LocallyIntegrable f μ := fun x ↦
    ⟨ball x 1, ball_mem_nhds x one_pos,
      integrableOn_ball_of_lintegral_rpow_ne_top hD hf.aestronglyMeasurable hp₀r hfp₀ x 1⟩
  have hae : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ uncenteredMaximalFunction μ f x := by
    filter_upwards [ae_forall_lt_exists_ball_lt_setLAverage hD hloc 0 one_pos] with x hx
    refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
    obtain ⟨r, ⟨hr0, _⟩, hlt⟩ := hx t (by simpa using ht)
    simp only [sub_zero] at hlt
    exact hlt.le.trans (setLAverage_le_uncenteredMaximalFunction μ f (mem_ball_self hr0))
  have hM_aesm : AEStronglyMeasurable (uncenteredMaximalFunction μ f) μ :=
    (lowerSemicontinuous_uncenteredMaximalFunction μ f).measurable.aestronglyMeasurable
  have hle : eLpNorm f p μ ≤ eLpNorm (uncenteredMaximalFunction μ f) p μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hM_aesm]
    simp only [eNorm_eq_self]
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
    filter_upwards [hae] with x hx using ENNReal.rpow_le_rpow hx ENNReal.toReal_nonneg
  exact hle.trans
    (eLpNorm_uncenteredMaximalFunction_le_eLpNorm_sharpMaximalFunction_of_isDoubling
      hD huniv hp₀ hp₀p hp hp_top hf)

omit [CompleteSpace F] in
/-- On a finite-measure doubling space, the mean oscillation `⨍⁻ ‖f - ⨍ f‖ₑ` is finite and
bounded pointwise by `f^# x`, so `μ univ * (⨍⁻ ‖f - ⨍ f‖ₑ)^p ≤ ∫⁻ (f^#)^p`. -/
private theorem measure_univ_mul_laverage_sub_average_rpow_le
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    (huniv : μ univ ≠ ∞) (hμ0 : μ univ ≠ 0) {f : X → F} (hf : Integrable f μ)
    {p : ℝ} (hp0 : 0 < p) :
    let a₀ := ⨍⁻ x, ‖f x - ⨍ z, f z ∂μ‖ₑ ∂μ
    a₀ ≠ ∞ ∧ μ univ * a₀ ^ p ≤ ∫⁻ x, sharpMaximalFunction μ f x ^ p ∂μ := by
  intro a₀
  have : IsFiniteMeasure μ := ⟨huniv.lt_top⟩
  have hne : Nonempty X := by
    by_contra h; rw [not_nonempty_iff] at h; exact hμ0 (by simp [Set.eq_empty_of_isEmpty])
  obtain ⟨x₀⟩ := hne
  obtain ⟨R₀, hR₀⟩ :=
    (Metric.isBounded_iff_subset_ball x₀).1 ((measure_univ_lt_top_iff_isBounded hD).1 huniv.lt_top)
  have huniv_ball : (univ : Set X) = ball x₀ R₀ := Subset.antisymm hR₀ (subset_univ _)
  have ha₀_le (x : X) : a₀ ≤ sharpMaximalFunction μ f x := by
    have havg : (⨍ z in ball x₀ R₀, f z ∂μ) = ⨍ z, f z ∂μ := by
      rw [← huniv_ball, Measure.restrict_univ]
    have hx : x ∈ ball x₀ R₀ := by rw [← huniv_ball]; trivial
    have h := setLAverage_enorm_sub_setAverage_le_sharpMaximalFunction μ f hx
    rwa [havg, ← huniv_ball, Measure.restrict_univ] at h
  have ha₀_fin : a₀ ≠ ∞ := by
    simp only [a₀, laverage_eq]
    exact ENNReal.div_ne_top (hf.sub (integrable_const _)).2.ne hμ0
  refine ⟨ha₀_fin, ?_⟩
  calc μ univ * a₀ ^ p = ∫⁻ _ : X, a₀ ^ p ∂μ := by rw [lintegral_const, mul_comm]
    _ ≤ ∫⁻ x, sharpMaximalFunction μ f x ^ p ∂μ :=
        lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (ha₀_le x) hp0.le

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- On a finite-measure doubling space, the superlevel set `{M_u g > s}` has nonempty complement
whenever `s > D² (⨍⁻ ‖g‖ₑ)`. -/
private theorem compl_set_lt_uncenteredMaximalFunction_nonempty_of_gt
    [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D) (huniv : μ univ ≠ ∞) (hμ0 : μ univ ≠ 0)
    (hD0 : D ≠ 0) {g : X → F} (ha₀_fin : (⨍⁻ x, ‖g x‖ₑ ∂μ) ≠ ∞)
    {s : ℝ} (hs_gt : (D : ℝ) ^ 2 * (⨍⁻ x, ‖g x‖ₑ ∂μ).toReal < s) :
    {x | ENNReal.ofReal s < uncenteredMaximalFunction μ g x}ᶜ.Nonempty := by
  have hDpos : 0 < (D : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hD0)
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
  have hwk := mul_meas_lt_uncenteredMaximalFunction_le hD g (ENNReal.ofReal s)
  rw [hemp] at hwk
  have hint_eq : ∫⁻ x, ‖g x‖ₑ ∂μ = (⨍⁻ x, ‖g x‖ₑ ∂μ) * μ univ := by
    rw [laverage_eq]; exact (ENNReal.div_mul_cancel hμ0 huniv).symm
  rw [hint_eq, ← mul_assoc] at hwk
  have hle_s : ENNReal.ofReal s ≤ (D : ℝ≥0∞) ^ 2 * (⨍⁻ x, ‖g x‖ₑ ∂μ) := by
    by_contra hlt; push Not at hlt
    exact (ENNReal.mul_lt_mul_left hμ0 huniv hlt).not_ge hwk
  have hDa : (D : ℝ≥0∞) ^ 2 * (⨍⁻ x, ‖g x‖ₑ ∂μ) =
      ENNReal.ofReal ((D : ℝ) ^ 2 * (⨍⁻ x, ‖g x‖ₑ ∂μ).toReal) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hDpos.le,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal ha₀_fin]
  rw [hDa] at hle_s
  exact hs_gt.not_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle_s)

/-- Integrating a good-`λ` inequality above threshold `s₀ ≥ 0` together with the trivial bound
`m ≤ M₀` on `(0, s₀)` against `t ^ (p - 1)` over `(0, ∞)`. -/
private theorem setLIntegral_Ioi_le_of_goodLambda_above {m σ : ℝ → ℝ≥0∞}
    (hm : Antitone m) (hσ : Antitone σ) {A γ p s₀ : ℝ} (hA1 : 1 ≤ A) (hγ : 0 < γ)
    (hs₀ : 0 ≤ s₀) (hp : 1 < p) {K M₀ : ℝ≥0∞}
    (hm_le : ∀ t, m t ≤ M₀)
    (hfin : ∀ N : ℕ, ∫⁻ t in Ioo (0 : ℝ) (N : ℝ), m t * ENNReal.ofReal (t ^ (p - 1)) ≠ ∞)
    (hlevel : ∀ s : ℝ, s₀ / A < s → m (A * s) ≤ K * ENNReal.ofReal γ * m s + σ (γ * s))
    (hconst : ENNReal.ofReal (A ^ p) * (K * ENNReal.ofReal γ) = 2⁻¹) :
    ∫⁻ t in Ioi (0 : ℝ), m t * ENNReal.ofReal (t ^ (p - 1)) ≤
      2 * (M₀ * ENNReal.ofReal (s₀ ^ p / p) +
        ENNReal.ofReal (A ^ p) * (ENNReal.ofReal (γ ^ (-p)) *
          ∫⁻ t in Ioi (0 : ℝ), σ t * ENNReal.ofReal (t ^ (p - 1)))) := by
  set w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (p - 1))
  set J := ∫⁻ t in Ioi (0 : ℝ), σ t * w t
  have hlow : ∫⁻ t in Ioo (0 : ℝ) s₀, m t * w t ≤ M₀ * ENNReal.ofReal (s₀ ^ p / p) := by
    calc ∫⁻ t in Ioo (0 : ℝ) s₀, m t * w t
        ≤ ∫⁻ t in Ioo (0 : ℝ) s₀, M₀ * w t :=
          setLIntegral_mono' measurableSet_Ioo fun t _ ↦ mul_le_mul_left (hm_le t) _
      _ = M₀ * ∫⁻ t in Ioo (0 : ℝ) s₀, w t := lintegral_const_mul _ (by fun_prop)
      _ = M₀ * ENNReal.ofReal (s₀ ^ p / p) := by
          rw [lintegral_ofReal_rpow_Ioo (by linarith : (-1 : ℝ) < p - 1) hs₀, sub_add_cancel]
  rw [setLIntegral_Ioi_mul_rpow_eq_iSup hm p]
  refine iSup_le fun N ↦ ?_
  by_cases hNs₀ : (N : ℝ) ≤ s₀
  · exact (lintegral_mono_set (Ioo_subset_Ioo_right hNs₀)).trans
      (hlow.trans (le_trans le_self_add (le_mul_of_one_le_left zero_le one_le_two)))
  · push Not at hNs₀
    refine le_two_mul_of_le_inv_two_mul_add (hfin N) ?_
    have hhigh := setLIntegral_Ioo_mul_rpow_le_half_add hA1 hγ hs₀ hNs₀.le hσ.measurable
      hlevel hconst
    calc ∫⁻ t in Ioo (0 : ℝ) (N : ℝ), m t * w t
        ≤ (∫⁻ t in Ioo (0 : ℝ) s₀, m t * w t) + ∫⁻ t in Ioo s₀ (N : ℝ), m t * w t :=
          setLIntegral_Ioo_split_le (fun t ↦ m t * w t)
      _ ≤ M₀ * ENNReal.ofReal (s₀ ^ p / p) +
            (2⁻¹ * (∫⁻ t in Ioo (0 : ℝ) (N : ℝ), m t * w t) +
              ENNReal.ofReal (A ^ p) * (ENNReal.ofReal (γ ^ (-p)) * J)) := add_le_add hlow hhigh
      _ = 2⁻¹ * (∫⁻ t in Ioo (0 : ℝ) (N : ℝ), m t * w t) +
            (M₀ * ENNReal.ofReal (s₀ ^ p / p) +
              ENNReal.ofReal (A ^ p) * (ENNReal.ofReal (γ ^ (-p)) * J)) := by ring

/-- Combines the low-height `s₀` term and the good-`λ` layer-cake tail into the final
finite-measure Fefferman–Stein bound. -/
private theorem feffermanStein_finite_combine {D p : ℝ} (hDpos : 0 < D) (hp0 : 0 < p)
    {μU a₀ I J S : ℝ≥0∞} (ha₀_fin : a₀ ≠ ∞) (ha₀_int : μU * a₀ ^ p ≤ S)
    (hJ_eq : ENNReal.ofReal p * J = S)
    (hIoi : I ≤ 2 * (μU * ENNReal.ofReal (((D ^ 2 + 2) * D ^ 2 * a₀.toReal) ^ p / p) +
      ENNReal.ofReal ((D ^ 2 + 2) ^ p) *
        (ENNReal.ofReal (((2 * (D ^ 2 + 2) ^ p * D ^ 7)⁻¹) ^ (-p)) * J))) :
    ENNReal.ofReal p * I ≤
      ENNReal.ofReal (2 * (((D ^ 2 + 2) * D ^ 2) ^ p +
        (D ^ 2 + 2) ^ p * (2 * (D ^ 2 + 2) ^ p * D ^ 7) ^ p)) * S := by
  set A : ℝ := D ^ 2 + 2
  have hA : 0 < A := by positivity
  set s₀ : ℝ := A * D ^ 2 * a₀.toReal
  have hs₀_term : ENNReal.ofReal p * (μU * ENNReal.ofReal (s₀ ^ p / p)) ≤
      ENNReal.ofReal ((A * D ^ 2) ^ p) * S := by
    have hp_mul : ENNReal.ofReal p * ENNReal.ofReal (s₀ ^ p / p) = ENNReal.ofReal (s₀ ^ p) := by
      rw [← ENNReal.ofReal_mul hp0.le, mul_div_cancel₀ _ hp0.ne']
    have hs₀_pow : ENNReal.ofReal (s₀ ^ p) = ENNReal.ofReal ((A * D ^ 2) ^ p) * a₀ ^ p := by
      have hs₀p : s₀ ^ p = (A * D ^ 2) ^ p * a₀.toReal ^ p :=
        Real.mul_rpow (by positivity) ENNReal.toReal_nonneg
      rw [hs₀p, ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le, ENNReal.ofReal_toReal ha₀_fin]
    calc ENNReal.ofReal p * (μU * ENNReal.ofReal (s₀ ^ p / p))
        = ENNReal.ofReal ((A * D ^ 2) ^ p) * (μU * a₀ ^ p) := by
          rw [mul_left_comm, hp_mul, hs₀_pow]; ring
      _ ≤ ENNReal.ofReal ((A * D ^ 2) ^ p) * S := mul_le_mul_right ha₀_int _
  calc ENNReal.ofReal p * I
      ≤ ENNReal.ofReal p * (2 * (μU * ENNReal.ofReal (s₀ ^ p / p) +
          ENNReal.ofReal (A ^ p) *
            (ENNReal.ofReal (((2 * A ^ p * D ^ 7)⁻¹) ^ (-p)) * J))) := mul_le_mul_right hIoi _
    _ = 2 * (ENNReal.ofReal p * (μU * ENNReal.ofReal (s₀ ^ p / p)) +
          (ENNReal.ofReal (A ^ p) * ENNReal.ofReal (((2 * A ^ p * D ^ 7)⁻¹) ^ (-p))) *
            (ENNReal.ofReal p * J)) := by ring
    _ ≤ 2 * (ENNReal.ofReal ((A * D ^ 2) ^ p) * S +
          ENNReal.ofReal (A ^ p * (2 * A ^ p * D ^ 7) ^ p) * S) := by
        rw [ofReal_rpow_mul_inv_rpow_neg hA hDpos, hJ_eq]
        exact mul_le_mul_right (add_le_add_left hs₀_term _) _
    _ = ENNReal.ofReal (2 * ((A * D ^ 2) ^ p + A ^ p * (2 * A ^ p * D ^ 7) ^ p)) * S := by
        rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]

/-- **The Fefferman–Stein inequality on a finite-measure doubling space**, in `lintegral` form:
for `μ univ < ∞`, `1 < p < ∞`, and integrable `f`,
`∫⁻ (M_u (f - ⨍ f))^p ≤ C(D, p) ∫⁻ (f^#)^p`. -/
theorem lintegral_uncenteredMaximalFunction_sub_average_rpow_le
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    (huniv : μ univ ≠ ∞) {f : X → F} (hf : Integrable f μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, uncenteredMaximalFunction μ (fun y ↦ f y - ⨍ z, f z ∂μ) x ^ p ∂μ ≤
      ENNReal.ofReal (2 * ((((D : ℝ) ^ 2 + 2) * (D : ℝ) ^ 2) ^ p +
        ((D : ℝ) ^ 2 + 2) ^ p * (2 * ((D : ℝ) ^ 2 + 2) ^ p * (D : ℝ) ^ 7) ^ p)) *
        ∫⁻ x, sharpMaximalFunction μ f x ^ p ∂μ := by
  rcases eq_or_ne D 0 with rfl | hD0
  · simp [uncenteredMaximalFunction_eq_zero_of_isDoubling_zero hD,
      ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)]
  rcases eq_or_ne (μ univ) 0 with hμ0 | hμ0
  · simp [Measure.measure_univ_eq_zero.1 hμ0]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hDpos : 0 < (D : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hD0)
  have : IsFiniteMeasure μ := ⟨huniv.lt_top⟩
  set g : X → F := fun y ↦ f y - ⨍ z, f z ∂μ
  have hg_int : Integrable g μ := hf.sub (integrable_const _)
  have hg_sharp : sharpMaximalFunction μ g = sharpMaximalFunction μ f := by
    simpa [g, sub_eq_add_neg] using
      sharpMaximalFunction_add_const hf.aestronglyMeasurable (-(⨍ z, f z ∂μ))
  set a₀ : ℝ≥0∞ := ⨍⁻ x, ‖g x‖ₑ ∂μ
  obtain ⟨ha₀_fin, ha₀_int⟩ := measure_univ_mul_laverage_sub_average_rpow_le hD huniv hμ0 hf hp0
  set A : ℝ := (D : ℝ) ^ 2 + 2
  have hA1 : 1 ≤ A := by simp only [A]; nlinarith
  set γ : ℝ := (2 * A ^ p * (D : ℝ) ^ 7)⁻¹
  have hγ : 0 < γ := by positivity
  set s₀ : ℝ := A * (D : ℝ) ^ 2 * a₀.toReal
  have hs₀ : 0 ≤ s₀ := by positivity
  set m : ℝ → ℝ≥0∞ := fun t ↦ μ {x | ENNReal.ofReal t < uncenteredMaximalFunction μ g x}
  set σ : ℝ → ℝ≥0∞ := fun t ↦ μ {x | ENNReal.ofReal t < sharpMaximalFunction μ f x}
  set w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (p - 1))
  set J := ∫⁻ t in Ioi (0 : ℝ), σ t * w t
  have hm : Antitone m := fun s t hst ↦ measure_mono fun x hx ↦
    (ENNReal.ofReal_le_ofReal hst).trans_lt hx
  have hσ : Antitone σ := fun s t hst ↦ measure_mono fun x hx ↦
    (ENNReal.ofReal_le_ofReal hst).trans_lt hx
  -- Good-`λ` for `s > s₀ / A = D² a₀`, and trivial `m ≤ μ univ` bound on `(0, s₀)`.
  have hlevel : ∀ s : ℝ, s₀ / A < s →
      m (A * s) ≤ (D : ℝ≥0∞) ^ 7 * ENNReal.ofReal γ * m s + σ (γ * s) := fun s hs ↦ by
    have hs_gt : (D : ℝ) ^ 2 * a₀.toReal < s := by
      have hdiv : s₀ / A = (D : ℝ) ^ 2 * a₀.toReal := by
        simp only [s₀]; field_simp [(zero_lt_one.trans_le hA1).ne']
      rwa [hdiv] at hs
    exact goodLambda_level_step hD (fun _ _ ↦ hg_int.integrableOn) hg_sharp
      (lt_of_le_of_lt (by positivity) hs_gt) hγ
      (ne_top_of_le_ne_top huniv (measure_mono (subset_univ _)))
      (compl_set_lt_uncenteredMaximalFunction_nonempty_of_gt hD huniv hμ0 hD0 ha₀_fin hs_gt)
  have hIoi := setLIntegral_Ioi_le_of_goodLambda_above hm hσ hA1 hγ hs₀ hp
    (fun _ ↦ measure_mono (subset_univ _))
    (fun N ↦ setLIntegral_meas_lt_uncenteredMaximalFunction_ne_top hD hg_int.aestronglyMeasurable
      le_rfl hp.le hp (by simpa using hg_int.2.ne) (Nat.cast_nonneg N))
    hlevel (feffermanStein_const_eq_inv_two hD0 p)
  rw [lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ
      (measurable_uncenteredMaximalFunction μ g).aemeasurable hp0]
  exact feffermanStein_finite_combine hDpos hp0 ha₀_fin ha₀_int
    (lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ
      (measurable_sharpMaximalFunction μ f).aemeasurable hp0).symm hIoi

end FeffermanStein

end TauCeti
