/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Asymptotics.RegularVariation.Karamata
import TauCeti.Analysis.Asymptotics.RegularVariation.Laplace
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# The Abelian estimate and truncated moments for a regularly varying tail

Let `F` be a probability measure on `ℝ≥0` whose tail `tailFn F x = F((x, ∞))` is regularly
varying with index `-α`, `α < 1`. Writing the Laplace transform through the tail,
`1 - F̂(s) = s ∫₀^∞ F((v, ∞)) e^{-sv} dv`, the Abelian theorem for regularly varying functions
gives `1 - F̂(s) ∼ Γ(1 - α) F((1/s, ∞))` as `s ↓ 0`. This is the estimate behind the asymptotics
of the renewal function of a law with infinite mean, and behind the stable limit of sums of such
laws.

For a finite measure `F` with a regularly varying tail, the file also bounds quantities at a
threshold by the tail there, uniformly in the threshold. The tails at the proportional thresholds
`c x` and `x` are comparable, and for an index `-α` the truncated moment of order `t > α` at `y` is
at most a constant multiple of `y ^ t F((y, ∞))`. Both bounds enter the Fuk–Nagaev inequality for
sums with a truncated maximum.

Conversely, for a measurable `A`, regularly varying with positive index, the file constructs a
finite measure on `ℝ≥0` with an explicit density and with tail asymptotic to `1 / A`.

## Main results

* `TauCeti.IsRegularlyVarying.measure_singleton_zero_lt_one`: a probability measure with a
  regularly varying tail is not concentrated at `0`.
* `TauCeti.tendsto_one_sub_laplaceTransform_div_tailFn`: **the Abelian estimate**
  `(1 - F̂(s)) / F((1/s, ∞)) → Γ(1 - α)` as `s ↓ 0`, for a regularly varying tail of index `-α`
  with `α < 1`.
* `TauCeti.tendsto_laplaceTransform_div_pow`: if moreover `n F((a n, ∞)) → 1`, then
  `F̂(l / a n) ^ n → exp (-Γ(1 - α) l ^ α)` for `l > 0`.
* `TauCeti.exists_tailFn_mul_le_mul_tailFn`: a regularly varying tail at `c x` is at most a
  constant multiple of the tail at `x`, for every `c > 0` and every `x`.
* `TauCeti.exists_setIntegral_rpow_le_mul_tailFn`: for a regularly varying tail of index `-α`
  and `t > α`, the truncated moments are dominated by the tail,
  `∫_{u ≤ y} u ^ t dF ≤ K y ^ t F((y, ∞))` for all `y > 0` (by the layer-cake formula and
  Karamata's theorem).
* `TauCeti.IsRegularlyVarying.exists_measure_map_coe_eq_withDensity`: for `A` measurable and
  regularly varying with index `α > 0`, the measure with density `α / (t * A t)` on some `(x₀, ∞)`
  is finite and has tail asymptotic to `1 / A`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, §8.1.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, volume II,
  second edition, Wiley, 1971, §XIII.5.
* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron.
  J. Probab. 24 (2019), paper no. 72, Remark 10.1 and Lemma 10.2 (there for a law on
  the integers and increasing `A`; the density `α / (t * A t)` used here is a continuous analogue).
-/

public section

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace TauCeti

/-- A probability measure on `ℝ≥0` with a regularly varying tail is not concentrated at `0`. -/
theorem IsRegularlyVarying.measure_singleton_zero_lt_one {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {ρ : ℝ} (hF : IsRegularlyVarying ρ (tailFn F)) : F {0} < 1 := by
  refine prob_le_one.lt_of_ne fun h ↦ ?_
  have h0 := hF.pos_of_antitone (antitone_tailFn F) ((0 : ℝ≥0) : ℝ)
  rw [tailFn_coe, measureReal_def, measure_mono_null (t := {0}ᶜ) (fun p hp ↦ ne_of_gt hp)
    ((prob_compl_eq_zero_iff (measurableSet_singleton 0)).2 h)] at h0
  simp at h0

/-- **The Abelian estimate.** If the tail of a probability measure `F` on `ℝ≥0` is regularly
varying with index `-α`, `α < 1`, then `(1 - F̂(s)) / F((1/s, ∞)) → Γ(1 - α)` as `s ↓ 0`. -/
theorem tendsto_one_sub_laplaceTransform_div_tailFn (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {α : ℝ} (hα : α < 1) (hF : IsRegularlyVarying (-α) (tailFn F)) :
    Tendsto (fun s ↦ (1 - laplaceTransform F s) / tailFn F s⁻¹) (𝓝[>] 0)
      (𝓝 (Real.Gamma (1 - α))) := by
  have hint (x : ℝ) : IntegrableOn (tailFn F) (Ioc 0 x) :=
    ((locallyIntegrable_tailFn F).integrableOn_isCompact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hlim := (hF.tendsto_integral_mul_exp_neg_div_div_mul (measurable_tailFn F) hint
    (by linarith)).comp tendsto_inv_nhdsGT_zero
  rw [neg_add_eq_sub] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  simp only [Function.comp_apply, div_inv_eq_mul]
  rw [laplaceTransform_eq_sub_mul_integral_tailFn F hs, probReal_univ, sub_sub_cancel]
  simp_rw [mul_comm _ s]
  field_simp

/-- **The transforms of normed convolution powers.** Let the tail of a probability measure `F` on
`ℝ≥0` be regularly varying with index `-α`, `α < 1`, and let `n F((a n, ∞)) → 1`. Then
`F̂(l / a n) ^ n → exp (-Γ(1 - α) l ^ α)` for every `l > 0`. The left side is the Laplace transform
at `l` of the sum of `n` independent variables of law `F`, divided by `a n`. -/
theorem tendsto_laplaceTransform_div_pow (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {α : ℝ} (hα : α < 1) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun n ↦ laplaceTransform F (l / a n) ^ n) atTop
      (𝓝 (Real.exp (-(Real.Gamma (1 - α) * l ^ α)))) := by
  have hanti := antitone_tailFn F
  have hatop := hF.tendsto_atTop_of_tendsto_mul hanti tendsto_natCast_atTop_atTop ha
  have hzero : Tendsto (fun n ↦ l / a n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop hatop, by
      filter_upwards [hatop.eventually_gt_atTop 0] with n hn using div_pos hl hn⟩
  -- `n (1 - F̂(l / a n))` is the product of the Abelian ratio at `l / a n`, the ratio of the tails
  -- at `a n / l` and `a n`, and `n F((a n, ∞))`.
  have hprod := (((tendsto_one_sub_laplaceTransform_div_tailFn F hα hF).comp hzero).mul
    ((hF.tendsto_div l⁻¹ (inv_pos.2 hl)).comp hatop)).mul ha
  rw [mul_one, Real.inv_rpow hl.le, Real.rpow_neg hl.le, inv_inv] at hprod
  have hexp : Tendsto (fun n : ℕ ↦ n * (laplaceTransform F (l / a n) - 1)) atTop
      (𝓝 (-(Real.Gamma (1 - α) * l ^ α))) := by
    refine hprod.neg.congr fun n ↦ ?_
    have h1 := (hF.pos_of_antitone hanti (a n)).ne'
    have h2 := (hF.pos_of_antitone hanti (a n / l)).ne'
    simp only [Function.comp_apply, inv_div, ← div_eq_mul_inv]
    field_simp
    ring
  simpa using Real.tendsto_one_add_pow_exp_of_tendsto hexp

/-- **Tails at proportional thresholds are comparable.** If the tail of a finite measure `F` on
`ℝ≥0` is regularly varying, then for every `c > 0` there is `K > 0` with
`F((c x, ∞)) ≤ K F((x, ∞))` for every real `x`. -/
theorem exists_tailFn_mul_le_mul_tailFn (F : Measure ℝ≥0) [IsFiniteMeasure F] {ρ : ℝ}
    (hF : IsRegularlyVarying ρ (tailFn F)) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ x, tailFn F (c * x) ≤ K * tailFn F x := by
  have hanti := antitone_tailFn F
  have hpos := hF.pos_of_antitone hanti
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1
    ((hF.tendsto_div c hc).eventually_lt_const (lt_add_one (c ^ ρ)))
  refine ⟨max (c ^ ρ + 1) (F.real univ / tailFn F x₀), lt_max_of_lt_left (by positivity),
    fun x ↦ ?_⟩
  rcases le_or_gt x₀ x with hx₀x | hxx₀
  · have h := (hx₀ x hx₀x).le
    rw [div_le_iff₀ (hpos x), mul_comm x c] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos x).le)
  · calc tailFn F (c * x) ≤ F.real univ := tailFn_le_measureReal_univ F _
      _ = F.real univ / tailFn F x₀ * tailFn F x₀ := (div_mul_cancel₀ _ (hpos x₀).ne').symm
      _ ≤ _ := by
          gcongr
          · exact (hpos _).le
          · exact le_max_right _ _
          · exact hanti hxx₀.le

/-- For a tail of index `-α` with `α * n < 1`, integrating its inverse `n`th power against
`dz / z²` from `y` to any upper endpoint costs at most a constant times its value at `y`
divided by `y`, uniformly above any fixed positive threshold. -/
theorem exists_setIntegral_inv_tailFn_pow_div_sq_le {F : Measure ℝ≥0} [IsFiniteMeasure F]
    {α x₁ : ℝ} (hF : IsRegularlyVarying (-α) (tailFn F)) (n : ℕ) (hα : α * n < 1)
    (hx₁ : 0 < x₁) :
    ∃ K > 0, ∀ y b : ℝ, x₁ ≤ y →
      (∫ z in Ioc y b, (tailFn F z)⁻¹ ^ n / z ^ 2) ≤ K * ((tailFn F y)⁻¹ ^ n / y) := by
  obtain ⟨β, hlo, hhi⟩ := exists_between hα
  have hT := hF.pos_of_antitone (antitone_tailFn F)
  have hU : IsRegularlyVarying (α * n) (fun y ↦ (tailFn F y)⁻¹ ^ n) := by
    simpa only [neg_neg, Real.rpow_natCast] using hF.inv.rpow n
  have hmono : Monotone (fun y ↦ (tailFn F y)⁻¹ ^ n) :=
    fun a b hab ↦ pow_le_pow_left₀ (inv_pos.mpr (hT a)).le (inv_tailFn_le (hT b) hab) n
  obtain ⟨C, hC, h⟩ := hU.exists_forall_le_mul_rpow_mul_of_monotone hmono hx₁
    (pow_pos (inv_pos.mpr (hT x₁)) n) hlo
  refine ⟨C / (1 - β), div_pos hC (sub_pos.mpr hhi), fun y b hy ↦ ?_⟩
  have hy' := hx₁.trans_le hy
  have hr : β - 2 < -1 := by linarith
  have hn (z : ℝ) := (pow_pos (inv_pos.mpr (hT z)) n).le
  let A := C * (tailFn F y)⁻¹ ^ n / y ^ β
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hC.le (hn y)) (by positivity)
  rcases le_or_gt y b with hab | hab
  · rw [← intervalIntegral.integral_of_le hab]
    refine (Real.le_norm_self _).trans <|
      (TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_rpow_of_lt_neg_one
        hr hy' hab hA ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      rw [Real.norm_of_nonneg (div_nonneg (hn z) (sq_nonneg _))]
      have hz' := hy'.trans hz.1
      refine (div_le_div_of_nonneg_right (h y z hy hz.1.le) (sq_nonneg z)).trans_eq ?_
      rw [Real.div_rpow hz'.le hy'.le, Real.rpow_sub hz' β 2, Real.rpow_two]
      unfold A
      ring
    · rw [show β - 2 + 1 = β - 1 by ring, Real.rpow_sub_one hy'.ne']
      unfold A
      have hne := sub_ne_zero.mpr hhi.ne
      field_simp
      ring
  · rw [Ioc_eq_empty_of_le hab.le, setIntegral_empty]
    exact mul_nonneg (div_pos hC (sub_pos.mpr hhi)).le (div_nonneg (hn y) hy'.le)

/-! ### Truncated moments -/

/-- Karamata's theorem for `z ↦ z ^ (t - 1) F((z, ∞))`, regularly varying with index
`t - 1 - α > -1`: eventually `∫_0^y z ^ (t - 1) F((z, ∞)) dz ≤ 2 / (t - α) · y ^ t F((y, ∞))`. -/
private theorem eventually_integral_rpow_mul_tailFn_le (F : Measure ℝ≥0) [IsFiniteMeasure F]
    {α t : ℝ} (hF : IsRegularlyVarying (-α) (tailFn F)) (hαt : α < t) (ht : 0 < t) :
    ∀ᶠ y in atTop, ∫ z in 0..y, z ^ (t - 1) * tailFn F z ≤ 2 / (t - α) * y ^ t * tailFn F y := by
  have hpos := hF.pos_of_antitone (antitone_tailFn F)
  set U : ℝ → ℝ := fun z ↦ z ^ (t - 1) * tailFn F z
  have hint (x : ℝ) : IntegrableOn U (Ioc 0 x) := by
    simpa only [U, tailFn_def, mul_comm] using
      integrableOn_weighted_tail_Ioc (μ := F) (b := x) (fun u : ℝ≥0 ↦ (u : ℝ)) ht
  have hK := ((isRegularlyVarying_rpow (t - 1)).mul hF).tendsto_mul_div_integral (c := 0)
    ((measurable_id.pow_const _).mul (measurable_tailFn F)) hint (by linarith)
  filter_upwards [hK.eventually (lt_mem_nhds (by linarith : (t - α) / 2 < t - 1 + -α + 1)),
    eventually_gt_atTop 0] with y (hlt : (t - α) / 2 < y * U y / ∫ z in 0..y, U z) hy
  have hUy : 0 < y * U y := mul_pos hy (mul_pos (Real.rpow_pos_of_pos hy _) (hpos y))
  have hI : 0 < ∫ z in 0..y, U z := by
    by_contra hI
    exact (div_nonpos_of_nonneg_of_nonpos hUy.le (not_lt.1 hI)).not_gt
      ((by linarith : (0 : ℝ) < (t - α) / 2).trans hlt)
  have hyU : y * U y = y ^ t * tailFn F y := by
    simp only [U, Real.rpow_sub_one hy.ne']
    field_simp
  rw [lt_div_iff₀ hI, hyU] at hlt
  rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

/-- **Truncated moments of a regularly varying tail.** If the tail of a finite measure `F` on
`ℝ≥0` is regularly varying with index `-α` and `α < t`, the truncated moment of order `t` is
dominated by the tail: there is `K > 0` with `∫_{u ≤ y} u ^ t dF ≤ K y ^ t F((y, ∞))` for every
`y > 0`. -/
theorem exists_setIntegral_rpow_le_mul_tailFn (F : Measure ℝ≥0) [IsFiniteMeasure F] {α t : ℝ}
    (hF : IsRegularlyVarying (-α) (tailFn F)) (hαt : α < t) :
    ∃ K > 0, ∀ y > 0, ∫ u in {u : ℝ≥0 | (u : ℝ) ≤ y}, (u : ℝ) ^ t ∂F ≤ K * y ^ t * tailFn F y := by
  have hanti := antitone_tailFn F
  have hpos := hF.pos_of_antitone hanti
  have hα : 0 ≤ α := by
    simpa using hF.inv.nonneg_of_monotoneOn (x₀ := 0)
      fun a _ b _ hab ↦ inv_anti₀ (hpos b) (hanti hab)
  have ht : 0 < t := hα.trans_lt hαt
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 (eventually_integral_rpow_mul_tailFn_le F hF hαt ht)
  refine ⟨max (2 * t / (t - α)) (F.real univ / tailFn F y₀),
    lt_max_of_lt_left (div_pos (by positivity) (sub_pos.2 hαt)), fun y hy ↦ ?_⟩
  rcases le_or_gt y₀ y with hy₀y | hyy₀
  · -- Large `y`: the layer-cake bound and Karamata's theorem.
    calc ∫ u in {u : ℝ≥0 | (u : ℝ) ≤ y}, (u : ℝ) ^ t ∂F
        ≤ t * ∫ z in 0..y, z ^ (t - 1) * tailFn F z :=
          setIntegral_rpow_le_mul_integral_tailFn F ht hy.le
      _ ≤ t * (2 / (t - α) * y ^ t * tailFn F y) := mul_le_mul_of_nonneg_left (hy₀ y hy₀y) ht.le
      _ = 2 * t / (t - α) * y ^ t * tailFn F y := by ring
      _ ≤ _ := by
          gcongr
          · exact (hpos _).le
          · exact le_max_left _ _
  · -- Small `y`: `u ^ t ≤ y ^ t` on `{u ≤ y}`, and the tail at `y` is at least the tail at `y₀`.
    calc ∫ u in {u : ℝ≥0 | (u : ℝ) ≤ y}, (u : ℝ) ^ t ∂F
        ≤ ∫ _ in {u : ℝ≥0 | (u : ℝ) ≤ y}, y ^ t ∂F :=
          setIntegral_mono_of_nonneg (fun u _ ↦ Real.rpow_nonneg u.coe_nonneg t)
            (fun u hu ↦ Real.rpow_le_rpow u.coe_nonneg hu ht.le) (integrable_const _)
      _ ≤ F.real univ * y ^ t := by
          rw [setIntegral_const, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) (by positivity)
      _ = F.real univ / tailFn F y₀ * y ^ t * tailFn F y₀ := by
          field_simp [(hpos y₀).ne']
      _ ≤ _ := by
          gcongr
          · exact (hpos _).le
          · exact le_max_right _ _
          · exact hanti hyy₀.le

/-! ### A density with a prescribed tail -/

/-- **A density with a prescribed regularly varying tail.** Let `A` be measurable and regularly
varying with index `α > 0`. For some `x₀ ≥ 0` the measure on `(x₀, ∞)` with density `α / (t * A t)`
is finite and its tail is asymptotic to `1 / A`. It is given here as a measure on `ℝ≥0`, whose
pushforward to `ℝ` is described by the density. -/
theorem IsRegularlyVarying.exists_measure_map_coe_eq_withDensity {α : ℝ} {A : ℝ → ℝ}
    (hA : IsRegularlyVarying α A) (hAm : Measurable A) (hα : 0 < α) :
    ∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ Tendsto (fun x ↦ A x * tailFn μ x) atTop (𝓝 1) ∧
      ∃ x₀ : ℝ, 0 ≤ x₀ ∧ μ.map ((↑) : ℝ≥0 → ℝ) =
        (volume.restrict (Ioi x₀)).withDensity fun t ↦ ENNReal.ofReal (α / (t * A t)) := by
  -- The density `g t = α / (t A t)` has index `-1 - α`.
  set g : ℝ → ℝ := fun t ↦ α / (t * A t) with hg
  have hgm : Measurable g := measurable_const.div (measurable_id.mul hAm)
  have hgv : IsRegularlyVarying (-(1 + α)) g := by
    simpa only [Real.rpow_one, ← div_eq_mul_inv] using
      ((isRegularlyVarying_rpow 1).mul hA).inv.const_mul hα
  have hρ : -(1 + α) < -1 := by linarith
  obtain ⟨x₀, hx₀, hgpos, hint⟩ := (eventually_ge_atTop 0).and ((eventually_forall_ge_atTop.2
    hgv.eventually_pos).and (hgv.eventually_integrableOn_Ioi hgm hρ)) |>.exists
  let ν : Measure ℝ := (volume.restrict (Ioi x₀)).withDensity fun t ↦ ENNReal.ofReal (g t)
  have hν : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hint.2
  -- The measure `ν` is carried by `(x₀, ∞)`, so it is the pushforward of a measure on `ℝ≥0`.
  have hmap : (ν.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = ν :=
    Measure.map_coe_map_toNNReal_of_ae_nonneg <| (withDensity_absolutelyContinuous _ _).ae_le <|
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hx₀.trans (mem_Ioi.1 ht).le
  refine ⟨ν.map Real.toNNReal, inferInstance, ?_, x₀, hx₀, hmap⟩
  -- The tail of this measure is the integral of `g`, and Karamata's theorem applies.
  have htail (x : ℝ) (hx : x₀ ≤ x) : tailFn (ν.map Real.toNNReal) x = ∫ t in Ioi x, g t := by
    have hrestrict : (volume.restrict (Ioi x₀)).restrict (Ioi x) = volume.restrict (Ioi x) :=
      Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hx)
    rw [tailFn_eq_map_real_Ioi, hmap, TauCeti.MeasureTheory.measureReal_withDensity_ofReal ?_
      measurableSet_Ioi.nullMeasurableSet hgm.aemeasurable, hrestrict]
    rw [hrestrict]
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      (hgpos t (hx.trans (mem_Ioi.1 ht).le)).le
  have hlim := ((hgv.tendsto_mul_div_integral_Ioi hgm hρ.le).inv₀ (by linarith)).const_mul α
  rw [show α * (-(-(1 + α) + 1))⁻¹ = 1 by rw [show -(-(1 + α) + 1) = α by ring,
    mul_inv_cancel₀ hα.ne']] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop x₀, hA.eventually_pos, eventually_gt_atTop 0]
    with x hx hAx hx0
  rw [htail x hx]
  simp only [hg]
  field_simp

end TauCeti
