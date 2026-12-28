/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.EMetricSpace.ArcLength
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-!
# Line integrals against arc length along paths

For a path `γ : ℝ → E` into a (weak pseudo) extended metric space, only its values on `[0, 1]`
matter. When `γ` has finite length `arcLength γ 0 1`, the arc-length measure `ds` of `γ` is the
Lebesgue–Stieltjes measure of `t ↦ arcLength γ 0 t`, cut off at `0` and `1`, and the *line
integral* of a density `ρ : E → [0, ∞]` along `γ` is `∫_γ ρ ds = ∫_{[0, 1]} ρ(γ t) ds(t)`. A path
of infinite length is given line integral `∞`, so that it satisfies every lower bound on line
integrals, as in the definition of the modulus of a path family.

## Main definitions

* `TauCeti.arcLengthMeasure γ`: the arc-length measure of a path `γ` of finite length on `[0, 1]`.
* `TauCeti.lineIntegral γ ρ`: the line integral `∫_γ ρ ds` of `ρ` along `γ` on `[0, 1]`.

## Main statements

* `TauCeti.arcLengthMeasure_Icc`, `TauCeti.arcLengthMeasure_univ`: the arc-length measure gives
  `[0, 1]`, and all of `ℝ`, the length of `γ`.
* `TauCeti.arcLengthMeasure_Iic`: the arc-length measure of `(-∞, t]`, for any path of finite
  length; it determines the measure.
* `TauCeti.arcLengthMeasure_Ioc`: for a continuous path, the arc-length measure gives a
  subinterval `(s, t]` of `[0, 1]` the length of `γ` on `[s, t]`.
* `TauCeti.lineIntegral_const`: `∫_γ c ds = c · length(γ)`.
* `TauCeti.lineIntegral_sq_le`: the Cauchy–Schwarz inequality `(∫_γ ρ ds)² ≤ length(γ) ∫_γ ρ² ds`.
* `TauCeti.arcLength_lineMap`, `TauCeti.arcLengthMeasure_lineMap`: a segment `t ↦ p + t (q - p)`
  has length `|q - p|` on `[0, 1]`, and its arc-length measure is `|q - p|` times Lebesgue measure
  on `[0, 1]`.
* `TauCeti.lineIntegral_lineMap`, `TauCeti.lineIntegral_lineMap_add_smul`: the line integral along
  a segment as an integral over `[0, 1]`, and in the arc-length parameter of the segment.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, Chapter I, Section D.
* O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, Chapter I.
-/

open Set Filter MeasureTheory Topology
open scoped ENNReal

public section

namespace TauCeti

section LineIntegral

variable {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E] {γ γ' : ℝ → E}
  {ρ ρ' : E → ℝ≥0∞}

/-- For a path of finite length on `[0, 1]`, the length of its restriction to `[0, min t 1]` is a
monotone function of `t`. -/
private lemma monotone_toReal_arcLength_min (h : arcLength γ 0 1 ≠ ∞) :
    Monotone fun t : ℝ => (arcLength γ 0 (min t 1)).toReal := by
  intro s t hst
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top h ?_) ?_
  · exact eVariationOn.mono γ (Icc_subset_Icc_right (min_le_right t 1))
  · exact eVariationOn.mono γ (Icc_subset_Icc_right (min_le_min_right 1 hst))

/-- The arc-length measure `ds` of a path `γ` on `[0, 1]`: when `γ` has finite length on `[0, 1]`,
the Lebesgue–Stieltjes measure of `t ↦ arcLength γ 0 (min t 1)`, which is `0` for `t ≤ 0` and the
length of `γ` for `t ≥ 1`. It is `0` when `γ` has infinite length on `[0, 1]`. -/
noncomputable def arcLengthMeasure (γ : ℝ → E) : Measure ℝ :=
  open scoped Classical in
  if h : arcLength γ 0 1 ≠ ∞ then (monotone_toReal_arcLength_min h).stieltjesFunction.measure
  else 0

/-- The arc-length measure of a path of infinite length on `[0, 1]` is `0`. -/
@[simp]
theorem arcLengthMeasure_of_arcLength_eq_top (h : arcLength γ 0 1 = ∞) :
    arcLengthMeasure γ = 0 := by
  simp [arcLengthMeasure, h]

/-- The Stieltjes function defining the arc-length measure of a path of finite length vanishes on
`(-∞, 0)`. -/
private lemma stieltjesFunction_arcLength_of_neg (h : arcLength γ 0 1 ≠ ∞) {t : ℝ} (ht : t < 0) :
    (monotone_toReal_arcLength_min h).stieltjesFunction t = 0 := by
  have hF := monotone_toReal_arcLength_min h
  have hF0 : ∀ s : ℝ, s ≤ 0 → (arcLength γ 0 (min s 1)).toReal = 0 := fun s hs => by
    simp [arcLength_eq_zero_of_le γ (min_le_of_left_le hs)]
  rw [Monotone.stieltjesFunction_eq]
  refine le_antisymm ?_ ((hF0 t ht.le).symm.trans_le (hF.le_rightLim le_rfl))
  exact (hF.rightLim_le (by linarith : t < t / 2)).trans_eq (hF0 _ (by linarith))

/-- The Stieltjes function defining the arc-length measure of a path of finite length is the
length of the path on `[1, ∞)`. -/
private lemma stieltjesFunction_arcLength_of_one_le (h : arcLength γ 0 1 ≠ ∞) {t : ℝ}
    (ht : 1 ≤ t) :
    (monotone_toReal_arcLength_min h).stieltjesFunction t = (arcLength γ 0 1).toReal := by
  have hF := monotone_toReal_arcLength_min h
  have hF1 : ∀ s : ℝ, 1 ≤ s → (arcLength γ 0 (min s 1)).toReal = (arcLength γ 0 1).toReal :=
    fun s hs => by simp [min_eq_right hs]
  rw [Monotone.stieltjesFunction_eq]
  exact le_antisymm ((hF.rightLim_le (lt_add_one t)).trans_eq (hF1 _ (by linarith)))
    ((hF1 t ht).symm.trans_le (hF.le_rightLim le_rfl))

/-- The Stieltjes function defining the arc-length measure of a path of finite length tends to `0`
at `-∞`. -/
private lemma tendsto_stieltjesFunction_arcLength_atBot (h : arcLength γ 0 1 ≠ ∞) :
    Tendsto (monotone_toReal_arcLength_min h).stieltjesFunction atBot (𝓝 0) :=
  tendsto_const_nhds.congr' <| (eventually_lt_atBot 0).mono fun _ ht =>
    (stieltjesFunction_arcLength_of_neg h ht).symm

/-- The arc-length measure of a path of finite length gives `(-∞, t]` the right limit at `t` of
`s ↦ arcLength γ 0 (min s 1)`. As the measure is finite, this determines it for every path of
finite length; for a continuous path, `TauCeti.arcLengthMeasure_Ioc` is simpler to use. -/
theorem arcLengthMeasure_Iic (h : arcLength γ 0 1 ≠ ∞) (t : ℝ) :
    arcLengthMeasure γ (Iic t) =
      ENNReal.ofReal (Function.rightLim (fun s => (arcLength γ 0 (min s 1)).toReal) t) := by
  rw [arcLengthMeasure, dite_eq_left h,
    StieltjesFunction.measure_Iic _ (tendsto_stieltjesFunction_arcLength_atBot h), sub_zero,
    Monotone.stieltjesFunction_eq]

/-- The arc-length measure of a path of finite length gives `[0, 1]` the length of the path. -/
@[simp]
theorem arcLengthMeasure_Icc (h : arcLength γ 0 1 ≠ ∞) :
    arcLengthMeasure γ (Icc 0 1) = arcLength γ 0 1 := by
  have hleft : Function.leftLim (monotone_toReal_arcLength_min h).stieltjesFunction 0 = 0 := by
    refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    exact (stieltjesFunction_arcLength_of_neg h ht).symm
  rw [arcLengthMeasure, dite_eq_left h, StieltjesFunction.measure_Icc, hleft,
    stieltjesFunction_arcLength_of_one_le h le_rfl, sub_zero, ENNReal.ofReal_toReal h]

/-- The arc-length measure of a path of finite length has total mass the length of the path; with
`TauCeti.arcLengthMeasure_Icc`, it is concentrated on `[0, 1]`. -/
@[simp]
theorem arcLengthMeasure_univ (h : arcLength γ 0 1 ≠ ∞) :
    arcLengthMeasure γ univ = arcLength γ 0 1 := by
  have htop : Tendsto (monotone_toReal_arcLength_min h).stieltjesFunction atTop
      (𝓝 (arcLength γ 0 1).toReal) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun _ ht =>
      (stieltjesFunction_arcLength_of_one_le h ht).symm
  rw [arcLengthMeasure, dite_eq_left h, StieltjesFunction.measure_univ _
    (tendsto_stieltjesFunction_arcLength_atBot h) htop, sub_zero,
    ENNReal.ofReal_toReal h]

/-- The arc-length measure of a path is finite: its total mass is the length of the path, or `0`
for a path of infinite length. -/
instance isFiniteMeasure_arcLengthMeasure (γ : ℝ → E) : IsFiniteMeasure (arcLengthMeasure γ) := by
  by_cases h : arcLength γ 0 1 = ∞
  · rw [arcLengthMeasure_of_arcLength_eq_top h]
    infer_instance
  · exact ⟨by rw [arcLengthMeasure_univ h]; exact lt_top_iff_ne_top.2 h⟩

/-- For a continuous path of finite length on `[0, 1]`, the Stieltjes function defining the
arc-length measure is the length of the path on `[0, t]` at each `t ∈ [0, 1]`. Continuity rules
out jumps, at which the Stieltjes function would record the right limit instead. -/
private lemma stieltjesFunction_arcLength_of_mem_Icc {F : Type*} [PseudoEMetricSpace F]
    {η : ℝ → F} (h : arcLength η 0 1 ≠ ∞) (hη : ContinuousOn η (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    (monotone_toReal_arcLength_min h).stieltjesFunction t = (arcLength η 0 t).toReal := by
  rcases ht.2.eq_or_lt with rfl | ht1
  · exact stieltjesFunction_arcLength_of_one_le h le_rfl
  have hbv : BoundedVariationOn η (Icc 0 1) := h
  have hc := hbv.continuousWithinAt_variationOnFromTo_inter_Ici (a := 0) ⟨le_rfl, zero_le_one⟩ ht
    ((hη t ht).mono inter_subset_left)
  have hmem : Icc 0 1 ∩ Ici t ∈ 𝓝[>] t := mem_of_superset (Ioo_mem_nhdsGT ht1)
    fun y hy => ⟨⟨ht.1.trans hy.1.le, hy.2.le⟩, hy.1.le⟩
  have hv : ∀ y ∈ Icc (0 : ℝ) 1,
      variationOnFromTo η (Icc 0 1) 0 y = (arcLength η 0 (min y 1)).toReal := fun y hy => by
    rw [variationOnFromTo.eq_of_le _ _ hy.1, min_eq_left hy.2,
      inter_eq_right.2 (Icc_subset_Icc_right hy.2), arcLength]
  have := (hc.tendsto.mono_left (nhdsWithin_le_of_mem hmem)).congr'
    (eventually_of_mem hmem fun y hy => hv y hy.1)
  rw [hv t ht, min_eq_left ht.2] at this
  rw [Monotone.stieltjesFunction_eq]
  exact rightLim_eq_of_tendsto this

/-- The arc-length measure of a continuous path of finite length on `[0, 1]` gives a subinterval
`(s, t]` of `[0, 1]` the length of the path on `[s, t]`. Without continuity, the measure of
`(s, t]` would omit a jump of the path at `s` from the right, and for `t < 1` would include a jump
at `t` from the right, unlike the length on `[s, t]`. -/
theorem arcLengthMeasure_Ioc {F : Type*} [PseudoEMetricSpace F] {η : ℝ → F}
    (h : arcLength η 0 1 ≠ ∞) (hη : ContinuousOn η (Icc 0 1)) {s t : ℝ} (hs : 0 ≤ s)
    (ht : t ≤ 1) : arcLengthMeasure η (Ioc s t) = arcLength η s t := by
  rcases le_total t s with hts | hst
  · rw [Ioc_eq_empty_of_le hts, arcLength_eq_zero_of_le η hts, measure_empty]
  have hfin : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → arcLength η a b ≠ ∞ := fun ha hb =>
    ne_top_of_le_ne_top h (eVariationOn.mono η (Icc_subset_Icc ha hb))
  rw [arcLengthMeasure, dite_eq_left h, StieltjesFunction.measure_Ioc,
    stieltjesFunction_arcLength_of_mem_Icc h hη ⟨hs.trans hst, ht⟩,
    stieltjesFunction_arcLength_of_mem_Icc h hη ⟨hs, hst.trans ht⟩,
    ← arcLength_add_arcLength η hs hst, ENNReal.toReal_add (hfin le_rfl (hst.trans ht))
      (hfin hs ht), add_sub_cancel_left, ENNReal.ofReal_toReal (hfin hs ht)]

/-- The arc-length measure of a path depends only on the values of the path on `[0, 1]`. -/
theorem arcLengthMeasure_congr (h : EqOn γ γ' (Icc 0 1)) :
    arcLengthMeasure γ = arcLengthMeasure γ' := by
  have hlen : ∀ t, arcLength γ 0 (min t 1) = arcLength γ' 0 (min t 1) := fun t =>
    eVariationOn.eq_of_eqOn (h.mono (Icc_subset_Icc_right (min_le_right t 1)))
  have h1 : arcLength γ 0 1 = arcLength γ' 0 1 := by simpa using hlen 1
  by_cases hγ : arcLength γ 0 1 = ∞
  · rw [arcLengthMeasure_of_arcLength_eq_top hγ, arcLengthMeasure_of_arcLength_eq_top (h1 ▸ hγ)]
  · have hfun : (fun t : ℝ => (arcLength γ 0 (min t 1)).toReal) =
        fun t => (arcLength γ' 0 (min t 1)).toReal := funext fun t => by rw [hlen t]
    rw [arcLengthMeasure, arcLengthMeasure, dite_eq_left hγ, dite_eq_left (h1 ▸ hγ)]
    congr 1
    ext t
    simp only [Monotone.stieltjesFunction_eq, hfun]

/-- The line integral `∫_γ ρ ds` of a density `ρ : E → [0, ∞]` along a path `γ` on `[0, 1]`: the
integral of `ρ ∘ γ` over `[0, 1]` against the arc-length measure of `γ`. It is `∞` when `γ` has
infinite length on `[0, 1]`, so that such a path satisfies every lower bound on line integrals.
Only the values of `γ` on `[0, 1]` matter (`TauCeti.lineIntegral_congr_path`). -/
noncomputable def lineIntegral (γ : ℝ → E) (ρ : E → ℝ≥0∞) : ℝ≥0∞ :=
  open scoped Classical in
  if arcLength γ 0 1 = ∞ then ∞ else ∫⁻ t in Icc 0 1, ρ (γ t) ∂arcLengthMeasure γ

/-- The line integral along a path of infinite length on `[0, 1]` is `∞`. -/
@[simp]
theorem lineIntegral_of_arcLength_eq_top (h : arcLength γ 0 1 = ∞) : lineIntegral γ ρ = ∞ := by
  simp [lineIntegral, h]

/-- Along a path of finite length, the line integral is the integral of `ρ ∘ γ` over `[0, 1]`
against the arc-length measure. -/
theorem lineIntegral_of_arcLength_ne_top (h : arcLength γ 0 1 ≠ ∞) :
    lineIntegral γ ρ = ∫⁻ t in Icc 0 1, ρ (γ t) ∂arcLengthMeasure γ := by
  simp [lineIntegral, h]

/-- The line integral is monotone in the density on the trace of the path. -/
theorem lineIntegral_mono_on (hρ : ∀ x ∈ γ '' Icc 0 1, ρ x ≤ ρ' x) :
    lineIntegral γ ρ ≤ lineIntegral γ ρ' := by
  by_cases h : arcLength γ 0 1 = ∞
  · simp [h]
  rw [lineIntegral_of_arcLength_ne_top h, lineIntegral_of_arcLength_ne_top h]
  exact setLIntegral_mono' measurableSet_Icc fun t ht => hρ _ (mem_image_of_mem γ ht)

/-- The line integral is monotone in the density. -/
@[gcongr]
theorem lineIntegral_mono (hρ : ρ ≤ ρ') : lineIntegral γ ρ ≤ lineIntegral γ ρ' :=
  lineIntegral_mono_on fun x _ => hρ x

/-- The line integral depends only on the values of the density on the trace of the path. -/
theorem lineIntegral_congr (hρ : EqOn ρ ρ' (γ '' Icc 0 1)) :
    lineIntegral γ ρ = lineIntegral γ ρ' :=
  le_antisymm (lineIntegral_mono_on fun _ hx => (hρ hx).le)
    (lineIntegral_mono_on fun _ hx => (hρ hx).ge)

/-- The line integral depends only on the values of the path on `[0, 1]`. -/
theorem lineIntegral_congr_path (h : EqOn γ γ' (Icc 0 1)) :
    lineIntegral γ ρ = lineIntegral γ' ρ := by
  have h1 : arcLength γ 0 1 = arcLength γ' 0 1 := eVariationOn.eq_of_eqOn h
  by_cases hγ : arcLength γ 0 1 = ∞
  · rw [lineIntegral_of_arcLength_eq_top hγ, lineIntegral_of_arcLength_eq_top (h1 ▸ hγ)]
  rw [lineIntegral_of_arcLength_ne_top hγ, lineIntegral_of_arcLength_ne_top (h1 ▸ hγ),
    arcLengthMeasure_congr h]
  exact setLIntegral_congr_fun measurableSet_Icc fun t ht => by rw [h ht]

/-- The line integral of a constant density along a path of finite length is the constant times
the length of the path. -/
@[simp]
theorem lineIntegral_const (h : arcLength γ 0 1 ≠ ∞) (c : ℝ≥0∞) :
    lineIntegral γ (fun _ => c) = c * arcLength γ 0 1 := by
  rw [lineIntegral_of_arcLength_ne_top h, setLIntegral_const, arcLengthMeasure_Icc h]

/-- The line integral of a finite nonzero multiple of a density is that multiple of the line
integral. -/
theorem lineIntegral_const_mul {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞) (ρ : E → ℝ≥0∞) :
    lineIntegral γ (fun x => c * ρ x) = c * lineIntegral γ ρ := by
  by_cases h : arcLength γ 0 1 = ∞
  · simp [h, ENNReal.mul_top hc₀]
  rw [lineIntegral_of_arcLength_ne_top h, lineIntegral_of_arcLength_ne_top h,
    lintegral_const_mul' c _ hc]

/-- The line integral is superadditive in the density. -/
theorem le_lineIntegral_add (ρ ρ' : E → ℝ≥0∞) :
    lineIntegral γ ρ + lineIntegral γ ρ' ≤ lineIntegral γ (fun x => ρ x + ρ' x) := by
  by_cases h : arcLength γ 0 1 = ∞
  · simp [h]
  rw [lineIntegral_of_arcLength_ne_top h, lineIntegral_of_arcLength_ne_top h,
    lineIntegral_of_arcLength_ne_top h]
  exact le_lintegral_add _ _

/-- The line integral is additive in the density when the first density is a.e.-measurable along
the path with respect to arc length on `[0, 1]`. -/
theorem lineIntegral_add
    (hρ : AEMeasurable (fun t => ρ (γ t)) ((arcLengthMeasure γ).restrict (Icc 0 1)))
    (ρ' : E → ℝ≥0∞) :
    lineIntegral γ (fun x => ρ x + ρ' x) = lineIntegral γ ρ + lineIntegral γ ρ' := by
  by_cases h : arcLength γ 0 1 = ∞
  · simp [h]
  rw [lineIntegral_of_arcLength_ne_top h, lineIntegral_of_arcLength_ne_top h,
    lineIntegral_of_arcLength_ne_top h]
  exact lintegral_add_left' hρ _

/-- The line integral of any density along a path of length zero, such as a path that is constant
on `[0, 1]`, vanishes. -/
theorem lineIntegral_eq_zero_of_arcLength_eq_zero (h : arcLength γ 0 1 = 0) :
    lineIntegral γ ρ = 0 := by
  have h' : arcLength γ 0 1 ≠ ∞ := by simp [h]
  rw [lineIntegral_of_arcLength_ne_top h']
  exact setLIntegral_measure_zero _ _ ((arcLengthMeasure_Icc h').trans h)

/-- The line integral along a constant path vanishes. -/
@[simp]
theorem lineIntegral_const_path (x : E) (ρ : E → ℝ≥0∞) : lineIntegral (fun _ : ℝ => x) ρ = 0 :=
  lineIntegral_eq_zero_of_arcLength_eq_zero (arcLength_fun_const x 0 1)

/-- The Cauchy–Schwarz inequality for line integrals: `(∫_γ ρ ds)² ≤ length(γ) · ∫_γ ρ² ds`. No
measurability of `ρ` is needed. Both sides are `∞` for a path of infinite length. -/
theorem lineIntegral_sq_le (γ : ℝ → E) (ρ : E → ℝ≥0∞) :
    lineIntegral γ ρ ^ 2 ≤ arcLength γ 0 1 * lineIntegral γ (fun x => ρ x ^ 2) := by
  by_cases h : arcLength γ 0 1 = ∞
  · simp [h]
  rw [lineIntegral_of_arcLength_ne_top h, lineIntegral_of_arcLength_ne_top h]
  set μ := (arcLengthMeasure γ).restrict (Icc 0 1)
  have hμ : μ univ = arcLength γ 0 1 := by
    rw [Measure.restrict_apply_univ, arcLengthMeasure_Icc h]
  -- Replace `ρ ∘ γ` by a measurable minorant `g` with the same integral, and apply Hölder's
  -- inequality with exponents `2, 2` to `g` and the constant function `1`.
  obtain ⟨g, hg, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq μ fun t => ρ (γ t)
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hg.aemeasurable
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const, one_mul,
    hμ] at key
  calc (∫⁻ t, ρ (γ t) ∂μ) ^ 2
      ≤ ((∫⁻ t, g t ^ 2 ∂μ) ^ (1 / 2 : ℝ) * arcLength γ 0 1 ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [hgeq]
        gcongr
    _ = arcLength γ 0 1 * ∫⁻ t, g t ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ _), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num [mul_comm]
    _ ≤ arcLength γ 0 1 * ∫⁻ t, ρ (γ t) ^ 2 ∂μ := by
        gcongr with t
        exact hgle t

end LineIntegral

section Segment

variable {V P : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] [PseudoMetricSpace P]
  [NormedAddTorsor V P]

/-- The segment `AffineMap.lineMap p q` has length `(b - a) · |q - p|` on `[a, b]` (and `0` when
`b ≤ a`). -/
theorem arcLength_lineMap (p q : P) (a b : ℝ) :
    arcLength (AffineMap.lineMap p q : ℝ → P) a b = ENNReal.ofReal (b - a) * edist p q := by
  rcases le_total b a with hba | hab
  · simp [arcLength_eq_zero_of_le _ hba, ENNReal.ofReal_of_nonpos (sub_nonpos.2 hba)]
  refine le_antisymm ?_ ?_
  · have := ((lipschitzWith_lineMap (𝕜 := ℝ) p q).lipschitzOnWith (s := univ)).comp_eVariationOn_le
      (g := id) (s := Icc a b) (mapsTo_univ _ _)
    rw [eVariationOn_id_Icc, ← eDist_nnDist] at this
    rw [arcLength, mul_comm]
    exact this
  · have h : edist (AffineMap.lineMap p q a : P) (AffineMap.lineMap p q b) =
        ENNReal.ofReal (b - a) * edist p q := by
      rw [edist_dist, dist_lineMap_lineMap, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hab), ENNReal.ofReal_mul (sub_nonneg.2 hab), edist_dist]
    exact h ▸ edist_le_arcLength _ hab

/-- The arc-length measure of the segment `AffineMap.lineMap p q` is `|q - p|` times Lebesgue
measure on `[0, 1]`. -/
theorem arcLengthMeasure_lineMap (p q : P) :
    arcLengthMeasure (AffineMap.lineMap p q : ℝ → P) = edist p q • volume.restrict (Icc 0 1) := by
  have h : arcLength (AffineMap.lineMap p q : ℝ → P) 0 1 ≠ ∞ := by
    simp [arcLength_lineMap, edist_ne_top]
  refine Measure.ext_of_Iic _ _ fun t => ?_
  have hF : (fun s => (arcLength (AffineMap.lineMap p q : ℝ → P) 0 (min s 1)).toReal) =
      fun s => max (min s 1) 0 * dist p q := by
    ext s
    rw [arcLength_lineMap, ENNReal.toReal_mul, sub_zero, ENNReal.toReal_ofReal', edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
  have hc : Continuous fun s : ℝ => max (min s 1) 0 * dist p q := by fun_prop
  rw [arcLengthMeasure_Iic h, hF, rightLim_eq_of_tendsto (hc.tendsto t |>.mono_left
    nhdsWithin_le_nhds), smul_apply, Measure.restrict_apply measurableSet_Iic, smul_eq_mul,
    ENNReal.ofReal_mul (le_max_right _ _), edist_dist, mul_comm]
  congr 1
  rcases lt_or_ge t 0 with ht | ht
  · rw [max_eq_right (by linarith [min_le_left t 1]), ENNReal.ofReal_zero, eq_comm]
    rw [show Iic t ∩ Icc 0 1 = ∅ from eq_empty_of_forall_notMem fun x hx => by
      simp only [mem_inter_iff, mem_Iic, mem_Icc] at hx; linarith, measure_empty]
  · rw [max_eq_left (le_min ht zero_le_one), show Iic t ∩ Icc 0 1 = Icc 0 (min t 1) by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto, Real.volume_Icc,
      sub_zero]

/-- The line integral along the segment `AffineMap.lineMap p q` is `|q - p|` times the integral of
the density along the segment over `[0, 1]`. -/
theorem lineIntegral_lineMap (p q : P) (ρ : P → ℝ≥0∞) :
    lineIntegral (AffineMap.lineMap p q : ℝ → P) ρ =
      edist p q * ∫⁻ t in Icc (0 : ℝ) 1, ρ (AffineMap.lineMap p q t) := by
  rw [lineIntegral_of_arcLength_ne_top (by simp [arcLength_lineMap, edist_ne_top]),
    arcLengthMeasure_lineMap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    Measure.restrict_restrict_of_subset subset_rfl]

end Segment

section NormedSpace

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- The line integral along the segment from `p` to `p + ℓ v`, for a unit vector `v` and `ℓ ≥ 0`,
is the integral of the density over the segment in its arc-length parameter `s ∈ [0, ℓ]`. -/
theorem lineIntegral_lineMap_add_smul {v : V} (hv : ‖v‖ = 1) (p : V) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (ρ : V → ℝ≥0∞) :
    lineIntegral (AffineMap.lineMap p (p + ℓ • v) : ℝ → V) ρ = ∫⁻ s in Icc 0 ℓ, ρ (p + s • v) := by
  have hpt : ∀ t : ℝ, AffineMap.lineMap p (p + ℓ • v) t = p + (ℓ * t) • v := fun t => by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, add_sub_cancel_left, smul_smul, vadd_eq_add,
      add_comm, mul_comm]
  rw [lineIntegral_lineMap, edist_dist, dist_self_add_right, norm_smul, hv, mul_one,
    Real.norm_of_nonneg hℓ]
  simp_rw [hpt]
  rcases hℓ.eq_or_lt with rfl | hℓ
  · simp
  -- Substitute `s = ℓ t`.
  have hinj : InjOn (fun t : ℝ => ℓ * t) (Icc 0 1) := fun x _ y _ h => mul_left_cancel₀ hℓ.ne' h
  have himg : (fun t : ℝ => ℓ * t) '' Icc 0 1 = Icc 0 ℓ := by
    rw [image_mul_left_Icc hℓ.le zero_le_one, mul_zero, mul_one]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← himg,
    lintegral_image_eq_lintegral_abs_deriv_mul
      measurableSet_Icc (fun t _ => (hasDerivAt_const_mul ℓ).hasDerivWithinAt) hinj,
    abs_of_pos hℓ]

end NormedSpace

end TauCeti
