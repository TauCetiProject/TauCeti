/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.EMetricSpace.ArcLength
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.Topology.MetricSpace.Arclength.Basic
import TauCeti.Topology.MetricSpace.Length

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
* `TauCeti.eVariationOn_le_arcLengthMeasure`: the variation of a continuous path on an interval
  contained in `[0, 1]` is at most the arc-length measure of the interval.
* `TauCeti.lineIntegral_const`: `∫_γ c ds = c · length(γ)`.
* `TauCeti.sq_lineIntegral_le_mul_lineIntegral_sq`: the Cauchy–Schwarz inequality
  `(∫_γ ρ ds)² ≤ length(γ) ∫_γ ρ² ds`.
* `TauCeti.arcLengthMeasure_lineMap`: the arc-length measure of a segment `t ↦ p + t (q - p)` is
  `|q - p|` times Lebesgue measure on `[0, 1]`.
* `TauCeti.lineIntegral_lineMap`, `TauCeti.lineIntegral_lineMap_add_smul`: the line integral along
  a segment as an integral over `[0, 1]`, and in the arc-length parameter of the segment.
* `TauCeti.inv_le_setLIntegral_sq_of_one_le_lineIntegral`: Cauchy–Schwarz along a segment of
  length `ℓ`: if `∫ ρ ds ≥ 1` along it, then `∫ ρ² ds ≥ 1 / ℓ`.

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

/-- The variation of a continuous path of finite length on an interval contained in `[0, 1]`, open
or closed at either end, is at most the arc-length measure of that interval. -/
theorem eVariationOn_le_arcLengthMeasure {F : Type*} [PseudoEMetricSpace F] {η : ℝ → F} {I : Set ℝ}
    (h : arcLength η 0 1 ≠ ∞) (hη : ContinuousOn η (Icc 0 1)) (hI : I.OrdConnected)
    (hI01 : I ⊆ Icc 0 1) : eVariationOn η I ≤ arcLengthMeasure η I := by
  refine iSup_le fun p => ?_
  obtain ⟨n, u, hu, huI⟩ := p
  calc ∑ i ∈ Finset.range n, edist (η (u (i + 1))) (η (u i))
      ≤ eVariationOn η (Icc (u 0) (u n)) :=
        eVariationOn.sum_le_of_monotoneOn_Iic (hu.monotoneOn _) fun i hi =>
          ⟨hu (Nat.zero_le i), hu hi⟩
    _ = arcLengthMeasure η (Ioc (u 0) (u n)) :=
        (arcLengthMeasure_Ioc h hη (hI01 (huI 0)).1 (hI01 (huI n)).2).symm
    _ ≤ arcLengthMeasure η I :=
        measure_mono (Ioc_subset_Icc_self.trans (hI.out (huI 0) (huI n)))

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
theorem sq_lineIntegral_le_mul_lineIntegral_sq (γ : ℝ → E) (ρ : E → ℝ≥0∞) :
    lineIntegral γ ρ ^ 2 ≤ arcLength γ 0 1 * lineIntegral γ (fun x => ρ x ^ 2) := by
  by_cases h : arcLength γ 0 1 = ∞
  · simp [h]
  rw [lineIntegral_of_arcLength_ne_top h, lineIntegral_of_arcLength_ne_top h]
  exact MeasureTheory.sq_lintegral_le_mul_lintegral_sq_of_ae_support_subset (N := univ)
    (.of_forall fun _ _ => mem_univ _) (by rw [Measure.restrict_apply_univ, arcLengthMeasure_Icc h])

/-- Cumulative arclength sends any measure giving each initial interval `(a,t]` its length
to Lebesgue measure on the length interval. The last point of each level set accommodates
pauses of the curve. -/
theorem _root_.BoundedVariationOn.map_variationOnFromTo_restrict_Ioc
    {α X : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
    [TopologicalSpace α] [OrderTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [PseudoEMetricSpace X] {γ : α → X} {a b : α}
    (hbv : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc a b)) {μ : Measure α}
    (hμ : ∀ t ∈ Icc a b, μ (Ioc a t) = eVariationOn γ (Icc a t)) :
    (μ.restrict (Ioc a b)).map (variationOnFromTo γ (Icc a b) a) =
      volume.restrict (Icc 0 (eVariationOn γ (Icc a b)).toReal) := by
  rcases le_or_gt a b with hab | hba
  case inr => simp [Ioc_eq_empty_of_le hba.le, Icc_eq_empty_of_lt hba]
  let s := variationOnFromTo γ (Icc a b) a
  let L := (eVariationOn γ (Icc a b)).toReal
  have ha := left_mem_Icc.2 hab
  have hs : ContinuousOn s (Icc a b) :=
    hbv.locallyBoundedVariationOn.continuousOn_variationOnFromTo_Icc ha subset_rfl hc
  have hm : MonotoneOn s (Icc a b) :=
    variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn ha
  symm
  refine Measure.ext_of_Iic _ _ fun y ↦ ?_
  rw [Measure.map_apply_of_aemeasurable ((hs.mono Ioc_subset_Icc_self).aemeasurable
    measurableSet_Ioc) measurableSet_Iic, Measure.restrict_apply' measurableSet_Ioc,
    ← restrict_Ioc_eq_restrict_Icc, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge y 0 with hy | hy
  · have he : s ⁻¹' Iic y ∩ Ioc a b = ∅ := eq_empty_of_forall_notMem fun t ht ↦
      hy.not_ge ((variationOnFromTo.mem_Icc hbv (Ioc_subset_Icc_self ht.2)).1.trans ht.1)
    rw [he, Iic_inter_Ioc_of_le (hy.le.trans ENNReal.toReal_nonneg), Ioc_eq_empty_of_le hy.le,
      measure_empty, measure_empty]
  have hi : s '' Icc a b = Icc 0 L := hbv.image_variationOnFromTo_Icc hc hab
  obtain ⟨u, hu, hu'⟩ : min y L ∈ s '' Icc a b := by
    rw [hi]
    exact ⟨le_min hy ENNReal.toReal_nonneg, min_le_right _ _⟩
  obtain ⟨t, ⟨⟨ht, hty⟩, hmax⟩⟩ :=
    (hs.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc y).exists_isGreatest
      ⟨u, hu, hu'.trans_le (min_le_left _ _)⟩
  have hst : s t = min y L := le_antisymm (le_min hty (variationOnFromTo.mem_Icc hbv ht).2)
    (hu'.symm.trans_le (hm hu ht (hmax ⟨hu, hu'.trans_le (min_le_left _ _)⟩)))
  have he : s ⁻¹' Iic y ∩ Ioc a b = Ioc a t := by
    exact Set.ext fun x ↦ ⟨fun h ↦ ⟨h.2.1, hmax ⟨Ioc_subset_Icc_self h.2, h.1⟩⟩,
      fun h ↦ ⟨(hm ⟨h.1.le, h.2.trans ht.2⟩ ht h.2).trans hty, h.1, h.2.trans ht.2⟩⟩
  have he' : Iic y ∩ Ioc 0 L = Ioc 0 (min y L) := by ext; simp; tauto
  rw [he, he', Real.volume_Ioc, sub_zero, ← hst, hμ t ht]
  simp only [s, variationOnFromTo.eq_of_le γ _ ht.1, inter_eq_right.2 (Icc_subset_Icc_right ht.2),
    ENNReal.ofReal_toReal (hbv.mono (Icc_subset_Icc_right ht.2))]

end LineIntegral

section Segment

variable {V P : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] [PseudoMetricSpace P]
  [NormedAddTorsor V P]

/-- The arc-length measure of the segment `AffineMap.lineMap p q` is `|q - p|` times Lebesgue
measure on `[0, 1]`. -/
@[simp]
theorem arcLengthMeasure_lineMap (p q : P) :
    arcLengthMeasure (AffineMap.lineMap p q : ℝ → P) = edist p q • volume.restrict (Icc 0 1) := by
  have h : arcLength (AffineMap.lineMap p q : ℝ → P) 0 1 ≠ ∞ := by
    rw [arcLength, (isGeodesicSegment_lineMap p q).eVariationOn_eq]
    exact edist_ne_top p q
  refine Measure.ext_of_Iic _ _ fun t => ?_
  have hF : (fun s => (arcLength (AffineMap.lineMap p q : ℝ → P) 0 (min s 1)).toReal) =
      fun s => max (min s 1) 0 * dist p q := by
    ext s
    rcases lt_or_ge (min s 1) 0 with hs | hs
    · simp [arcLength_eq_zero_of_le _ hs.le, hs.le]
    rw [arcLength, (isGeodesicSegment_lineMap p q).eVariationOn_eq_edist
      (left_mem_Icc.2 zero_le_one) ⟨hs, min_le_right s 1⟩ hs]
    simp [edist_dist, max_eq_left hs, abs_of_nonneg hs, mul_nonneg hs dist_nonneg]
  have hc : Continuous fun s : ℝ => max (min s 1) 0 * dist p q := by fun_prop
  rw [arcLengthMeasure_Iic h, hF, rightLim_eq_of_tendsto (hc.tendsto t |>.mono_left
    nhdsWithin_le_nhds)]
  rcases lt_or_ge t 0 with ht | ht
  · have : Iic t ∩ Icc 0 1 = ∅ := eq_empty_of_forall_notMem fun x hx => by
      simp only [mem_inter_iff, mem_Iic, mem_Icc] at hx; linarith
    simp [Measure.restrict_apply measurableSet_Iic, this, (min_le_left t 1).trans ht.le]
  · have : Iic t ∩ Icc 0 1 = Icc 0 (min t 1) := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
    simp [Measure.restrict_apply measurableSet_Iic, this, ht, edist_dist, ENNReal.ofReal_mul,
      mul_comm]

/-- The line integral along the segment `AffineMap.lineMap p q` is `|q - p|` times the integral of
the density along the segment over `[0, 1]`. -/
@[simp]
theorem lineIntegral_lineMap (p q : P) (ρ : P → ℝ≥0∞) :
    lineIntegral (AffineMap.lineMap p q : ℝ → P) ρ =
      edist p q * ∫⁻ t in Icc (0 : ℝ) 1, ρ (AffineMap.lineMap p q t) := by
  rw [lineIntegral_of_arcLength_ne_top (by
      rw [arcLength, (isGeodesicSegment_lineMap p q).eVariationOn_eq]; exact edist_ne_top p q),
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
  have h := setLIntegral_comp_mul_add_uIoc (fun s => ρ (p + s • v)) hℓ.ne' 0 0 1
  simp only [add_zero, mul_zero, mul_one, uIoc_of_le zero_le_one, uIoc_of_le hℓ.le,
    restrict_Ioc_eq_restrict_Icc] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul hℓ.le, abs_of_pos (inv_pos.2 hℓ),
    mul_inv_cancel₀ hℓ.ne', ENNReal.ofReal_one, one_mul]

/-- Cauchy–Schwarz along a segment: if `∫ ρ ds ≥ 1` along the segment of length `ℓ > 0` from `p`
in the unit direction `v`, then `∫₀^ℓ ρ(p + s v)² ds ≥ 1 / ℓ`. -/
theorem inv_le_setLIntegral_sq_of_one_le_lineIntegral {v : V} (hv : ‖v‖ = 1) (p : V) {ℓ : ℝ}
    (hℓ : 0 < ℓ) {ρ : V → ℝ≥0∞}
    (h : 1 ≤ lineIntegral (AffineMap.lineMap p (p + ℓ • v) : ℝ → V) ρ) :
    (ENNReal.ofReal ℓ)⁻¹ ≤ ∫⁻ s in Icc 0 ℓ, ρ (p + s • v) ^ 2 := by
  have hcs := sq_lineIntegral_le_mul_lineIntegral_sq (AffineMap.lineMap p (p + ℓ • v) : ℝ → V) ρ
  rw [arcLength, (isGeodesicSegment_lineMap _ _).eVariationOn_eq, edist_dist, dist_self_add_right,
    norm_smul, hv, mul_one, Real.norm_of_nonneg hℓ.le,
    lineIntegral_lineMap_add_smul hv p hℓ.le fun x => ρ x ^ 2] at hcs
  rw [ENNReal.inv_le_iff_le_mul (fun _ => (ENNReal.ofReal_pos.2 hℓ).ne')
    (fun h => absurd h ENNReal.ofReal_ne_top)]
  exact (one_le_pow₀ h).trans hcs

end NormedSpace

end TauCeti
