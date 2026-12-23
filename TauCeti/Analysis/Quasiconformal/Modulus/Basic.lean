/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.EMetricSpace.ArcLength
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Line integrals along paths and the modulus of a path family

The modulus of a family of paths is the basic conformal invariant of geometric function theory: it
measures how "thick" the family is, and quasiconformal maps distort it by a bounded factor. This
file sets up the definitions for paths parametrized by `[0, 1]` and proves their elementary
properties.

For a path `γ : ℝ → E` into a (weak pseudo) extended metric space, only its values on `[0, 1]`
matter. When `γ` has finite length `arcLength γ 0 1`, the arc-length measure `ds` of `γ` is the
Lebesgue–Stieltjes measure of `t ↦ arcLength γ 0 t`, cut off at `0` and `1`, and the *line
integral* of a density `ρ : E → [0, ∞]` along `γ` is `∫_γ ρ ds = ∫_{[0, 1]} ρ(γ t) ds(t)`. A path
of infinite length is given line integral `∞`, so that it imposes no condition in the definition
of the modulus.

A Borel density `ρ : ℂ → [0, ∞]` is *admissible* for a family `Γ` of paths in the plane when
`∫_γ ρ ds ≥ 1` for every `γ ∈ Γ`, and the *modulus* of `Γ` is the infimum of `∫ ρ² dA` over the
admissible `ρ`.

## Main definitions

* `TauCeti.arcLengthMeasure γ`: the arc-length measure of a path `γ` of finite length on `[0, 1]`.
* `TauCeti.lineIntegral γ ρ`: the line integral `∫_γ ρ ds` of `ρ` along `γ` on `[0, 1]`.
* `TauCeti.pathModulus`: the modulus of families of paths in `ℂ`, an outer measure on the paths.

## Main statements

* `TauCeti.arcLengthMeasure_Icc`, `TauCeti.arcLengthMeasure_univ`: the arc-length measure gives
  `[0, 1]`, and all of `ℝ`, the length of `γ`.
* `TauCeti.lineIntegral_const`: `∫_γ c ds = c · length(γ)`.
* `TauCeti.pathModulus_le`, `TauCeti.le_pathModulus_iff`: upper and lower bounds for the modulus.
* `TauCeti.pathModulus_eq_top_of_arcLength_eq_zero`: a family containing a constant path has
  modulus `∞`.
* `TauCeti.pathModulus_setOf_arcLength_ne_top`: the paths of infinite length do not affect the
  modulus.
* `TauCeti.pathModulus_le_volume_div_sq`: the length–area bound `M(Γ) ≤ area(E) / L²` for a family
  of paths in `E` of length at least `L`.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, Chapter I, Sections A and D.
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

/-- The arc-length measure of a path of finite length gives `[0, 1]` the length of the path. -/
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
theorem arcLengthMeasure_univ (h : arcLength γ 0 1 ≠ ∞) :
    arcLengthMeasure γ univ = arcLength γ 0 1 := by
  have hbot : Tendsto (monotone_toReal_arcLength_min h).stieltjesFunction atBot (𝓝 0) :=
    tendsto_const_nhds.congr' <| (eventually_lt_atBot 0).mono fun _ ht =>
      (stieltjesFunction_arcLength_of_neg h ht).symm
  have htop : Tendsto (monotone_toReal_arcLength_min h).stieltjesFunction atTop
      (𝓝 (arcLength γ 0 1).toReal) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun _ ht =>
      (stieltjesFunction_arcLength_of_one_le h ht).symm
  rw [arcLengthMeasure, dite_eq_left h, StieltjesFunction.measure_univ _ hbot htop, sub_zero,
    ENNReal.ofReal_toReal h]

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
theorem lineIntegral_const (h : arcLength γ 0 1 ≠ ∞) (c : ℝ≥0∞) :
    lineIntegral γ (fun _ => c) = c * arcLength γ 0 1 := by
  rw [lineIntegral_of_arcLength_ne_top h, setLIntegral_const, arcLengthMeasure_Icc h]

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

end LineIntegral

section Modulus

variable {Γ : Set (ℝ → ℂ)} {ρ : ℂ → ℝ≥0∞}

/-- The infimum of `∫ ρ² dA` over the Borel densities `ρ` that are admissible for `Γ`; this is
the function underlying the outer measure `TauCeti.pathModulus`. -/
private noncomputable def modulus (Γ : Set (ℝ → ℂ)) : ℝ≥0∞ :=
  ⨅ (ρ : ℂ → ℝ≥0∞) (_ : Measurable ρ) (_ : ∀ γ ∈ Γ, 1 ≤ lineIntegral γ ρ), ∫⁻ z, ρ z ^ 2

private lemma modulus_le (hρ : Measurable ρ) (hadm : ∀ γ ∈ Γ, 1 ≤ lineIntegral γ ρ) :
    modulus Γ ≤ ∫⁻ z, ρ z ^ 2 :=
  iInf₂_le_of_le ρ hρ (iInf_le _ hadm)

/-- Countable subadditivity: for each `i` take a density admissible for `Γ i` whose energy is
within `ε' i` of `modulus (Γ i)`, where `∑ ε' i ≤ ε`. Their supremum is admissible for the union,
and its square is at most the sum of their squares. -/
private lemma modulus_iUnion_le {ι : Type*} [Countable ι] (Γ : ι → Set (ℝ → ℂ)) :
    modulus (⋃ i, Γ i) ≤ ∑' i, modulus (Γ i) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt => ?_
  obtain ⟨ε', hε'0, hε'⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_ne_zero.2 hε.ne') ι
  have hchoice : ∀ i, ∃ ρ : ℂ → ℝ≥0∞, Measurable ρ ∧ (∀ γ ∈ Γ i, 1 ≤ lineIntegral γ ρ) ∧
      ∫⁻ z, ρ z ^ 2 < modulus (Γ i) + ε' i := fun i => by
    have hi : modulus (Γ i) < modulus (Γ i) + ε' i :=
      ENNReal.lt_add_right (ne_top_of_tsum_ne_top hlt.ne i) (hε'0 i).ne'
    simpa only [modulus, iInf_lt_iff, exists_prop] using hi
  choose ρ hρ hadm hint using hchoice
  calc modulus (⋃ i, Γ i) ≤ ∫⁻ z, (⨆ i, ρ i z) ^ 2 := by
        refine modulus_le (Measurable.iSup hρ) fun γ hγ => ?_
        obtain ⟨i, hi⟩ := mem_iUnion.1 hγ
        exact (hadm i γ hi).trans (lineIntegral_mono fun z => le_iSup (fun i => ρ i z) i)
    _ ≤ ∫⁻ z, ∑' i, ρ i z ^ 2 := by
        refine lintegral_mono fun z => ?_
        rw [ENNReal.iSup_pow_of_ne_zero two_ne_zero]
        exact iSup_le fun i => le_tsum (fun i => ρ i z ^ 2) i
    _ = ∑' i, ∫⁻ z, ρ i z ^ 2 := lintegral_tsum fun i => ((hρ i).pow_const 2).aemeasurable
    _ ≤ ∑' i, (modulus (Γ i) + ε' i) := tsum_le_tsum fun i => (hint i).le
    _ ≤ ∑' i, modulus (Γ i) + ε := by
        rw [tsum_add]
        gcongr

/-- The modulus `M(Γ)` of a family `Γ` of paths in the plane, parametrized by `[0, 1]`: the
infimum of `∫ ρ² dA` over the Borel densities `ρ : ℂ → [0, ∞]` that are admissible for `Γ`, that
is, satisfy `∫_γ ρ ds ≥ 1` for every `γ ∈ Γ` (`TauCeti.pathModulus_apply`). A path of infinite
length imposes no condition, since its line integral is `∞`.

The modulus is an outer measure on the paths: it vanishes on the empty family, is monotone, and
is countably subadditive, so `MeasureTheory.measure_mono`, `MeasureTheory.measure_union_le` and
`MeasureTheory.measure_iUnion_le` apply to it. -/
noncomputable def pathModulus : OuterMeasure (ℝ → ℂ) where
  measureOf := modulus
  empty := nonpos_iff_eq_zero.1 <| (modulus_le (ρ := 0) measurable_zero (by simp)).trans_eq
    (by simp)
  mono {_ _} h := le_iInf₂ fun ρ hρ => le_iInf fun hadm =>
    modulus_le hρ fun γ hγ => hadm γ (h hγ)
  iUnion_nat Γ _ := modulus_iUnion_le Γ

/-- The modulus of `Γ` is the infimum of `∫ ρ² dA` over the Borel densities admissible for `Γ`. -/
theorem pathModulus_apply (Γ : Set (ℝ → ℂ)) :
    pathModulus Γ =
      ⨅ (ρ : ℂ → ℝ≥0∞) (_ : Measurable ρ) (_ : ∀ γ ∈ Γ, 1 ≤ lineIntegral γ ρ), ∫⁻ z, ρ z ^ 2 :=
  (rfl)

/-- An admissible density bounds the modulus from above. -/
theorem pathModulus_le (hρ : Measurable ρ) (hadm : ∀ γ ∈ Γ, 1 ≤ lineIntegral γ ρ) :
    pathModulus Γ ≤ ∫⁻ z, ρ z ^ 2 :=
  modulus_le hρ hadm

/-- A lower bound for the modulus is a lower bound for `∫ ρ² dA` over the admissible `ρ`. -/
theorem le_pathModulus_iff {c : ℝ≥0∞} :
    c ≤ pathModulus Γ ↔
      ∀ ρ : ℂ → ℝ≥0∞, Measurable ρ → (∀ γ ∈ Γ, 1 ≤ lineIntegral γ ρ) → c ≤ ∫⁻ z, ρ z ^ 2 := by
  simp only [pathModulus_apply, le_iInf_iff]

/-- A family containing a path of length zero, such as a constant path, has modulus `∞`: no
density is admissible for it. -/
theorem pathModulus_eq_top_of_arcLength_eq_zero {γ : ℝ → ℂ} (hγ : γ ∈ Γ)
    (h : arcLength γ 0 1 = 0) : pathModulus Γ = ∞ := by
  refine top_unique (le_pathModulus_iff.2 fun ρ _ hadm => ?_)
  have := hadm γ hγ
  rw [lineIntegral_eq_zero_of_arcLength_eq_zero h] at this
  exact absurd this (by simp)

/-- The paths of infinite length do not affect the modulus. -/
theorem pathModulus_setOf_arcLength_ne_top (Γ : Set (ℝ → ℂ)) :
    pathModulus {γ ∈ Γ | arcLength γ 0 1 ≠ ∞} = pathModulus Γ := by
  refine le_antisymm (measure_mono fun γ hγ => hγ.1) ?_
  refine le_pathModulus_iff.2 fun ρ hρ hadm => pathModulus_le hρ fun γ hγ => ?_
  by_cases h : arcLength γ 0 1 = ∞
  · simp [h]
  · exact hadm γ ⟨hγ, h⟩

/-- The length–area bound: if every path of `Γ` maps `[0, 1]` into a set `E` and has length at
least `L ≠ 0`, then `M(Γ) ≤ area(E) / L²`. The density `L⁻¹` on a measurable hull of `E` is
admissible. -/
theorem pathModulus_le_volume_div_sq {E : Set ℂ} {L : ℝ≥0∞} (hL : L ≠ 0)
    (hmaps : ∀ γ ∈ Γ, MapsTo γ (Icc 0 1) E) (hlen : ∀ γ ∈ Γ, L ≤ arcLength γ 0 1) :
    pathModulus Γ ≤ volume E / L ^ 2 := by
  set F := toMeasurable volume E
  have hF : MeasurableSet F := measurableSet_toMeasurable volume E
  calc pathModulus Γ ≤ ∫⁻ z, F.indicator (fun _ => L⁻¹) z ^ 2 := by
        refine pathModulus_le (measurable_const.indicator hF) fun γ hγ => ?_
        by_cases h : arcLength γ 0 1 = ∞
        · simp [h]
        have hρ : EqOn (F.indicator fun _ => L⁻¹) (fun _ => L⁻¹) (γ '' Icc 0 1) := by
          rintro _ ⟨t, ht, rfl⟩
          exact indicator_of_mem (subset_toMeasurable volume E (hmaps γ hγ ht)) _
        rw [lineIntegral_congr hρ, lineIntegral_const h,
          ← ENNReal.inv_mul_cancel hL (ne_top_of_le_ne_top h (hlen γ hγ))]
        gcongr
        exact hlen γ hγ
    _ = ∫⁻ z, F.indicator (fun _ => L⁻¹ ^ 2) z := by
        congr 1
        ext z
        by_cases hz : z ∈ F <;> simp [hz]
    _ = volume E / L ^ 2 := by
        rw [lintegral_indicator_const hF, measure_toMeasurable, ENNReal.div_eq_inv_mul,
          ENNReal.inv_pow]

end Modulus

end TauCeti
