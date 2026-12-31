/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.MeasureTheory.Integral.CurveIntegral.ArcLength
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The modulus of a path family

The modulus of a family of paths is the basic conformal invariant of geometric function theory: it
measures how "thick" the family is, and quasiconformal maps distort it by a bounded factor. This
file defines it for paths parametrized by `[0, 1]` and proves its elementary properties.

A Borel density `ρ : ℂ → [0, ∞]` is *admissible* for a family `Γ` of paths in the plane when
the line integral `TauCeti.lineIntegral γ ρ`, that is `∫_γ ρ ds`, is at least `1` for every
`γ ∈ Γ`, and the *modulus* of `Γ` is the infimum of `∫ ρ² dA` over the admissible `ρ`. A path of
infinite length has line integral `∞`, so it imposes no condition.

## Main definitions

* `TauCeti.pathModulus`: the modulus of families of paths in `ℂ`, an outer measure on the paths.
* `TauCeti.joiningPaths D α β`: the family of paths on `[0, 1]` that join `α` to `β` through `D`.

## Main statements

* `TauCeti.pathModulus_le`, `TauCeti.le_pathModulus_iff`: upper and lower bounds for the modulus.
* `TauCeti.pathModulus_eq_top_of_arcLength_eq_zero`: a family containing a constant path has
  modulus `∞`.
* `TauCeti.pathModulus_setOf_arcLength_ne_top`: the paths of infinite length do not affect the
  modulus.
* `TauCeti.pathModulus_le_volume_div_sq`: the length–area bound `M(Γ) ≤ area(E) / L²` for a family
  of paths in `E` of length at least `L`.
* `TauCeti.comp_mem_joiningPaths`: a map continuous on `closure D` carries the paths joining `α`
  to `β` through `D` to paths joining `f '' α` to `f '' β` through `f '' D`.
* `TauCeti.pathModulus_joiningPaths_le`: the length–area bound for the paths joining two sets at
  distance at least `L` through `D`, `M ≤ area(closure D) / L²`.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, Chapter I, Sections A and D.
* O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, Chapter I.
-/

open Set Filter MeasureTheory Topology
open scoped ENNReal

public section

namespace TauCeti

section Modulus

variable {Γ : Set (ℝ → ℂ)} {ρ : ℂ → ℝ≥0∞}

/-- The infimum of `∫ ρ² dA` over the Borel densities `ρ` that are admissible for `Γ`; this is
the function underlying the outer measure `TauCeti.pathModulus`. -/
private noncomputable def modulus (Γ : Set (ℝ → ℂ)) : ℝ≥0∞ :=
  ⨅ (ρ : ℂ → ℝ≥0∞) (_ : Measurable ρ) (_ : ∀ γ ∈ Γ, 1 ≤ lineIntegral γ ρ), ∫⁻ z, ρ z ^ 2

private lemma modulus_le (hρ : Measurable ρ) (hadm : ∀ γ ∈ Γ, 1 ≤ lineIntegral γ ρ) :
    modulus Γ ≤ ∫⁻ z, ρ z ^ 2 :=
  iInf₂_le_of_le ρ hρ (iInf_le _ hadm)

/-- The modulus of a countable union of path families is at most the sum of their moduli. -/
private lemma modulus_iUnion_le {ι : Type*} [Countable ι] (Γ : ι → Set (ℝ → ℂ)) :
    modulus (⋃ i, Γ i) ≤ ∑' i, modulus (Γ i) := by
  -- For each `i`, take a density admissible for `Γ i` whose energy is within `ε' i` of
  -- `modulus (Γ i)`, where `∑ ε' i ≤ ε`. Their supremum is admissible for the union, and its
  -- square is at most the sum of their squares.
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
least `L ≠ 0`, then `M(Γ) ≤ area(E) / L²`. No measurability of `E` is required. -/
theorem pathModulus_le_volume_div_sq {E : Set ℂ} {L : ℝ≥0∞} (hL : L ≠ 0)
    (hmaps : ∀ γ ∈ Γ, MapsTo γ (Icc 0 1) E) (hlen : ∀ γ ∈ Γ, L ≤ arcLength γ 0 1) :
    pathModulus Γ ≤ volume E / L ^ 2 := by
  -- The density `L⁻¹` on a measurable hull of `E` is admissible.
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

section JoiningPaths

variable {X : Type*} [TopologicalSpace X] {D D' α α' β β' : Set X} {γ : ℝ → X}

/-- The family of paths that join `α` to `β` through `D`: the maps `γ : ℝ → X` that are
continuous on `[0, 1]`, start in `α` (`γ 0 ∈ α`), end in `β` (`γ 1 ∈ β`), and lie in `D` at every
`0 < t < 1`. By continuity such a path maps `[0, 1]` into `closure D`
(`TauCeti.mapsTo_closure_of_mem_joiningPaths`), so only the parts of `α` and `β` in `closure D`
matter (`TauCeti.joiningPaths_inter_closure`). -/
def joiningPaths (D α β : Set X) : Set (ℝ → X) :=
  {γ | ContinuousOn γ (Icc 0 1) ∧ γ 0 ∈ α ∧ γ 1 ∈ β ∧ ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ D}

@[simp]
theorem mem_joiningPaths :
    γ ∈ joiningPaths D α β ↔
      ContinuousOn γ (Icc 0 1) ∧ γ 0 ∈ α ∧ γ 1 ∈ β ∧ ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ D :=
  Iff.rfl

/-- No path joins anything through the empty set. -/
@[simp]
theorem joiningPaths_empty (α β : Set X) : joiningPaths ∅ α β = (∅ : Set (ℝ → X)) :=
  eq_empty_of_forall_notMem fun _ hγ => hγ.2.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩

/-- The family of joining paths is monotone in the domain and in both end sets. -/
@[gcongr]
theorem joiningPaths_mono (hD : D ⊆ D') (hα : α ⊆ α') (hβ : β ⊆ β') :
    joiningPaths D α β ⊆ joiningPaths D' α' β' :=
  fun _ hγ => ⟨hγ.1, hα hγ.2.1, hβ hγ.2.2.1, fun t ht => hD (hγ.2.2.2 t ht)⟩

/-- A path joining `α` to `β` through `D` maps `[0, 1]` into the closure of `D`. -/
theorem mapsTo_closure_of_mem_joiningPaths (hγ : γ ∈ joiningPaths D α β) :
    MapsTo γ (Icc 0 1) (closure D) := by
  intro t ht
  have hcl : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  exact closure_mono (image_subset_iff.2 hγ.2.2.2)
    (((hγ.1 t ht).mono Ioo_subset_Icc_self).mem_closure_image hcl)

/-- Composing a path joining `α` to `β` through `D` with a map `f` that is continuous on the
closure of `D` gives a path joining `f '' α` to `f '' β` through `f '' D`. -/
theorem comp_mem_joiningPaths {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    (hf : ContinuousOn f (closure D)) (hγ : γ ∈ joiningPaths D α β) :
    f ∘ γ ∈ joiningPaths (f '' D) (f '' α) (f '' β) :=
  ⟨hf.comp hγ.1 (mapsTo_closure_of_mem_joiningPaths hγ), mem_image_of_mem f hγ.2.1,
    mem_image_of_mem f hγ.2.2.1, fun t ht => mem_image_of_mem f (hγ.2.2.2 t ht)⟩

/-- Only the points of `α` and `β` in the closure of `D` can be joined through `D`. -/
theorem joiningPaths_inter_closure (D α β : Set X) :
    joiningPaths D (α ∩ closure D) (β ∩ closure D) = joiningPaths D α β := by
  refine (joiningPaths_mono subset_rfl inter_subset_left inter_subset_left).antisymm
    fun γ hγ => ?_
  have h := mapsTo_closure_of_mem_joiningPaths hγ
  exact ⟨hγ.1, ⟨hγ.2.1, h (left_mem_Icc.2 zero_le_one)⟩,
    ⟨hγ.2.2.1, h (right_mem_Icc.2 zero_le_one)⟩, hγ.2.2.2⟩

end JoiningPaths

/-- The length–area bound for joining families: if every point of `α` is at distance at least
`L ≠ 0` from every point of `β`, the paths joining `α` to `β` through `D` have modulus at most
`area(closure D) / L²`. -/
theorem pathModulus_joiningPaths_le {D α β : Set ℂ} {L : ℝ≥0∞} (hL : L ≠ 0)
    (hdist : ∀ z ∈ α, ∀ w ∈ β, L ≤ edist z w) :
    pathModulus (joiningPaths D α β) ≤ volume (closure D) / L ^ 2 :=
  pathModulus_le_volume_div_sq hL (fun _ hγ => mapsTo_closure_of_mem_joiningPaths hγ)
    fun _ hγ => (hdist _ hγ.2.1 _ hγ.2.2.1).trans (edist_le_arcLength _ zero_le_one)

end TauCeti
