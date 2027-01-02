/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# A function is bounded by its essential suprema on half-lines

For every measure `μ` on `ℝ` and any `u : ℝ → ℝ≥0∞`, almost every `t` satisfies
`u t ≤ eLpNormEssSup ((Iic t).indicator u) μ`: the value at `t` is at most the essential supremum
of `u` on the half-line ending at `t`. Since `eLpNorm f ∞ μ` is at least `eLpNormEssSup f μ` (it is
equal for almost everywhere strongly measurable `f` and `∞` otherwise), the same bound holds with
`eLpNorm ((Iic t).indicator u) ∞ μ`.

More generally, the half-lines may be pulled back along any function `φ` on a measure space
`(α, ν)` with values in a linear order with a second-countable order topology: for each fixed `φ`
and `f : α → ℝ≥0∞`, almost every `y` satisfies `f y ≤ essSup f (ν.restrict (φ ⁻¹' Iic (φ y)))`,
with no measurability assumption on `f` or `φ`. For `φ = -‖·‖` on a normed space this bounds a
function almost everywhere by its essential supremum outside the ball through the point, which is
how radially decreasing majorants of kernels are built.

## Main results

* `TauCeti.measure_le_of_forall_inter_preimage_Iic`: a set `S` whose truncations
  `S ∩ φ ⁻¹' (-∞, φ t]`, `t ∈ S`, all have measure at most `c` has measure at most `c`.
* `TauCeti.ae_le_essSup_restrict_preimage_Iic`: `f y ≤ essSup f (ν.restrict (φ ⁻¹' Iic (φ y)))`
  for `ν`-almost every `y`.
* `TauCeti.ae_le_eLpNormEssSup_indicator_Iic`: `u t ≤ eLpNormEssSup ((Iic t).indicator u) μ` for
  `μ`-almost every `t`.
* `TauCeti.ae_le_eLpNorm_top_indicator_Iic`: `u t ≤ eLpNorm ((Iic t).indicator u) ∞ μ` for
  `μ`-almost every `t`.
* `TauCeti.ae_le_essSup_indicator_Ioi`: if singletons are null,
  `v x ≤ essSup ((Ioi x).indicator v) μ`
  for `μ`-almost every `x`.

## Proof

Write `g t = eLpNormEssSup ((Iic t).indicator u) μ`. The exceptional set is the union over
rationals `r` of `S_r = {t | g t < r < u t}`. For `t ∈ S_r`, every `s ∈ S_r` with `s ≤ t` has
`u s > r > g t`, so `S_r ∩ (-∞, t]` is null. A set `S` all of whose truncations
`S ∩ φ ⁻¹' (-∞, φ t]`, `t ∈ S`, have measure at most `c` has measure at most `c`: Mathlib supplies
a countable subset of `φ '' S` with a point at least as large as each value in `φ '' S`. Choosing
preimages in `S` gives a countable cover by nested truncations. The indicator statement follows by
taking `φ = id`.
-/

public section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

variable {μ : Measure ℝ}

section Preimage

variable {α β : Type*} [MeasurableSpace α] {ν : Measure α} [LinearOrder β]
  [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]

/-- Let `φ` take values in a linear order with a second-countable order topology. A set `S` whose
truncations `S ∩ φ ⁻¹' (-∞, φ t]`, `t ∈ S`, all have measure at most `c` has measure at most `c`. In
particular, `S` is null when all these truncations are. -/
theorem measure_le_of_forall_inter_preimage_Iic (φ : α → β) {S : Set α} {c : ℝ≥0∞}
    (h : ∀ t ∈ S, ν (S ∩ φ ⁻¹' Iic (φ t)) ≤ c) : ν S ≤ c := by
  obtain ⟨d, hds, hdc, hd⟩ := exists_countable_subset_mem_closure_inter_Ici (φ '' S)
  have hpre : ∀ u : d, ∃ t ∈ S, φ t = (u : β) := fun u ↦ hds u.property
  choose t ht hφ using hpre
  have : Countable d := hdc.to_subtype
  have hmono : Monotone fun u : d ↦ S ∩ φ ⁻¹' Iic (φ (t u)) := fun u w huw ↦ by
    simp only [hφ]
    gcongr
  calc ν S ≤ ν (⋃ u : d, S ∩ φ ⁻¹' Iic (φ (t u))) := measure_mono fun s hs ↦ by
        obtain ⟨u, hud, hsu⟩ :=
          closure_nonempty_iff.mp ⟨φ s, hd _ (mem_image_of_mem φ hs)⟩
        exact mem_iUnion.2
          ⟨⟨u, hud⟩, hs, by simpa only [mem_preimage, mem_Iic, mem_Ici, hφ] using hsu⟩
    _ = ⨆ u : d, ν (S ∩ φ ⁻¹' Iic (φ (t u))) := hmono.directed_le.measure_iUnion
    _ ≤ c := iSup_le fun u ↦ h _ (ht u)

/-- Let `φ` take values in a linear order with a second-countable order topology. Every
`f : α → ℝ≥0∞` is almost everywhere at most its essential supremum on the sublevel set of `φ`
through the point: `f y ≤ essSup f (ν.restrict (φ ⁻¹' Iic (φ y)))` for `ν`-almost every `y`. -/
theorem ae_le_essSup_restrict_preimage_Iic (φ : α → β) (f : α → ℝ≥0∞) :
    ∀ᵐ y ∂ν, f y ≤ essSup f (ν.restrict (φ ⁻¹' Iic (φ y))) := by
  set g : α → ℝ≥0∞ := fun y ↦ essSup f (ν.restrict (φ ⁻¹' Iic (φ y)))
  set S : ℚ → Set α := fun r ↦ {y | g y < ENNReal.ofReal r ∧ ENNReal.ofReal r < f y}
  -- For `y ∈ S r`, `f ≤ g y` almost everywhere on the sublevel set through `y`, so the
  -- truncation of `S r` at `y` is null.
  have hS : ∀ r y, y ∈ S r → ν (S r ∩ φ ⁻¹' Iic (φ y)) = 0 := fun r y hy ↦
    measure_mono_null (t := {z | g y < f z} ∩ φ ⁻¹' Iic (φ y))
      (fun z hz ↦ ⟨hy.1.trans hz.1.2, hz.2⟩)
      (Measure.measure_inter_eq_zero_of_restrict
        (meas_essSup_lt (f := f) (μ := ν.restrict (φ ⁻¹' Iic (φ y)))))
  have hnull : ν (⋃ r, S r) = 0 :=
    measure_iUnion_null fun r ↦ nonpos_iff_eq_zero.1 <|
      measure_le_of_forall_inter_preimage_Iic φ fun y hy ↦ (hS r y hy).le
  refine measure_mono_null (fun y hy ↦ ?_) hnull
  obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (not_le.1 hy)
  exact mem_iUnion.2 ⟨r, hr1, hr2⟩

end Preimage

/-- For every measure `μ` on `ℝ`, almost every `t` satisfies
`u t ≤ eLpNormEssSup ((Iic t).indicator u) μ`. -/
theorem ae_le_eLpNormEssSup_indicator_Iic (u : ℝ → ℝ≥0∞) :
    ∀ᵐ t ∂μ, u t ≤ eLpNormEssSup ((Iic t).indicator u) μ := by
  filter_upwards [ae_le_essSup_restrict_preimage_Iic (ν := μ) id u] with t ht
  simpa only [eLpNormEssSup_eq_essSup_eNorm, eNorm_eq_self,
    ENNReal.essSup_indicator_eq_essSup_restrict measurableSet_Iic.nullMeasurableSet,
    preimage_id, id_eq] using ht

/-- For every measure `μ` on `ℝ`, almost every `t` satisfies
`u t ≤ eLpNorm ((Iic t).indicator u) ∞ μ`. -/
theorem ae_le_eLpNorm_top_indicator_Iic (u : ℝ → ℝ≥0∞) :
    ∀ᵐ t ∂μ, u t ≤ eLpNorm ((Iic t).indicator u) ∞ μ :=
  (ae_le_eLpNormEssSup_indicator_Iic u).mono fun _ ht ↦ ht.trans eLpNormEssSup_le_eLpNorm_top

/-- If singletons are null, then for almost every `x`, the value `v x` is bounded by the
essential supremum of `v` on `(x, ∞)`. -/
theorem ae_le_essSup_indicator_Ioi [NullSingletonClass μ] (v : ℝ → ℝ≥0∞) :
    ∀ᵐ x ∂μ, v x ≤ essSup ((Ioi x).indicator v) μ := by
  filter_upwards [ae_le_essSup_restrict_preimage_Iic (ν := μ) OrderDual.toDual v] with x hx
  have hI : OrderDual.toDual ⁻¹' Iic (OrderDual.toDual x) = Ici x := by
    ext
    simp
  rw [hI] at hx
  rwa [ENNReal.essSup_indicator_eq_essSup_restrict measurableSet_Ioi.nullMeasurableSet,
    restrict_Ioi_eq_restrict_Ici]

end TauCeti
