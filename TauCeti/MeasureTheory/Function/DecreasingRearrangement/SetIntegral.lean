/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import TauCeti.MeasureTheory.Function.DecreasingRearrangement
import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Integrated rearrangements as suprema of set integrals

The integral of a nonnegative function over any set of measure at most `t` is bounded by
`∫₀ᵗ f*`. For an atomless measure and an a.e. measurable function, the bound is sharp among
measurable sets of measure exactly `t`, provided the total mass is at least `t`.

On an infinite measure space the supremum need not be attained. For example, on the positive
half-line, `x / (1 + x)` has rearrangement identically one but is strictly below one everywhere.
To approximate the supremum, keep the strict superlevel set at `f* t` and fill the remaining
mass from a lower level using Sierpiński's theorem.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft (2019), Proposition 3.24.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞} {t : ℝ}

/-- The integrated rearrangement bounds the integral on any set of measure at most `t`. -/
theorem setLIntegral_le_integratedDecreasingRearrangement (f : α → ℝ≥0∞) {s : Set α}
    (hs : μ s ≤ ENNReal.ofReal t) :
    ∫⁻ x in s, f x ∂μ ≤ μ.integratedDecreasingRearrangement f t := by
  obtain ⟨g, hg, hfg, heq⟩ := μ.exists_measurable_ge_decreasingRearrangement_eq f
  rw [← μ.integratedDecreasingRearrangement_congr (fun x _ ↦ congrFun heq x) t,
    μ.integratedDecreasingRearrangement_eq_iInf_lintegral_sub hg.aemeasurable]
  refine le_iInf fun c ↦ ?_
  calc
    ∫⁻ x in s, f x ∂μ ≤ ∫⁻ x in s, (g x - c + c) ∂μ :=
      lintegral_mono fun x ↦ (hfg x).trans le_tsub_add
    _ ≤ (∫⁻ x, (g x - c) ∂μ) + ENNReal.ofReal t * c := by
      rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm c]
      exact add_le_add (setLIntegral_le_lintegral _ _) (mul_le_mul_left hs c)

variable [NoAtoms μ]

/-- Keep all the excess above the threshold and collect at least `b` per unit of mass. -/
private theorem exists_setLIntegral_ge_of_le_decreasingRearrangement (hf : Measurable f)
    {b : ℝ≥0∞} (hb : b ≤ μ.decreasingRearrangement f t)
    (hm : ENNReal.ofReal t ≤ μ {x | b ≤ f x}) :
    ∃ s : Set α, MeasurableSet s ∧ μ s = ENNReal.ofReal t ∧
      (∫⁻ x, (f x - μ.decreasingRearrangement f t) ∂μ) + ENNReal.ofReal t * b ≤
        ∫⁻ x in s, f x ∂μ := by
  let c := μ.decreasingRearrangement f t
  let u := {x | c < f x}
  have hu : MeasurableSet u := measurableSet_lt measurable_const hf
  have hμu : μ u ≤ ENNReal.ofReal t := μ.measure_setOf_decreasingRearrangement_lt_le f t
  obtain ⟨v, hv, hvm, hμv⟩ := NoAtoms.exists_measurable_subset_measure_eq
    ((measurableSet_le measurable_const hf).diff hu)
    ((tsub_le_tsub_right hm (μ u)).trans le_measure_sdiff)
  have hs := hu.union hvm
  have hμs : μ (u ∪ v) = ENNReal.ofReal t := by
    rw [measure_union (disjoint_sdiff_right.mono_right hv) hvm, hμv, add_tsub_cancel_of_le hμu]
  refine ⟨u ∪ v, hs, hμs, ?_⟩
  have hexcess : (∫⁻ x in u ∪ v, (f x - c) ∂μ) = ∫⁻ x, (f x - c) ∂μ := by
    rw [← lintegral_indicator hs, indicator_eq_self.2]
    exact fun _ hx ↦ Or.inl (lt_of_not_ge fun h ↦ hx (tsub_eq_zero_of_le h))
  calc
    _ = ∫⁻ x in u ∪ v, (f x - c + b) ∂μ := by
      rw [lintegral_add_right _ measurable_const, hexcess, setLIntegral_const, hμs, mul_comm b]
    _ ≤ ∫⁻ x in u ∪ v, f x ∂μ := by
      refine setLIntegral_mono hf fun x hx ↦ ?_
      have hbx : b ≤ f x := hx.elim (fun h ↦ hb.trans h.le) (fun h ↦ (hv h).1)
      exact (add_le_add_left (tsub_le_tsub_left hb (f x)) b).trans_eq
        (tsub_add_cancel_of_le hbx)

/-- On an atomless space, the integrated rearrangement is the supremum of the integrals over
measurable sets of the prescribed mass. No finiteness assumption on the measure is needed. -/
theorem integratedDecreasingRearrangement_eq_iSup_setLIntegral (hf : AEMeasurable f μ)
    (ht : ENNReal.ofReal t ≤ μ univ) :
    μ.integratedDecreasingRearrangement f t =
      ⨆ (s : Set α) (_ : MeasurableSet s) (_ : μ s = ENNReal.ofReal t), ∫⁻ x in s, f x ∂μ := by
  refine le_antisymm ?_ (iSup_le fun s ↦ iSup_le fun _ ↦ iSup_le fun hs ↦
    μ.setLIntegral_le_integratedDecreasingRearrangement f hs.le)
  let g := hf.mk f
  rw [μ.integratedDecreasingRearrangement_congr_ae hf.ae_eq_mk,
    μ.integratedDecreasingRearrangement_eq_lintegral_sub hf.measurable_mk.aemeasurable]
  -- Zero is admissible even when the threshold vanishes. Every strictly lower level works too.
  let B := {b | b ≤ μ.decreasingRearrangement g t ∧ ENNReal.ofReal t ≤ μ {x | b ≤ g x}}
  have : Nonempty B := ⟨⟨0, zero_le, by simpa using ht⟩⟩
  have hle : μ.decreasingRearrangement g t ≤ ⨆ b : B, b.val := by
    rw [μ.decreasingRearrangement_def]
    refine iSup_le fun b ↦ iSup_le fun hm ↦ le_iSup (fun b : B ↦ b.val) ⟨b, ?_, ?_⟩
    · exact (μ.lt_decreasingRearrangement_iff.2 hm).le
    · exact hm.le.trans (measure_mono fun x (h : b < g x) ↦ h.le)
  refine (add_le_add le_rfl (mul_le_mul_right hle (ENNReal.ofReal t))).trans ?_
  rw [ENNReal.mul_iSup, ENNReal.add_iSup]
  refine iSup_le fun b ↦ ?_
  obtain ⟨s, hs, hμs, hbound⟩ := μ.exists_setLIntegral_ge_of_le_decreasingRearrangement
    hf.measurable_mk b.property.1 b.property.2
  refine le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le hμs ?_))
  exact hbound.trans_eq (lintegral_congr_ae (ae_restrict_of_ae hf.ae_eq_mk.symm))

end MeasureTheory.Measure
