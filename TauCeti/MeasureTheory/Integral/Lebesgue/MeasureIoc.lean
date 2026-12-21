/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Lebesgue integrals of the masses of half-open intervals

For an s-finite measure `m` on `ℝ`, integrating the mass of a half-open interval with one fixed
endpoint against Lebesgue measure gives the integral of a hinge function against `m`:

* `∫⁻ s in (a, x], m (a, s] = ∫⁻ t in (a, ∞), (x - t)⁺ dm(t)`;
* `∫⁻ s in (x, a], m (s, a] = ∫⁻ t in (-∞, a], (t - x)⁺ dm(t)`.

Both compute the product measure of `{(s, t) | a < t ≤ s}`, respectively of
`{(s, t) | s < t ≤ a}`. When `m` is the Stieltjes measure of a nondecreasing right-continuous `F`,
the left-hand sides are `∫ (F s - F a) ds` and `∫ (F a - F s) ds`, so these identities are the
integration by parts behind Taylor's formula for convex functions of one real variable.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- Integrating the mass `m (a, s]` over `s ∈ (a, x]` gives the integral of the hinge
`t ↦ (x - t)⁺` against `m` over `(a, ∞)`. -/
theorem setLIntegral_measure_Ioc_left (m : Measure ℝ) [SFinite m] (a x : ℝ) :
    ∫⁻ s in Ioc a x, m (Ioc a s) = ∫⁻ t in Ioi a, ENNReal.ofReal (x - t) ∂m := by
  set S : Set (ℝ × ℝ) := {p | a < p.2 ∧ p.2 ≤ p.1}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  calc ∫⁻ s in Ioc a x, m (Ioc a s)
      = (volume.restrict (Ioc a x)).prod m S := (Measure.prod_apply hS).symm
    _ = ∫⁻ t, volume.restrict (Ioc a x) ((·, t) ⁻¹' S) ∂m := Measure.prod_apply_symm hS
    _ = ∫⁻ t, (Ioi a).indicator (fun t ↦ ENNReal.ofReal (x - t)) t ∂m := by
        refine lintegral_congr fun t ↦ ?_
        rw [Measure.restrict_apply (measurable_prodMk_right hS)]
        by_cases ht : a < t
        · have hset : (·, t) ⁻¹' S ∩ Ioc a x = Icc t x := by
            ext s
            simp only [S, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioc, mem_Icc]
            exact ⟨fun h ↦ ⟨h.1.2, h.2.2⟩, fun h ↦ ⟨⟨ht, h.1⟩, ht.trans_le h.1, h.2⟩⟩
          rw [indicator_of_mem (show t ∈ Ioi a from ht), hset, Real.volume_Icc]
        · have hset : (·, t) ⁻¹' S ∩ Ioc a x = ∅ := by
            ext s
            simp only [S, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false,
              iff_false]
            exact fun h ↦ ht h.1.1
          rw [indicator_of_notMem (show t ∉ Ioi a from ht), hset, measure_empty]
    _ = ∫⁻ t in Ioi a, ENNReal.ofReal (x - t) ∂m := lintegral_indicator measurableSet_Ioi _

/-- Integrating the mass `m (s, a]` over `s ∈ (x, a]` gives the integral of the hinge
`t ↦ (t - x)⁺` against `m` over `(-∞, a]`. -/
theorem setLIntegral_measure_Ioc_right (m : Measure ℝ) [SFinite m] (x a : ℝ) :
    ∫⁻ s in Ioc x a, m (Ioc s a) = ∫⁻ t in Iic a, ENNReal.ofReal (t - x) ∂m := by
  set S : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 ≤ a}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  calc ∫⁻ s in Ioc x a, m (Ioc s a)
      = (volume.restrict (Ioc x a)).prod m S := (Measure.prod_apply hS).symm
    _ = ∫⁻ t, volume.restrict (Ioc x a) ((·, t) ⁻¹' S) ∂m := Measure.prod_apply_symm hS
    _ = ∫⁻ t, (Iic a).indicator (fun t ↦ ENNReal.ofReal (t - x)) t ∂m := by
        refine lintegral_congr fun t ↦ ?_
        rw [Measure.restrict_apply (measurable_prodMk_right hS)]
        by_cases ht : t ≤ a
        · have hset : (·, t) ⁻¹' S ∩ Ioc x a = Ioo x t := by
            ext s
            simp only [S, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioc, mem_Ioo]
            exact ⟨fun h ↦ ⟨h.2.1, h.1.1⟩, fun h ↦ ⟨⟨h.2, ht⟩, h.1, h.2.le.trans ht⟩⟩
          rw [indicator_of_mem (show t ∈ Iic a from ht), hset, Real.volume_Ioo]
        · have hset : (·, t) ⁻¹' S ∩ Ioc x a = ∅ := by
            ext s
            simp only [S, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false,
              iff_false]
            exact fun h ↦ ht h.1.2
          rw [indicator_of_notMem (show t ∉ Iic a from ht), hset, measure_empty]
    _ = ∫⁻ t in Iic a, ENNReal.ofReal (t - x) ∂m := lintegral_indicator measurableSet_Iic _

end MeasureTheory
