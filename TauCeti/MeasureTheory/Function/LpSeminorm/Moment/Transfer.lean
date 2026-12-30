/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Passing moment comparisons to limits

A uniform comparison between two moment seminorms passes to a limit in the first
seminorm. Applying this to increments shows that convergence in one moment implies
convergence in another whenever the increments satisfy a uniform comparison.
This applies to quasi-norms below exponent one and needs no completeness of the target.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
  {f : ι → Ω → E} {g : Ω → E} {p q : ℝ≥0∞}

/-- A uniform moment comparison passes to an `Lᵖ` limit, including at the
supremum exponent and at positive exponents below one. -/
theorem eLpNorm_le_mul_of_tendsto_eLpNorm_sub
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hp : p ≠ 0) (C : ℝ≥0)
    (h : Tendsto (fun i ↦ eLpNorm (f i - g) p μ) l (𝓝 0))
    (hcomp : ∀ᶠ i in l, eLpNorm (f i) q μ ≤ C * eLpNorm (f i) p μ) :
    eLpNorm g q μ ≤ C * eLpNorm g p μ := by
  have hnorm : Tendsto (fun i ↦ eLpNorm (f i) p μ) l (𝓝 (eLpNorm g p μ)) := by
    have h' : Tendsto (fun i ↦ eLpNorm (g - f i) p μ) l (𝓝 0) := by
      simpa only [eLpNorm_sub_comm] using h
    simpa only [sub_zero] using
      (TauCeti.tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := 0) h')
  have hmul := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) hnorm
    (Or.inr ENNReal.coe_ne_top)
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  exact eLpNorm_le_of_tendstoInMeasure
    (hcomp.and (hmul.eventually (gt_mem_nhds hb)) |>.mono fun i hi ↦ hi.1.trans hi.2.le)
    (tendstoInMeasure_of_tendsto_eLpNorm hp h) hf

/-- If the increments `f j - f i` from a fixed index `i` eventually satisfy a uniform
moment comparison, then so does the remaining error `f i - g` of an `Lᵖ` limit `g`. -/
theorem eLpNorm_sub_le_mul_of_increment_le_mul
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hp : p ≠ 0) (C : ℝ≥0) {i : ι}
    (hcomp : ∀ᶠ j in l, eLpNorm (f j - f i) q μ ≤ C * eLpNorm (f j - f i) p μ)
    (h : Tendsto (fun i ↦ eLpNorm (f i - g) p μ) l (𝓝 0)) :
    eLpNorm (f i - g) q μ ≤ C * eLpNorm (f i - g) p μ := by
  have ht : Tendsto (fun j ↦ eLpNorm ((f j - f i) - (g - f i)) p μ) l (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_right] using h
  simpa only [eLpNorm_sub_comm] using
    eLpNorm_le_mul_of_tendsto_eLpNorm_sub (fun j ↦ (hf j).sub (hf i)) hp C ht hcomp

/-- If the increments of a sequence satisfy a uniform moment comparison, convergence
in the first moment seminorm implies convergence in the second. For each fixed starting
index, the comparison need only hold eventually in the terminal index. -/
theorem tendsto_eLpNorm_sub_of_increment_le_mul
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hp : p ≠ 0) (C : ℝ≥0)
    (hcomp : ∀ i, ∀ᶠ j in l,
      eLpNorm (f j - f i) q μ ≤ C * eLpNorm (f j - f i) p μ)
    (h : Tendsto (fun i ↦ eLpNorm (f i - g) p μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (f i - g) q μ) l (𝓝 0) := by
  have hbound (i : ι) : eLpNorm (f i - g) q μ ≤ C * eLpNorm (f i - g) p μ :=
    eLpNorm_sub_le_mul_of_increment_le_mul hf hp C (hcomp i) h
  have ht := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ zero_le) hbound

omit [l.IsCountablyGenerated] in
/-- A limit in a positive moment seminorm belongs to the corresponding `Lᵖ` space if the
approximating functions eventually belong to it. -/
theorem memLp_of_tendsto_eLpNorm_sub
    (hp : p ≠ 0) (hf : ∀ᶠ i in l, MemLp (f i) p μ)
    (h : Tendsto (fun i ↦ eLpNorm (f i - g) p μ) l (𝓝 0)) : MemLp g p μ := by
  obtain ⟨i, hi, hdiff⟩ := (hf.and (h.eventually (gt_mem_nhds ENNReal.zero_lt_top))).exists
  have hm : MemLp (f i - g) p μ :=
    (memLp_iff_eLpNorm_of_ne_zero hp).2 hdiff
  simpa only [sub_sub_cancel] using hi.sub hm

end MeasureTheory
