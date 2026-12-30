/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.OnCover

/-!
# Randomizing selected martingale differences

A finite family of distinct martingale differences may be indexed in any order, even
when the selected indices have gaps. Both one-sided estimates compare the randomization
with the sum of the selected differences, with no change in constant. This allows Haar
generations to be selected by scale, independently of their order in the filtration.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

/-- Either one-sided randomized bound holds for every subfamily of a finite martingale
difference sequence. The embedding need not preserve the time order. -/
theorem RandomBound.le_of_lpDifferences_comp_embedding
    {E Ω ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
    {p : ℝ≥0∞} {C : ℝ≥0} {upper : Bool} {n : ℕ} {d : Fin n → Ω → E} [Fintype ι]
    (h : RandomBound E upper p C) (hd : LpDifferences μ F p d)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (e : ι ↪ Fin n) :
    (if upper then rademacherELpNorm (d ∘ e) p μ else eLpNorm (fun ω ↦ ∑ i, d (e i) ω) p μ) ≤
      C * (if upper then eLpNorm (fun ω ↦ ∑ i, d (e i) ω) p μ
        else rademacherELpNorm (d ∘ e) p μ) := by
  classical
  have he : LpDifferences μ F p (Function.extend e (d ∘ e) 0) := by
    let a : Fin n → ℝ := fun j ↦ if j ∈ Set.range e then 1 else 0
    suffices Function.extend e (d ∘ e) 0 = fun j ω ↦ a j • d j ω by
      rw [this]
      exact hd.smul a
    funext j ω
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp [a, e.injective.extend_apply]
    · simp only [a, ite_eq_right hj, Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_smul]
  have hsum : (fun ω ↦ ∑ j, Function.extend e (d ∘ e) 0 j ω) =
      fun ω ↦ ∑ i, d (e i) ω := by
    simpa only [Finset.sum_fn, Function.comp_apply] using
      Finset.sum_extend_zero_of_injective (d ∘ e) e.injective (fun _ ↦ Finset.mem_univ _)
  simpa only [rademacherELpNorm_extend_zero, hsum] using h.le_of_lpDifferences he hp hp_top

end TauCeti.UMD
