/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.Martingale.Transform.OperatorField.Basic
import TauCeti.Data.Int.Interval

/-!
# Restricting martingale transforms to a finite window

Clamping time to the test window lets one apply estimates for martingales that are constant
outside the window. The input and transform have the same window maxima as before, and
σ-finiteness at the starting time suffices for the sampled filtration at every level.
-/

public section

open MeasureTheory Finset

namespace TauCeti

/-- Clamping a martingale and its filtration to `[a, b]` gives a finite test on a σ-finite
filtration whenever the initial level is σ-finite. The terminal input and both window
maxima are preserved for arbitrary initial and difference coefficients. -/
theorem MartingaleOnCover.exists_martingaleTransform_window
    {Ω 𝕜 E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {F : Filtration ℤ m} {f : ℤ → Ω → E} {a b : ℤ} [SigmaFinite (μ.trim (F.le a))]
    (hf : MartingaleOnCover f F μ) (hab : a ≤ b)
    (z : Ω → E →L[𝕜] Y) (v : ℤ → Ω → E →L[𝕜] Y) :
    ∃ (G : Filtration ℤ m) (g : ℤ → Ω → E),
      SigmaFiniteFiltration μ G ∧ MartingaleOnCover g G μ ∧
      (∀ j ≤ a, g j =ᵐ[μ] g a) ∧ (∀ j, b ≤ j → g j =ᵐ[μ] g b) ∧ g b = f b ∧
      (fun ω ↦ ⨆ j ∈ Icc a b, ‖g j ω‖ₑ) = (fun ω ↦ ⨆ j ∈ Icc a b, ‖f j ω‖ₑ) ∧
      (fun ω ↦ ⨆ j ∈ Icc a b, ‖martingaleTransform z v a g j ω‖ₑ) =
      (fun ω ↦ ⨆ j ∈ Icc a b, ‖martingaleTransform z v a f j ω‖ₑ) := by
  let t (j : ℤ) := max a (min j b)
  have ht : Monotone t := monotone_const.max (monotone_id.min monotone_const)
  have he (j : ℤ) (hj : j ∈ Icc a b) : t j = j := by
    obtain ⟨hl, hr⟩ := mem_Icc.1 hj
    exact (congrArg (max a) (min_eq_left hr)).trans (max_eq_right hl)
  refine ⟨F.comp ht, fun j ↦ f (t j),
    Filtration.sigmaFiniteFiltration_comp_of_le (n := a) ht (fun _ ↦ le_max_left _ _),
    hf.comp ht, ?_, ?_, congrArg f (he b (right_mem_Icc.2 hab)), ?_, ?_⟩
  · intro j hj
    exact .of_eq (congrArg f (by unfold t; omega))
  · intro j hj
    exact .of_eq (congrArg f (by unfold t; omega))
  · exact funext fun ω ↦ biSup_congr fun j hj ↦ by simp only [he j hj]
  · funext ω
    refine biSup_congr fun j hj ↦ ?_
    rw [martingaleTransform_apply, martingaleTransform_apply, he a (left_mem_Icc.2 hab)]
    congr 2
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' := Ioc_subset_Ioc_right (mem_Icc.1 hj).2 hk
    rw [he k (Ioc_subset_Icc_self hk'), he (k - 1) (sub_one_mem_Icc_of_mem_Ioc hk')]

end TauCeti
