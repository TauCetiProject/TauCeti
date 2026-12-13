/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Order.SuccPred.Archimedean

/-!
# `Lᵖ` membership along paths with dominated jumps

On a discrete interval, domination of jump norms propagates `Lᵖ` membership from the
initial value, provided every level of the dominating path belongs to `Lᵖ` and the
subordinate jumps are almost everywhere strongly measurable. No martingale assumption
is needed, and the exponent may lie anywhere in `[0, ∞]`.
-/

public section

open MeasureTheory Order
open scoped ENNReal

namespace TauCeti

/-- Domination of jump norms on a discrete interval propagates `Lᵖ` membership from the
initial subordinate value when every dominating level belongs to `Lᵖ`. Only the
subordinate jumps need to be almost everywhere strongly measurable; the target spaces
may differ, and every exponent in `[0, ∞]` is allowed. -/
theorem memLp_of_dominated_succ {Ω E K ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup K]
    [Preorder ι] [SuccOrder ι] [IsSuccArchimedean ι]
    {f : ι → Ω → E} {g : ι → Ω → K} {a b : ι} (hab : a ≤ b) {p : ℝ≥0∞}
    (hfm : ∀ j, a ≤ j → j ≤ b → MemLp (f j) p μ)
    (hgm : ∀ j, a ≤ j → succ j ≤ b → AEStronglyMeasurable (g (succ j) - g j) μ)
    (hga : MemLp (g a) p μ)
    (hsub : ∀ j, a ≤ j → succ j ≤ b →
      ∀ᵐ ω ∂μ, ‖g (succ j) ω - g j ω‖ ≤ ‖f (succ j) ω - f j ω‖) :
    MemLp (g b) p μ := by
  refine Succ.rec (P := fun j _ ↦ j ≤ b → MemLp (g j) p μ) (fun _ ↦ hga) ?_ hab le_rfl
  intro j haj ih hjb
  have hj : j ≤ b := (le_succ j).trans hjb
  have hd := ((hfm (succ j) (haj.trans (le_succ j)) hjb).sub (hfm j haj hj)).of_le
    (hgm j haj hjb) (hsub j haj hjb)
  simpa only [add_sub_cancel] using (ih hj).add hd

end TauCeti
