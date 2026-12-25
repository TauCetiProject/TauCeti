/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Semicontinuity.Berge
import TauCeti.Topology.Algebra.GroupWithZero.Order
import TauCeti.Topology.Piecewise
import TauCeti.Topology.Semicontinuity.Hemicontinuity
import TauCeti.Examples.Topology.Semicontinuity.ClosedGraph

/-!
# Examples for Berge's maximum theorem

On the closed unit interval the maximizers of `x * y` jump at zero, even though the value is
continuous and the argmax is upper hemicontinuous. Removing the right endpoint can destroy
attainment. For the identity payoff, enlarging the feasible set from `{0}` to `[0,1]` at zero
preserves upper hemicontinuity, while shrinking it from `[0,1]` to `{0}` preserves lower
hemicontinuity. In both examples the value is discontinuous at zero.

At every real price `p`, the affordable quantities in the unit interval form a nonempty
compact interval (`unitBudget_eq_Icc`). The correspondence `unitBudget` is both upper and
lower hemicontinuous, so the largest affordable quantity varies continuously with price
(`continuous_sSup_unitBudget`). For `p > 0`, it is `min 1 (1 / p)` (`sSup_unitBudget`).

## References

* C. Berge, *Espaces topologiques et fonctions multivoques* (1959), for the maximum theorem
  applied to multiplication on the unit interval and to the identity payoff on the unit budget.
-/

public section

open Function Set

namespace TauCeti.Examples.Berge

/-- Maximizing `x * y` on the unit interval selects the left endpoint for negative `x`,
the right endpoint for positive `x`, and the whole interval at zero. -/
theorem argmaxCorr_mul_Icc (x : ℝ) :
    argmaxCorr (fun _ ↦ Icc 0 1) (· * ·) x =
      if x < 0 then {0} else if 0 < x then {1} else Icc 0 1 := by
  ext y
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [mem_argmaxCorr_iff, isMaxOn_iff, mul_le_mul_left_of_neg hx, mem_Icc,
      ite_eq_left hx, mem_singleton_iff]
    grind
  · simp [isMaxOn_iff]
  · simp only [mem_argmaxCorr_iff, isMaxOn_iff, mul_le_mul_iff_of_pos_left hx, mem_Icc,
      ite_eq_right hx.not_gt, ite_eq_left hx, mem_singleton_iff]
    grind

/-- The best payoff on the unit interval is the positive part of the parameter. -/
theorem sSup_image_mul_Icc (x : ℝ) :
    sSup ((fun y ↦ x * y) '' Icc 0 1) = max x 0 := by
  rw [← uIcc_of_le zero_le_one, image_const_mul_uIcc]
  simp only [mul_zero, mul_one, uIcc]
  rw [csSup_Icc inf_le_sup, max_comm]

/-- The argmax of multiplication on a fixed unit interval is upper hemicontinuous everywhere. -/
theorem upperHemicontinuous_argmaxCorr_mul_Icc :
    UpperHemicontinuous (argmaxCorr (fun _ : ℝ ↦ Icc 0 1) (· * ·)) := fun _ ↦
  (berge_maximum_theorem (φ := fun _ : ℝ ↦ Icc 0 1) (f := (· * ·))
    (fun _ ↦ nonempty_Icc.mpr zero_le_one) (fun _ ↦ isCompact_Icc)
    continuous_mul.continuousOn .const .const).2.1

/-- The argmax of `x * y` on the unit interval is not lower hemicontinuous at zero.
The open set `Ioi 0` meets it at zero but misses it for every negative parameter. -/
theorem not_lowerHemicontinuousAt_argmaxCorr_mul_Icc :
    ¬ LowerHemicontinuousAt (argmaxCorr (fun _ : ℝ ↦ Icc 0 1) (· * ·)) 0 := by
  intro h
  have he := lowerHemicontinuousAt_iff.mp h (Ioi 0) isOpen_Ioi ⟨1, by simp [argmaxCorr_mul_Icc]⟩
  obtain ⟨x, hx, hmeet⟩ := he.exists_lt
  simp [argmaxCorr_mul_Icc, hx] at hmeet

/-- The identity payoff has no maximizer on the nonempty half-open unit interval. -/
theorem argmaxCorr_id_Ico {α : Type*} (x : α) :
    argmaxCorr (fun _ ↦ Ico (0 : ℝ) 1) (fun _ ↦ id) x = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
  have he := sSup_image_eq_of_mem_argmaxCorr hy
  rw [image_id, csSup_Ico zero_lt_one, id_eq] at he
  have hyI := argmaxCorr_subset hy
  exact (mem_Ico.mp hyI).2.ne he.symm

-- Both jumps use the interval [0, a] off zero and [0, b] at zero.
private theorem Icc_update_jump {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) :
    let φ := update (fun _ : ℝ ↦ Icc 0 a) 0 (Icc 0 b)
    (a ≤ b → UpperHemicontinuous φ) ∧ (b ≤ a → LowerHemicontinuous φ) ∧
      (∀ x, (φ x).Nonempty ∧ IsCompact (φ x)) ∧
      sSup ∘ φ = update (fun _ ↦ a) 0 b ∧ ¬ ContinuousAt (sSup ∘ φ) 0 := by
  intro φ
  refine ⟨fun hab x ↦ ?_, fun hba x ↦ ?_, ?_, ?_⟩
  · refine UpperHemicontinuousAt.of_forall_isOpen fun G _ ↦ ?_
    exact eventually_update_const (u := 0) (a := Icc 0 a) (b := Icc 0 b)
      (· ⊆ G) (fun h ↦ (Icc_subset_Icc_right hab).trans h) x
  · exact lowerHemicontinuousAt_iff.mpr fun G _ ↦
      eventually_update_const (u := 0) (a := Icc 0 a) (b := Icc 0 b)
        (fun s ↦ (s ∩ G).Nonempty) (fun h ↦
          h.mono (inter_subset_inter_left _ (Icc_subset_Icc_right hba))) x
  · simp [φ, forall_update_iff _ (fun _ s ↦ Set.Nonempty s ∧ IsCompact s), isCompact_Icc, ha, hb]
  · simp only [φ, comp_update]
    simp [comp_def, csSup_Icc ha, csSup_Icc hb, continuousAt_update_same,
      tendsto_const_nhds_iff, hne]

/-- There is an upper hemicontinuous correspondence with nonempty compact values whose
supremum is one at zero and zero elsewhere, hence discontinuous at zero. -/
theorem exists_upperHemicontinuous_not_continuousAt_sSup :
    ∃ φ : ℝ → Set ℝ, UpperHemicontinuous φ ∧ (∀ x, (φ x).Nonempty ∧ IsCompact (φ x)) ∧
      sSup ∘ φ = update (fun _ ↦ 0) 0 1 ∧ ¬ ContinuousAt (sSup ∘ φ) 0 := by
  obtain ⟨hu, -, h⟩ := Icc_update_jump le_rfl zero_le_one zero_ne_one
  exact ⟨_, hu zero_le_one, h⟩

/-- There is a lower hemicontinuous correspondence with nonempty compact values whose
supremum is zero at zero and one elsewhere, hence discontinuous at zero. -/
theorem exists_lowerHemicontinuous_not_continuousAt_sSup :
    ∃ φ : ℝ → Set ℝ, LowerHemicontinuous φ ∧ (∀ x, (φ x).Nonempty ∧ IsCompact (φ x)) ∧
      sSup ∘ φ = update (fun _ ↦ 1) 0 0 ∧ ¬ ContinuousAt (sSup ∘ φ) 0 := by
  obtain ⟨-, hl, h⟩ := Icc_update_jump zero_le_one le_rfl one_ne_zero
  exact ⟨_, hl zero_le_one, h⟩

/-- Quantities in the unit interval affordable at price `p` with one unit of income. -/
def unitBudget (p : ℝ) : Set ℝ := {y ∈ Icc (0 : ℝ) 1 | p * y ≤ 1}

theorem unitBudget_apply (p : ℝ) : unitBudget p = {y ∈ Icc (0 : ℝ) 1 | p * y ≤ 1} := (rfl)

@[simp] theorem mem_unitBudget_iff {p y : ℝ} :
    y ∈ unitBudget p ↔ y ∈ Icc (0 : ℝ) 1 ∧ p * y ≤ 1 := by
  rw [unitBudget_apply, mem_ofPred_eq]

/-- The unit budget is the interval from zero to `(max 1 p)⁻¹` at every real price. -/
theorem unitBudget_eq_Icc (p : ℝ) : unitBudget p = Icc 0 (max 1 p)⁻¹ := by
  ext y
  rw [← one_div]
  simp +contextual [-one_div, and_assoc, le_div_iff₀' (lt_max_of_lt_left zero_lt_one),
    max_mul_of_nonneg]

theorem nonempty_unitBudget (p : ℝ) : (unitBudget p).Nonempty := ⟨0, by simp⟩

theorem isCompact_unitBudget (p : ℝ) : IsCompact (unitBudget p) := by
  rw [unitBudget_eq_Icc]
  exact isCompact_Icc

/-- The unit budget is upper hemicontinuous at every real price. -/
theorem upperHemicontinuous_unitBudget : UpperHemicontinuous unitBudget := by
  simpa only [comp_def, ← unitBudget_eq_Icc] using
    ClosedGraph.upperHemicontinuous_Icc_zero.comp (continuous_inv_const_sup zero_lt_one)

/-- The unit budget is lower hemicontinuous at every real price. -/
theorem lowerHemicontinuous_unitBudget : LowerHemicontinuous unitBudget := by
  rw [funext unitBudget_eq_Icc]
  exact fun p ↦ continuousAt_const.lowerHemicontinuousAt_Icc
    (continuous_inv_const_sup zero_lt_one).continuousAt (.of_forall fun q ↦ by positivity)

/-- At a positive price the value of the identity payoff is the smaller of the two caps. -/
theorem sSup_unitBudget {p : ℝ} (hp : 0 < p) : sSup (unitBudget p) = min 1 (1 / p) := by
  rw [unitBudget_eq_Icc, csSup_Icc (by positivity)]
  simpa only [one_div, inv_one] using
    inv_antitoneOn_Ioi.map_max (mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)) (mem_Ioi.mpr hp)

/-- The largest affordable quantity is continuous, including at the switch at price one. -/
theorem continuous_sSup_unitBudget : Continuous (fun p ↦ sSup (unitBudget p)) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  simpa only [image_id] using (berge_maximum_theorem (f := fun _ ↦ id) nonempty_unitBudget
    isCompact_unitBudget continuous_snd.continuousOn (upperHemicontinuous_unitBudget p)
    (lowerHemicontinuous_unitBudget p)).1

end TauCeti.Examples.Berge
