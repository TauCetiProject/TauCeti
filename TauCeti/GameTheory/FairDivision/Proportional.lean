/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.FairDivision.CutSet
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Measure.Interval

/-!
# Proportional division of the cake

For `n + 1` measures on `ℝ`, each finite on the cake `[0, 1)` and without atoms there, the cake can
be cut into `n + 1` intervals and the intervals handed out so that every player receives a piece
worth at least `1 / (n + 1)` of its value of the whole cake. The measures need not be probability
measures nor positive on intervals.

The proof is the moving-knife procedure. On the remaining cake `[a, 1)` with `r` remaining players,
every player marks the point `s` with `r * μ [a, s) = μ [a, 1)` (by the intermediate value
theorem for the continuous function `t ↦ μ [a, t)`); a player with the leftmost mark takes
`[a, s)`, and every other player values the rest `[s, 1)` at least `(r - 1) / r` of `[a, 1)`.

## Main results

* `TauCeti.FairDivision.exists_proportional_intervals`: proportional division into intervals.

## References

* A. R. Karlin and Y. Peres, *Game Theory, Alive*, American Mathematical Society, 2017,
  Definition 11.1.1 and Lemma 11.1.4, p. 194.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.FairDivision

/-- The statement proved by the moving-knife induction for `n + 1` players on the cake `[a, 1)`:
the cake can be cut into `n + 1` consecutive intervals of nonnegative lengths `x`, starting at `a`,
and assigned by a permutation so that every player receives at least `1 / (n + 1)` of its value of
`[a, 1)`. -/
private def ProportionalOn (n : ℕ) : Prop :=
  ∀ a : ℝ, a ≤ 1 → ∀ μ : Fin (n + 1) → Measure ℝ, (∀ p, μ p (Ico a 1) ≠ ∞) →
    (∀ p, ∀ t ∈ Ico a 1, μ p {t} = 0) →
    ∃ x : Fin (n + 1) → ℝ, (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 - a ∧
      ∃ π : Equiv.Perm (Fin (n + 1)), ∀ p, μ p (Ico a 1) ≤
        ((n : ℝ≥0∞) + 1) * μ p (Ico (a + cutPoint x (π p)) (a + cutPoint x ((π p : ℕ) + 1)))

/-- With one player, the whole remaining cake is a single piece. -/
private theorem proportionalOn_zero : ProportionalOn 0 := by
  intro a ha μ _ _
  refine ⟨fun _ => 1 - a, fun _ => sub_nonneg.2 ha, by simp, Equiv.refl _, fun p => ?_⟩
  have h1 := cutPoint_succ (fun _ : Fin 1 => 1 - a) 0
  simp only [Fin.val_zero, cutPoint_zero, zero_add] at h1
  simp only [Equiv.refl_apply, Fin.val_eq_zero p, cutPoint_zero, add_zero, h1,
    add_sub_cancel, Nat.cast_zero, zero_add, one_mul, le_refl]

/-- The moving-knife induction. The player with the leftmost mark takes the first piece,
and the remaining players divide the rest among themselves. -/
private theorem proportionalOn (n : ℕ) : ProportionalOn n := by
  induction n with
  | zero => exact proportionalOn_zero
  | succ n ih =>
    intro a ha μ hfin hatom
    have hK0 : (n : ℝ≥0∞) + 1 + 1 ≠ 0 := by simp
    have hKt : (n : ℝ≥0∞) + 1 + 1 ≠ ∞ := by simp
    -- every player marks a point `s p` cutting off `1 / (n + 2)` of its value of `[a, 1)`
    have hs : ∀ p, ∃ s ∈ Icc a 1, μ p (Ico a s) = μ p (Ico a 1) / ((n : ℝ≥0∞) + 1 + 1) :=
      fun p => intermediate_value_Icc ha
        (continuousOn_measure_Ico (hfin p) (hatom p))
        ⟨by simp only [Ico_self, measure_empty, zero_le],
          ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le (le_add_left le_rfl))⟩
    choose s hsI hsμ using hs
    -- a player with the leftmost mark takes `[a, b)`
    obtain ⟨p₀, -, hp₀⟩ := Finset.exists_min_image Finset.univ s Finset.univ_nonempty
    have hab : a ≤ s p₀ := (hsI p₀).1
    have hb1 : s p₀ ≤ 1 := (hsI p₀).2
    obtain ⟨x, hx0, hxs, π, hμ⟩ := ih (s p₀) hb1 (fun i => μ (p₀.succAbove i))
      (fun i => ne_top_of_le_ne_top (hfin _) (measure_mono (Ico_subset_Ico_left hab)))
      (fun i t ht => hatom _ t ⟨hab.trans ht.1, ht.2⟩)
    have hcut : ∀ k : ℕ, a + cutPoint (Fin.cons (s p₀ - a) x : Fin (n + 2) → ℝ) (k + 1) =
        s p₀ + cutPoint x k := fun k => by
      rw [cutPoint_cons_succ]
      ring
    refine ⟨Fin.cons (s p₀ - a) x, Fin.cases (sub_nonneg.2 hab) hx0, ?_,
      (Equiv.Perm.decomposeFin'Symm p₀ π.symm).symm, fun p => ?_⟩
    · rw [Fin.sum_cons, hxs, sub_add_sub_cancel']
    · push_cast
      rcases eq_or_ne p p₀ with rfl | hp
      · have h1 := hcut 0
        rw [cutPoint_zero, add_zero] at h1
        rw [Equiv.Perm.decomposeFin'Symm_symm_eq_zero, Fin.val_zero, cutPoint_zero, add_zero, h1,
          hsμ, ENNReal.mul_div_cancel hK0 hKt]
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hp
      have hi : (Equiv.Perm.decomposeFin'Symm p₀ π.symm).symm (p₀.succAbove i) = (π i).succ := by
        rw [Equiv.symm_apply_eq, Equiv.Perm.decomposeFin'Symm_succ, Equiv.symm_apply_apply]
      rw [hi, Fin.val_succ, hcut, hcut]
      have hsplit : μ (p₀.succAbove i) (Ico a 1) =
          μ (p₀.succAbove i) (Ico a (s p₀)) + μ (p₀.succAbove i) (Ico (s p₀) 1) := by
        rw [← measure_union Ico_disjoint_Ico_same measurableSet_Ico, Ico_union_Ico_eq_Ico hab hb1]
      rw [hsplit]
      refine ENNReal.add_le_add_one_mul (by simp) (hsplit ▸ hfin (p₀.succAbove i)) ?_ (hμ i)
      rw [← hsplit]
      calc _ ≤ ((n : ℝ≥0∞) + 1 + 1) * μ (p₀.succAbove i) (Ico a (s (p₀.succAbove i))) :=
            by gcongr; exact hp₀ _ (Finset.mem_univ _)
        _ = μ (p₀.succAbove i) (Ico a 1) := by rw [hsμ, ENNReal.mul_div_cancel hK0 hKt]

/-- **Proportional division into intervals.** For `n + 1` measures that are finite and have no
atoms on `[0, 1)`, some cut-set and some assignment of its pieces give every player a piece worth
at least `1 / (n + 1)` of that player's value of the whole cake. -/
theorem exists_proportional_intervals (n : ℕ) (μ : Fin (n + 1) → Measure ℝ)
    (hfin : ∀ p, μ p (Ico 0 1) ≠ ∞) (hatom : ∀ p, ∀ t ∈ Ico (0 : ℝ) 1, μ p {t} = 0) :
    ∃ x ∈ simplex (Fin (n + 1)), ∃ π : Equiv.Perm (Fin (n + 1)),
      ∀ p, μ p (Ico 0 1) ≤ ((n : ℝ≥0∞) + 1) * μ p (piece x (π p)) := by
  obtain ⟨x, hx0, hxs, π, hμ⟩ := proportionalOn n 0 zero_le_one μ hfin hatom
  refine ⟨x, mem_simplex_iff.2 ⟨hx0, by rw [hxs, sub_zero]⟩,
    π, fun p => ?_⟩
  simpa only [piece_def, zero_add] using hμ p

end TauCeti.FairDivision
