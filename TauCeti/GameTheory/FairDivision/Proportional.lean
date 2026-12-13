/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.FairDivision.CutSet
import Mathlib.GroupTheory.Perm.Fin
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
and handed out injectively so that every player receives at least `1 / (n + 1)` of its value of
`[a, 1)`. -/
private def ProportionalOn (n : ℕ) : Prop :=
  ∀ a : ℝ, a ≤ 1 → ∀ μ : Fin (n + 1) → Measure ℝ, (∀ p, μ p (Ico a 1) ≠ ∞) →
    (∀ p, ∀ t ∈ Ico a 1, μ p {t} = 0) →
    ∃ x : Fin (n + 1) → ℝ, (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 - a ∧
      ∃ f : Fin (n + 1) → Fin (n + 1), Function.Injective f ∧ ∀ p, μ p (Ico a 1) ≤
        ((n : ℝ≥0∞) + 1) * μ p (Ico (a + cutPoint x (f p)) (a + cutPoint x ((f p : ℕ) + 1)))

/-- With one player, the whole remaining cake is a single piece. -/
private theorem proportionalOn_zero : ProportionalOn 0 := by
  intro a ha μ _ _
  refine ⟨fun _ => 1 - a, fun _ => sub_nonneg.2 ha, by simp, id, Function.injective_id,
    fun p => ?_⟩
  have h1 := cutPoint_succ (fun _ : Fin 1 => 1 - a) 0
  simp only [Fin.val_zero, cutPoint_zero, zero_add] at h1
  simp only [id, Fin.val_eq_zero p, cutPoint_zero, add_zero, h1,
    add_sub_cancel, Nat.cast_zero, zero_add, one_mul, le_refl]

/-- One round of the moving knife, for a player who does not take the first piece `[a, b)`: if
the player values `[a, b)` at most `1 / (k + 1)` of `[a, 1)` and receives at least `1 / k` of its
value of the rest `[b, 1)`, then it receives at least `1 / (k + 1)` of its value of `[a, 1)`. -/
private theorem le_add_one_mul_of_round (μ : Measure ℝ) {a b : ℝ} (hab : a ≤ b) (hb1 : b ≤ 1)
    (hfin : μ (Ico a 1) ≠ ∞) {k P : ℝ≥0∞} (hk0 : k ≠ 0) (hk : k ≠ ∞)
    (hA : (k + 1) * μ (Ico a b) ≤ μ (Ico a 1)) (hB : μ (Ico b 1) ≤ k * P) :
    μ (Ico a 1) ≤ (k + 1) * P := by
  -- the value of `[a, 1)` splits into those of `[a, b)` and `[b, 1)`
  have hsplit : μ (Ico a 1) = μ (Ico a b) + μ (Ico b 1) := by
    rw [← measure_union Ico_disjoint_Ico_same measurableSet_Ico, Ico_union_Ico_eq_Ico hab hb1]
  refine (ENNReal.mul_le_mul_iff_right hk0 hk).1 (ENNReal.le_of_add_le_add_right hfin ?_)
  calc k * μ (Ico a 1) + μ (Ico a 1) = (k + 1) * μ (Ico a b) + (k + 1) * μ (Ico b 1) := by
        rw [← mul_add, ← hsplit, add_mul, one_mul]
    _ ≤ μ (Ico a 1) + (k + 1) * (k * P) := add_le_add hA (by gcongr)
    _ = k * ((k + 1) * P) + μ (Ico a 1) := by rw [add_comm, mul_left_comm]

/-- One round of the moving knife: the player with the leftmost mark takes `[a, b)`, and the
remaining players divide `[b, 1)` among themselves. -/
private theorem proportionalOn_succ {n : ℕ} (ih : ProportionalOn n) : ProportionalOn (n + 1) := by
  intro a ha μ hfin hatom
  have hK0 : (n : ℝ≥0∞) + 1 + 1 ≠ 0 := by simp
  have hKt : (n : ℝ≥0∞) + 1 + 1 ≠ ∞ := by simp
  -- every player marks a point `s p` cutting off `1 / (n + 2)` of its value of `[a, 1)`
  have hs : ∀ p, ∃ s ∈ Icc a 1, μ p (Ico a s) = μ p (Ico a 1) / ((n : ℝ≥0∞) + 1 + 1) :=
    fun p => intermediate_value_Icc ha
      (Measure.continuousOn_measure_Ico (μ p) (hfin p) (hatom p))
      ⟨by simp only [Ico_self, measure_empty, zero_le],
        ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le (le_add_left le_rfl))⟩
  choose s hsI hsμ using hs
  -- a player with the leftmost mark takes `[a, b)`
  obtain ⟨p₀, -, hp₀⟩ := Finset.exists_min_image Finset.univ s Finset.univ_nonempty
  have hab : a ≤ s p₀ := (hsI p₀).1
  have hb1 : s p₀ ≤ 1 := (hsI p₀).2
  obtain ⟨x, hx0, hxs, f, hf, hμ⟩ := ih (s p₀) hb1 (fun i => μ (p₀.succAbove i))
    (fun i => ne_top_of_le_ne_top (hfin _) (measure_mono (Ico_subset_Ico_left hab)))
    (fun i t ht => hatom _ t ⟨hab.trans ht.1, ht.2⟩)
  have hcut : ∀ k : ℕ, a + cutPoint (Fin.cons (s p₀ - a) x : Fin (n + 2) → ℝ) (k + 1) =
      s p₀ + cutPoint x k := fun k => by
    rw [cutPoint_cons_succ]
    ring
  refine ⟨Fin.cons (s p₀ - a) x, Fin.cases (sub_nonneg.2 hab) hx0, ?_,
    Fin.insertNth p₀ 0 (Fin.succ ∘ f), ?_, fun p => ?_⟩
  · rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, hxs]
    ring
  · rw [← Fin.cons_comp_cycleRange]
    exact (Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => Fin.succ_ne_zero _ hi,
      (Fin.succ_injective _).comp hf⟩).comp p₀.cycleRange.injective
  · push_cast
    rcases eq_or_ne p p₀ with rfl | hp
    · have h1 := hcut 0
      rw [cutPoint_zero, add_zero] at h1
      rw [Fin.insertNth_apply_same, Fin.val_zero, cutPoint_zero, add_zero, h1,
        hsμ, ENNReal.mul_div_cancel hK0 hKt]
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hp
    rw [Fin.insertNth_apply_succAbove, Function.comp_apply, Fin.val_succ, hcut, hcut]
    refine le_add_one_mul_of_round _ hab hb1 (hfin _) (by simp) (by simp) ?_ (hμ i)
    calc _ ≤ ((n : ℝ≥0∞) + 1 + 1) * μ (p₀.succAbove i) (Ico a (s (p₀.succAbove i))) :=
          by gcongr; exact hp₀ _ (Finset.mem_univ _)
      _ = μ (p₀.succAbove i) (Ico a 1) := by rw [hsμ, ENNReal.mul_div_cancel hK0 hKt]

/-- The moving-knife induction. -/
private theorem proportionalOn (n : ℕ) : ProportionalOn n := by
  induction n with
  | zero => exact proportionalOn_zero
  | succ n ih => exact proportionalOn_succ ih

/-- **Proportional division into intervals.** For `n + 1` measures that are finite and have no
atoms on `[0, 1)`, some cut-set and some assignment of its pieces give every player a piece worth
at least `1 / (n + 1)` of that player's value of the whole cake. -/
theorem exists_proportional_intervals (n : ℕ) (μ : Fin (n + 1) → Measure ℝ)
    (hfin : ∀ p, μ p (Ico 0 1) ≠ ∞) (hatom : ∀ p, ∀ t ∈ Ico (0 : ℝ) 1, μ p {t} = 0) :
    ∃ x ∈ simplex (Fin (n + 1)), ∃ π : Equiv.Perm (Fin (n + 1)),
      ∀ p, μ p (Ico 0 1) ≤ ((n : ℝ≥0∞) + 1) * μ p (piece x (π p)) := by
  obtain ⟨x, hx0, hxs, f, hf, hμ⟩ := proportionalOn n 0 zero_le_one μ hfin hatom
  refine ⟨x, mem_simplex_iff.2 ⟨hx0, by rw [hxs, sub_zero]⟩,
    Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun p => ?_⟩
  simpa only [Equiv.ofBijective_apply, piece_def, zero_add] using hμ p

end TauCeti.FairDivision
