/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Mechanical.Complexity
public import TauCeti.Combinatorics.Words.Mechanical.Frequency
public import TauCeti.Combinatorics.Words.Periodic

/-!
# Exact factor counts for mechanical words of rational slope

Let `r` be a rational slope with reduced denominator `q`. In any `q` consecutive positions of
either mechanical word, the factor attached to a cut point occurs exactly `q` times the length
of the following arc. Thus the limiting frequency from
`TauCeti.MechanicalWord.tendsto_occurrenceCount_div` is already attained in every full period.
The error for a prefix is strictly less than `q`, independently of the factor length.

The complexity at length `n` is `min (n + 1) q`. As soon as `q ≤ n + 1`, the factors distinguish
all residues modulo `q`, so their counts in arbitrary prefixes can be read off from their starting
positions and their frequencies are all `1 / q`.
-/

public section

open Finset Function

namespace TauCeti.MechanicalWord

open Rotation

variable {r : ℚ} {ρ : ℝ} {u : ℕ → ℤ} {n : ℕ}

/-- The reduced denominator of a rational slope is a period of either mechanical word,
for every intercept. -/
theorem periodic_ratCast (hu : u = lowerMechanical r ρ ∨ u = upperMechanical r ρ) :
    Periodic u r.den := by
  have hr : (r.den : ℝ) * r = r.num := by exact_mod_cast r.den_mul_eq_num
  intro i
  rw [add_comm]
  rcases hu with rfl | rfl
  · rw [lowerMechanical_add, hr, lowerMechanical_add_intCast]
  · rw [upperMechanical_add, hr, upperMechanical_add_intCast]

/-- For a rational slope, the number of length-`n` factors is the smaller of `n + 1` and
the reduced denominator. -/
theorem complexity_ratCast (hu : u = lowerMechanical r ρ ∨ u = upperMechanical r ρ) (n : ℕ) :
    complexity u n = min (n + 1) r.den := by
  simp only [funext_iff, lowerMechanical_def, upperMechanical_def] at hu
  rw [complexity_def, range_factor_eq_image_orbitFract hu]
  simp only [← lowerMechanical_def]
  rw [(injOn_map_range_lowerMechanical r n).ncard_image,
    Set.ncard_coe_finset, ← Rat.cast_neg, card_orbitFract_ratCast, Rat.neg_den]

/-- **Exact count over one period.** If the gap following `t` has length `g`, the factor
attached to `t` starts at exactly `r.den * g` positions in every block of `r.den` consecutive
positions. The last gap ends at `1`. -/
theorem card_filter_Ico_eq_den_mul_gap
    (hu : u = lowerMechanical r ρ ∨ u = upperMechanical r ρ)
    {t g : ℝ} (ht : t ∈ orbitFract (-(r : ℝ)) (n + 1))
    (hg : (∃ z, IsLeast ((orbitFract (-(r : ℝ)) (n + 1) : Set ℝ) ∩ Set.Ioi t) z ∧ g = z - t) ∨
      (IsGreatest (orbitFract (-(r : ℝ)) (n + 1) : Set ℝ) t ∧ g = 1 - t)) (a : ℕ) :
    (#{i ∈ Ico a (a + r.den) | (List.range n).map (fun k ↦ u (i + k)) =
      (List.range n).map (lowerMechanical r t)} : ℝ) = r.den * g := by
  have h := (periodic_ratCast hu).card_filter_Ico_eq_mul_frequency
    ((List.range n).map (lowerMechanical r t)) a
  simp only [funext_iff, lowerMechanical_def, upperMechanical_def] at hu
  have hfreq := frequency_eq_of_tendsto (tendsto_occurrenceCount_div hu ht hg)
  simp only [← lowerMechanical_def] at hfreq
  simpa only [List.length_map, List.length_range, hfreq] using h

/-- For a rational slope the error in the count predicted by the gap is strictly less than
the denominator, even for factors much longer than one period. -/
theorem abs_occurrenceCount_sub_mul_lt_den
    (hu : u = lowerMechanical r ρ ∨ u = upperMechanical r ρ)
    {t g : ℝ} (ht : t ∈ orbitFract (-(r : ℝ)) (n + 1))
    (hg : (∃ z, IsLeast ((orbitFract (-(r : ℝ)) (n + 1) : Set ℝ) ∩ Set.Ioi t) z ∧ g = z - t) ∨
      (IsGreatest (orbitFract (-(r : ℝ)) (n + 1) : Set ℝ) t ∧ g = 1 - t)) (N : ℕ) :
    |(occurrenceCount u ((List.range n).map (lowerMechanical r t)) N : ℝ) - (N + 1) * g| <
      r.den := by
  have h := (periodic_ratCast hu).abs_occurrenceCount_sub_mul_le_mod
    ((List.range n).map (lowerMechanical r t)) N
  have heq : (occurrenceCount u ((List.range n).map (lowerMechanical r t)) (r.den - 1) : ℝ) =
      r.den * g := by
    simpa only [occurrenceCount_def, List.length_map, List.length_range,
      Nat.sub_add_cancel r.den_pos, zero_add, Nat.Ico_zero_eq_range] using
      card_filter_Ico_eq_den_mul_gap hu ht hg 0
  rw [heq, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr r.den_ne_zero)] at h
  exact h.trans_lt (by exact_mod_cast Nat.mod_lt _ r.den_pos)

/-- For `n + 1` at least the denominator, the factor of length `n` at `j` occurs once per
period and once more if its residue is in the incomplete period. -/
theorem occurrenceCount_factor_ratCast (hu : u = lowerMechanical r ρ ∨ u = upperMechanical r ρ)
    (hn : r.den ≤ n + 1) (j N : ℕ) :
    occurrenceCount u ((List.range n).map fun k ↦ u (j + k)) N =
      (N + 1) / r.den + if j % r.den < (N + 1) % r.den then 1 else 0 :=
  (periodic_ratCast hu).occurrenceCount_factor_of_complexity_eq r.den_pos
    ((complexity_ratCast hu n).trans (min_eq_right hn)) j N

/-- All factors of length at least the denominator minus one have equal frequency. -/
theorem frequency_eq_one_div_den (hu : u = lowerMechanical r ρ ∨ u = upperMechanical r ρ)
    (hn : r.den ≤ n + 1) {w : List ℤ}
    (hw : w ∈ Set.range fun i ↦ (List.range n).map fun k ↦ u (i + k)) :
    frequency u w = 1 / (r.den : ℝ) := by
  obtain ⟨j, rfl⟩ := hw
  exact (periodic_ratCast hu).frequency_factor_of_complexity_eq r.den_pos
    ((complexity_ratCast hu n).trans (min_eq_right hn)) j

end TauCeti.MechanicalWord
