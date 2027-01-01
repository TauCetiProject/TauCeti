/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Mechanical.Rational

/-!
# Factor counts at slopes one half and one third

For the alternating lower word, a final unpaired position contributes an extra occurrence of
`01`. For either choice of rounding and every intercept, the length-two factors at slope `1/2`
and the length-three factors at slope `1/3` are equally frequent within each length.
-/

public section

open Function

namespace TauCeti.MechanicalWordExamples

open MechanicalWord Rotation

/-- Among positions `0, …, N` of `0101…`, exactly `N / 2 + 1` start the factor `01`. -/
theorem occurrenceCount_zero_one (N : ℕ) :
    occurrenceCount (lowerMechanical (1 / 2) 0) [0, 1] N = N / 2 + 1 := by
  have h := occurrenceCount_factor_ratCast (r := 1 / 2) (ρ := 0) (n := 2)
    (Or.inl rfl) (by norm_num) 0 N
  norm_num [List.range_succ, lowerMechanical_def] at h ⊢
  rw [h]
  split <;> omega

variable {u : ℕ → ℤ} {ρ : ℝ}

/-- It suffices to evaluate the lower prefixes at the finitely many cut points. -/
private theorem factors_and_frequency {r : ℚ} {n : ℕ}
    (hu : u = lowerMechanical r ρ ∨ u = upperMechanical r ρ) (hn : r.den ≤ n + 1)
    (s : Set (List ℤ))
    (hs : ∀ w, (∃ k : ℕ, k < n + 1 ∧
      (List.range n).map (lowerMechanical r (Int.fract (k * -(r : ℝ)))) = w) ↔ w ∈ s) :
    (Set.range fun i ↦ (List.range n).map fun k ↦ u (i + k)) = s ∧
      ∀ w ∈ s, frequency u w = 1 / (r.den : ℝ) := by
  have hr : (Set.range fun i ↦ (List.range n).map fun k ↦ u (i + k)) = s := by
    simp only [funext_iff, lowerMechanical_def, upperMechanical_def] at hu
    rw [range_factor_eq_image_orbitFract hu]
    ext w
    rw [← hs]
    simp [← lowerMechanical_def, mem_orbitFract]
  exact ⟨hr, fun _ hw ↦ frequency_eq_one_div_den hu hn (hr.symm ▸ hw)⟩

/-- The two factors of length two at slope `1/2` both occur with frequency `1/2`. -/
example (hu : u = lowerMechanical (1 / 2) ρ ∨ u = upperMechanical (1 / 2) ρ) :
    (Set.range fun i ↦ (List.range 2).map fun k ↦ u (i + k)) = {[0, 1], [1, 0]} ∧
      ∀ w ∈ ({[0, 1], [1, 0]} : Set (List ℤ)), frequency u w = 1 / 2 := by
  have h' := factors_and_frequency (r := 1 / 2) (n := 2) (ρ := ρ) (u := u)
    (by simpa using hu) (by norm_num) {[0, 1], [1, 0]} (by
      intro w
      simp only [Nat.exists_lt_succ_right, Int.fract]
      norm_num [List.range_succ, lowerMechanical_def]
      grind)
  norm_num at h' ⊢
  exact h'

/-- At slope `1/3` the repeated cut at zero leaves three factors of length three,
each of frequency `1/3`. -/
example (hu : u = lowerMechanical (1 / 3) ρ ∨ u = upperMechanical (1 / 3) ρ) :
    (Set.range fun i ↦ (List.range 3).map fun k ↦ u (i + k)) =
      {[0, 0, 1], [0, 1, 0], [1, 0, 0]} ∧
      ∀ w ∈ ({[0, 0, 1], [0, 1, 0], [1, 0, 0]} : Set (List ℤ)), frequency u w = 1 / 3 := by
  have h' := factors_and_frequency (r := 1 / 3) (n := 3) (ρ := ρ) (u := u)
    (by simpa using hu) (by norm_num) {[0, 0, 1], [0, 1, 0], [1, 0, 0]} (by
      intro w
      simp only [Nat.exists_lt_succ_right, Int.fract]
      norm_num [List.range_succ, lowerMechanical_def]
      grind)
  norm_num at h' ⊢
  exact h'

end TauCeti.MechanicalWordExamples
