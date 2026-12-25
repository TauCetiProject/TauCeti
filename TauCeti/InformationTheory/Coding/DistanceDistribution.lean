/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic

/-!
# Distance distribution of a code

The distance distribution counts ordered pairs at each Hamming distance, including pairs
of equal words. We do not divide by the size of the code, so these counts are natural
numbers even for the empty code. `Finset.sum_distanceDistribution_nsmul` turns a linear
functional of the distribution into a sum over pairs, as used in Delsarte's inequalities.

See Guruswami, Rudra and Sudan, *Essential Coding Theory* (August 2025), §8.2, for the
normalized distribution of a binary code.
-/

public section

namespace Finset

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)] (C : Finset (∀ i, β i))

/-- The unnormalized distance distribution: the number of ordered pairs in `C` at distance `i`. -/
def distanceDistribution (i : ℕ) : ℕ :=
  #{p ∈ C ×ˢ C | hammingDist p.1 p.2 = i}

/-- The distance distribution as a count in the Cartesian square. -/
theorem distanceDistribution_def (i : ℕ) :
    C.distanceDistribution i = #{p ∈ C ×ˢ C | hammingDist p.1 p.2 = i} := (rfl)

/-- An empty code contributes no pairs at any distance. -/
@[simp]
theorem distanceDistribution_empty (i : ℕ) :
    (∅ : Finset (∀ j, β j)).distanceDistribution i = 0 := by
  simp [distanceDistribution_def]

/-- A singleton code contributes just one pair, at distance zero. -/
@[simp]
theorem distanceDistribution_singleton (x : ∀ j, β j) (i : ℕ) :
    ({x} : Finset _).distanceDistribution i = if i = 0 then 1 else 0 := by
  simp [distanceDistribution_def, filter_singleton, apply_ite card, eq_comm (a := i)]

/-- The support of the distribution consists of the distances realized in the code. -/
theorem distanceDistribution_ne_zero_iff {i : ℕ} :
    C.distanceDistribution i ≠ 0 ↔ ∃ x ∈ C, ∃ y ∈ C, hammingDist x y = i := by
  simp [distanceDistribution_def]

/-- No distance exceeds the length of a word. -/
@[simp]
theorem distanceDistribution_eq_zero_of_card_lt {i : ℕ} (hi : Fintype.card ι < i) :
    C.distanceDistribution i = 0 := by
  by_contra h
  obtain ⟨_, _, _, _, rfl⟩ := C.distanceDistribution_ne_zero_iff.mp h
  exact hi.not_ge hammingDist_le_card_fintype

/-- At distance zero, each word contributes exactly its diagonal pair. -/
@[simp]
theorem distanceDistribution_zero : C.distanceDistribution 0 = #C := by
  classical
  simp only [distanceDistribution_def, hammingDist_eq_zero, ← diag_eq_filter, diag_card]

/-- Grouping a sum over pairs by Hamming distance. -/
theorem sum_distanceDistribution_nsmul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i ∈ range (Fintype.card ι + 1), C.distanceDistribution i • f i =
      ∑ x ∈ C, ∑ y ∈ C, f (hammingDist x y) := by
  have h := TauCeti.sum_card_filter_nsmul_eq_sum_comp (s := C ×ˢ C)
    (t := range (Fintype.card ι + 1)) (g := fun p ↦ hammingDist p.1 p.2)
    (fun _ _ ↦ mem_range.mpr (Nat.lt_succ_of_le hammingDist_le_card_fintype)) f
  simpa only [distanceDistribution_def, sum_product] using h

/-- The total mass of the distance distribution is the square of the code size. -/
@[simp]
theorem sum_distanceDistribution :
    ∑ i ∈ range (Fintype.card ι + 1), C.distanceDistribution i = #C ^ 2 := by
  simpa [sq] using C.sum_distanceDistribution_nsmul (fun _ ↦ 1 : ℕ → ℕ)

end Finset
