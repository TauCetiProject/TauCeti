/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Data.Fin.PartialProd
import TauCeti.Data.Nat.Choose.Multinomial

/-!
# Unit-step lattice paths

A unit-step path of length `L` from `0` to `v : ι → ℕ` is a sequence `p₀ = 0, p₁, …, p_L = v` of
points of the lattice `ι → ℤ` in which every step `pₖ₊₁ - pₖ` is a coordinate vector
`Pi.single i 1`. For `ι = Fin d` these are the paths in `ℤᵈ` with steps `e₁, …, e_d`.

Such a path is the sequence of partial sums of its steps, so it is determined by the word
`w : Fin L → ι` of their directions, and the partial sums of a word `w` end at `v` exactly when each
letter `i` occurs `v i` times in `w` (`TauCeti.partialSum_single_mem_unitStepPaths_iff`). This gives
a bijection of the unit-step paths of length `L` from `0` to `v` with the words of length `L` with
`v i` letters `i` (`TauCeti.unitStepPathsEquiv`).

For finite `ι` it follows that every unit-step path from `0` to `v` has length `∑ i, v i`
(`TauCeti.sum_eq_of_mem_unitStepPaths`), and that the paths of this length number
`(∑ i, v i)! / ∏ i, (v i)!` (`TauCeti.card_unitStepPaths`).

The north-east paths `TauCeti.LatticePath` are a different model of the plane case: they have
arbitrary endpoints, and their vertices are indexed by the sum of the coordinates.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Proposition 1.2.1 (p. 28 of the author's version of 15 July 2011). Stanley states the count for
  `ℤᵈ`. The bijection with words is stated here for any index type `ι`, and the count for any
  finite one.
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [DecidableEq ι] {L : ℕ} {v : ι → ℕ}

/-- The unit-step paths of length `L` from `0` to `v`: the sequences `p₀, …, p_L` of points of
`ι → ℤ` with `p₀ = 0` and `p_L = v` in which every step `pₖ₊₁ - pₖ` is a coordinate vector. -/
def unitStepPaths (L : ℕ) (v : ι → ℕ) : Set (Fin (L + 1) → ι → ℤ) :=
  {p | p 0 = 0 ∧ p (Fin.last L) = (fun i ↦ (v i : ℤ)) ∧
    ∀ k : Fin L, ∃ i, p k.succ - p k.castSucc = Pi.single i 1}

/-- A sequence is a unit-step path from `0` to `v` when it starts at `0`, ends at `v` and all its
steps are coordinate vectors. -/
theorem mem_unitStepPaths {p : Fin (L + 1) → ι → ℤ} :
    p ∈ unitStepPaths L v ↔ p 0 = 0 ∧ p (Fin.last L) = (fun i ↦ (v i : ℤ)) ∧
      ∀ k : Fin L, ∃ i, p k.succ - p k.castSucc = Pi.single i 1 :=
  Iff.rfl

/-- The partial sums of the coordinate vectors of a word `w` form a unit-step path from `0` to `v`
exactly when each letter `i` occurs `v i` times in `w`. -/
@[simp]
theorem partialSum_single_mem_unitStepPaths_iff {w : Fin L → ι} :
    Fin.partialSum (fun k ↦ (Pi.single (w k) 1 : ι → ℤ)) ∈ unitStepPaths L v ↔
      ∀ i, #{k | w k = i} = v i := by
  have hlast (i : ι) :
      Fin.partialSum (fun k ↦ (Pi.single (w k) 1 : ι → ℤ)) (Fin.last L) i = #{k | w k = i} := by
    rw [Fin.partialSum_last, Finset.sum_apply]
    simp [Pi.single_apply, eq_comm]
  have hstep (k : Fin L) : ∃ i, Fin.partialSum (fun k ↦ (Pi.single (w k) 1 : ι → ℤ)) k.succ -
      Fin.partialSum (fun k ↦ (Pi.single (w k) 1 : ι → ℤ)) k.castSucc = Pi.single i 1 :=
    ⟨w k, Fin.partialSum_succ_sub_partialSum_castSucc _ k⟩
  simp only [mem_unitStepPaths, Fin.partialSum_zero, hstep, implies_true, and_true, true_and]
  simp only [funext_iff, hlast, Nat.cast_inj]

/-- Sending a word to the partial sums of its coordinate vectors is a bijection from the words with
`v i` letters `i` onto the unit-step paths from `0` to `v`. -/
private theorem bijective_partialSum_single (L : ℕ) (v : ι → ℕ) :
    Function.Bijective fun w : {w : Fin L → ι // ∀ i, #{k | w k = i} = v i} ↦
      (⟨Fin.partialSum fun k ↦ Pi.single (w.val k) 1,
        partialSum_single_mem_unitStepPaths_iff.2 w.property⟩ : unitStepPaths L v) := by
  refine ⟨fun w w' h ↦ Subtype.ext (funext fun k ↦ ?_), fun ⟨p, hp⟩ ↦ ?_⟩
  · have h' : Fin.partialSum (fun k ↦ (Pi.single (w.val k) 1 : ι → ℤ)) =
        Fin.partialSum fun k ↦ Pi.single (w'.val k) 1 := Subtype.ext_iff.1 h
    have hk := (Fin.eq_partialSum_iff.1 h').2 k
    rw [Fin.partialSum_succ, add_right_inj] at hk
    exact Pi.single_left_injective one_ne_zero hk
  · obtain ⟨h0, -, hstep⟩ := mem_unitStepPaths.1 hp
    choose w hw using hstep
    obtain rfl : p = Fin.partialSum fun k ↦ Pi.single (w k) 1 :=
      Fin.eq_partialSum_iff.2 ⟨h0, fun k ↦ by rw [← hw k, add_sub_cancel]⟩
    exact ⟨⟨w, partialSum_single_mem_unitStepPaths_iff.1 hp⟩, rfl⟩

/-- **Paths and words.** The unit-step paths of length `L` from `0` to `v` correspond to the words
of length `L` in which each letter `i` occurs `v i` times: a path goes to the word of the directions
of its steps (`TauCeti.succ_sub_castSucc_eq_single_unitStepPathsEquiv`), and a word to the partial
sums of its coordinate vectors (`TauCeti.coe_unitStepPathsEquiv_symm_apply`). -/
noncomputable def unitStepPathsEquiv (L : ℕ) (v : ι → ℕ) :
    unitStepPaths L v ≃ {w : Fin L → ι // ∀ i, #{k | w k = i} = v i} :=
  (Equiv.ofBijective _ (bijective_partialSum_single L v)).symm

/-- The path of a word is the sequence of partial sums of its coordinate vectors. -/
@[simp]
theorem coe_unitStepPathsEquiv_symm_apply (w : {w : Fin L → ι // ∀ i, #{k | w k = i} = v i}) :
    ((unitStepPathsEquiv L v).symm w : Fin (L + 1) → ι → ℤ) =
      Fin.partialSum fun k ↦ Pi.single (w.val k) 1 := by
  rw [unitStepPathsEquiv, Equiv.symm_symm, Equiv.ofBijective_apply]

/-- The `k`-th step of a unit-step path is the coordinate vector of the `k`-th letter of its
word. -/
theorem succ_sub_castSucc_eq_single_unitStepPathsEquiv (p : unitStepPaths L v) (k : Fin L) :
    p.val k.succ - p.val k.castSucc = Pi.single ((unitStepPathsEquiv L v p).val k) 1 := by
  obtain ⟨w, rfl⟩ := (unitStepPathsEquiv L v).symm.surjective p
  rw [Equiv.apply_symm_apply, coe_unitStepPathsEquiv_symm_apply,
    Fin.partialSum_succ_sub_partialSum_castSucc]

/-- The `k`-th letter of the word of a unit-step path is `i` exactly when the `k`-th step of the
path is the coordinate vector of `i`. -/
theorem unitStepPathsEquiv_apply_eq_iff {p : unitStepPaths L v} {k : Fin L} {i : ι} :
    (unitStepPathsEquiv L v p).val k = i ↔ p.val k.succ - p.val k.castSucc = Pi.single i 1 := by
  rw [succ_sub_castSucc_eq_single_unitStepPathsEquiv,
    (Pi.single_left_injective (one_ne_zero (α := ℤ))).eq_iff]

variable [Fintype ι]

/-- The length of a unit-step path from `0` to `v` is the sum of the coordinates of `v`. -/
theorem sum_eq_of_mem_unitStepPaths {p : Fin (L + 1) → ι → ℤ} (hp : p ∈ unitStepPaths L v) :
    ∑ i, v i = L := by
  let w := unitStepPathsEquiv L v ⟨p, hp⟩
  simp_rw [← w.property]
  rw [← card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _, card_univ, Fintype.card_fin]

/-- **Counting unit-step paths** (Stanley, Proposition 1.2.1). If `L = ∑ i, v i`, the unit-step
paths of length `L` from `0` to `v` number the multinomial coefficient `L! / ∏ i, (v i)!`. -/
theorem card_unitStepPaths (hv : ∑ i, v i = L) :
    Nat.card (unitStepPaths L v) = Nat.multinomial univ v := by
  rw [Nat.card_congr (unitStepPathsEquiv L v),
    Nat.card_subtype_card_fiber_eq_multinomial (hv.trans (Fintype.card_fin L).symm)]

/-- There is a unit-step path of length `L` from `0` to `v` exactly when `L` is the sum of the
coordinates of `v`. -/
@[simp]
theorem unitStepPaths_nonempty_iff : (unitStepPaths L v).Nonempty ↔ ∑ i, v i = L := by
  refine ⟨fun ⟨_, hp⟩ ↦ sum_eq_of_mem_unitStepPaths hp, fun hv ↦ ?_⟩
  have h : 0 < Nat.card (unitStepPaths L v) := by
    rw [card_unitStepPaths hv]
    exact Nat.multinomial_pos _ _
  exact Set.nonempty_coe_sort.1 (Nat.card_pos_iff.1 h).1

/-! ### Small cases -/

/-- There are `6` unit-step paths from the origin to `(2, 2)`. -/
example : Nat.card (unitStepPaths 4 ![2, 2]) = 6 := by
  rw [card_unitStepPaths (by decide)]
  decide

/-- The three words `001`, `010` and `100` are the words with two letters `0` and one letter `1`. -/
example : Nat.card {w : Fin 3 → Fin 2 // ∀ i, #{k | w k = i} = ![2, 1] i} = 3 := by
  rw [Nat.card_subtype_card_fiber_eq_multinomial (by decide)]
  decide

/-- There is exactly one unit-step path of length `0` from the origin to itself, in every dimension,
zero included. -/
example : Nat.card (unitStepPaths 0 (0 : ι → ℕ)) = 1 := by
  rw [card_unitStepPaths (by simp)]
  simp [Nat.multinomial]

/-- No unit-step path of length `2` returns to the origin: a step `-eᵢ` is not allowed. -/
example : unitStepPaths 2 (0 : ι → ℕ) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, unitStepPaths_nonempty_iff]
  simp

end TauCeti
