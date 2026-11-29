/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Set.Defs
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetParameter
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Separation of the jumps of a theta-lift descent pair

Shift the target row by the lift weight `κ + (2j + 1)g` and reflect it according to the
CM embedding sign. The stem jumps remain close to the signed negative lift weight, whereas
the tail jumps have size controlled by the chain length and the half-gap `g`. Consequently,
a cutoff between these two scales selects exactly the tail, with multiplicity equal to the
chain length. This is the jump count used to impose the weight conditions in anticyclotomic
twisting arguments.

The jump formula and its separation follow `New.Selmer.abs_descentPair_weight_add_liftWeight_le`,
`New.Selmer.le_natAbs_descentPair_jump_and_le`, and `New.Selmer.countP_low_weights_descentPair`
in `grh/src/New/Congruences/GaloisRepresentations/RowsFromEigensystems.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`.
-/

public section

namespace TauCeti.OneSidedBound

/-- The normalized jump at one CM embedding of sign `ε`, in the descent pair for lift `j`.
Here `k` is the source rank, `κ` the base weight, `g` the half-gap, and `t` the string length. -/
def descentPairJump (k κ g t j : ℕ) (ε : ℤˣ) (i : ℕ) : ℤ :=
  (t / 2 : ℕ) - (ε : ℤ) * (targetParameter k κ g i + (κ + (2 * j + 1) * g : ℕ))

/-- On the stem, the row is consecutive. -/
@[simp] theorem descentPairJump_of_succ_lt {k i : ℕ} (κ g t j : ℕ) (ε : ℤˣ)
    (hi : i + 1 < k) :
    descentPairJump k κ g t j ε i =
      (t / 2 : ℕ) - (ε : ℤ) * ((k / 2 : ℕ) - 1 - (i : ℤ) +
        (κ + (2 * j + 1) * g : ℕ)) := by
  rw [descentPairJump, targetParameter_of_succ_lt _ _ hi]

/-- On the tail, the base weight cancels and the offset from the lift centre is an odd
multiple of the half-gap. -/
@[simp] theorem descentPairJump_of_le_succ {k i : ℕ} (κ g t j : ℕ) (ε : ℤˣ)
    (hi : k ≤ i + 1) :
    descentPairJump k κ g t j ε i =
      (t / 2 : ℕ) - (ε : ℤ) * ((2 * ((j : ℤ) - ((i : ℤ) + 2 - k)) + 1) * g) := by
  rw [descentPairJump, targetParameter_of_le_succ _ _ hi]
  push_cast
  ring

/-- Stem jumps lie within `t` of the signed negative lift weight when `k ≤ t`. -/
theorem abs_sign_mul_descentPairJump_add_liftWeight_le {k t i : ℕ} (κ g j : ℕ) (ε : ℤˣ)
    (hkt : k ≤ t) (hi : i + 1 < k) :
    |(ε : ℤ) * descentPairJump k κ g t j ε i + (κ + (2 * j + 1) * g : ℕ)| ≤ t := by
  rw [descentPairJump_of_succ_lt _ _ _ _ _ hi]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp only [Units.val_one, Units.val_neg,
    one_mul, neg_mul] <;> rw [abs_le] <;> constructor <;> omega

/-- Tail jumps are bounded above and below independently of the base weight. The lower
endpoint is allowed to be negative, so this estimate needs no relation between `t` and `g`. -/
theorem abs_descentPairJump_mem_Icc_of_tail {k m t j i : ℕ} (κ g : ℕ) (ε : ℤˣ)
    (hjm : j ≤ m) (hi : k ≤ i + 1) (him : i + 2 ≤ k + m) :
    |descentPairJump k κ g t j ε i| ∈
      Set.Icc ((g : ℤ) - (t / 2 : ℕ)) ((2 * (m : ℤ) - 1) * g + (t / 2 : ℕ)) := by
  rw [descentPairJump_of_le_succ _ _ _ _ _ hi]
  let c : ℤ := 2 * ((j : ℤ) - ((i : ℤ) + 2 - k)) + 1
  have hc : 1 ≤ |c| := Int.one_le_abs (by dsimp [c]; omega)
  have hcm : |c| ≤ 2 * (m : ℤ) - 1 := by
    rw [abs_le]
    dsimp [c]
    omega
  have hlo : (g : ℤ) ≤ |c * g| := by
    simpa [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) g)] using
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℤ) g)
  have hhi : |c * g| ≤ (2 * (m : ℤ) - 1) * g := by
    simpa [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) g)] using
      mul_le_mul_of_nonneg_right hcm (Nat.cast_nonneg (α := ℤ) g)
  have hε : |(ε : ℤ)| = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hnorm : |(ε : ℤ) * (c * g)| = |c * g| := by rw [abs_mul, hε, one_mul]
  have hhalf : (0 : ℤ) ≤ ((t / 2 : ℕ) : ℤ) := Nat.cast_nonneg _
  have h₁ := abs_sub_abs_le_abs_sub ((ε : ℤ) * (c * g)) ((t / 2 : ℕ) : ℤ)
  have h₂ := abs_add_le ((t / 2 : ℕ) : ℤ) (-((ε : ℤ) * (c * g)))
  rw [← sub_eq_add_neg, abs_neg] at h₂
  rw [hnorm, abs_of_nonneg hhalf, abs_sub_comm] at h₁
  rw [hnorm, abs_of_nonneg hhalf] at h₂
  exact ⟨by linarith, by linarith⟩

/-- A cutoff above all tail jumps and strictly below the stem jumps selects exactly the
tail indices. This identifies the selected jumps, rather than just their number. -/
theorem abs_descentPairJump_le_iff {k m t j i : ℕ} (κ g : ℕ) (ε : ℤˣ) (B : ℤ)
    (hkt : k ≤ t) (hjm : j ≤ m) (him : i + 2 ≤ k + m)
    (hB : (2 * (m : ℤ) - 1) * g + (t / 2 : ℕ) ≤ B)
    (hlarge : B + t < (κ + (2 * j + 1) * g : ℕ)) :
    |descentPairJump k κ g t j ε i| ≤ B ↔ k ≤ i + 1 := by
  constructor
  · intro hlow
    by_contra! hi
    have hstem := abs_sign_mul_descentPairJump_add_liftWeight_le κ g j ε hkt hi
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg, one_mul, neg_mul] at hstem hlow
    all_goals rw [abs_le] at hstem hlow; omega
  · intro hi
    exact (abs_descentPairJump_mem_Icc_of_tail κ g ε hjm hi him).2.trans hB

/-- In rank `k - 1 + m`, precisely `m` normalized jumps are at most a cutoff separating the
tail from the stem. The count includes multiplicities and allows an empty tail. -/
theorem card_abs_descentPairJump_le {k m t j : ℕ} (κ g : ℕ) (ε : ℤˣ) (B : ℤ)
    (hk : 0 < k) (hkt : k ≤ t) (hjm : j ≤ m)
    (hB : (2 * (m : ℤ) - 1) * g + (t / 2 : ℕ) ≤ B)
    (hlarge : B + t < (κ + (2 * j + 1) * g : ℕ)) :
    (Finset.univ.filter fun i : Fin (k - 1 + m) ↦
      |descentPairJump k κ g t j ε i.val| ≤ B).card = m := by
  have heq : (fun i : Fin (k - 1 + m) ↦ |descentPairJump k κ g t j ε i.val| ≤ B) =
      (fun i ↦ ¬i.val < k - 1) := by
    funext i
    apply propext
    rw [abs_descentPairJump_le_iff κ g ε B hkt hjm (by omega) hB hlarge]
    omega
  simp only [heq]
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin (k - 1 + m) ↦ i.val < k - 1)
  rw [Finset.card_univ, Fintype.card_fin, Fin.card_filter_val_lt] at hcard
  omega

end TauCeti.OneSidedBound
