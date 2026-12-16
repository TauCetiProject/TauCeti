/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Fin
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Target.Parameter
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.Linarith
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
  (t / 2 : ℕ) - (ε : ℤ) * (targetParameter k κ g i + (κ + (2 * (j : ℤ) + 1) * g))

/-- The jump is the signed shifted target parameter subtracted from the half-length. -/
theorem descentPairJump_def (k κ g t j : ℕ) (ε : ℤˣ) (i : ℕ) :
    descentPairJump k κ g t j ε i =
      (t / 2 : ℕ) - (ε : ℤ) *
        (targetParameter k κ g i + (κ + (2 * (j : ℤ) + 1) * g)) := (rfl)

/-- On the stem, the jump is the signed shifted consecutive target parameter. -/
@[simp] theorem descentPairJump_of_succ_lt {k i : ℕ} (κ g t j : ℕ) (ε : ℤˣ)
    (hi : i + 1 < k) :
    descentPairJump k κ g t j ε i =
      (t / 2 : ℕ) - (ε : ℤ) *
        ((k / 2 : ℕ) - 1 - (i : ℤ) + (κ + (2 * (j : ℤ) + 1) * g)) := by
  rw [descentPairJump_def, targetParameter_of_succ_lt _ _ hi]

/-- On the tail, the base weight cancels and the offset from the lift centre is an odd
multiple of the half-gap. -/
@[simp] theorem descentPairJump_of_le_succ {k i : ℕ} (κ g t j : ℕ) (ε : ℤˣ)
    (hi : k ≤ i + 1) :
    descentPairJump k κ g t j ε i =
      (t / 2 : ℕ) - (ε : ℤ) * ((2 * ((j : ℤ) - ((i : ℤ) + 2 - k)) + 1) * g) := by
  rw [descentPairJump_def, targetParameter_add_liftWeight_of_le_succ _ _ _ hi]

/-- Stem jumps lie within `⌊t/2⌋ + ⌊(k - 1)/2⌋` of the signed negative lift weight.
This radius is at most `t` whenever `k ≤ t`. -/
theorem abs_sign_mul_descentPairJump_add_liftWeight_le {k t i : ℕ} (κ g j : ℕ) (ε : ℤˣ)
    (hi : i + 1 < k) :
    |(ε : ℤ) * descentPairJump k κ g t j ε i + (κ + (2 * j + 1) * g : ℕ)| ≤
      (t / 2 + (k - 1) / 2 : ℕ) := by
  have he : (ε : ℤ) * descentPairJump k κ g t j ε i + (κ + (2 * j + 1) * g : ℕ) =
      (ε : ℤ) * (t / 2 : ℕ) - ((k / 2 : ℕ) - 1 - (i : ℤ)) := by
    rw [descentPairJump_of_succ_lt _ _ _ _ _ hi, mul_sub, ← mul_assoc,
      Int.isUnit_mul_self ε.isUnit, one_mul]
    push_cast
    ring
  rw [he]
  have hstem := abs_targetParameter_le_of_succ_lt κ g hi
  rw [targetParameter_of_succ_lt _ _ hi] at hstem
  have htriangle := abs_sub ((ε : ℤ) * (t / 2 : ℕ)) ((k / 2 : ℕ) - 1 - (i : ℤ))
  rw [abs_mul, ← Int.cast_id (n := (ε : ℤ)), abs_unit_intCast, one_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (t / 2)), Int.cast_id] at htriangle
  rw [Nat.cast_add]
  linarith

/-- A tail jump has magnitude at least the half-gap minus the half-length, independently
of the chain length and lift index. -/
theorem le_abs_descentPairJump_of_tail {k t i : ℕ} (κ g j : ℕ) (ε : ℤˣ)
    (hi : k ≤ i + 1) :
    (g : ℤ) - (t / 2 : ℕ) ≤ |descentPairJump k κ g t j ε i| := by
  have hlo := le_abs_targetParameter_add_liftWeight_of_le_succ κ g j hi
  have htriangle := abs_sub_abs_le_abs_sub
    ((ε : ℤ) * (targetParameter k κ g i + (κ + (2 * (j : ℤ) + 1) * g)))
    ((t / 2 : ℕ) : ℤ)
  rw [abs_mul, ← Int.cast_id (n := (ε : ℤ)), abs_unit_intCast, one_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (t / 2)), abs_sub_comm, Int.cast_id] at htriangle
  rw [descentPairJump_def]
  linarith

/-- Tail jumps are bounded above and below independently of the base weight. The lower
endpoint is allowed to be negative, so this estimate needs no relation between `t` and `g`. -/
theorem abs_descentPairJump_mem_Icc_of_tail {k m t j i : ℕ} (κ g : ℕ) (ε : ℤˣ)
    (hjm : j ≤ m) (hi : k ≤ i + 1) (him : i + 2 ≤ k + m) :
    |descentPairJump k κ g t j ε i| ∈
      Set.Icc ((g : ℤ) - (t / 2 : ℕ)) ((2 * (m : ℤ) - 1) * g + (t / 2 : ℕ)) := by
  refine Set.mem_Icc.mpr ⟨le_abs_descentPairJump_of_tail κ g j ε hi, ?_⟩
  rw [descentPairJump_of_le_succ _ _ _ _ _ hi]
  let c : ℤ := 2 * ((j : ℤ) - ((i : ℤ) + 2 - k)) + 1
  have hcm : |c| ≤ 2 * (m : ℤ) - 1 := by
    rw [abs_le]
    dsimp [c]
    omega
  have hhi : |c * g| ≤ (2 * (m : ℤ) - 1) * g := by
    simpa [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) g)] using
      mul_le_mul_of_nonneg_right hcm (Nat.cast_nonneg (α := ℤ) g)
  have htriangle := abs_sub ((t / 2 : ℕ) : ℤ) ((ε : ℤ) * (c * g))
  rw [abs_mul, ← Int.cast_id (n := (ε : ℤ)), abs_unit_intCast, one_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (t / 2)), Int.cast_id] at htriangle
  exact htriangle.trans (by linarith)

/-- A cutoff at least as large as every tail magnitude and strictly below every stem
magnitude selects exactly the tail indices. This identifies the selected jumps, rather than
just their number. -/
theorem abs_descentPairJump_le_iff {k m t j i : ℕ} (κ g : ℕ) (ε : ℤˣ) (B : ℤ)
    (hjm : j ≤ m) (him : i + 2 ≤ k + m)
    (hB : (2 * (m : ℤ) - 1) * g + (t / 2 : ℕ) ≤ B)
    (hlarge : B + (t / 2 + (k - 1) / 2 : ℕ) < (κ + (2 * j + 1) * g : ℕ)) :
    |descentPairJump k κ g t j ε i| ≤ B ↔ k ≤ i + 1 := by
  constructor
  · intro hlow
    by_contra! hi
    have hstem := abs_sign_mul_descentPairJump_add_liftWeight_le (t := t) κ g j ε hi
    have htriangle := abs_sub_abs_le_abs_sub
      ((κ + (2 * j + 1) * g : ℕ) : ℤ)
      (-((ε : ℤ) * descentPairJump k κ g t j ε i))
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (κ + (2 * j + 1) * g)), abs_neg,
      abs_mul, ← Int.cast_id (n := (ε : ℤ)), abs_unit_intCast, one_mul, sub_neg_eq_add,
      Int.cast_id,
      add_comm _ ((ε : ℤ) * descentPairJump k κ g t j ε i)] at htriangle
    omega
  · intro hi
    exact (Set.mem_Icc.mp (abs_descentPairJump_mem_Icc_of_tail κ g ε hjm hi him)).2.trans hB

/-- In rank `k - 1 + m`, precisely `m` normalized jumps have absolute value at most a cutoff
separating the tail from the stem. The count includes multiplicities and allows an empty tail. -/
theorem card_filter_abs_descentPairJump_le {k m t j : ℕ} (κ g : ℕ) (ε : ℤˣ) (B : ℤ)
    (hk : 0 < k) (hjm : j ≤ m)
    (hB : (2 * (m : ℤ) - 1) * g + (t / 2 : ℕ) ≤ B)
    (hlarge : B + (t / 2 + (k - 1) / 2 : ℕ) < (κ + (2 * j + 1) * g : ℕ)) :
    (Finset.univ.filter fun i : Fin (k - 1 + m) ↦
      |descentPairJump k κ g t j ε i.val| ≤ B).card = m := by
  have heq : (fun i : Fin (k - 1 + m) ↦ |descentPairJump k κ g t j ε i.val| ≤ B) =
      (fun i ↦ ¬i.val < k - 1) := by
    funext i
    apply propext
    rw [abs_descentPairJump_le_iff κ g ε B hjm (by omega) hB hlarge]
    omega
  simp only [heq]
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin (k - 1 + m) ↦ i.val < k - 1)
  rw [Finset.card_univ, Fintype.card_fin, Fin.card_filter_val_lt] at hcard
  omega

/-- On a multiset `S` of indices, the number of negative descent-pair jumps at the sign `ε`, plus
the number at the sign `-ε`, is at most the cardinality of `S`. -/
theorem countP_descentPairJump_neg_add_le (k κ g t j : ℕ) (ε : ℤˣ) (S : Multiset ℕ) :
    S.countP (fun i ↦ descentPairJump k κ g t j ε i < 0) +
      S.countP (fun i ↦ descentPairJump k κ g t j (-ε) i < 0) ≤ Multiset.card S := by
  rw [Multiset.card_eq_countP_add_countP (fun i ↦ descentPairJump k κ g t j ε i < 0)]
  refine Nat.add_le_add_left ?_ _
  rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun i hi ↦ ?_)
  have h : descentPairJump k κ g t j ε i + descentPairJump k κ g t j (-ε) i = 2 * (t / 2 : ℕ) := by
    simp only [descentPairJump_def, Units.val_neg]
    ring
  omega

end TauCeti.OneSidedBound
