/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Basic
public import TauCeti.Data.Fin.Parity
import Mathlib.Data.Fin.Rev

/-!
# Alternating walks on even cycles

The two parity-dependent steps on `Fin (2 * n)` are involutions. Alternating them
moves around the cycle by the length of the walk in the initial direction.
-/

public section

namespace TauCeti

/-- Alternating Boolean sequence starting at `x`. -/
def altBool (x : Bool) : ℕ → Bool
  | 0 => x
  | n + 1 => !(altBool x n)

@[simp] lemma altBool_zero (x : Bool) : altBool x 0 = x := (rfl)
@[simp] lemma altBool_succ (x : Bool) (n : ℕ) : altBool x (n + 1) = !(altBool x n) := (rfl)

/-- Complementing the initial colour complements every term in the sequence. -/
lemma altBool_not (x : Bool) (n : ℕ) : altBool (!x) n = !(altBool x n) := by
  induction n with | zero => rfl | succ n ih => simp [ih]

/-- The tail of the alternating sequence starts with the opposite colour. -/
lemma altBool_succ_eq_altBool_not (x : Bool) (n : ℕ) : altBool x (n + 1) = altBool (!x) n := by
  induction n generalizing x with | zero => rfl | succ n ih => rw [altBool_succ, ih, altBool_succ]

/-- Alternating for `m + n` steps is the composition of the two colour changes. -/
lemma altBool_add (x : Bool) (m n : ℕ) : altBool x (m + n) = altBool (altBool x m) n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.add_succ, altBool_succ, ih]

/-- Applying the alternating colour change twice gives the original colour. -/
@[simp] lemma altBool_altBool (x : Bool) (n : ℕ) : altBool (altBool x n) n = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [altBool_not, ih]

/-- Alternating for `m` steps and then `h` steps has the same effect as `h - m` steps. -/
lemma altBool_altBool_of_le (x : Bool) {m h : ℕ} (hm : m ≤ h) :
    altBool (altBool x m) h = altBool x (h - m) := by
  calc
    altBool (altBool x m) h = altBool (altBool x m) (m + (h - m)) := by
      rw [Nat.add_comm m, Nat.sub_add_cancel hm]
    _ = altBool x (h - m) := by rw [altBool_add, altBool_altBool]

/-- The alternating sequence returns to its starting colour exactly at even indices. -/
lemma altBool_eq_iff_even (x : Bool) (n : ℕ) : altBool x n = x ↔ Even n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altBool_succ, Bool.not_eq_eq_eq_not, Nat.even_add_one]
    cases hx : x <;> cases ha : altBool x n <;> simp_all

/-- The alternating sequence has the opposite colour exactly at odd indices. -/
lemma altBool_eq_not_iff_odd (x : Bool) (n : ℕ) : altBool x n = !x ↔ Odd n := by
  rw [Bool.eq_not_iff, ne_eq, altBool_eq_iff_even, Nat.not_even_iff_odd]

/-- The signs of the initial and final colours differ by `(-1)^n` after `n` alternations,
where `true` has sign `1`. -/
lemma neg_one_pow_mul_altBool_sign_mul_sign {S : Type*} [Ring S] (x : Bool) (n : ℕ) :
    (-1 : S) ^ n * (if altBool x n = true then (1 : S) else -1) *
      (if x = true then (1 : S) else -1) = 1 := by
  induction n with
  | zero => cases x <;> simp
  | succ n ih =>
    rw [pow_succ', altBool_succ]
    have hnot : (if (!altBool x n) = true then (1 : S) else -1) =
        -(if altBool x n = true then (1 : S) else -1) := by cases altBool x n <;> simp
    rw [hnot, neg_one_mul, neg_mul_neg, ih]

private def altStepFun (n : ℕ) [NeZero n] (s : Bool) (t : Fin (2 * n)) : Fin (2 * n) :=
  if s = decide (Even t.val) then t + 1 else t - 1

private lemma altStepFun_involutive (n : ℕ) [NeZero n] (s : Bool) :
    Function.Involutive (altStepFun n s) := by
  intro t
  have hone : (1 : Fin (2 * n)) = Fin.ofNat (2 * n) 1 :=
    Fin.ext (by rw [Fin.val_one', Fin.val_ofNat])
  have h1 : decide (Even (t + 1).val) = !decide (Even t.val) := by
    have h := t.even_val_add_nat 1
    have hev : Even (t + 1).val ↔ ¬ Even t.val := by
      simpa [hone] using h
    by_cases ht : Even t.val <;> simp [ht, hev]
  have h2 : decide (Even (t - 1).val) = !decide (Even t.val) := by
    have h := t.even_val_sub_nat 1
    have hev : Even (t - 1).val ↔ ¬ Even t.val := by
      simpa [hone] using h
    by_cases ht : Even t.val <;> simp [ht, hev]
  unfold altStepFun; cases hs : s <;> cases ht : decide (Even t.val) <;> simp [ht, h1, h2]

/-- One step on the even cycle, advancing when the index parity matches `s` and retreating
otherwise. The two choices of `s` give two involutions. -/
def altStep (n : ℕ) [NeZero n] (s : Bool) : Equiv.Perm (Fin (2 * n)) :=
  (altStepFun_involutive n s).toPerm

/-- Each of the two parity-dependent steps is an involution. -/
lemma altStep_involutive (n : ℕ) [NeZero n] (s : Bool) :
    Function.Involutive (altStep n s) :=
  (altStepFun_involutive n s).toPerm_involutive

@[simp] lemma altStep_apply_apply (n : ℕ) [NeZero n] (s : Bool) (t : Fin (2 * n)) :
    altStep n s (altStep n s t) = t :=
  altStep_involutive n s t

@[simp] lemma altStep_symm (n : ℕ) [NeZero n] (s : Bool) :
    (altStep n s).symm = altStep n s :=
  (altStepFun_involutive n s).toPerm_symm

/-- One step advances or retreats by one according to the index parity. -/
lemma altStep_apply (n : ℕ) [NeZero n] (s : Bool) (t : Fin (2 * n)) :
    altStep n s t = if s = decide (Even t.val) then t + 1 else t - 1 := (rfl)

private lemma fin_rev_even_iff (n : ℕ) [NeZero n] (t : Fin (2 * n)) :
    Even (Fin.rev t).val ↔ ¬ Even t.val := by
  have ht := t.isLt
  rw [Fin.val_rev, show 2 * n - (t.val + 1) = (2 * n - 1) - t.val by omega, Nat.even_sub (by omega)]
  have hodd : ¬ Even (2 * n - 1) := by
    rw [Nat.even_sub (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne n)))]; simp
  simp [hodd]

/-- Reversal of the index cycle commutes with either step. -/
lemma altStep_rev (n : ℕ) [NeZero n] (s : Bool) (t : Fin (2 * n)) :
    altStep n s (Fin.rev t) = Fin.rev (altStep n s t) := by
  have hdec : decide (Even (Fin.rev t).val) = !decide (Even t.val) := by
    by_cases htv : Even t.val
    · rw [decide_eq_false (by simpa [htv] using fin_rev_even_iff n t), decide_eq_true htv]; rfl
    · rw [decide_eq_true (by simpa [htv] using fin_rev_even_iff n t), decide_eq_false htv]; rfl
  rw [altStep_apply, altStep_apply, hdec]
  cases hs : s <;> cases ht : decide (Even t.val) <;> simp [Fin.rev_sub, Fin.rev_add]

/-- A forward step that stays within the index range increases the index by one. -/
lemma altStep_val_of_eq {n : ℕ} [NeZero n] {s : Bool} {t : Fin (2 * n)}
    (hs : s = decide (Even t.val)) (hlt : t.val + 1 < 2 * n) :
    (altStep n s t).val = t.val + 1 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : (1 : Fin (2 * n)).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  simp only [altStep_apply, hs, ↓reduceIte, Fin.val_add, h1]; exact Nat.mod_eq_of_lt hlt

/-- A backward step at a nonzero index decreases the index by one. -/
lemma altStep_val_of_ne {n : ℕ} [NeZero n] {s : Bool} {t : Fin (2 * n)}
    (hs : s ≠ decide (Even t.val)) (ht0 : t.val ≠ 0) :
    (altStep n s t).val = t.val - 1 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n); have ht := t.isLt
  have h1 : (1 : Fin (2 * n)).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  simp only [altStep_apply, hs, ↓reduceIte, Fin.val_sub, h1]
  rw [show 2 * n - 1 + t.val = (t.val - 1) + 2 * n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- A backward step from zero wraps around to the last index. -/
lemma altStep_val_zero_false (n : ℕ) [NeZero n] : (altStep n false 0).val = 2 * n - 1 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : (1 : Fin (2 * n)).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hsub : (0 : Fin (2 * n)) - 1 = ⟨2 * n - 1, by omega⟩ := by
    rw [Fin.ext_iff, Fin.val_sub, Fin.val_zero, h1, add_zero]; exact Nat.mod_eq_of_lt (by omega)
  rw [altStep_apply]; simp [hsub]

/-- Alternating walk on `Fin (2 * n)` starting at `t`. -/
def altWalkFin (n : ℕ) [NeZero n] (s : Bool) (m : ℕ) (t : Fin (2 * n)) : Fin (2 * n) :=
  if s = decide (Even t.val) then t + Fin.ofNat (2 * n) m else t - Fin.ofNat (2 * n) m

/-- The alternating walk is addition or subtraction of its length on the cycle. -/
lemma altWalkFin_def (n : ℕ) [NeZero n] (s : Bool) (m : ℕ) (t : Fin (2 * n)) :
    altWalkFin n s m t =
      if s = decide (Even t.val) then t + Fin.ofNat (2 * n) m else t - Fin.ofNat (2 * n) m :=
  (rfl)

@[simp] lemma altWalkFin_zero (n : ℕ) [NeZero n] (s : Bool) (t : Fin (2 * n)) :
    altWalkFin n s 0 t = t := by
  rw [altWalkFin, show Fin.ofNat (2 * n) 0 = 0 from Fin.ext (Nat.zero_mod _)]; simp

/-- Walking the full length of the cycle returns to the starting index. -/
lemma altWalkFin_two_mul (n : ℕ) [NeZero n] (s : Bool) (t : Fin (2 * n)) :
    altWalkFin n s (2 * n) t = t := by
  rw [altWalkFin, show Fin.ofNat (2 * n) (2 * n) = 0 from Fin.ext (Nat.mod_self _)]; simp

/-- The next step of the walk uses the starting direction at even times and its opposite
at odd times. -/
lemma altWalkFin_succ (n : ℕ) [NeZero n] (s : Bool) (m : ℕ) (t : Fin (2 * n)) :
    altWalkFin n s (m + 1) t = altStep n (if Even m then s else !s) (altWalkFin n s m t) := by
  have hadd : Fin.ofNat (2 * n) (m + 1) = Fin.ofNat (2 * n) m + 1 :=
    Fin.ext (by simp [Fin.val_add, Nat.add_mod])
  rw [altStep_apply]
  by_cases hs : s = decide (Even t.val)
  · simp only [altWalkFin, hs, ↓reduceIte, hadd]; have hev := t.even_val_add_nat m
    by_cases hm : Even m
    · have hc : decide (Even (t + Fin.ofNat (2 * n) m).val) = decide (Even t.val) := by
        cases h : decide (Even t.val) <;> simp_all
      simp only [hm, ↓reduceIte, hc, ← hs, add_assoc]
    · have hc : decide (Even (t + Fin.ofNat (2 * n) m).val) = !decide (Even t.val) := by
        cases h : decide (Even t.val) <;> simp_all
      simp only [hm, ↓reduceIte, hc, ← hs, add_assoc]
  · simp only [altWalkFin, hs, ↓reduceIte, hadd]; have hev := t.even_val_sub_nat m
    by_cases hm : Even m
    · have hc : s ≠ decide (Even (t - Fin.ofNat (2 * n) m).val) := by
        cases h1 : s <;> cases h2 : decide (Even t.val) <;> simp_all
      simp only [hm, ↓reduceIte, hc, sub_add_eq_sub_sub]
    · have hc : (!s) ≠ decide (Even (t - Fin.ofNat (2 * n) m).val) := by
        cases h1 : s <;> cases h2 : decide (Even t.val) <;> simp_all
      simp only [hm, ↓reduceIte, hc, sub_add_eq_sub_sub]

end TauCeti
