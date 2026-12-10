/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Basic
public import TauCeti.Data.Fin.Parity
import TauCeti.Data.Fin.Rev

/-!
# Alternating walks on even cycles

The two parity-dependent steps on `Fin (2 * n)` are involutions. Alternating them
moves around the cycle by the length of the walk in the initial direction.
-/

public section

namespace Nat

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

/-- Reversal of the index cycle commutes with either step. -/
lemma altStep_rev (n : ℕ) [NeZero n] (s : Bool) (t : Fin (2 * n)) :
    altStep n s (Fin.rev t) = Fin.rev (altStep n s t) := by
  have hrev := t.even_val_rev_iff_of_even (even_two_mul n)
  have hdec : decide (Even (Fin.rev t).val) = !decide (Even t.val) := by
    by_cases htv : Even t.val
    · rw [decide_eq_false (by simpa [htv] using hrev), decide_eq_true htv]; rfl
    · rw [decide_eq_true (by simpa [htv] using hrev), decide_eq_false htv]; rfl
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
  have hwrap : 2 * n - 1 + t.val = (t.val - 1) + 2 * n := by omega
  rw [hwrap, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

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
  simp [altWalkFin]

/-- Walking the full length of the cycle returns to the starting index. -/
lemma altWalkFin_two_mul (n : ℕ) [NeZero n] (s : Bool) (t : Fin (2 * n)) :
    altWalkFin n s (2 * n) t = t := by
  simp [altWalkFin]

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

end Nat
