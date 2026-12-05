/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Fin.Basic

/-!
# Symmetric weight vectors for level-one classical groups

`TauCeti.ModularForm.ClassicalWeightVector` uses doubled integer coordinates with the same
parity to encode half-integral weights with integral differences.
`TauCeti.ModularForm.ClassicalWeightVector.IsRegular` tests adjacent drops; the pairwise
characterization gives the regularity condition of Chenevier–Taïbi, §1.2 and §2.2 of
*Discrete series multiplicities for classical groups over ℤ and level 1 algebraic cusp forms*.
-/

public section

namespace TauCeti.ModularForm

/-- A weakly decreasing symmetric vector of half-integer weights with integral differences,
represented by its doubled integer coordinates. The common parity of the doubled coordinates
says exactly that their pairwise differences are divisible by two. -/
structure ClassicalWeightVector (m : ℕ) where
  /-- Build a weight vector from doubled coordinates satisfying the order, symmetry and
  parity conditions. -/
  ofDoubledCoords ::
  /-- Twice each weight, in decreasing order. -/
  doubledCoords : Fin m → ℤ
  /-- The coordinates are weakly decreasing. -/
  antitone : Antitone doubledCoords
  /-- Reversing the vector negates each coordinate. -/
  symmetric (i : Fin m) : doubledCoords i.rev = -doubledCoords i
  /-- All doubled coordinates have the same parity. -/
  modEq_two (i j : Fin m) : doubledCoords i ≡ doubledCoords j [ZMOD 2]

namespace ClassicalWeightVector

variable {m : ℕ}

/-- A weight vector is determined by its doubled integer coordinates. -/
theorem doubledCoords_injective :
    Function.Injective (doubledCoords : ClassicalWeightVector m → Fin m → ℤ) := by
  intro a b hab
  cases a
  cases b
  cases hab
  rfl

/-- A vector is regular if each adjacent pair strictly decreases, except that no strict drop is
required across the midpoint when the dimension is divisible by four. -/
def IsRegular (w : ClassicalWeightVector m) : Prop :=
  ∀ ⦃i j : Fin m⦄, (i : ℕ) + 1 = j →
    ¬ (4 ∣ m ∧ (i : ℕ) + 1 = m / 2) → w.doubledCoords j < w.doubledCoords i

/-- Regularity is exactly the adjacent-drop condition on the doubled coordinates. -/
@[simp]
theorem isRegular_def (w : ClassicalWeightVector m) :
    w.IsRegular ↔ ∀ ⦃i j : Fin m⦄, (i : ℕ) + 1 = j →
      ¬ (4 ∣ m ∧ (i : ℕ) + 1 = m / 2) → w.doubledCoords j < w.doubledCoords i :=
  Iff.rfl

/-- In a regular vector, the only equal coordinates at distinct ordered indices are the
central pair of zeros in dimension divisible by four, and allowing only that pair suffices for
regularity. Indices are zero-based. -/
theorem isRegular_iff_no_repeated_coordinates_except_central_zero (w : ClassicalWeightVector m) :
    w.IsRegular ↔ ∀ ⦃i j : Fin m⦄, i < j → w.doubledCoords i = w.doubledCoords j →
      4 ∣ m ∧ (i : ℕ) + 1 = m / 2 ∧ (j : ℕ) = m / 2 ∧
        w.doubledCoords i = 0 ∧ w.doubledCoords j = 0 := by
  constructor
  · intro h i j hij heq
    have central {a b : Fin m} (ha : i ≤ a) (hb : b ≤ j) (hab : (a : ℕ) + 1 = b) :
        4 ∣ m ∧ (b : ℕ) = m / 2 := by
      by_contra hn
      have hdrop : w.doubledCoords b < w.doubledCoords a := h hab (by simpa only [hab] using hn)
      exact hdrop.not_ge (calc
        w.doubledCoords a ≤ w.doubledCoords i := w.antitone ha
        _ = w.doubledCoords j := heq
        _ ≤ w.doubledCoords b := w.antitone hb)
    let k : Fin m := ⟨(i : ℕ) + 1, by omega⟩
    let l : Fin m := ⟨(j : ℕ) - 1, by omega⟩
    have hik : (i : ℕ) + 1 = k := rfl
    have hlj : (l : ℕ) + 1 = j := Nat.sub_add_cancel (by omega)
    obtain ⟨hdiv, hk⟩ := central le_rfl (by omega) hik
    have hj : (j : ℕ) = m / 2 := (central (by omega) le_rfl hlj).2
    have hi : (i : ℕ) + 1 = m / 2 := hik.trans hk
    have hrev : i.rev = j := by
      apply Fin.ext
      rw [Fin.val_rev]
      omega
    have hneg : w.doubledCoords j = -w.doubledCoords i := hrev ▸ w.symmetric i
    have hi0 : w.doubledCoords i = 0 := by omega
    exact ⟨hdiv, hi, hj, hi0, heq ▸ hi0⟩
  · intro h i j hij hnot
    have hlt : i < j := by omega
    have hne : w.doubledCoords i ≠ w.doubledCoords j := by
      intro heq
      obtain ⟨hdiv, hmid, _⟩ := h hlt heq
      exact hnot ⟨hdiv, hmid⟩
    exact lt_of_le_of_ne (w.antitone hlt.le) (Ne.symm hne)

end ClassicalWeightVector

end TauCeti.ModularForm
