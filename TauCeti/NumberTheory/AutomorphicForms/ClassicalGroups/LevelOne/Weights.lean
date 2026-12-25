/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.ModEq
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
import Mathlib.Algebra.Ring.Int.Parity

/-!
# Symmetric weight vectors for level-one classical groups

`TauCeti.ModularForm.ClassicalWeightVector` uses a self-dual `TauCeti.DominantWeight` for
the doubled integer coordinates and requires them to have the same parity.
`TauCeti.ModularForm.ClassicalWeightVector.ofDoubledCoords` constructs the vector directly
from coordinates with these properties.
`TauCeti.ModularForm.ClassicalWeightVector.IsRegular` tests adjacent drops; the pairwise
characterization gives the regularity condition of Chenevier–Taïbi, §1.2 and §2.2 of
*Discrete series multiplicities for classical groups over ℤ and level 1 algebraic cusp forms*.
`TauCeti.ModularForm.ClassicalWeightVector.isRegular_iff_lt_of_two_mul_add_one_lt` restates it
through the coordinates before the middle, which determine the vector.
`TauCeti.ModularForm.ClassicalWeightVector.IsIntegral` says that all weights are integers.
-/

public section

namespace TauCeti.ModularForm

/-- A weakly decreasing symmetric vector of half-integer weights with integral differences,
represented by a self-dual dominant weight of doubled integer coordinates. The common parity
of those coordinates says exactly that their pairwise differences are divisible by two. -/
@[ext]
structure ClassicalWeightVector (m : ℕ) where
  /-- The dominant weight of doubled integer coordinates. -/
  toDominantWeight : DominantWeight m
  /-- Reversal and negation fix the dominant weight. -/
  dual_eq : toDominantWeight.dual = toDominantWeight
  /-- All doubled coordinates have the same parity. -/
  modEq_two (i j : Fin m) : toDominantWeight.val i ≡ toDominantWeight.val j [ZMOD 2]

namespace ClassicalWeightVector

variable {m : ℕ}

/-- Twice each weight, in decreasing order. -/
abbrev doubledCoords (w : ClassicalWeightVector m) : Fin m → ℤ :=
  w.toDominantWeight.val

/-- Evaluating a doubled coordinate evaluates the underlying dominant weight. -/
theorem doubledCoords_apply (w : ClassicalWeightVector m) (i : Fin m) :
    w.doubledCoords i = w.toDominantWeight.val i :=
  rfl

/-- Reversing the vector negates each doubled coordinate. -/
theorem doubledCoords_rev (w : ClassicalWeightVector m) (i : Fin m) :
    w.doubledCoords i.rev = -w.doubledCoords i := by
  simpa only [doubledCoords_apply, DominantWeight.dual_apply, Fin.rev_rev] using
    (congrArg (fun l => l.val i.rev) w.dual_eq).symm

/-- A weight vector is determined by its doubled integer coordinates. -/
theorem doubledCoords_injective :
    Function.Injective (doubledCoords : ClassicalWeightVector m → Fin m → ℤ) :=
  Subtype.val_injective.comp (fun _ _ h => ClassicalWeightVector.ext h)

/-- Construct a weight vector from weakly decreasing doubled integer coordinates that are
negated by reversal and have common parity. -/
def ofDoubledCoords (a : Fin m → ℤ) (ha : Antitone a)
    (hs : ∀ i, a i.rev = -a i) (hp : ∀ i j, a i ≡ a j [ZMOD 2]) :
    ClassicalWeightVector m where
  toDominantWeight := ⟨a, ha⟩
  dual_eq := Subtype.ext (funext fun i => calc
    (DominantWeight.dual ⟨a, ha⟩).val i = -a i.rev := DominantWeight.dual_apply ⟨a, ha⟩ i
    _ = a i := (congrArg Neg.neg (hs i)).trans (neg_neg _))
  modEq_two := hp

/-- Taking doubled coordinates after construction recovers the input function. -/
@[simp]
theorem doubledCoords_ofDoubledCoords (a : Fin m → ℤ) (ha : Antitone a)
    (hs : ∀ i, a i.rev = -a i) (hp : ∀ i j, a i ≡ a j [ZMOD 2]) :
    (ofDoubledCoords a ha hs hp).doubledCoords = a := by
  rw [ofDoubledCoords]

/-- Constructing a weight vector from its own doubled coordinates recovers the vector. -/
@[simp]
theorem ofDoubledCoords_doubledCoords (w : ClassicalWeightVector m) :
    ofDoubledCoords w.doubledCoords w.toDominantWeight.antitone
      w.doubledCoords_rev w.modEq_two = w :=
  doubledCoords_injective (doubledCoords_ofDoubledCoords ..)

/-- A vector is regular if each adjacent pair strictly decreases, except that no strict drop is
required across the midpoint when the dimension is divisible by four. -/
def IsRegular (w : ClassicalWeightVector m) : Prop :=
  ∀ ⦃i j : Fin m⦄, (i : ℕ) + 1 = j →
    ¬ (4 ∣ m ∧ (i : ℕ) + 1 = m / 2) → w.doubledCoords j < w.doubledCoords i

/-- Regularity is exactly the adjacent-drop condition on the doubled coordinates. -/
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
        w.doubledCoords a ≤ w.doubledCoords i := w.toDominantWeight.antitone ha
        _ = w.doubledCoords j := heq
        _ ≤ w.doubledCoords b := w.toDominantWeight.antitone hb)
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
    have hneg : w.doubledCoords j = -w.doubledCoords i := hrev ▸ w.doubledCoords_rev i
    have hi0 : w.doubledCoords i = 0 := by omega
    exact ⟨hdiv, hi, hj, hi0, heq ▸ hi0⟩
  · intro h i j hij hnot
    have hlt : i < j := by omega
    have hne : w.doubledCoords i ≠ w.doubledCoords j := by
      intro heq
      obtain ⟨hdiv, hmid, _⟩ := h hlt heq
      exact hnot ⟨hdiv, hmid⟩
    exact lt_of_le_of_ne (w.toDominantWeight.antitone hlt.le) (Ne.symm hne)

/-! ### The coordinates before the middle -/

/-- Any two doubled coordinates of a weight vector have the same remainder modulo `2`. -/
theorem doubledCoords_emod_two (w : ClassicalWeightVector m) (i j : Fin m) :
    w.doubledCoords i % 2 = w.doubledCoords j % 2 := by
  have h := w.modEq_two i j
  rw [Int.ModEq, ← doubledCoords_apply, ← doubledCoords_apply] at h
  exact h

/-- The middle coordinate of a weight vector of odd length is zero. -/
theorem doubledCoords_eq_zero_of_two_mul_add_one_eq (w : ClassicalWeightVector m) {k : Fin m}
    (hk : 2 * (k : ℕ) + 1 = m) : w.doubledCoords k = 0 := by
  have h : k.rev = k := Fin.ext (by rw [Fin.val_rev]; omega)
  have := w.doubledCoords_rev k
  rw [h] at this
  omega

/-- The coordinates before the middle of a weight vector are nonnegative. -/
theorem doubledCoords_nonneg_of_two_mul_add_one_lt (w : ClassicalWeightVector m) {k : Fin m}
    (hk : 2 * (k : ℕ) + 1 < m) : 0 ≤ w.doubledCoords k := by
  have hle : k ≤ k.rev := Fin.le_def.2 (by rw [Fin.val_rev]; omega)
  have := w.toDominantWeight.antitone hle
  rw [← doubledCoords_apply, ← doubledCoords_apply, doubledCoords_rev] at this
  omega

/-- A weight vector is determined by its coordinates before the middle. -/
theorem ext_of_two_mul_add_one_lt {v w : ClassicalWeightVector m}
    (h : ∀ k : Fin m, 2 * (k : ℕ) + 1 < m → v.doubledCoords k = w.doubledCoords k) : v = w := by
  refine doubledCoords_injective (funext fun k => ?_)
  rcases lt_trichotomy (2 * (k : ℕ) + 1) m with hk | hk | hk
  · exact h k hk
  · rw [v.doubledCoords_eq_zero_of_two_mul_add_one_eq hk,
      w.doubledCoords_eq_zero_of_two_mul_add_one_eq hk]
  · have := h k.rev (by rw [Fin.val_rev]; omega)
    rw [v.doubledCoords_rev, w.doubledCoords_rev] at this
    exact neg_injective this

/-- A weight vector is regular exactly when its coordinates before the middle strictly
decrease and, unless `4 ∣ m`, are positive. -/
theorem isRegular_iff_lt_of_two_mul_add_one_lt (w : ClassicalWeightVector m) :
    w.IsRegular ↔
      (∀ ⦃i j : Fin m⦄, i < j → 2 * (j : ℕ) + 1 < m → w.doubledCoords j < w.doubledCoords i) ∧
        (¬ 4 ∣ m → ∀ k : Fin m, 2 * (k : ℕ) + 1 < m → 0 < w.doubledCoords k) := by
  constructor
  · intro h
    rw [isRegular_iff_no_repeated_coordinates_except_central_zero] at h
    refine ⟨fun i j hij hj => ?_, fun h4 k hk => ?_⟩
    · refine lt_of_le_of_ne (w.toDominantWeight.antitone hij.le) fun heq => ?_
      have := (h hij heq.symm).2.2.1
      omega
    · have hlt : k < k.rev := Fin.lt_def.2 (by rw [Fin.val_rev]; omega)
      have hnonneg := w.doubledCoords_nonneg_of_two_mul_add_one_lt hk
      refine lt_of_le_of_ne hnonneg fun h0 => h4 (h hlt ?_).1
      rw [doubledCoords_rev]
      omega
  · rintro ⟨hstrict, hpos⟩
    rw [isRegular_def]
    intro i j hij hnot
    rcases lt_or_ge (2 * (j : ℕ) + 1) m with hj | hj
    · exact hstrict (Fin.lt_def.2 (by omega)) hj
    rcases lt_or_ge m (2 * (i : ℕ) + 1) with hi | hi
    · -- Both indices lie after the middle: reflect them before it.
      have := hstrict (i := j.rev) (j := i.rev) (Fin.lt_def.2 (by simp only [Fin.val_rev]; omega))
        (by rw [Fin.val_rev]; omega)
      rw [doubledCoords_rev, doubledCoords_rev] at this
      omega
    rcases eq_or_lt_of_le hi with hi | hi
    · -- `i` is the middle of an odd-length vector.
      rw [w.doubledCoords_eq_zero_of_two_mul_add_one_eq hi, ← neg_neg (w.doubledCoords j),
        ← doubledCoords_rev, neg_lt_zero]
      exact hpos (by omega) _ (by rw [Fin.val_rev]; omega)
    rcases eq_or_lt_of_le hj with hj | hj
    · -- `j` is the middle of an odd-length vector.
      rw [w.doubledCoords_eq_zero_of_two_mul_add_one_eq hj.symm]
      exact hpos (by omega) i (by omega)
    · -- `i` and `j` are the two central indices of an even-length vector.
      have hrev : j.rev = i := Fin.ext (by rw [Fin.val_rev]; omega)
      have hi4 : ¬ 4 ∣ m := fun h4 => hnot ⟨h4, by omega⟩
      rw [← neg_neg (w.doubledCoords j), ← doubledCoords_rev, hrev]
      have := hpos hi4 i (by omega)
      omega

/-! ### Integral weight vectors -/

/-- A weight vector is integral when all its weights are integers, that is, when all its doubled
coordinates are even. Since the doubled coordinates share one parity, a nonempty weight vector
that is not integral has all its doubled coordinates odd (`not_isIntegral_iff`). -/
def IsIntegral (w : ClassicalWeightVector m) : Prop :=
  ∀ k, Even (w.doubledCoords k)

/-- A weight vector is integral exactly when all its doubled coordinates are even. -/
theorem isIntegral_def (w : ClassicalWeightVector m) :
    w.IsIntegral ↔ ∀ k, Even (w.doubledCoords k) :=
  Iff.rfl

/-- The doubled coordinates of an integral weight vector are even. -/
theorem IsIntegral.doubledCoords_emod_two_eq_zero {w : ClassicalWeightVector m}
    (h : w.IsIntegral) (k : Fin m) : w.doubledCoords k % 2 = 0 :=
  Int.even_iff.1 ((isIntegral_def w).1 h k)

/-- A weight vector of odd length is integral: its middle weight is zero. -/
theorem isIntegral_of_odd (hm : Odd m) (w : ClassicalWeightVector m) : w.IsIntegral := by
  obtain ⟨r, hr⟩ := hm
  refine (isIntegral_def w).2 fun k => ?_
  have h := w.doubledCoords_emod_two k ⟨r, by omega⟩
  rw [w.doubledCoords_eq_zero_of_two_mul_add_one_eq (k := ⟨r, by omega⟩) (by simp only; omega)]
    at h
  exact Int.even_iff.2 h

/-- A nonempty weight vector is not integral exactly when all its doubled coordinates are odd. -/
theorem not_isIntegral_iff (hm : 0 < m) (w : ClassicalWeightVector m) :
    ¬ w.IsIntegral ↔ ∀ k, Odd (w.doubledCoords k) := by
  simp only [IsIntegral, not_forall, Int.not_even_iff_odd]
  refine ⟨fun ⟨k, hk⟩ k' => ?_, fun h => ⟨⟨0, hm⟩, h _⟩⟩
  rw [Int.odd_iff] at hk ⊢
  rw [← w.doubledCoords_emod_two k k', hk]

end ClassicalWeightVector

end TauCeti.ModularForm
