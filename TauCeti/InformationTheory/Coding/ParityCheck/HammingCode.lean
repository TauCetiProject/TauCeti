/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.Combinatorics.AssociationScheme.Hamming.Basic
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.InformationTheory.Hamming

/-!
# The Hamming codes

Let `F` be a finite field with `q` elements. The points of the Hamming code of redundancy `r` are
the vectors of `F ^ r` whose first nonzero entry is `1`; they form a set of representatives for the
lines through the origin of `F ^ r`, so there are `1 + q + ⋯ + q ^ (r - 1)` of them. The Hamming
code is the linear code, with these points as coordinates, that is checked by the matrix whose
columns are the points: its words are the `x` with `∑ p, x p • p = 0`.

Every vector of `F ^ r` is the syndrome of exactly one word of weight at most `1`, because every
nonzero vector is in exactly one way a scalar multiple of a point. Hence every word is within
distance `1` of exactly one codeword, which says that the Hamming code is a perfect code of
radius `1`. The code has dimension `n - r`, where `n` is its length, and minimum distance `3` for
`r ≥ 2`. For `r ≤ 1` it is the zero code.

For `q = 2` the points are all the nonzero vectors. For `q > 2` and `r ≥ 1` the matrix with all
nonzero vectors as columns has proportional columns, so the code it checks has minimum distance `2`.

## Main definitions

* `TauCeti.HammingPoint F r`: the vectors of `F ^ r` with first nonzero entry `1`.
* `TauCeti.HammingPoint.equivProjectivization`: the points are the lines through the origin.
* `TauCeti.hammingCode F r`: the Hamming code of redundancy `r`.

## Main results

* `TauCeti.card_hammingPoint`: there are `∑ i < r, q ^ i` points.
* `TauCeti.finrank_hammingCode_add`: the dimension plus `r` is the length.
* `TauCeti.existsUnique_mem_hammingCode_hammingDist_le_one` and
  `TauCeti.isPerfectSet_hammingCode`: the Hamming code is perfect of radius `1`.
* `TauCeti.hammingMinDist_hammingCode`: for `r ≥ 2` the minimum distance is `3`.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, draft of August 2025,
  Definition 2.4.1, Proposition 2.4.2 and Exercise 2.21.
* R. W. Hamming, *Error detecting and error correcting codes*, Bell System Technical Journal 29
  (1950), 147–160.
-/

public section

open Finset Matrix

namespace TauCeti

variable {F : Type*} {r : ℕ}

/-! ### Vectors with first nonzero entry `1` -/

/-- The coordinates of the Hamming code of redundancy `r`: the vectors of `F ^ r` whose first
nonzero entry is `1`. -/
@[ext]
structure HammingPoint (F : Type*) [Zero F] [One F] (r : ℕ) where
  /-- The vector underlying a point. -/
  val : Fin r → F
  /-- The first nonzero entry of the vector is `1`. -/
  exists_eq_one : ∃ i, val i = 1 ∧ ∀ j < i, val j = 0

namespace HammingPoint

section ZeroOne

variable [Zero F] [One F]

/-- A point is determined by its vector. -/
theorem val_injective : Function.Injective (val : HammingPoint F r → Fin r → F) :=
  fun _ _ ↦ HammingPoint.ext

instance [Finite F] : Finite (HammingPoint F r) :=
  Finite.of_injective _ val_injective

/-- The points as a finite coordinate type. -/
noncomputable instance [Finite F] : Fintype (HammingPoint F r) :=
  Fintype.ofFinite _

/-- A point is a nonzero vector. -/
@[simp]
theorem val_ne_zero [NeZero (1 : F)] (p : HammingPoint F r) : p.val ≠ 0 := by
  obtain ⟨i, hi, -⟩ := p.exists_eq_one
  exact fun h ↦ one_ne_zero (hi.symm.trans (congrFun h i))

end ZeroOne

section DivisionRing

variable [DivisionRing F]

/-- Every nonzero vector is a nonzero multiple of a point. -/
theorem exists_smul_val_eq {v : Fin r → F} (hv : v ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ p : HammingPoint F r, c • p.val = v := by
  classical
  obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin r)) {i | v i ≠ 0}
    (Function.ne_iff.1 hv)
  refine ⟨v i, hi, ⟨(v i)⁻¹ • v, i, inv_mul_cancel₀ hi, fun j hj ↦ ?_⟩, smul_inv_smul₀ hi v⟩
  have : v j = 0 := by_contra fun h ↦ hmin j h hj
  simp [this]

/-- A nonzero vector is a multiple of a point in only one way. -/
theorem eq_and_eq_of_smul_val_eq {p p' : HammingPoint F r} {c c' : F} (hc : c ≠ 0)
    (h : c • p.val = c' • p'.val) : c = c' ∧ p = p' := by
  obtain ⟨i, hi, hlt⟩ := p.exists_eq_one
  obtain ⟨i', hi', hlt'⟩ := p'.exists_eq_one
  have hval (j : Fin r) : c * p.val j = c' * p'.val j := congrFun h j
  have hc' : c' ≠ 0 := by
    rintro rfl
    exact smul_ne_zero hc p.val_ne_zero (h.trans (zero_smul F _))
  -- The first nonzero entries of the two points are in the same place.
  obtain rfl : i = i' := by
    rcases lt_trichotomy i i' with hii | hii | hii
    · exact absurd (by simpa [hi, hlt' i hii] using hval i) hc
    · exact hii
    · exact absurd (by simpa [hi', hlt i' hii] using (hval i').symm) hc'
  obtain rfl : c = c' := by simpa [hi, hi'] using hval i
  exact ⟨rfl, val_injective (smul_right_injective _ hc h)⟩

/-- The points represent the lines through the origin of `F ^ r`, each exactly once. -/
noncomputable def equivProjectivization (F : Type*) [DivisionRing F] (r : ℕ) :
    HammingPoint F r ≃ Projectivization F (Fin r → F) :=
  Equiv.ofBijective (fun p ↦ Projectivization.mk F p.val p.val_ne_zero) <| by
    refine ⟨fun p p' h ↦ ?_, fun l ↦ ?_⟩
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 h
      exact (eq_and_eq_of_smul_val_eq one_ne_zero ((one_smul F p.val).trans hc.symm)).2
    · obtain ⟨c, -, p, hp⟩ := exists_smul_val_eq l.rep_ne_zero
      refine ⟨p, ?_⟩
      rw [← l.mk_rep]
      exact ((Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨c, hp⟩).symm

@[simp]
theorem equivProjectivization_apply (p : HammingPoint F r) :
    equivProjectivization F r p = Projectivization.mk F p.val p.val_ne_zero :=
  (rfl)

end DivisionRing

end HammingPoint

/-- There are `1 + q + ⋯ + q ^ (r - 1)` vectors of length `r` with first nonzero entry `1` over a
finite field with `q` elements. -/
theorem card_hammingPoint (F : Type*) [Field F] [Finite F] (r : ℕ) :
    Nat.card (HammingPoint F r) = ∑ i ∈ range r, Nat.card F ^ i := by
  rw [Nat.card_congr (HammingPoint.equivProjectivization F r)]
  exact Projectivization.card_of_finrank F _ (Module.finrank_fin_fun F)

/-! ### The Hamming code -/

variable [Field F] [Finite F]

/-- The Hamming code of redundancy `r` over a finite field `F`: the linear code checked by the
matrix whose columns are the vectors of `F ^ r` with first nonzero entry `1`. -/
noncomputable def hammingCode (F : Type*) [Field F] [Finite F] (r : ℕ) :
    LinearCode F (HammingPoint F r) :=
  (Matrix.of fun i (p : HammingPoint F r) ↦ p.val i).checkedBy

/-- The Hamming code is checked by the matrix whose columns are the points. -/
theorem hammingCode_def (F : Type*) [Field F] [Finite F] (r : ℕ) :
    hammingCode F r = (Matrix.of fun i (p : HammingPoint F r) ↦ p.val i).checkedBy :=
  (rfl)

private theorem of_val_mulVec (x : HammingPoint F r → F) :
    (Matrix.of fun i (p : HammingPoint F r) ↦ p.val i) *ᵥ x = ∑ p, x p • p.val := by
  ext i
  simp [mulVec, dotProduct, mul_comm]

/-- The words of the Hamming code are the linear relations between the points. -/
@[simp]
theorem mem_hammingCode_iff {x : HammingPoint F r → F} :
    x ∈ hammingCode F r ↔ ∑ p, x p • p.val = 0 := by
  rw [hammingCode_def, mem_checkedBy_iff, of_val_mulVec]

/-- Every vector `s` of `F ^ r` is the syndrome `∑ p, e p • p` of exactly one word `e` of weight at
most `1`. -/
theorem existsUnique_hammingNorm_le_one_and_sum_smul_val_eq [DecidableEq F] (s : Fin r → F) :
    ∃! e : HammingPoint F r → F, hammingNorm e ≤ 1 ∧ ∑ p, e p • p.val = s := by
  classical
  have hsum (p : HammingPoint F r) (c : F) :
      ∑ p', (Pi.single p c : HammingPoint F r → F) p' • p'.val = c • p.val := by
    simp [Pi.single_apply, ite_smul]
  -- A word of weight at most `1` is zero or has one nonzero entry.
  have hcases {e : HammingPoint F r → F} (he : hammingNorm e ≤ 1) :
      e = 0 ∨ ∃ p c, c ≠ 0 ∧ e = Pi.single p c := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with h | h
    · exact .inl (hammingNorm_eq_zero.1 h)
    · exact .inr (hammingNorm_eq_one_iff_exists_eq_single.1 h)
  refine existsUnique_of_exists_of_unique ?_ ?_
  · rcases eq_or_ne s 0 with rfl | hs
    · exact ⟨0, by simp⟩
    · obtain ⟨c, -, p, rfl⟩ := HammingPoint.exists_smul_val_eq hs
      exact ⟨Pi.single p c, hammingNorm_single_le_one p c, hsum p c⟩
  · rintro e e' ⟨he, rfl⟩ ⟨he', h⟩
    rcases hcases he with rfl | ⟨p, c, hc, rfl⟩ <;>
      rcases hcases he' with rfl | ⟨p', c', hc', rfl⟩
    · rfl
    · simp [hsum, hc', p'.val_ne_zero] at h
    · simp [hsum, hc, p.val_ne_zero, eq_comm] at h
    · rw [hsum, hsum] at h
      obtain ⟨rfl, rfl⟩ := HammingPoint.eq_and_eq_of_smul_val_eq hc' h
      rfl

/-- The Hamming code has redundancy `r`: its dimension plus `r` is its length. -/
theorem finrank_hammingCode_add (F : Type*) [Field F] [Finite F] (r : ℕ) :
    Module.finrank F (hammingCode F r) + r = Nat.card (HammingPoint F r) := by
  classical
  have hrange : LinearMap.range
      (Matrix.of fun i (p : HammingPoint F r) ↦ p.val i).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.2 fun s ↦ by
      obtain ⟨e, ⟨-, he⟩, -⟩ := existsUnique_hammingNorm_le_one_and_sum_smul_val_eq s
      exact ⟨e, by rw [mulVecLin_apply, of_val_mulVec, he]⟩
  have h := LinearMap.finrank_range_add_finrank_ker
    (Matrix.of fun i (p : HammingPoint F r) ↦ p.val i).mulVecLin
  rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
    ← checkedBy_def, ← hammingCode_def] at h
  rw [Nat.card_eq_fintype_card, ← h, add_comm]

/-- Over a field with `q` elements, the number of words of the Hamming code of length `n` times
`q ^ r` is `q ^ n`, the number of all words. -/
theorem natCard_hammingCode_mul_pow (F : Type*) [Field F] [Finite F] (r : ℕ) :
    Nat.card (hammingCode F r) * Nat.card F ^ r = Nat.card F ^ Nat.card (HammingPoint F r) := by
  rw [Module.natCard_eq_pow_finrank (K := F), ← pow_add, finrank_hammingCode_add]

/-- For `r ≤ 1` the Hamming code is the zero code. -/
theorem hammingCode_eq_bot (hr : r ≤ 1) : hammingCode F r = ⊥ := by
  have h := finrank_hammingCode_add F r
  rw [card_hammingPoint] at h
  apply Submodule.finrank_eq_zero.1
  interval_cases r <;> simpa using h

section Distance

variable [DecidableEq F]

/-- **The Hamming code is perfect of radius `1`**: every word is within Hamming distance `1` of
exactly one codeword. -/
theorem existsUnique_mem_hammingCode_hammingDist_le_one (y : HammingPoint F r → F) :
    ∃! c, c ∈ hammingCode F r ∧ hammingDist y c ≤ 1 := by
  -- The codeword is `y - e`, where `e` is the word of weight at most `1` with the syndrome of `y`.
  refine ((Equiv.subLeft y).existsUnique_congr fun {e} ↦ ?_).1
    (existsUnique_hammingNorm_le_one_and_sum_smul_val_eq (∑ p, y p • p.val))
  simp [hammingDist_eq_hammingNorm_sub, sub_smul, sub_eq_zero, and_comm,
    eq_comm (a := ∑ p, e p • p.val)]

/-- The Hamming code is a perfect set of the Hamming association scheme for the distances `0` and
`1`. -/
theorem isPerfectSet_hammingCode (F : Type*) [Field F] [Finite F] [DecidableEq F] (r : ℕ) :
    IsPerfectSet hammingRel {i | (i : ℕ) ≤ 1}
      (hammingCode F r : Set (HammingPoint F r → F)).toFinite.toFinset :=
  isPerfectSet_hammingRel_iff.2 fun y ↦ by
    simpa only [Set.Finite.mem_toFinset, SetLike.mem_coe] using
      existsUnique_mem_hammingCode_hammingDist_le_one y

/-- Distinct words of the Hamming code are at distance at least `3`. This holds for every `r`; for
`r ≤ 1` there is only one word. -/
theorem three_le_hammingDist_of_mem_hammingCode {x y : HammingPoint F r → F}
    (hx : x ∈ hammingCode F r) (hy : y ∈ hammingCode F r) (hxy : x ≠ y) :
    3 ≤ hammingDist x y := by
  by_contra! h
  -- Words at distance at most `2` have a common word within distance `1`.
  obtain ⟨z, hxz, hzy⟩ := exists_hammingDist_le_one_and_hammingDist_le (k := 1)
    (Nat.le_of_lt_succ h)
  exact hxy ((existsUnique_mem_hammingCode_hammingDist_le_one z).unique
    ⟨hx, by rwa [hammingDist_comm]⟩ ⟨hy, hzy⟩)

/-- For `r ≥ 2` the Hamming code has minimum distance `3`. -/
theorem hammingMinDist_hammingCode (hr : 2 ≤ r) :
    Set.hammingMinDist (hammingCode F r : Set (HammingPoint F r → F)) = 3 := by
  classical
  -- For `r ≥ 2` there are two different points, hence a word `y` of weight `2`.
  have hcard : 1 < Nat.card (HammingPoint F r) := by
    rw [card_hammingPoint]
    calc 1 < ∑ i ∈ range 2, Nat.card F ^ i := by simp [sum_range_succ, Nat.card_pos]
      _ ≤ _ := sum_le_sum_of_subset (range_subset_range.2 hr)
  have := Finite.one_lt_card_iff_nontrivial.1 hcard
  obtain ⟨p, p', hp⟩ := exists_pair_ne (HammingPoint F r)
  set y : HammingPoint F r → F := Pi.single p 1 + Pi.single p' 1
  have hone (p : HammingPoint F r) : hammingNorm (Pi.single p 1 : HammingPoint F r → F) = 1 :=
    hammingNorm_eq_one_iff_exists_eq_single.2 ⟨p, 1, one_ne_zero, rfl⟩
  have hy : hammingNorm y = 2 := by
    rw [hammingNorm_add_of_disjoint, hone, hone]
    simpa [Pi.support_single_of_ne] using hp
  -- The codeword within distance `1` of `y` is nonzero and has weight at most `3`.
  obtain ⟨c, ⟨hc, hyc⟩, -⟩ := existsUnique_mem_hammingCode_hammingDist_le_one y
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [hammingDist_zero_right] at hyc
    omega
  have hc3 : hammingNorm c ≤ 3 := by
    have := hammingDist_triangle_left c 0 y
    simp only [hammingDist_zero_right] at this
    omega
  refine le_antisymm ?_ ?_
  · exact (Set.hammingMinDist_le_hammingNorm (zero_mem _) hc hc0).trans hc3
  · exact (Set.le_hammingMinDist_iff ⟨c, hc, 0, zero_mem _, hc0⟩).2 fun _ hx _ hy hxy ↦
      three_le_hammingDist_of_mem_hammingCode hx hy hxy

end Distance

end TauCeti
