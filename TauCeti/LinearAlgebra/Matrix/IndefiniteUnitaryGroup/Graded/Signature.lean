/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Basic
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Data.Fin.Rev
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Signature and diagonalization of the graded Gram matrix

On `X ⊕ Fin s`, the graded Gram matrix `TauCeti.gradedGram X s N` is the identity on `X` and pairs
string basis vectors `e_a` and `e_{s - 1 - a}` to `1`, except that the middle vector `e_a` of an
odd-length string (`a = a.rev`) has norm `-N`. This file constructs an explicit frame diagonalizing
the graded Gram matrix and determines its signature: `⌊(s + 1) / 2⌋` negative signs and
`|X| + ⌊s / 2⌋` positive signs.

In any commutative star ring `R` with self-adjoint elements `t` and `r` satisfying `2 * t ^ 2 = 1`
and `r ^ 2 * N = 1`, the frame `TauCeti.gradedFrame X s t r` conjugates `gradedGram X s N` to the
diagonal sign matrix `diagonal (Sum.elim 1 (gradedStringSign s))`
(`TauCeti.conjTranspose_gradedFrame_mul_gradedGram_mul`). The normalization identities also give
invertibility without any star assumptions (`TauCeti.isUnit_gradedFrame`). Over any star ring `R`
(not necessarily commutative), the frame is unitary whenever `r ^ 2 = 1`
(`TauCeti.conjTranspose_gradedFrame_mul_self`).
Over any `[RCLike 𝕜]` (in particular `ℝ` or `ℂ`)
with `N : ℝ` positive, permuting the columns gives congruence to `diagonal (fun i ↦ (ε i : 𝕜))`
for every sign vector `ε : X ⊕ Fin s → ℤˣ` having exactly `(s + 1) / 2` entries equal to `-1`
(`TauCeti.exists_conjTranspose_mul_gradedGram_mul_eq_diagonal_sign`).

## Main definitions and results

* `TauCeti.gradedStringSign`: the sign assignment on `Fin s`, `-1` on the first `⌊(s + 1) / 2⌋`
  indices and `1` on the rest, with `TauCeti.gradedStringSign_eq_neg_one_iff`,
  `TauCeti.gradedStringSign_eq_one_iff`, `TauCeti.gradedStringSign_eq_neg_one_of_eq_rev`,
  `TauCeti.gradedStringSign_mul_rev`, `TauCeti.gradedStringSign_rev_eq_neg`,
  `TauCeti.card_filter_gradedStringSign_eq_neg_one` and, with `+1` on a definite block,
  `TauCeti.card_filter_sumElim_gradedStringSign_eq_neg_one`.
* `TauCeti.gradedStringFrame`, `TauCeti.gradedFrame`: explicit frames diagonalizing the string
  block and the full graded Gram matrix `TauCeti.gradedGram X s N`, with block/entry lemmas
  `TauCeti.gradedFrame_eq_fromBlocks`, `TauCeti.gradedFrame_inl_inl`, `TauCeti.gradedFrame_inl_inr`,
  `TauCeti.gradedFrame_inr_inl`, and `TauCeti.gradedFrame_inr_inr`.
* `TauCeti.conjTranspose_gradedStringFrame_mul_gradedStringGram_mul`,
  `TauCeti.conjTranspose_gradedFrame_mul_gradedGram_mul`: diagonalization of the string block and
  the graded Gram matrix over any commutative star ring with `2 * t ^ 2 = 1` and `r ^ 2 * N = 1`.
* `TauCeti.conjTranspose_gradedStringFrame_mul_self`,
  `TauCeti.conjTranspose_gradedFrame_mul_self`: unitarity of the frames over any star ring when
  `2 * t ^ 2 = 1` and `r ^ 2 = 1`.
* `TauCeti.exists_perm_conjTranspose_submatrix_gradedFrame_mul_gradedGram_mul`: over any
  commutative star ring, an invertible column permutation of the frame conjugates the graded Gram
  matrix to the diagonal matrix of any sign vector with `(s + 1) / 2` entries equal to `-1`.
* `TauCeti.exists_conjTranspose_mul_gradedGram_mul_eq_diagonal_sign`: over `[RCLike 𝕜]` with
  `0 < N`, an invertible frame carries `gradedGram X s (N : 𝕜)` to `diagonal (fun i ↦ (ε i : 𝕜))`
  for every sign vector `ε` with `(s + 1) / 2` entries equal to `-1`; it is unitary when `N = 1`.

## References

* Adapted from `New.Seesaw.stringSign`, `New.Seesaw.stringFrame`,
  `New.Seesaw.gram_stringFrame_eq_signMatrix`, `New.Seesaw.conjTranspose_stringFrame_one_mul_self`,
  and `New.Seesaw.exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix` in
  `src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), generalized
  from `ℂ` and `N : ℕ` to arbitrary star rings (with `2 * t ^ 2 = 1` and `r ^ 2 = 1`) for the
  explicit frames and unitarity, to commutative star rings (with `2 * t ^ 2 = 1` and
  `r ^ 2 * N = 1`) for Gram diagonalization, and to `[RCLike 𝕜]` with `N : ℝ` (`0 < N`) for the
  existence theorem.
-/

public section

open Matrix

namespace TauCeti

/-! ### String signs -/

section Signs

/-- The canonical sign assignment on a string of length `s`: `-1` at the first `⌊(s + 1) / 2⌋`
indices and `1` at the remaining indices. -/
def gradedStringSign (s : ℕ) (b : Fin s) : ℤˣ :=
  if (b : ℕ) < (s + 1) / 2 then -1 else 1

/-- Unfolding lemma for `gradedStringSign`. -/
theorem gradedStringSign_def (s : ℕ) (b : Fin s) :
    gradedStringSign s b = if (b : ℕ) < (s + 1) / 2 then -1 else 1 := by
  simp [gradedStringSign]

/-- `gradedStringSign s b = -1` if and only if `(b : ℕ) < (s + 1) / 2`. -/
@[simp]
theorem gradedStringSign_eq_neg_one_iff {s : ℕ} {b : Fin s} :
    gradedStringSign s b = -1 ↔ (b : ℕ) < (s + 1) / 2 := by
  unfold gradedStringSign
  split_ifs with h <;> simp [h]

/-- `gradedStringSign s b = 1` if and only if `(s + 1) / 2 ≤ (b : ℕ)`. -/
@[simp]
theorem gradedStringSign_eq_one_iff {s : ℕ} {b : Fin s} :
    gradedStringSign s b = 1 ↔ (s + 1) / 2 ≤ (b : ℕ) := by
  unfold gradedStringSign
  split_ifs with h <;> simp [h, not_lt.mp]

/-- At the middle index `b = b.rev` of an odd-length string, `gradedStringSign s b = -1`. -/
theorem gradedStringSign_eq_neg_one_of_eq_rev {s : ℕ} {b : Fin s} (hb : b = b.rev) :
    gradedStringSign s b = -1 :=
  gradedStringSign_eq_neg_one_iff.mpr (b.le_rev_iff_val_lt.mp hb.le)

/-- Paired indices `b ≠ b.rev` carry opposite signs: `σ b * σ b.rev = -1`. -/
theorem gradedStringSign_mul_rev {s : ℕ} {b : Fin s} (hb : b ≠ b.rev) :
    gradedStringSign s b * gradedStringSign s b.rev = -1 := by
  have hiff : (b.rev : ℕ) < (s + 1) / 2 ↔ ¬ (b : ℕ) < (s + 1) / 2 := by grind
  simp only [gradedStringSign, hiff]
  split_ifs <;> decide

/-- Paired indices `b ≠ b.rev` satisfy `gradedStringSign s b.rev = -gradedStringSign s b`. -/
theorem gradedStringSign_rev_eq_neg {s : ℕ} {b : Fin s} (hb : b ≠ b.rev) :
    gradedStringSign s b.rev = -gradedStringSign s b := by
  have h := gradedStringSign_mul_rev hb
  rcases Int.units_eq_one_or (gradedStringSign s b) with h1 | h1 <;>
    rcases Int.units_eq_one_or (gradedStringSign s b.rev) with h2 | h2 <;>
    simp [h1, h2] at h ⊢

/-- Exactly `⌊(s + 1) / 2⌋` indices of `Fin s` have `gradedStringSign s b = -1`. -/
theorem card_filter_gradedStringSign_eq_neg_one (s : ℕ) :
    (Finset.univ.filter fun b : Fin s ↦ gradedStringSign s b = -1).card = (s + 1) / 2 := by
  have hset : (Finset.univ.filter fun b : Fin s ↦ gradedStringSign s b = -1) =
      (Finset.univ.filter fun b : Fin s ↦ (b : ℕ) < (s + 1) / 2) := by
    ext b
    simp
  rw [hset, Fin.card_filter_val_lt]
  omega

/-- On a definite block `X` followed by a string of length `s`, the signs `+1` on `X` and
`gradedStringSign s` on the string take the value `-1` exactly `⌊(s + 1) / 2⌋` times. -/
theorem card_filter_sumElim_gradedStringSign_eq_neg_one (X : Type*) [Fintype X] (s : ℕ) :
    (Finset.univ.filter fun i : X ⊕ Fin s ↦
      Sum.elim (1 : X → ℤˣ) (gradedStringSign s) i = -1).card = (s + 1) / 2 := by
  rw [← card_filter_gradedStringSign_eq_neg_one s, Finset.card_filter, Finset.card_filter,
    Fintype.sum_sum_type]
  simp

end Signs

/-! ### Explicit frames and unitarity over a ring -/

section FrameDefs

variable {R : Type*} [Ring R]

/-- Explicit frame on the string `Fin s` with off-middle scaling `t` and middle scaling `r`:
column `b` is `r • e_b` when `b = b.rev`, and `(gradedStringSign s b : R) * t • e_b + t • e_{b.rev}`
when `b ≠ b.rev`. -/
def gradedStringFrame (s : ℕ) (t r : R) : Matrix (Fin s) (Fin s) R :=
  of fun a b : Fin s ↦
    if b = b.rev then (if a = b then r else 0)
    else (if a = b then (gradedStringSign s b : R) * t else 0) + if a = b.rev then t else 0

-- Oriented as `b.rev = b` so `@[simp]` passes `simpNF` (`b = b.rev` loops under `simp`).
/-- Entry formula for `gradedStringFrame` at the middle column `b.rev = b`. -/
@[simp]
theorem gradedStringFrame_apply_of_eq_rev {s : ℕ} {t r : R} {a b : Fin s} (hb : b.rev = b) :
    gradedStringFrame s t r a b = if a = b then r else 0 := by
  simp only [gradedStringFrame, of_apply, eq_true hb.symm, ↓reduceIte]

/-- Entry formula for `gradedStringFrame` at a non-middle column `b ≠ b.rev`. -/
@[simp]
theorem gradedStringFrame_apply_of_ne_rev {s : ℕ} {t r : R} {a b : Fin s} (hb : b ≠ b.rev) :
    gradedStringFrame s t r a b =
      (if a = b then (gradedStringSign s b : R) * t else 0) + if a = b.rev then t else 0 := by
  simp only [gradedStringFrame, of_apply, eq_false hb, ↓reduceIte]

/-- Contracting a column of `gradedStringFrame s t r` against a vector `v : Fin s → R`. -/
theorem sum_gradedStringFrame_mul {s : ℕ} (t r : R) (a : Fin s) (v : Fin s → R) :
    ∑ i : Fin s, gradedStringFrame s t r i a * v i =
      if a = a.rev then r * v a
      else (gradedStringSign s a : R) * t * v a + t * v a.rev := by
  split_ifs with ha
  · simp [gradedStringFrame_apply_of_eq_rev ha.symm]
  · simp [gradedStringFrame_apply_of_ne_rev ha, add_mul, Finset.sum_add_distrib]

/-- Explicit block-diagonal frame on `X ⊕ Fin s`: the identity on `X` and `gradedStringFrame s t r`
on the string `Fin s`. -/
def gradedFrame (X : Type*) [DecidableEq X] (s : ℕ) (t r : R) :
    Matrix (X ⊕ Fin s) (X ⊕ Fin s) R :=
  fromBlocks 1 0 0 (gradedStringFrame s t r)

/-- `gradedFrame` as a block-diagonal matrix. -/
theorem gradedFrame_eq_fromBlocks (X : Type*) [DecidableEq X] (s : ℕ) (t r : R) :
    gradedFrame X s t r = fromBlocks 1 0 0 (gradedStringFrame s t r) := by
  rw [gradedFrame]

/-- The `(inl x, inl y)` entry of `gradedFrame` is the Kronecker delta. -/
@[simp]
theorem gradedFrame_inl_inl {X : Type*} [DecidableEq X] (s : ℕ) (t r : R) (x y : X) :
    gradedFrame X s t r (.inl x) (.inl y) = if x = y then 1 else 0 := by
  simp [gradedFrame_eq_fromBlocks, Matrix.one_apply]

/-- The `(inl x, inr b)` entry of `gradedFrame` is `0`. -/
@[simp]
theorem gradedFrame_inl_inr {X : Type*} [DecidableEq X] (s : ℕ) (t r : R) (x : X) (b : Fin s) :
    gradedFrame X s t r (.inl x) (.inr b) = 0 := by
  simp [gradedFrame_eq_fromBlocks]

/-- The `(inr a, inl y)` entry of `gradedFrame` is `0`. -/
@[simp]
theorem gradedFrame_inr_inl {X : Type*} [DecidableEq X] (s : ℕ) (t r : R) (a : Fin s) (y : X) :
    gradedFrame X s t r (.inr a) (.inl y) = 0 := by
  simp [gradedFrame_eq_fromBlocks]

/-- The `(inr a, inr b)` entry of `gradedFrame` is the `(a, b)` entry of `gradedStringFrame`. -/
@[simp]
theorem gradedFrame_inr_inr {X : Type*} [DecidableEq X] (s : ℕ) (t r : R) (a b : Fin s) :
    gradedFrame X s t r (.inr a) (.inr b) = gradedStringFrame s t r a b := by
  simp [gradedFrame_eq_fromBlocks]

/-- When `t` and `r` are self-adjoint, every entry of `gradedStringFrame s t r` is self-adjoint. -/
theorem star_gradedStringFrame_apply [StarRing R] {s : ℕ} {t r : R} (ht : star t = t)
    (hr : star r = r) (a b : Fin s) :
    star (gradedStringFrame s t r a b) = gradedStringFrame s t r a b := by
  simp only [gradedStringFrame, of_apply]
  rcases Int.units_eq_one_or (gradedStringSign s b) with h | h <;>
    split_ifs <;> simp [h, ht, hr]

/-- When `t` and `r` are self-adjoint, `(gradedStringFrame s t r)ᴴ = (gradedStringFrame s t r)ᵀ`. -/
theorem conjTranspose_gradedStringFrame [StarRing R] {s : ℕ} {t r : R}
    (ht : star t = t) (hr : star r = r) :
    (gradedStringFrame s t r)ᴴ = (gradedStringFrame s t r)ᵀ := by
  ext a b
  exact star_gradedStringFrame_apply ht hr b a

/-- **Unitarity of the string frame when `r ^ 2 = 1`.** Over any star ring `R`, if `t` and `r` are
self-adjoint with `2 * t ^ 2 = 1` and `r ^ 2 = 1`, then `gradedStringFrame s t r` is unitary
(`Fᴴ * F = 1`). -/
theorem conjTranspose_gradedStringFrame_mul_self [StarRing R] {s : ℕ} {t r : R}
    (ht_star : star t = t) (hr_star : star r = r) (ht : 2 * t ^ 2 = 1) (hr : r ^ 2 = 1) :
    (gradedStringFrame s t r)ᴴ * gradedStringFrame s t r = 1 := by
  rw [conjTranspose_gradedStringFrame ht_star hr_star]
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [transpose_apply, sum_gradedStringFrame_mul]
  have htt : t * t = t ^ 2 := (sq t).symm
  have hsq : (gradedStringSign s a : R) * t * ((gradedStringSign s a : R) * t) = t ^ 2 := by
    rw [Int.cast_units_mul_mul_cast, sq]
  by_cases ha : a = a.rev
  · simp only [eq_true ha, ↓reduceIte]
    by_cases hb : b = b.rev
    · obtain rfl := Fin.eq_of_eq_rev_of_eq_rev ha hb
      rw [gradedStringFrame_apply_of_eq_rev ha.symm]
      simpa [sq] using hr
    · rw [gradedStringFrame_apply_of_ne_rev hb]
      grind [Fin.rev_rev]
  · simp only [eq_false ha, ↓reduceIte]
    by_cases hb : b = b.rev
    · rw [gradedStringFrame_apply_of_eq_rev hb.symm, gradedStringFrame_apply_of_eq_rev hb.symm]
      grind [Fin.rev_rev]
    · rw [gradedStringFrame_apply_of_ne_rev hb, gradedStringFrame_apply_of_ne_rev hb]
      have hcross : (gradedStringSign s b.rev : R) * t * t + t * ((gradedStringSign s b : R) * t) =
          0 := by
        rw [gradedStringSign_rev_eq_neg hb]
        push_cast
        rw [← mul_assoc, (Int.cast_commute _ t).symm.eq]
        simp
      have h2t : t ^ 2 + t ^ 2 = 1 := by simpa [two_mul] using ht
      grind [Fin.rev_rev]

/-- **Unitarity of the graded frame when `r ^ 2 = 1`.** -/
theorem conjTranspose_gradedFrame_mul_self [StarRing R] {X : Type*} [Fintype X] [DecidableEq X]
    {s : ℕ} {t r : R} (ht_star : star t = t) (hr_star : star r = r)
    (ht : 2 * t ^ 2 = 1) (hr : r ^ 2 = 1) :
    (gradedFrame X s t r)ᴴ * gradedFrame X s t r = 1 := by
  rw [gradedFrame_eq_fromBlocks, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp [conjTranspose_gradedStringFrame_mul_self ht_star hr_star ht hr]

end FrameDefs

/-! ### Diagonalization over a commutative star ring -/

section AlgebraicFrame

variable {R : Type*} [CommRing R] [StarRing R]

/-- **Diagonalization of the string Gram block.** Over any commutative star ring `R`, if `t` and
`r` are self-adjoint with `2 * t ^ 2 = 1` and `r ^ 2 * N = 1`, then `gradedStringFrame s t r`
conjugates `gradedStringGram s N` to `diagonal (fun b ↦ (gradedStringSign s b : R))`. -/
theorem conjTranspose_gradedStringFrame_mul_gradedStringGram_mul {s : ℕ} {t r N : R}
    (ht_star : star t = t) (hr_star : star r = r) (ht : 2 * t ^ 2 = 1) (hr : r ^ 2 * N = 1) :
    (gradedStringFrame s t r)ᴴ * gradedStringGram s N * gradedStringFrame s t r =
      diagonal fun b : Fin s ↦ (gradedStringSign s b : R) := by
  rw [conjTranspose_gradedStringFrame ht_star hr_star]
  ext a b
  have h1 : ((gradedStringFrame s t r)ᵀ * gradedStringGram s N *
      gradedStringFrame s t r) a b =
      ∑ i : Fin s, gradedStringFrame s t r i a *
        ((if i = i.rev then -N else 1) * gradedStringFrame s t r i.rev b) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [transpose_apply, Matrix.mul_apply, gradedStringGram_apply, ite_mul, zero_mul,
      Fintype.sum_ite_eq]
  rw [h1, sum_gradedStringFrame_mul, diagonal_apply]
  by_cases ha : a = a.rev
  · simp only [eq_true ha, ↓reduceIte]
    by_cases hb : b = b.rev
    · obtain rfl := Fin.eq_of_eq_rev_of_eq_rev ha hb
      rw [← ha, gradedStringFrame_apply_of_eq_rev ha.symm, gradedStringSign_eq_neg_one_of_eq_rev ha]
      simp only [↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      calc r * (-N * r) = -(r ^ 2 * N) := by ring
        _ = -1 := by rw [hr]
    · rw [← ha, gradedStringFrame_apply_of_ne_rev hb]
      grind [Fin.rev_rev]
  · simp only [eq_false ha, ↓reduceIte, Fin.rev_rev]
    by_cases hb : b = b.rev
    · rw [gradedStringFrame_apply_of_eq_rev hb.symm, gradedStringFrame_apply_of_eq_rev hb.symm]
      grind [Fin.rev_rev]
    · rw [gradedStringFrame_apply_of_ne_rev hb, gradedStringFrame_apply_of_ne_rev hb]
      have hmul : (gradedStringSign s b.rev : R) * (gradedStringSign s b : R) = -1 := by
        rw [gradedStringSign_rev_eq_neg hb]
        simp [Int.cast_units_mul_self]
      grind [Fin.rev_rev]

/-- **Diagonalization of the graded Gram matrix.** Over any commutative star ring `R` with
self-adjoint `t`, `r` satisfying `2 * t ^ 2 = 1` and `r ^ 2 * N = 1`, `gradedFrame X s t r`
conjugates `gradedGram X s N` to `diagonal (Sum.elim 1 (fun b ↦ (gradedStringSign s b : R)))`. -/
theorem conjTranspose_gradedFrame_mul_gradedGram_mul {X : Type*} [Fintype X] [DecidableEq X]
    {s : ℕ} {t r N : R} (ht_star : star t = t) (hr_star : star r = r)
    (ht : 2 * t ^ 2 = 1) (hr : r ^ 2 * N = 1) :
    (gradedFrame X s t r)ᴴ * gradedGram X s N * gradedFrame X s t r =
      diagonal (Sum.elim (fun _ : X ↦ (1 : R)) fun b : Fin s ↦ (gradedStringSign s b : R)) := by
  rw [gradedFrame_eq_fromBlocks, gradedGram_eq_fromBlocks, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_multiply]
  ext (x | a) (y | b) <;>
    simp [fromBlocks,
      conjTranspose_gradedStringFrame_mul_gradedStringGram_mul ht_star hr_star ht hr,
      diagonal_apply, Matrix.one_apply]

omit [StarRing R] in
/-- The graded frame is invertible when `2 * t ^ 2 = 1` and `r ^ 2 * N = 1`. -/
theorem isUnit_gradedFrame {X : Type*} [Fintype X] [DecidableEq X]
    {s : ℕ} {t r N : R} (ht : 2 * t ^ 2 = 1) (hr : r ^ 2 * N = 1) :
    IsUnit (gradedFrame X s t r) := by
  let : StarRing R := starRingOfComm
  apply isUnit_of_mul_isUnit_right (x := (gradedFrame X s t r)ᴴ * gradedGram X s N)
  rw [conjTranspose_gradedFrame_mul_gradedGram_mul rfl rfl ht hr,
    Matrix.isUnit_diagonal, Pi.isUnit_iff]
  rintro (_ | b)
  · exact isUnit_one
  · exact (gradedStringSign s b).isUnit.map (Int.castRingHom R)

/-- **Graded frames for every sign vector.** Over a commutative star ring `R` with self-adjoint
`t`, `r` satisfying `2 * t ^ 2 = 1` and `r ^ 2 * N = 1`, let `ε : X ⊕ Fin s → ℤˣ` have exactly
`(s + 1) / 2` entries `-1`. Then permuting the columns of `gradedFrame X s t r` by some `e` gives
an invertible matrix conjugating `gradedGram X s N` to `diagonal (fun i ↦ (ε i : R))`. -/
theorem exists_perm_conjTranspose_submatrix_gradedFrame_mul_gradedGram_mul {X : Type*}
    [Fintype X] [DecidableEq X] {s : ℕ} {t r N : R} (ht_star : star t = t)
    (hr_star : star r = r) (ht : 2 * t ^ 2 = 1) (hr : r ^ 2 * N = 1) {ε : X ⊕ Fin s → ℤˣ}
    (hε : (Finset.univ.filter fun i ↦ ε i = -1).card = (s + 1) / 2) :
    ∃ e : Equiv.Perm (X ⊕ Fin s), IsUnit ((gradedFrame X s t r).submatrix id e) ∧
      ((gradedFrame X s t r).submatrix id e)ᴴ * gradedGram X s N *
          (gradedFrame X s t r).submatrix id e = diagonal (fun i ↦ (ε i : R)) := by
  -- The explicit frame gives the canonical signs `σ`; a permutation `e` rearranges them into `ε`.
  let σ : X ⊕ Fin s → ℤˣ := Sum.elim (fun _ ↦ 1) (gradedStringSign s)
  have hσ_neg : (Finset.univ.filter fun i ↦ σ i = -1).card = (s + 1) / 2 :=
    card_filter_sumElim_gradedStringSign_eq_neg_one X s
  obtain ⟨e, he⟩ := Function.exists_perm_of_card_filter_eq_neg_one (hε.trans hσ_neg.symm)
  refine ⟨e, (isUnit_submatrix_equiv (Equiv.refl _) e).2 (isUnit_gradedFrame ht hr), ?_⟩
  rw [conjTranspose_submatrix_id_mul_mul_submatrix_id,
    conjTranspose_gradedFrame_mul_gradedGram_mul ht_star hr_star ht hr, submatrix_diagonal_equiv]
  congr 1
  funext i
  rw [Function.comp_apply, ← congrFun he i, Function.comp_apply]
  cases e i <;> simp [σ]

end AlgebraicFrame

/-! ### Signature over `ℝ` and `ℂ` -/

section RCLikeSignature

/-- **Signature of the graded Gram matrix over `ℝ` or `ℂ`.** Let `𝕜` be an `[RCLike 𝕜]` field,
`X` a finite type, `s : ℕ`, and `N : ℝ` positive. For every sign assignment `ε : X ⊕ Fin s → ℤˣ`
with exactly `(s + 1) / 2` entries equal to `-1`, there exists an invertible matrix `y` on
`X ⊕ Fin s` over `𝕜` such that `yᴴ * gradedGram X s (N : 𝕜) * y = diagonal (fun i ↦ (ε i : 𝕜))`,
and `y` is unitary (`yᴴ * y = 1`) whenever `N = 1`. -/
theorem exists_conjTranspose_mul_gradedGram_mul_eq_diagonal_sign
    {𝕜 X : Type*} [RCLike 𝕜] [Fintype X] [DecidableEq X] {s : ℕ} {N : ℝ} (hN : 0 < N)
    {ε : X ⊕ Fin s → ℤˣ}
    (hε : (Finset.univ.filter fun i ↦ ε i = -1).card = (s + 1) / 2) :
    ∃ y : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜, IsUnit y ∧
      yᴴ * gradedGram X s (N : 𝕜) * y = diagonal (fun i ↦ (ε i : 𝕜)) ∧
        (N = 1 → yᴴ * y = 1) := by
  let t : 𝕜 := ((Real.sqrt 2)⁻¹ : ℝ)
  let r : 𝕜 := ((Real.sqrt N)⁻¹ : ℝ)
  have hsq_ofReal {x : ℝ} (hx : 0 < x) : (((Real.sqrt x)⁻¹ : ℝ) : 𝕜) ^ 2 * (x : 𝕜) = 1 := by
    simpa only [RCLike.algebraMap_eq_ofReal] using Real.map_inv_sqrt_sq_mul (algebraMap ℝ 𝕜) hx
  have ht : 2 * t ^ 2 = 1 := by
    have h := hsq_ofReal (by norm_num : (0 : ℝ) < 2)
    rw [RCLike.ofReal_ofNat, mul_comm] at h
    exact h
  have hr : r ^ 2 * (N : 𝕜) = 1 := hsq_ofReal hN
  obtain ⟨e, he_unit, he⟩ := exists_perm_conjTranspose_submatrix_gradedFrame_mul_gradedGram_mul
    (RCLike.conj_ofReal _) (RCLike.conj_ofReal _) ht hr hε
  refine ⟨(gradedFrame X s t r).submatrix id e, he_unit, he, fun hN1 ↦ ?_⟩
  rw [← mul_one ((gradedFrame X s t r).submatrix id e)ᴴ,
    conjTranspose_submatrix_id_mul_mul_submatrix_id, mul_one,
    conjTranspose_gradedFrame_mul_self (RCLike.conj_ofReal _) (RCLike.conj_ofReal _) ht
      (by simp [hN1]), submatrix_one_equiv]

end RCLikeSignature

end TauCeti
