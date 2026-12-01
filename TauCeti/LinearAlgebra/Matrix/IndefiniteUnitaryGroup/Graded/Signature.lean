/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Basic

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
(`TauCeti.conjTranspose_gradedFrame_mul_gradedGram_mul`); over any star ring `R` (not necessarily
commutative), it is unitary whenever `r ^ 2 = 1` (`TauCeti.conjTranspose_gradedFrame_mul_self`).
Over any `[RCLike 𝕜]` (in particular `ℝ` or `ℂ`)
with `N : ℝ` positive, permuting the columns gives congruence to `diagonal (fun i ↦ (ε i : 𝕜))`
for every sign vector `ε : X ⊕ Fin s → ℤˣ` having exactly `(s + 1) / 2` entries equal to `-1`
(`TauCeti.exists_conjTranspose_mul_gradedGram_mul_eq_diagonal_sign`).

## Main definitions and results

* `TauCeti.gradedStringSign`: the sign assignment on `Fin s`, `-1` on the first `⌊(s + 1) / 2⌋`
  indices and `1` on the rest, with `TauCeti.card_gradedStringSign_eq_neg_one`.
* `TauCeti.gradedStringFrame`, `TauCeti.gradedFrame`: explicit frames diagonalizing the string
  block and the full graded Gram matrix `TauCeti.gradedGram X s N`, with block/entry lemmas
  `TauCeti.gradedFrame_eq_fromBlocks`, `TauCeti.gradedFrame_inl_inl`, `TauCeti.gradedFrame_inl_inr`,
  `TauCeti.gradedFrame_inr_inl`, and `TauCeti.gradedFrame_inr_inr`.
* `TauCeti.conjTranspose_gradedStringFrame_mul_mul`,
  `TauCeti.conjTranspose_gradedFrame_mul_gradedGram_mul`: diagonalization of the string block and
  the graded Gram matrix over any commutative star ring with `2 * t ^ 2 = 1` and `r ^ 2 * N = 1`.
* `TauCeti.conjTranspose_gradedStringFrame_mul_self`,
  `TauCeti.conjTranspose_gradedFrame_mul_self`: unitarity of the frames over any star ring when
  `2 * t ^ 2 = 1` and `r ^ 2 = 1`.
* `TauCeti.exists_conjTranspose_mul_gradedGram_mul_eq_diagonal_sign`: over `[RCLike 𝕜]` with
  `0 < N`, `gradedGram X s (N : 𝕜)` is congruent to `diagonal (fun i ↦ (ε i : 𝕜))` for every
  sign vector `ε` with `(s + 1) / 2` entries equal to `-1`, and unitarily congruent when `N = 1`.

## References

* Adapted from `New.Seesaw.stringSign`, `New.Seesaw.stringFrame`,
  `New.Seesaw.gram_stringFrame_eq_signMatrix`, `New.Seesaw.conjTranspose_stringFrame_one_mul_self`,
  and `New.Seesaw.exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix` in
  `src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), generalized
  from `ℂ` and `N : ℕ` to arbitrary commutative star rings with `2 * t ^ 2 = 1` and `r ^ 2 * N = 1`
  for the explicit frames, and to `[RCLike 𝕜]` with `N : ℝ` (`0 < N`) for the existence theorem.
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

/-- At the middle index `b = b.rev` of an odd-length string, `gradedStringSign s b = -1`. -/
theorem gradedStringSign_eq_neg_one_of_eq_rev {s : ℕ} {b : Fin s} (hb : b = b.rev) :
    gradedStringSign s b = -1 := by
  have hlt : (b : ℕ) < (s + 1) / 2 := by grind
  simp [gradedStringSign, hlt]

/-- Paired indices `b ≠ b.rev` carry opposite signs: `σ b * σ b.rev = -1`. -/
theorem gradedStringSign_mul_rev {s : ℕ} {b : Fin s} (hb : b ≠ b.rev) :
    gradedStringSign s b * gradedStringSign s b.rev = -1 := by
  have hiff : (b.rev : ℕ) < (s + 1) / 2 ↔ ¬ (b : ℕ) < (s + 1) / 2 := by grind
  simp only [gradedStringSign, hiff]
  split_ifs <;> decide

/-- Exactly `⌊(s + 1) / 2⌋` indices of `Fin s` have `gradedStringSign s b = -1`. -/
theorem card_gradedStringSign_eq_neg_one (s : ℕ) :
    (Finset.univ.filter fun b : Fin s ↦ gradedStringSign s b = -1).card = (s + 1) / 2 := by
  have hset : (Finset.univ.filter fun b : Fin s ↦ gradedStringSign s b = -1) =
      (Finset.univ.filter fun b : Fin s ↦ (b : ℕ) < (s + 1) / 2) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, gradedStringSign]
    by_cases h : (b : ℕ) < (s + 1) / 2 <;> simp [h]
  rw [hset]
  have hle : (s + 1) / 2 ≤ s := by omega
  have hbij : (Finset.univ.filter fun b : Fin s ↦ (b : ℕ) < (s + 1) / 2).card =
      (Finset.range ((s + 1) / 2)).card :=
    Finset.card_bij (fun b _ ↦ (b : ℕ))
      (fun _ hb ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hb).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun n hn ↦ ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
  rw [hbij, Finset.card_range]

end Signs

/-! ### Explicit frames over a commutative star ring -/

section FrameDefs

variable {R : Type*} [Ring R]

/-- Explicit frame on the string `Fin s` with off-middle scaling `t` and middle scaling `r`:
column `b` is `r • e_b` when `b = b.rev`, and `(gradedStringSign s b : R) * t • e_b + t • e_{b.rev}`
when `b ≠ b.rev`. -/
def gradedStringFrame (s : ℕ) (t r : R) : Matrix (Fin s) (Fin s) R :=
  of fun a b : Fin s ↦
    if b = b.rev then (if a = b then r else 0)
    else (if a = b then (gradedStringSign s b : R) * t else 0) + if a = b.rev then t else 0

/-- Entry formula for `gradedStringFrame` at the middle column `b = b.rev`. -/
theorem gradedStringFrame_apply_of_eq_rev {s : ℕ} {t r : R} {a b : Fin s} (hb : b = b.rev) :
    gradedStringFrame s t r a b = if a = b then r else 0 := by
  dsimp only [gradedStringFrame, of_apply]
  exact ite_eq_left_of_eq_true _ _ (eq_true hb)

/-- Entry formula for `gradedStringFrame` at a non-middle column `b ≠ b.rev`. -/
theorem gradedStringFrame_apply_of_ne_rev {s : ℕ} {t r : R} {a b : Fin s} (hb : b ≠ b.rev) :
    gradedStringFrame s t r a b =
      (if a = b then (gradedStringSign s b : R) * t else 0) + if a = b.rev then t else 0 := by
  dsimp only [gradedStringFrame, of_apply]
  exact ite_eq_right_of_eq_false _ _ (eq_false hb)

/-- Explicit block-diagonal frame on `X ⊕ Fin s`: the identity on `X` and `gradedStringFrame s t r`
on the string `Fin s`. -/
def gradedFrame (X : Type*) [DecidableEq X] (s : ℕ) (t r : R) :
    Matrix (X ⊕ Fin s) (X ⊕ Fin s) R :=
  fromBlocks 1 0 0 (gradedStringFrame s t r)

/-- `gradedFrame` as a block-diagonal matrix. -/
theorem gradedFrame_eq_fromBlocks (X : Type*) [DecidableEq X] (s : ℕ) (t r : R) :
    gradedFrame X s t r = fromBlocks 1 0 0 (gradedStringFrame s t r) := by
  rfl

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

/-- **Unitarity of the string frame when `r ^ 2 = 1`.** Over any star ring `R`, if `t` and `r` are
self-adjoint with `2 * t ^ 2 = 1` and `r ^ 2 = 1`, then `gradedStringFrame s t r` is unitary
(`Fᴴ * F = 1`). -/
theorem conjTranspose_gradedStringFrame_mul_self [StarRing R] {s : ℕ} {t r : R}
    (ht_star : star t = t) (hr_star : star r = r) (ht : 2 * t ^ 2 = 1) (hr : r ^ 2 = 1) :
    (gradedStringFrame s t r)ᴴ * gradedStringFrame s t r = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hstar (i : Fin s) : (gradedStringFrame s t r)ᴴ a i = gradedStringFrame s t r i a := by
    rw [conjTranspose_apply, star_gradedStringFrame_apply ht_star hr_star]
  simp_rw [hstar]
  have hsq : ∀ u : ℤˣ, (u : R) * t * ((u : R) * t) = t ^ 2 := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sq]
  have htt : t * t = t ^ 2 := (sq t).symm
  by_cases ha : a = a.rev
  · simp only [gradedStringFrame_apply_of_eq_rev ha, ite_mul, zero_mul, Fintype.sum_ite_eq']
    by_cases hb : b = b.rev
    · have hab : a = b := Fin.ext (by grind)
      subst hab
      rw [gradedStringFrame_apply_of_eq_rev ha]
      simpa [sq] using hr
    · rw [gradedStringFrame_apply_of_ne_rev hb]
      grind [Fin.rev_rev]
  · simp only [gradedStringFrame_apply_of_ne_rev ha, add_mul, Finset.sum_add_distrib, ite_mul,
      zero_mul, Fintype.sum_ite_eq']
    by_cases hb : b = b.rev
    · rw [gradedStringFrame_apply_of_eq_rev hb, gradedStringFrame_apply_of_eq_rev hb]
      grind [Fin.rev_rev]
    · rw [gradedStringFrame_apply_of_ne_rev hb, gradedStringFrame_apply_of_ne_rev hb]
      have hcross : (gradedStringSign s b.rev : R) * t * t + t * ((gradedStringSign s b : R) * t) =
          0 := by
        have h := gradedStringSign_mul_rev hb
        rcases Int.units_eq_one_or (gradedStringSign s b) with h1 | h1 <;>
          rcases Int.units_eq_one_or (gradedStringSign s b.rev) with h2 | h2 <;>
          simp [h1, h2] at h ⊢
      have := hsq (gradedStringSign s a)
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

section AlgebraicFrame

variable {R : Type*} [CommRing R] [StarRing R]

/-- **Diagonalization of the string Gram block.** Over any commutative star ring `R`, if `t` and
`r` are self-adjoint with `2 * t ^ 2 = 1` and `r ^ 2 * N = 1`, then `gradedStringFrame s t r`
conjugates the string Gram block to `diagonal (fun b ↦ (gradedStringSign s b : R))`. -/
theorem conjTranspose_gradedStringFrame_mul_mul {s : ℕ} {t r N : R}
    (ht_star : star t = t) (hr_star : star r = r) (ht : 2 * t ^ 2 = 1) (hr : r ^ 2 * N = 1) :
    (gradedStringFrame s t r)ᴴ *
        (of fun a b : Fin s ↦ if a.rev = b then if a = b then -N else 1 else 0) *
        gradedStringFrame s t r =
      diagonal fun b : Fin s ↦ (gradedStringSign s b : R) := by
  ext a b
  have h1 : ((gradedStringFrame s t r)ᴴ *
      (of fun i j : Fin s ↦ if i.rev = j then if i = j then -N else 1 else 0) *
      gradedStringFrame s t r) a b =
      ∑ i : Fin s, gradedStringFrame s t r i a *
        ((if i = i.rev then -N else 1) * gradedStringFrame s t r i.rev b) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [conjTranspose_apply, star_gradedStringFrame_apply ht_star hr_star, Matrix.mul_apply,
      of_apply, ite_mul, zero_mul, Fintype.sum_ite_eq]
  rw [h1, diagonal_apply]
  by_cases ha : a = a.rev
  · simp only [gradedStringFrame_apply_of_eq_rev ha, ite_mul, zero_mul, Fintype.sum_ite_eq', ← ha]
    by_cases hb : b = b.rev
    · have hab : a = b := Fin.ext (by grind)
      subst hab
      rw [gradedStringFrame_apply_of_eq_rev ha, gradedStringSign_eq_neg_one_of_eq_rev ha]
      simp only [↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      calc r * (-N * r) = -(r ^ 2 * N) := by ring
        _ = -1 := by rw [hr]
    · rw [gradedStringFrame_apply_of_ne_rev hb]
      grind [Fin.rev_rev]
  · simp only [gradedStringFrame_apply_of_ne_rev ha, add_mul, Finset.sum_add_distrib, ite_mul,
      zero_mul, Fintype.sum_ite_eq', Fin.rev_rev]
    by_cases hb : b = b.rev
    · rw [gradedStringFrame_apply_of_eq_rev hb, gradedStringFrame_apply_of_eq_rev hb]
      grind [Fin.rev_rev]
    · rw [gradedStringFrame_apply_of_ne_rev hb, gradedStringFrame_apply_of_ne_rev hb]
      have hmul : (gradedStringSign s b.rev : R) * (gradedStringSign s b : R) = -1 := by
        have h := gradedStringSign_mul_rev hb
        rcases Int.units_eq_one_or (gradedStringSign s b) with h1 | h1 <;>
          rcases Int.units_eq_one_or (gradedStringSign s b.rev) with h2 | h2 <;>
          simp [h1, h2] at h ⊢
      grind [Fin.rev_rev]

/-- **Diagonalization of the graded Gram matrix.** Over any commutative star ring `R` with
self-adjoint `t`, `r` satisfying `2 * t ^ 2 = 1` and `r ^ 2 * N = 1`, `gradedFrame X s t r`
conjugates `gradedGram X s N` to `diagonal (Sum.elim 1 (fun b ↦ (gradedStringSign s b : R)))`. -/
theorem conjTranspose_gradedFrame_mul_gradedGram_mul {X : Type*} [Fintype X] [DecidableEq X]
    {s : ℕ} {t r N : R} (ht_star : star t = t) (hr_star : star r = r)
    (ht : 2 * t ^ 2 = 1) (hr : r ^ 2 * N = 1) :
    (gradedFrame X s t r)ᴴ * gradedGram X s N * gradedFrame X s t r =
      diagonal (Sum.elim (fun _ : X ↦ (1 : R)) fun b : Fin s ↦ (gradedStringSign s b : R)) := by
  have hblock : (gradedGram X s N).toBlocks₂₂ =
      of fun a b : Fin s ↦ if a.rev = b then if a = b then -N else 1 else 0 := by
    ext a b
    simp [Matrix.toBlocks₂₂]
  rw [gradedFrame_eq_fromBlocks, gradedGram_eq_fromBlocks, hblock, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_multiply]
  have hdiag : (gradedStringFrame s t r)ᴴ *
      (of fun a b : Fin s ↦ if a.rev = b then if a = b then -N else 1 else 0) *
      gradedStringFrame s t r = diagonal fun b : Fin s ↦ (gradedStringSign s b : R) :=
    conjTranspose_gradedStringFrame_mul_mul ht_star hr_star ht hr
  ext (x | a) (y | b) <;> simp [fromBlocks, hdiag, diagonal_apply, Matrix.one_apply]

end AlgebraicFrame

/-! ### Signature over `ℝ` and `ℂ` -/

section RCLikeSignature

private theorem exists_equiv_comp_eq_of_card_neg_one_eq {α β : Type*} [Fintype α] [Fintype β]
    {σ : α → ℤˣ} {ε : β → ℤˣ} (hcard : Fintype.card α = Fintype.card β)
    (hneg : (Finset.univ.filter fun a ↦ σ a = -1).card =
      (Finset.univ.filter fun b ↦ ε b = -1).card) :
    ∃ e : β ≃ α, ∀ b, σ (e b) = ε b := by
  classical
  have hfib (u : ℤˣ) : Fintype.card {b // ε b = u} = Fintype.card {a // σ a = u} := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · have h1 : Fintype.card {a // σ a = 1} = Fintype.card α - Fintype.card {a // σ a = -1} := by
        have heq : {a // σ a = 1} ≃ {a // ¬ (σ a = -1)} :=
          Equiv.subtypeEquivRight fun a ↦ by
            rcases Int.units_eq_one_or (σ a) with h | h <;> simp [h]
        rw [Fintype.card_congr heq, Fintype.card_subtype_compl]
      have h2 : Fintype.card {b // ε b = 1} = Fintype.card β - Fintype.card {b // ε b = -1} := by
        have heq : {b // ε b = 1} ≃ {b // ¬ (ε b = -1)} :=
          Equiv.subtypeEquivRight fun b ↦ by
            rcases Int.units_eq_one_or (ε b) with h | h <;> simp [h]
        rw [Fintype.card_congr heq, Fintype.card_subtype_compl]
      simp only [h1, h2, hcard, Fintype.card_subtype, hneg]
    · simpa [Fintype.card_subtype] using hneg.symm
  refine ⟨Equiv.ofFiberEquiv fun u ↦ Fintype.equivOfCardEq (hfib u), fun b ↦ ?_⟩
  exact (Fintype.equivOfCardEq (hfib (ε b)) ⟨b, rfl⟩).property

/-- **Signature of the graded Gram matrix over `ℝ` or `ℂ`.** Let `𝕜` be an `[RCLike 𝕜]` field,
`X` a finite type, `s : ℕ`, and `N : ℝ` positive. For every sign assignment `ε : X ⊕ Fin s → ℤˣ`
with exactly `(s + 1) / 2` entries equal to `-1`, there exists `y` on `X ⊕ Fin s` over `𝕜`
such that `yᴴ * gradedGram X s (N : 𝕜) * y = diagonal (fun i ↦ (ε i : 𝕜))`, and `y` is unitary
(`yᴴ * y = 1`) whenever `N = 1`. -/
theorem exists_conjTranspose_mul_gradedGram_mul_eq_diagonal_sign
    {𝕜 X : Type*} [RCLike 𝕜] [Fintype X] [DecidableEq X] {s : ℕ} {N : ℝ} (hN : 0 < N)
    {ε : X ⊕ Fin s → ℤˣ}
    (hε : (Finset.univ.filter fun i ↦ ε i = -1).card = (s + 1) / 2) :
    ∃ y : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜,
      yᴴ * gradedGram X s (N : 𝕜) * y = diagonal (fun i ↦ (ε i : 𝕜)) ∧
        (N = 1 → yᴴ * y = 1) := by
  let σ : X ⊕ Fin s → ℤˣ := Sum.elim (fun _ ↦ 1) (gradedStringSign s)
  have hσ_neg : (Finset.univ.filter fun i ↦ σ i = -1).card = (s + 1) / 2 := by
    rw [← card_gradedStringSign_eq_neg_one s]
    exact Finset.card_bij (fun i hi ↦ match i with | .inl _ => by simp [σ] at hi | .inr b => b)
      (fun i hi ↦ match i, hi with
        | .inl _, hi => by simp [σ] at hi
        | .inr _, hi => by simpa [σ] using hi)
      (fun i₁ hi₁ i₂ hi₂ h ↦ match i₁, i₂, hi₁, hi₂ with
        | .inl _, _, hi₁, _ => by simp [σ] at hi₁
        | _, .inl _, _, hi₂ => by simp [σ] at hi₂
        | .inr _, .inr _, _, _ => congrArg Sum.inr h)
      (fun b hb ↦ ⟨.inr b, by simpa [σ] using hb, rfl⟩)
  obtain ⟨e, hσe⟩ := exists_equiv_comp_eq_of_card_neg_one_eq rfl (hσ_neg.trans hε.symm)
  let t : 𝕜 := ((Real.sqrt 2)⁻¹ : ℝ)
  let r : 𝕜 := ((Real.sqrt N)⁻¹ : ℝ)
  have hsq_ofReal {x : ℝ} (hx : 0 < x) : (((Real.sqrt x)⁻¹ : ℝ) : 𝕜) ^ 2 * (x : 𝕜) = 1 := by
    have h1 : ((Real.sqrt x)⁻¹) ^ 2 * x = 1 := by
      rw [inv_pow, Real.sq_sqrt hx.le, inv_mul_cancel₀ hx.ne']
    calc (((Real.sqrt x)⁻¹ : ℝ) : 𝕜) ^ 2 * (x : 𝕜) = algebraMap ℝ 𝕜 (((Real.sqrt x)⁻¹) ^ 2 * x) :=
          by simp only [map_mul, map_pow, RCLike.algebraMap_eq_ofReal]
      _ = 1 := by rw [h1, map_one]
  have ht : 2 * t ^ 2 = 1 := by
    simpa [t, mul_comm, RCLike.ofReal_ofNat] using hsq_ofReal (by norm_num : (0 : ℝ) < 2)
  have hr : r ^ 2 * (N : 𝕜) = 1 := hsq_ofReal hN
  have hsub (M : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜) :
      ((gradedFrame X s t r).submatrix id e)ᴴ * M * (gradedFrame X s t r).submatrix id e =
        ((gradedFrame X s t r)ᴴ * M * gradedFrame X s t r).submatrix e e := by
    ext i j; simp [Matrix.mul_apply]
  refine ⟨(gradedFrame X s t r).submatrix id e, ?_, fun hN1 ↦ ?_⟩
  · rw [hsub, conjTranspose_gradedFrame_mul_gradedGram_mul (RCLike.conj_ofReal _)
      (RCLike.conj_ofReal _) ht hr]
    ext i j
    simp only [submatrix_apply, diagonal_apply, e.injective.eq_iff]
    split_ifs with hij
    · subst hij
      have hcast : (Sum.elim (fun _ : X ↦ (1 : 𝕜)) (fun b : Fin s ↦ (gradedStringSign s b : 𝕜)))
          (e i) = (σ (e i) : 𝕜) := by cases e i <;> simp [σ]
      rw [hcast, hσe]
    · rfl
  · rw [← Matrix.mul_one ((gradedFrame X s t r).submatrix id e)ᴴ, hsub, Matrix.mul_one,
      conjTranspose_gradedFrame_mul_self (RCLike.conj_ofReal _) (RCLike.conj_ofReal _) ht
        (by simp [hN1])]
    ext i j; simp [Matrix.one_apply, e.injective.eq_iff]

end RCLikeSignature

end TauCeti
