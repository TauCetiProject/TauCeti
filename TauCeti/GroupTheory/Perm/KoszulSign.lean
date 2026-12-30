/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.IntUnitsPower
public import TauCeti.GroupTheory.Perm.Fin
public import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.Algebra.BigOperators.Finset.Pairs

/-!
# The Koszul sign of a permutation of graded letters

Let `d : Fin n → ι` assign a degree to each of `n` letters, where the degrees live in a
Koszul-signed degree semiring `ι` (`[CommSemiring ι] [Module ι (Additive ℤˣ)]`, for instance `ℤ`,
`ℕ` or `ZMod 2`). Listing the letters in the order `σ 0, σ 1, …` of a permutation `σ`, every pair
of positions `i < j` whose letters appear in the opposite order, `σ j < σ i`, has to be exchanged
once to restore the natural order. Under the Koszul rule `x y = (-1) ^ (|x| |y|) y x` each such
exchange costs the sign `(-1) ^ (d (σ i) * d (σ j))`. The **Koszul sign** `σ.koszulSign d` is the
product of these signs over the inversions of `σ`. It is the sign by which a product of
homogeneous elements of a supercommutative algebra changes when its factors are permuted; see
`TauCeti.list_prod_ofFn_comp_perm_of_mul_eq_uzpow_smul_mul`.

## Main definitions

* `Equiv.Perm.koszulSign σ d`: the product of the signs `(-1) ^ (d (σ i) * d (σ j))` over the
  inversions `(i, j)` of `σ`.
* `Equiv.Perm.reindexKoszulSign σ d`: for a permutation of an arbitrary finite linear order, the
  sign of moving the factor in each slot `i`, of degree `d i`, to the slot `σ i`: the product of
  the signs `(-1) ^ (d i * d j)` over the inversions `(i, j)` of `σ`.

## Main results

* `Equiv.Perm.koszulSign_eq_prod_prod_Ioi`: the Koszul sign as a product over the increasing pairs
  of positions, in the form of `Equiv.Perm.sign_eq_prod_prod_Ioi`.
* `Equiv.Perm.koszulSign_consFin`: listing the letter `j` in front of the other letters, which are
  listed in the order of `π`, multiplies the Koszul sign of `π` by the signs of moving `j` past
  the letters `i < j`.
* `Equiv.Perm.koszulSign_swap_castSucc_succ`: exchanging two adjacent letters costs the sign of
  exchanging them once.
* `Equiv.Perm.koszulSign_mul`: the cocycle law
  `(σ * τ).koszulSign d = σ.koszulSign d * τ.koszulSign (d ∘ σ)`, which makes the signed
  permutation action on words of graded letters an action; `Equiv.Perm.koszulSign_inv` follows.
* `Equiv.Perm.koszulSign_eq_sign`: when every letter is odd, the Koszul sign is the sign of the
  permutation.
* `Equiv.Perm.koszulSign_eq_one`: when every letter is even, the Koszul sign is trivial.
* `Equiv.Perm.koszulSign_intCast`: the Koszul sign of integer degrees is the Koszul sign of their
  images in any Koszul-signed degree ring, such as their parities in `ZMod 2`.
* `Equiv.Perm.koszulSign_eq_sign_blockPerm`: for degrees in `ℕ`, the Koszul sign is the sign of
  the permutation `Equiv.Perm.blockPerm σ d` reordering consecutive blocks of sizes `d i`, so a
  letter of degree `k` behaves like a block of `k` odd letters.
* `Equiv.Perm.reindexKoszulSign_eq_prod_prod_Ioi`: the reindexing sign as a product over the
  increasing pairs of slots.
* `Equiv.Perm.reindexKoszulSign_mul`: the cocycle law of the reindexing sign, which makes the
  Koszul-signed permutation of tensor factors an action.
* `Equiv.Perm.reindexKoszulSign_update_add_one_mul`: raising the degree of one factor by one
  changes the reindexing sign by the signs of the factors it is moved past; this is what makes
  the signed permutation of tensor factors commute with the Koszul-signed tensor differential.
* `Equiv.Perm.reindexKoszulSign_const`: for factors of the same degree `s`, the reindexing sign of
  `σ` is `sign σ ^ s`.
* `Equiv.Perm.reindexKoszulSign_eq_koszulSign`: on `Fin n`, the reindexing sign is the Koszul sign
  of the letters relabelled along `σ`. The product form, the cocycle law, the triviality on even
  letters and the independence of the degree ring are proved for the reindexing sign and carried
  over to the Koszul sign by this comparison.

## References

* J. Pardon, *Contact homology and virtual fundamental cycles*, equation (1.1), for the Koszul
  commutation rule in free supercommutative algebras.
-/

public section

open Finset

namespace Equiv.Perm

variable {ι : Type*} [CommSemiring ι] [Module ι (Additive ℤˣ)] {n : ℕ}

/-- The Koszul sign of listing letters of degrees `d` in the order of `σ`: the product, over the
inversions `(i, j)` of `σ` (positions `i < j` with `σ j < σ i`), of the signs
`(-1) ^ (d (σ i) * d (σ j))` of exchanging the two letters. -/
def koszulSign (σ : Perm (Fin n)) (d : Fin n → ι) : ℤˣ :=
  ∏ p ∈ univ.inversions σ, (-1) ^ (d (σ p.1) * d (σ p.2))

theorem koszulSign_def (σ : Perm (Fin n)) (d : Fin n → ι) :
    σ.koszulSign d = ∏ p ∈ univ.inversions σ, (-1) ^ (d (σ p.1) * d (σ p.2)) := (rfl)

@[simp]
theorem koszulSign_one (d : Fin n → ι) : koszulSign 1 d = 1 := by
  simp [koszulSign_def]

section Reindex

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- The Koszul sign of moving tensor factors along a permutation `σ` of a finite linear order of
slots: the factor in the slot `i` has degree `d i` and moves to the slot `σ i`. Every pair of
slots `i < j` with `σ j < σ i` exchanges its two factors once, at the cost of the sign
`(-1) ^ (d i * d j)`. Unlike `Equiv.Perm.koszulSign`, which is stated for `Fin n` and indexes the
degrees by the letters listed in the order of `σ`, the degrees here are indexed by the slots the
factors start in (`Equiv.Perm.reindexKoszulSign_eq_koszulSign`). -/
def reindexKoszulSign (σ : Perm α) (d : α → ι) : ℤˣ :=
  ∏ p ∈ univ.inversions σ, (-1) ^ (d p.1 * d p.2)

theorem reindexKoszulSign_def (σ : Perm α) (d : α → ι) :
    σ.reindexKoszulSign d = ∏ p ∈ univ.inversions σ, (-1) ^ (d p.1 * d p.2) := (rfl)

/-- The reindexing sign as a double product over all pairs of slots. -/
theorem reindexKoszulSign_eq_prod_prod (σ : Perm α) (d : α → ι) :
    σ.reindexKoszulSign d =
      ∏ i, ∏ j, if i < j ∧ σ j < σ i then (-1) ^ (d i * d j) else 1 :=
  prod_univ_inversions σ fun a b ↦ (-1) ^ (d a * d b)

@[simp]
theorem reindexKoszulSign_one (d : α → ι) : reindexKoszulSign (1 : Perm α) d = 1 := by
  rw [reindexKoszulSign_eq_prod_prod]
  exact prod_eq_one fun i _ ↦ prod_eq_one fun j _ ↦
    ite_eq_right_iff.2 fun h ↦ (lt_asymm h.1 (by simpa using h.2)).elim

/-- The reindexing sign as a product over the increasing pairs of slots. -/
theorem reindexKoszulSign_eq_prod_prod_Ioi [LocallyFiniteOrderTop α] (σ : Perm α) (d : α → ι) :
    σ.reindexKoszulSign d =
      ∏ i, ∏ j ∈ Ioi i, if σ i < σ j then 1 else (-1) ^ (d i * d j) := by
  rw [reindexKoszulSign_eq_prod_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← filter_lt_eq_Ioi, prod_filter]
  refine prod_congr rfl fun j _ ↦ ?_
  have := σ.injective.ne (a₁ := i) (a₂ := j)
  grind

/-- **The reindexing sign is a cocycle.** Moving the factors along `τ` and then along `σ` costs
the sign of `τ` for the original degrees times the sign of `σ` for the degrees after the first
move. -/
theorem reindexKoszulSign_mul (σ τ : Perm α) (d : α → ι) :
    (σ * τ).reindexKoszulSign d = τ.reindexKoszulSign d * σ.reindexKoszulSign (d ∘ τ.symm) := by
  let _ : LocallyFiniteOrderTop α := .ofIci α (fun a ↦ univ.filter (a ≤ ·)) fun _ _ ↦ by simp
  -- Symmetrize the factors of the sign of `σ`, so that they can be reindexed along `τ`.
  set g : α → α → ℤˣ := fun a b ↦
    if (a < b ↔ σ a < σ b) then 1 else (-1) ^ (d (τ.symm a) * d (τ.symm b)) with hg
  have hgsymm (a b : α) : g a b = g b a := by
    have := σ.injective.ne (a₁ := a) (a₂ := b)
    simp only [hg, mul_comm (d (τ.symm a))]
    grind
  have hσ : σ.reindexKoszulSign (d ∘ τ.symm) = ∏ i, ∏ j ∈ Ioi i, g (τ i) (τ j) := by
    rw [TauCeti.prod_prod_Ioi_comp_perm g τ hgsymm, reindexKoszulSign_eq_prod_prod_Ioi]
    exact prod_congr rfl fun i _ ↦ prod_congr rfl fun j hj ↦ by simp [hg, (mem_Ioi.mp hj)]
  rw [hσ, reindexKoszulSign_eq_prod_prod_Ioi, reindexKoszulSign_eq_prod_prod_Ioi,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  simp only [hg, Perm.coe_mul, Function.comp_apply, Equiv.symm_apply_apply]
  by_cases h₁ : τ i < τ j <;> by_cases h₂ : σ (τ i) < σ (τ j) <;> simp [h₁, h₂]

/-- When every factor is even, the reindexing sign is trivial. -/
theorem reindexKoszulSign_eq_one (σ : Perm α) {d : α → ι}
    (hd : ∀ i, (-1 : ℤˣ) ^ d i = 1) : σ.reindexKoszulSign d = 1 := by
  rw [reindexKoszulSign_def]
  exact prod_eq_one fun p _ ↦ by rw [uzpow_mul, hd, one_uzpow]

/-- The reindexing sign of integer degrees `d` only depends on their images in a Koszul-signed
degree ring `R`; for `R = ZMod 2`, it is the reindexing sign of their parities. -/
theorem reindexKoszulSign_intCast {R : Type*} [CommRing R] [Module R (Additive ℤˣ)]
    (σ : Perm α) (d : α → ℤ) :
    σ.reindexKoszulSign (fun i ↦ (d i : R)) = σ.reindexKoszulSign d := by
  simp only [reindexKoszulSign_def, ← Int.cast_mul, uzpow_intCast]

/-- On `Fin n`, the reindexing sign of `σ` is the Koszul sign of `σ` for the letters relabelled
along `σ`: listing the letters in the order of `σ` puts the factor of the slot `i` at the position
`σ i`. -/
theorem reindexKoszulSign_eq_koszulSign (σ : Perm (Fin n)) (d : Fin n → ι) :
    σ.reindexKoszulSign d = σ.koszulSign (d ∘ σ.symm) := by
  simp [reindexKoszulSign_def, koszulSign_def]

/-- **Raising one degree.** If the factor in the slot `i` has its degree raised by one, the
reindexing sign of `σ`, corrected by the signs of the factors preceding `i`, becomes the original
reindexing sign corrected by the signs of the factors that `σ` places before `σ i`. -/
theorem reindexKoszulSign_update_add_one_mul (σ : Perm α) (d : α → ι) (i : α) :
    σ.reindexKoszulSign (Function.update d i (d i + 1)) * ∏ j with j < i, (-1) ^ d j =
      σ.reindexKoszulSign d * ∏ j with σ j < σ i, (-1) ^ d j := by
  classical
  -- Factor the sign of each inversion: a pair through `i` picks up the sign of its other slot.
  have hpair (a b : α) :
      (if a < b ∧ σ b < σ a then
        (-1 : ℤˣ) ^ (Function.update d i (d i + 1) a * Function.update d i (d i + 1) b) else 1) =
      (if a < b ∧ σ b < σ a then (-1) ^ (d a * d b) else 1) *
        ((if a = i then (if i < b ∧ σ b < σ i then (-1) ^ d b else 1) else 1) *
          (if b = i then (if a < i ∧ σ i < σ a then (-1) ^ d a else 1) else 1)) := by
    by_cases h : a < b ∧ σ b < σ a
    · rcases eq_or_ne a i with rfl | ha
      · simp [h, h.1.ne', add_mul, uzpow_add]
      rcases eq_or_ne b i with rfl | hb
      · simp [h, ha, mul_add, uzpow_add]
      · simp [h, ha, hb]
    · rcases eq_or_ne a i with rfl | ha
      · simp [h]
      rcases eq_or_ne b i with rfl | hb
      · simp [h]
      · simp [h, ha, hb]
  simp only [reindexKoszulSign_eq_prod_prod, hpair, prod_mul_distrib, prod_ite_eq', mem_univ,
    ite_true, prod_ite_irrel, prod_const_one, mul_assoc, prod_filter]
  congr 1
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j i with hji | rfl | hij
  · rcases lt_or_gt_of_ne (σ.injective.ne hji.ne) with hσ | hσ
    · simp [hji, hσ, hji.not_gt, hσ.not_gt]
    · simp [hji, hσ, hji.not_gt, hσ.not_gt]
  · simp
  · simp [hij, hij.not_gt]

end Reindex

/-- **Insertion of a first letter.** Listing the letter `j` first and the remaining letters in the
order of `π` costs the Koszul sign of `π` on the remaining letters, times the signs of moving the
letter `j` past each letter `i < j`. -/
@[simp]
theorem koszulSign_consFin (j : Fin (n + 1)) (π : Perm (Fin n)) (d : Fin (n + 1) → ι) :
    (consFin j π).koszulSign d =
      (∏ i ∈ Iio j, (-1) ^ (d j * d i)) * π.koszulSign (d ∘ j.succAbove) :=
  prod_univ_inversions_consFin j π fun a b ↦ (-1) ^ (d a * d b)

/-- The Koszul sign as a product over the increasing pairs of positions, in the form of
`Equiv.Perm.sign_eq_prod_prod_Ioi`. -/
theorem koszulSign_eq_prod_prod_Ioi (σ : Perm (Fin n)) (d : Fin n → ι) :
    σ.koszulSign d =
      ∏ i, ∏ j ∈ Ioi i, if σ i < σ j then 1 else (-1) ^ (d (σ i) * d (σ j)) := by
  simpa [reindexKoszulSign_eq_koszulSign, Function.comp_assoc] using
    σ.reindexKoszulSign_eq_prod_prod_Ioi (d ∘ σ)

/-- Exchanging two adjacent letters costs the sign `(-1) ^ (d i.castSucc * d i.succ)`: the only
inversion of the adjacent transposition is the exchanged pair. -/
@[simp]
theorem koszulSign_swap_castSucc_succ (i : Fin n) (d : Fin (n + 1) → ι) :
    (swap i.castSucc i.succ).koszulSign d = (-1) ^ (d i.castSucc * d i.succ) := by
  rw [koszulSign_def, inversions_univ_swap_castSucc_succ, prod_singleton, swap_apply_left,
    swap_apply_right, mul_comm]

/-- **The Koszul sign is a cocycle.** Listing letters in the order of `σ * τ` costs the Koszul
sign of `σ`, times the Koszul sign of `τ` acting on the letters already listed in the order of
`σ`. This is the consistency of the signed permutation action on words of graded letters. -/
theorem koszulSign_mul (σ τ : Perm (Fin n)) (d : Fin n → ι) :
    (σ * τ).koszulSign d = σ.koszulSign d * τ.koszulSign (d ∘ σ) := by
  simpa [reindexKoszulSign_eq_koszulSign, Function.comp_def, Perm.mul_def, mul_comm] using
    reindexKoszulSign_mul σ τ (d ∘ σ ∘ τ)

/-- The Koszul sign of the inverse permutation, acting on the letters listed in the order of
`σ`, is the Koszul sign of `σ`. -/
@[simp]
theorem koszulSign_inv (σ : Perm (Fin n)) (d : Fin n → ι) :
    σ⁻¹.koszulSign (d ∘ σ) = σ.koszulSign d := by
  have h := koszulSign_mul σ σ⁻¹ d
  rw [mul_inv_cancel, koszulSign_one] at h
  rw [eq_inv_of_mul_eq_one_right h.symm, Int.units_inv_eq_self]

/-- When every letter is odd, the Koszul sign of `σ` is its sign. -/
theorem koszulSign_eq_sign (σ : Perm (Fin n)) {d : Fin n → ι}
    (hd : ∀ i, (-1 : ℤˣ) ^ d i = -1) : σ.koszulSign d = sign σ := by
  rw [koszulSign_def, TauCeti.sign_eq_neg_one_pow_card_inversion, ← prod_const]
  exact prod_congr rfl fun p _ => by rw [uzpow_mul, hd, hd]

section Reindex

variable {α β : Type*} [LinearOrder α] [Fintype α] [LinearOrder β] [Fintype β]

/-- The reindexing sign only depends on the order of the slots. -/
theorem reindexKoszulSign_permCongr (e : α ≃o β) (σ : Perm α) (d : β → ι) :
    (e.toEquiv.permCongr σ).reindexKoszulSign d = σ.reindexKoszulSign (d ∘ e) := by
  simp only [reindexKoszulSign_eq_prod_prod]
  exact (Fintype.prod_equiv e.toEquiv _ _ fun i ↦
    Fintype.prod_equiv e.toEquiv _ _ fun j ↦ by simp).symm

/-- When every factor is odd, the reindexing sign of `σ` is its sign. -/
theorem reindexKoszulSign_eq_sign (σ : Perm α) {d : α → ι}
    (hd : ∀ i, (-1 : ℤˣ) ^ d i = -1) : σ.reindexKoszulSign d = sign σ := by
  let e : Fin (Fintype.card α) ≃o α := Fintype.orderIsoFinOfCardEq α rfl
  obtain ⟨τ, rfl⟩ := e.toEquiv.permCongr.surjective σ
  rw [reindexKoszulSign_permCongr, reindexKoszulSign_eq_koszulSign, sign_permCongr]
  exact koszulSign_eq_sign τ fun i ↦ hd _

/-- When all factors have the same degree `s`, the reindexing sign of `σ` is `sign σ ^ s`: the
sign of `σ` for odd `s`, and trivial for even `s`. -/
@[simp]
theorem reindexKoszulSign_const (σ : Perm α) (s : ι) :
    σ.reindexKoszulSign (fun _ ↦ s) = sign σ ^ s := by
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ s) with hs | hs
  · rw [σ.reindexKoszulSign_eq_one fun _ ↦ hs]
    rcases Int.units_eq_one_or (sign σ) with h | h <;> rw [h]
    exacts [(one_uzpow s).symm, hs.symm]
  · rw [σ.reindexKoszulSign_eq_sign fun _ ↦ hs]
    rcases Int.units_eq_one_or (sign σ) with h | h <;> rw [h]
    exacts [(one_uzpow s).symm, hs.symm]

end Reindex

/-- When every letter is even, the Koszul sign is trivial. -/
theorem koszulSign_eq_one (σ : Perm (Fin n)) {d : Fin n → ι}
    (hd : ∀ i, (-1 : ℤˣ) ^ d i = 1) : σ.koszulSign d = 1 := by
  simpa [reindexKoszulSign_eq_koszulSign, Function.comp_assoc] using
    σ.reindexKoszulSign_eq_one (d := d ∘ σ) fun i ↦ hd (σ i)

/-- For degrees in `ℕ`, the Koszul sign of `σ` is the sign of the permutation reordering
consecutive blocks of sizes `d i` in the order of `σ`: a letter of degree `k` exchanges like a
block of `k` odd letters. -/
theorem koszulSign_eq_sign_blockPerm (σ : Perm (Fin n)) (d : Fin n → ℕ) :
    σ.koszulSign d = sign (blockPerm σ d) := by
  rw [sign_blockPerm, koszulSign_def, ← prod_pow_eq_pow_sum]

/-- The Koszul sign of integer degrees `d` only depends on their images in a Koszul-signed degree
ring `R`; for `R = ZMod 2`, it is the Koszul sign of their parities. -/
theorem koszulSign_intCast {R : Type*} [CommRing R] [Module R (Additive ℤˣ)]
    (σ : Perm (Fin n)) (d : Fin n → ℤ) :
    σ.koszulSign (fun i ↦ (d i : R)) = σ.koszulSign d := by
  simpa [reindexKoszulSign_eq_koszulSign, Function.comp_def] using
    σ.reindexKoszulSign_intCast (R := R) (d ∘ σ)

end Equiv.Perm
