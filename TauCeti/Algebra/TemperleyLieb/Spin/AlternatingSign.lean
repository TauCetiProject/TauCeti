/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.MarkovTrace
public import TauCeti.Algebra.TemperleyLieb.Sign
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut

/-!
# The spin models of the Temperley–Lieb algebras at `q` and `-q`

The loop value `-(q + q⁻¹)` of the spin model changes sign when `q` is replaced by `-q`, and the
Temperley–Lieb algebras with opposite loop values are isomorphic by `e i ↦ -e i`
(`TauCeti.TemperleyLieb.signEquivOfAddEqZero`). Under this isomorphism the spin models at `q` and
`-q` are conjugate, by the diagonal matrix `J` that acts by `diag(1, -1)` on the strands in odd
positions, counted from `0` (`TauCeti.TemperleyLieb.alternatingSign_mul_spinRep_mul`). So a matrix
`M` is in the image of the spin model at `-q` exactly when `J * M * J` is in the image of the one at
`q` (`TauCeti.TemperleyLieb.mem_range_spinRep_neg_iff`).

For `q = 1` this relates the loop values `-2` and `2`. The spin model at `q = -1` has the symmetric
matrix `!![0, 1; 1, 0]` as its cup and as its cap, and the one at `q = 1` has the invariant tensor
and the invariant form of `SL₂`.

## Main definitions

* `TauCeti.TemperleyLieb.alternatingSign`: the diagonal matrix `J`.

## Main results

* `TauCeti.TemperleyLieb.alternatingSign_mul_spinRep_mul`: conjugation by `J` exchanges the spin
  models at `q` and `-q`.
* `TauCeti.TemperleyLieb.mem_range_spinRep_neg_iff`: comparison of the images.
-/

public section

open Matrix

namespace TauCeti.TemperleyLieb

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The sign of a spin at a position: `-1` for the spin `true` at an odd position. -/
private def spinSign (l : ℕ) (b : Bool) : R := if b ∧ Odd l then -1 else 1

private theorem spinSign_mul_self (l : ℕ) (b : Bool) : spinSign l b * spinSign l b = (1 : R) := by
  unfold spinSign
  split_ifs <;> simp

variable (R n) in
/-- The diagonal matrix on `n` spins that acts by `diag(1, -1)` on the strands in odd positions,
counted from `0`. -/
def alternatingSign : Matrix (Fin n → Bool) (Fin n → Bool) R :=
  .diagonal fun s ↦ ∏ l : Fin n, if s l ∧ Odd (l : ℕ) then -1 else 1

/-- The defining formula of `alternatingSign`: a diagonal matrix, whose entry at `s` has one factor
`-1` for each spin `true` at an odd position. -/
theorem alternatingSign_def :
    alternatingSign R n =
      .diagonal fun s ↦ ∏ l : Fin n, if s l ∧ Odd (l : ℕ) then -1 else 1 := (rfl)

/-- The matrix `alternatingSign` is an involution. -/
@[simp]
theorem alternatingSign_mul_self : alternatingSign R n * alternatingSign R n = 1 := by
  rw [alternatingSign, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext s
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun l _ ↦ spinSign_mul_self l (s l)

/-- The entries of a conjugate by `alternatingSign`. -/
theorem alternatingSign_mul_mul_apply (M : Matrix (Fin n → Bool) (Fin n → Bool) R)
    (s t : Fin n → Bool) :
    (alternatingSign R n * M * alternatingSign R n) s t =
      (∏ l : Fin n, if s l ∧ Odd (l : ℕ) then -1 else 1) * M s t *
        ∏ l : Fin n, if t l ∧ Odd (l : ℕ) then -1 else 1 := by
  rw [alternatingSign, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The signs of two spin configurations that agree away from two strands. -/
private theorem prod_spinSign_mul_prod_spinSign {j k : Fin n} (hjk : j ≠ k) {s t : Fin n → Bool}
    (h : ∀ l ∉ ({j, k} : Finset (Fin n)), s l = t l) :
    (∏ l : Fin n, spinSign l (s l)) * ∏ l : Fin n, spinSign l (t l) =
      spinSign j (s j) * spinSign j (t j) * (spinSign k (s k) * spinSign k (t k) : R) := by
  rw [← Finset.prod_mul_distrib]
  refine Fintype.prod_eq_mul j k hjk fun l hl ↦ ?_
  rw [h l (by simpa using hl), spinSign_mul_self]

/-- Conjugation by `alternatingSign` sends a generator matrix at `q`, on two strands of opposite
parity, to minus the generator matrix at `-q`. -/
theorem alternatingSign_mul_spinGenerator_mul (q : Rˣ) {j k : Fin n}
    (hjk : Odd (k : ℕ) ↔ ¬ Odd (j : ℕ)) :
    alternatingSign R n * spinGenerator q j k * alternatingSign R n = -spinGenerator (-q) j k := by
  ext s t
  rw [alternatingSign_mul_mul_apply, mul_right_comm, Matrix.neg_apply, spinGenerator_apply,
    spinGenerator_apply]
  split_ifs with h
  swap; · rw [mul_zero, neg_zero]
  refine (congrArg (· * _) (prod_spinSign_mul_prod_spinSign ?_ h)).trans ?_
  · rintro rfl
    exact iff_not_self hjk
  by_cases hj : Odd (j : ℕ) <;> cases s j <;> cases s k <;> cases t j <;> cases t k <;>
    simp [spinSign, hjk, hj]

variable {δ δ' : R} (q : Rˣ) (hδ : δ = -((q : R) + ((q⁻¹ : Rˣ) : R)))
  (hδ' : δ' = -(((-q : Rˣ) : R) + (((-q)⁻¹ : Rˣ) : R)))

include hδ hδ' in
/-- The loop values of the spin models at `q` and `-q` are opposite. -/
theorem loopValue_add_loopValue_neg : δ + δ' = 0 :=
  add_eq_zero_iff_neg_eq.2 ((neg_eq_neg_unit_add_inv hδ).trans hδ'.symm)

variable (R n) in
/-- The matrix `alternatingSign` as an invertible matrix, equal to its inverse. -/
private def alternatingSignUnit : GL (Fin n → Bool) R :=
  ⟨alternatingSign R n, alternatingSign R n, alternatingSign_mul_self, alternatingSign_mul_self⟩

private theorem val_alternatingSignUnit :
    (alternatingSignUnit R n : Matrix (Fin n → Bool) (Fin n → Bool) R) = alternatingSign R n := rfl

private theorem val_inv_alternatingSignUnit :
    ((alternatingSignUnit R n)⁻¹ : GL (Fin n → Bool) R).val = alternatingSign R n := rfl

/-- The spin models at `q` and `-q` as algebra homomorphisms, compared by the inner automorphism of
`alternatingSign`. -/
private theorem innerAut_comp_spinRep :
    ((GeneralLinearGroup.innerAut (alternatingSignUnit R n)).restrictScalars R :
        Matrix (Fin n → Bool) (Fin n → Bool) R →ₐ[R] Matrix (Fin n → Bool) (Fin n → Bool) R).comp
          (spinRep q hδ) =
      (spinRep (-q) hδ').comp
        (signEquivOfAddEqZero (loopValue_add_loopValue_neg q hδ hδ') n).toAlgHom := by
  refine hom_ext fun i ↦ ?_
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.restrictScalars_apply,
    GeneralLinearGroup.innerAut_apply, val_alternatingSignUnit, val_inv_alternatingSignUnit,
    spinRep_e, signEquivOfAddEqZero_e, map_neg]
  exact alternatingSign_mul_spinGenerator_mul q Nat.odd_add_one

/-- **The spin models at `q` and `-q` are conjugate**, up to the isomorphism `e i ↦ -e i` between
the Temperley–Lieb algebras with opposite loop values. -/
theorem alternatingSign_mul_spinRep_mul (x : TemperleyLieb R δ n) :
    alternatingSign R n * spinRep q hδ x * alternatingSign R n =
      spinRep (-q) hδ' (signEquivOfAddEqZero (loopValue_add_loopValue_neg q hδ hδ') n x) := by
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.restrictScalars_apply,
    GeneralLinearGroup.innerAut_apply, val_alternatingSignUnit, val_inv_alternatingSignUnit]
    using DFunLike.congr_fun (innerAut_comp_spinRep q hδ hδ') x

/-- A matrix is in the image of the spin model at `-q` exactly when its conjugate by
`alternatingSign` is in the image of the spin model at `q`. -/
theorem mem_range_spinRep_neg_iff {M : Matrix (Fin n → Bool) (Fin n → Bool) R} :
    M ∈ (spinRep (n := n) (-q) hδ').range ↔
      alternatingSign R n * M * alternatingSign R n ∈ (spinRep (n := n) q hδ).range := by
  have h := congrArg AlgHom.range (innerAut_comp_spinRep (n := n) q hδ hδ')
  rw [AlgHom.range_comp, AlgHom.range_comp,
    (AlgHom.range_eq_top (signEquivOfAddEqZero
      (loopValue_add_loopValue_neg q hδ hδ') n).toAlgHom).2 (AlgEquiv.surjective _),
    Algebra.map_top] at h
  rw [← h, GeneralLinearGroup.mem_map_innerAut_iff, val_alternatingSignUnit,
    val_inv_alternatingSignUnit]

end TauCeti.TemperleyLieb
