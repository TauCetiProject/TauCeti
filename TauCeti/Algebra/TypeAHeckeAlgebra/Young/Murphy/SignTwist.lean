/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.Rescale
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.SignTwist
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.Cellular

import Mathlib.Tactic.LinearCombination

/-!
# Murphy's cellular basis under the sign twist

The sign twist `TauCeti.TypeAHeckeAlgebra.negEquiv : H_n(q) ≃ H_n(-q)`, `T_i ↦ -T_i`, sends the
Young `q`-symmetrizer `x_p` at the parameter `q` to the Young `q`-symmetrizer at `-q`, and the PBW
element `T_w` to `(-1)^ℓ(w) T_w`. Hence it sends Murphy's element `m_st = T_(d(s)) x_p T_(d(t))*`
at `q` to `ε(s) ε(t) m_st` at `-q`, where `ε(t) = (-1)^ℓ(d(t))` is the sign of the minimal coset
representative `d(t)` carrying the row-reading tableau to `t`. So the image of Murphy's cellular
basis at `q` under the sign twist is Murphy's cellular basis at `-q` rescaled by these signs
(`TauCeti.TypeAHeckeAlgebra.map_negEquiv_murphyCellularBasis`).

Consequently the Specht modules at the parameters `q` and `-q` correspond: the coordinate change
`x_t ↦ ε(t) x_t` is an isometric isomorphism `S^p(q) ≃ S^p(-q)` intertwining the action of `h` on
the left with the action of its sign twist on the right
(`TauCeti.TypeAHeckeAlgebra.murphyCellModuleNegEquiv`). The cell representations and the Gram
matrices at `-q` are those at `q` conjugated by the diagonal matrix of the signs, the Gram
determinants at `q` and `-q` agree, and the head `D^p = S^p / rad S^p` is nonzero at `q` exactly
when it is nonzero at `-q`. All of this holds over every commutative ring and at every unit
parameter, roots of unity included.

At `q = -1` this identifies the Specht modules of `H_n(-1)` with those of the group algebra
`H_n(1)` pulled back along `T_i ↦ -T_i`, the sign twist of the symmetric group.

## Main results

* `TauCeti.TypeAHeckeAlgebra.negEquiv_murphyElement`: the sign twist of a Murphy element.
* `TauCeti.TypeAHeckeAlgebra.map_negEquiv_murphyCellularBasis`: the sign twist of Murphy's
  cellular basis is the sign rescaling of Murphy's cellular basis at `-q`.
* `TauCeti.TypeAHeckeAlgebra.cellRep_murphyCellularBasis_neg_negEquiv`,
  `TauCeti.TypeAHeckeAlgebra.gramMatrix_murphyCellularBasis_neg`,
  `TauCeti.TypeAHeckeAlgebra.det_gramMatrix_murphyCellularBasis_neg`: the cell representations,
  Gram matrices and Gram determinants at `-q`.
* `TauCeti.TypeAHeckeAlgebra.murphyCellModuleNegEquiv`: the isomorphism of Specht modules.
* `TauCeti.TypeAHeckeAlgebra.cellForm_murphyCellularBasis_neg_eq_zero_iff`: the heads at `q` and
  `-q` vanish together.

## References

* G. E. Murphy, *The representations of Hecke algebras of type `A_n`*, J. Algebra 173 (1995),
  97–121.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Sections 3.2–3.3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungDiagram (ofPartition)
open OrderDual (toDual ofDual)
open YoungTableau
open scoped TauCeti.PartitionLex

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The sign twist sends the Young `q`-symmetrizer at the parameter `q` to the Young
`q`-symmetrizer at the parameter `-q`. -/
@[simp]
theorem negEquiv_youngRowSymmetrizer {n : ℕ} (μ : n.Partition) :
    negEquiv R q n (youngRowSymmetrizer q μ) = youngRowSymmetrizer (-q) μ := by
  rw [youngRowSymmetrizer_def, youngRowSymmetrizer_def, negEquiv_parabolicEigenSum, Units.val_neg]

/-- The sign twist sends Murphy's element `m_st` at the parameter `q` to `ε(s) ε(t) m_st` at the
parameter `-q`, where `ε(t) = (-1)^ℓ(d(t))` is the sign of the minimal coset representative
`d(t)` carrying the row-reading tableau to `t`. -/
theorem negEquiv_murphyElement {μ : YoungDiagram} (s t : RowStandardTableau μ) :
    negEquiv R q μ.card (murphyElement q s t) =
      ((-1 : R) ^ (permCoxeterSystem μ.card).length (rowYoungConjugator s.toTableau) *
        (-1 : R) ^ (permCoxeterSystem μ.card).length (rowYoungConjugator t.toTableau)) •
        murphyElement (-q) s t := by
  rw [murphyElement_def, murphyElement_def, map_mul, map_mul, negEquiv_Tw, negEquiv_Tw,
    negEquiv_youngRowSymmetrizer, CoxeterSystem.length_inv, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_assoc]

/-- The sign twist sends the standard Murphy element `m_st` at the parameter `q` to
`ε(s) ε(t) m_st` at the parameter `-q`. -/
theorem negEquiv_murphyFamily (n : ℕ) (p : n.Partition)
    (s t : StandardYoungTableau (ofPartition p)) :
    negEquiv R q n (murphyFamily q n ⟨p, s, t⟩) =
      ((-1 : R) ^ (permCoxeterSystem _).length (rowYoungConjugator s.toTableau) *
        (-1 : R) ^ (permCoxeterSystem _).length (rowYoungConjugator t.toTableau)) •
        murphyFamily (-q) n ⟨p, s, t⟩ := by
  rw [murphyFamily_apply, murphyFamily_apply, negEquiv_cast, negEquiv_murphyElement, map_smul,
    StandardYoungTableau.toRowStandard_toTableau, StandardYoungTableau.toRowStandard_toTableau]

/-- **The sign twist of Murphy's cellular basis.** Transporting Murphy's cellular basis at the
parameter `q` along the sign twist `T_i ↦ -T_i` gives Murphy's cellular basis at the parameter
`-q`, rescaled by the signs `ε(t) = (-1)^ℓ(d(t))` of the tableaux. -/
theorem map_negEquiv_murphyCellularBasis (n : ℕ) :
    (murphyCellularBasis q n).map (negEquiv R q n) =
      (murphyCellularBasis (-q) n).rescale fun _ t ↦
        (-1 : Rˣ) ^ (permCoxeterSystem _).length (rowYoungConjugator t.toTableau) := by
  ext ⟨p, s, t⟩ : 2
  rw [CellularBasis.map_basis, CellularBasis.rescale_basis, murphyCellularBasis_basis,
    murphyCellularBasis_basis, negEquiv_murphyFamily, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

variable (n : ℕ)

/-- The signs `ε(t)` square to one. -/
private theorem neg_one_pow_mul_neg_one_pow (k : ℕ) : (-1 : R) ^ k * (-1) ^ k = 1 :=
  pow_mul_pow_eq_one k (by simp)

/-- **The cell representations at `-q`.** The action of the sign twist of `a` on the Specht
module `S^p(-q)` has the matrix of the action of `a` on `S^p(q)`, conjugated by the diagonal
matrix of the signs `ε(t) = (-1)^ℓ(d(t))`. -/
theorem cellRep_murphyCellularBasis_neg_negEquiv (p : (n.Partition)ᵒᵈ)
    (a : TypeAHeckeAlgebra R q n) (u s : StandardYoungTableau (ofPartition (ofDual p))) :
    (murphyCellularBasis (-q) n).cellRep p (negEquiv R q n a) u s =
      (-1 : R) ^ (permCoxeterSystem _).length (rowYoungConjugator u.toTableau) *
        (-1 : R) ^ (permCoxeterSystem _).length (rowYoungConjugator s.toTableau) *
        (murphyCellularBasis q n).cellRep p a u s := by
  have h := (murphyCellularBasis q n).cellRep_map (negEquiv R q n) p (negEquiv R q n a)
  rw [map_negEquiv_murphyCellularBasis, AlgEquiv.symm_apply_apply] at h
  rw [← h, CellularBasis.cellRep_rescale_apply, ← inv_pow, inv_neg_one]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  set εu := (-1 : R) ^ (permCoxeterSystem _).length (rowYoungConjugator u.toTableau)
  set εs := (-1 : R) ^ (permCoxeterSystem _).length (rowYoungConjugator s.toTableau)
  have hu : εu * εu = 1 := neg_one_pow_mul_neg_one_pow _
  have hs : εs * εs = 1 := neg_one_pow_mul_neg_one_pow _
  set X := (murphyCellularBasis (-q) n).cellRep p (negEquiv R q n a) u s
  linear_combination (-X) * hu + (-X * εu * εu) * hs

/-- **The Gram matrices at `-q`.** The Gram matrix of the Specht module `S^p(-q)` is that of
`S^p(q)` multiplied on both sides by the diagonal matrix of the signs `ε(t) = (-1)^ℓ(d(t))`. -/
theorem gramMatrix_murphyCellularBasis_neg (p : (n.Partition)ᵒᵈ)
    (t u : StandardYoungTableau (ofPartition (ofDual p))) :
    (murphyCellularBasis (-q) n).gramMatrix p t u =
      (-1 : R) ^ (permCoxeterSystem _).length (rowYoungConjugator t.toTableau) *
        (-1 : R) ^ (permCoxeterSystem _).length (rowYoungConjugator u.toTableau) *
        (murphyCellularBasis q n).gramMatrix p t u := by
  have h := (murphyCellularBasis q n).gramMatrix_map (negEquiv R q n) p
  rw [map_negEquiv_murphyCellularBasis] at h
  rw [← h, CellularBasis.gramMatrix_rescale_apply]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  set εt := (-1 : R) ^ (permCoxeterSystem _).length (rowYoungConjugator t.toTableau)
  set εu := (-1 : R) ^ (permCoxeterSystem _).length (rowYoungConjugator u.toTableau)
  have ht : εt * εt = 1 := neg_one_pow_mul_neg_one_pow _
  have hu : εu * εu = 1 := neg_one_pow_mul_neg_one_pow _
  set X := (murphyCellularBasis (-q) n).gramMatrix p t u
  linear_combination (-X) * ht + (-X * εt * εt) * hu

/-- **The Gram determinants at `q` and `-q` agree.** -/
theorem det_gramMatrix_murphyCellularBasis_neg (p : (n.Partition)ᵒᵈ) :
    ((murphyCellularBasis (-q) n).gramMatrix p).det =
      ((murphyCellularBasis q n).gramMatrix p).det := by
  have h := congrArg Matrix.det ((murphyCellularBasis q n).gramMatrix_map (negEquiv R q n) p)
  rw [map_negEquiv_murphyCellularBasis, CellularBasis.det_gramMatrix_rescale, ← Finset.prod_pow]
    at h
  rw [← h]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, sq,
    neg_one_pow_mul_neg_one_pow, Finset.prod_const_one, one_mul]

/-- **The heads at `q` and `-q`.** The bilinear form of the Specht module `S^p(-q)` vanishes, that
is, its head `D^p(-q)` is zero, exactly when the same holds at the parameter `q`. -/
@[simp]
theorem cellForm_murphyCellularBasis_neg_eq_zero_iff (p : (n.Partition)ᵒᵈ) :
    (murphyCellularBasis (-q) n).cellForm p = 0 ↔ (murphyCellularBasis q n).cellForm p = 0 := by
  rw [← (murphyCellularBasis q n).cellForm_map_eq_zero_iff (negEquiv R q n),
    map_negEquiv_murphyCellularBasis, CellularBasis.cellForm_rescale_eq_zero_iff]

/-- **The Specht modules at `q` and `-q`.** The isomorphism `S^p(q) ≃ S^p(-q)` of the Specht
modules at the parameters `q` and `-q` that multiplies the coordinate of the standard tableau `t`
by the sign `ε(t) = (-1)^ℓ(d(t))`. It intertwines the action of `a` on `S^p(q)` with the action
of the sign twist of `a` on `S^p(-q)` (`TauCeti.TypeAHeckeAlgebra.murphyCellModuleNegEquiv_smul`),
and it preserves the cell forms. -/
noncomputable def murphyCellModuleNegEquiv (p : (n.Partition)ᵒᵈ) :
    (murphyCellularBasis q n).CellModule p ≃ₗ[R] (murphyCellularBasis (-q) n).CellModule p :=
  ((murphyCellularBasis q n).cellModuleEquiv p).trans <|
    (LinearEquiv.piCongrRight fun t ↦ LinearEquiv.smulOfUnit
      ((-1 : Rˣ) ^ (permCoxeterSystem _).length (rowYoungConjugator t.toTableau))).trans
      ((murphyCellularBasis (-q) n).cellModuleEquiv p).symm

/-- The coordinates of the image of `x` under `murphyCellModuleNegEquiv` are those of `x`
multiplied by the signs `ε(t) = (-1)^ℓ(d(t))`. -/
@[simp]
theorem cellModuleEquiv_murphyCellModuleNegEquiv (p : (n.Partition)ᵒᵈ)
    (x : (murphyCellularBasis q n).CellModule p)
    (t : StandardYoungTableau (ofPartition (ofDual p))) :
    (murphyCellularBasis (-q) n).cellModuleEquiv p (murphyCellModuleNegEquiv q n p x) t =
      (-1 : R) ^ (permCoxeterSystem _).length (rowYoungConjugator t.toTableau) *
        (murphyCellularBasis q n).cellModuleEquiv p x t := by
  simp [murphyCellModuleNegEquiv, LinearEquiv.smulOfUnit, Units.smul_def]

/-- `murphyCellModuleNegEquiv` sends the standard basis vector of `t` to `ε(t)` times the standard
basis vector of `t`. -/
theorem murphyCellModuleNegEquiv_cellBasis (p : (n.Partition)ᵒᵈ)
    (t : StandardYoungTableau (ofPartition (ofDual p))) :
    murphyCellModuleNegEquiv q n p ((murphyCellularBasis q n).cellBasis p t) =
      (-1 : R) ^ (permCoxeterSystem _).length (rowYoungConjugator t.toTableau) •
        (murphyCellularBasis (-q) n).cellBasis p t := by
  apply ((murphyCellularBasis (-q) n).cellModuleEquiv p).injective
  ext u
  rw [cellModuleEquiv_murphyCellModuleNegEquiv, map_smul, CellularBasis.cellModuleEquiv_cellBasis,
    CellularBasis.cellModuleEquiv_cellBasis]
  by_cases h : u = t
  · subst h
    simp
  · simp [h]

/-- `murphyCellModuleNegEquiv` intertwines the action of `a` on `S^p(q)` with the action of its
sign twist on `S^p(-q)`. -/
@[simp]
theorem murphyCellModuleNegEquiv_smul (p : (n.Partition)ᵒᵈ) (a : TypeAHeckeAlgebra R q n)
    (x : (murphyCellularBasis q n).CellModule p) :
    murphyCellModuleNegEquiv q n p (a • x) =
      negEquiv R q n a • murphyCellModuleNegEquiv q n p x := by
  apply ((murphyCellularBasis (-q) n).cellModuleEquiv p).injective
  ext u
  simp only [cellModuleEquiv_murphyCellModuleNegEquiv, CellularBasis.cellModuleEquiv_smul,
    Matrix.mulVec, dotProduct, cellRep_murphyCellularBasis_neg_negEquiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  set εu := (-1 : R) ^ (permCoxeterSystem _).length (rowYoungConjugator u.toTableau)
  set εs := (-1 : R) ^ (permCoxeterSystem _).length (rowYoungConjugator s.toTableau)
  have hs : εs * εs = 1 := neg_one_pow_mul_neg_one_pow _
  linear_combination (-(εu * (murphyCellularBasis q n).cellRep p a u s *
    (murphyCellularBasis q n).cellModuleEquiv p x s)) * hs

/-- `murphyCellModuleNegEquiv` is an isometry for the cell forms of `S^p(q)` and `S^p(-q)`. -/
@[simp]
theorem cellForm_murphyCellModuleNegEquiv (p : (n.Partition)ᵒᵈ)
    (x y : (murphyCellularBasis q n).CellModule p) :
    (murphyCellularBasis (-q) n).cellForm p (murphyCellModuleNegEquiv q n p x)
        (murphyCellModuleNegEquiv q n p y) =
      (murphyCellularBasis q n).cellForm p x y := by
  simp only [CellularBasis.cellForm_apply, dotProduct, Matrix.mulVec,
    cellModuleEquiv_murphyCellModuleNegEquiv, gramMatrix_murphyCellularBasis_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  set εt := (-1 : R) ^ (permCoxeterSystem _).length (rowYoungConjugator t.toTableau)
  set εu := (-1 : R) ^ (permCoxeterSystem _).length (rowYoungConjugator u.toTableau)
  have ht : εt * εt = 1 := neg_one_pow_mul_neg_one_pow _
  have hu : εu * εu = 1 := neg_one_pow_mul_neg_one_pow _
  set X := (murphyCellularBasis q n).cellModuleEquiv p x t *
    ((murphyCellularBasis q n).gramMatrix p t u * (murphyCellularBasis q n).cellModuleEquiv p y u)
  linear_combination (X * εu * εu) * ht + X * hu

end TauCeti.TypeAHeckeAlgebra
