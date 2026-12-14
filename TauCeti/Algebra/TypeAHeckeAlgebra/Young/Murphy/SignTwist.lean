/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.Rescale
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.Cellular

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

## Main definitions

* `TauCeti.TypeAHeckeAlgebra.murphySign`: the sign `ε(t) = (-1)^ℓ(d(t))` of a tableau.
* `TauCeti.TypeAHeckeAlgebra.murphyCellModuleNegEquiv`: the isomorphism of Specht modules
  `S^p(q) ≃ S^p(-q)`, the composite of the transport of cell modules along the sign twist, the
  identification given by `TauCeti.TypeAHeckeAlgebra.map_negEquiv_murphyCellularBasis`, and the
  inverse of the rescaling of cell modules by the signs.

## Main results

* `TauCeti.TypeAHeckeAlgebra.negEquiv_murphyElement`: the sign twist of a Murphy element.
* `TauCeti.TypeAHeckeAlgebra.map_negEquiv_murphyCellularBasis`: the sign twist of Murphy's
  cellular basis is the sign rescaling of Murphy's cellular basis at `-q`.
* `TauCeti.TypeAHeckeAlgebra.cellRep_murphyCellularBasis_neg_negEquiv`,
  `TauCeti.TypeAHeckeAlgebra.gramMatrix_murphyCellularBasis_neg`,
  `TauCeti.TypeAHeckeAlgebra.det_gramMatrix_murphyCellularBasis_neg`: the cell representations,
  Gram matrices and Gram determinants at `-q`.
* `TauCeti.TypeAHeckeAlgebra.murphyCellModuleNegEquiv_smul`,
  `TauCeti.TypeAHeckeAlgebra.cellForm_murphyCellModuleNegEquiv`: the isomorphism of Specht
  modules intertwines the actions along the sign twist and preserves the cell forms.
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

section MurphySign

variable (R) {μ : YoungDiagram}

/-- The sign `ε(t) = (-1)^ℓ(d(t))` of a Young tableau `t`, the image in `Rˣ` of the sign of the
permutation `d(t) = TauCeti.YoungTableau.rowYoungConjugator t` carrying the row-reading tableau
to `t`. The sign twist sends Murphy's element `m_st` at the parameter `q` to `ε(s) ε(t) m_st` at
the parameter `-q`. -/
noncomputable def murphySign (t : YoungTableau μ) : Rˣ :=
  Units.map (Int.castRingHom R : ℤ →* R) (Equiv.Perm.sign (rowYoungConjugator t))

/-- The value of `murphySign` in the ring of scalars is `(-1)^ℓ(d(t))`. -/
theorem val_murphySign (t : YoungTableau μ) :
    (murphySign R t : R) = (-1) ^ (permCoxeterSystem μ.card).length (rowYoungConjugator t) := by
  simp [murphySign, Equiv.Perm.neg_one_pow_length_permCoxeterSystem]

/-- The sign `ε(t)` squares to `1`. -/
@[simp]
theorem murphySign_mul_self (t : YoungTableau μ) : murphySign R t * murphySign R t = 1 := by
  rw [murphySign, ← map_mul, Int.units_mul_self, map_one]

/-- The sign `ε(t)` squares to `1` in the ring of scalars. -/
@[simp]
theorem val_murphySign_mul_self (t : YoungTableau μ) :
    (murphySign R t : R) * murphySign R t = 1 := by
  rw [← Units.val_mul, murphySign_mul_self, Units.val_one]

/-- The sign `ε(t)` is its own inverse. -/
@[simp]
theorem murphySign_inv (t : YoungTableau μ) : (murphySign R t)⁻¹ = murphySign R t := by
  rw [murphySign, ← map_inv, Int.units_inv_eq_self]

end MurphySign

/-- The sign twist sends Murphy's element `m_st` at the parameter `q` to `ε(s) ε(t) m_st` at the
parameter `-q`, where `ε(t) = (-1)^ℓ(d(t))` is the sign of the minimal coset representative
`d(t)` carrying the row-reading tableau to `t`. -/
@[simp]
theorem negEquiv_murphyElement {μ : YoungDiagram} (s t : RowStandardTableau μ) :
    negEquiv R q μ.card (murphyElement q s t) =
      ((murphySign R s.toTableau : R) * murphySign R t.toTableau) • murphyElement (-q) s t := by
  simp [murphyElement_def, val_murphySign, smul_smul, mul_assoc, mul_comm]

/-- The sign twist sends the standard Murphy element `m_st` at the parameter `q` to
`ε(s) ε(t) m_st` at the parameter `-q`. -/
@[simp]
theorem negEquiv_murphyFamily (n : ℕ) (p : n.Partition)
    (s t : StandardYoungTableau (ofPartition p)) :
    negEquiv R q n (murphyFamily q n ⟨p, s, t⟩) =
      ((murphySign R s.toTableau : R) * murphySign R t.toTableau) •
        murphyFamily (-q) n ⟨p, s, t⟩ := by
  rw [murphyFamily_apply, murphyFamily_apply, negEquiv_cast, negEquiv_murphyElement, map_smul,
    StandardYoungTableau.toRowStandard_toTableau, StandardYoungTableau.toRowStandard_toTableau]

/-- **The sign twist of Murphy's cellular basis.** Transporting Murphy's cellular basis at the
parameter `q` along the sign twist `T_i ↦ -T_i` gives Murphy's cellular basis at the parameter
`-q`, rescaled by the signs `ε(t) = (-1)^ℓ(d(t))` of the tableaux. -/
theorem map_negEquiv_murphyCellularBasis (n : ℕ) :
    (murphyCellularBasis q n).map (negEquiv R q n) =
      (murphyCellularBasis (-q) n).rescale fun _ t ↦ murphySign R t.toTableau := by
  ext ⟨p, s, t⟩ : 2
  rw [CellularBasis.map_basis, CellularBasis.rescale_basis, murphyCellularBasis_basis,
    murphyCellularBasis_basis, negEquiv_murphyFamily]

variable (n : ℕ)

/-- **The cell representations at `-q`.** The action of the sign twist of `a` on the Specht
module `S^p(-q)` has the matrix of the action of `a` on `S^p(q)`, conjugated by the diagonal
matrix of the signs `ε(t) = (-1)^ℓ(d(t))`. -/
theorem cellRep_murphyCellularBasis_neg_negEquiv (p : (n.Partition)ᵒᵈ)
    (a : TypeAHeckeAlgebra R q n) (u s : StandardYoungTableau (ofPartition (ofDual p))) :
    (murphyCellularBasis (-q) n).cellRep p (negEquiv R q n a) u s =
      murphySign R u.toTableau * murphySign R s.toTableau *
        (murphyCellularBasis q n).cellRep p a u s := by
  have h := (murphyCellularBasis q n).cellRep_map (negEquiv R q n) p (negEquiv R q n a)
  rw [map_negEquiv_murphyCellularBasis, AlgEquiv.symm_apply_apply] at h
  rw [← h, CellularBasis.cellRep_rescale_apply, murphySign_inv]
  grind [val_murphySign_mul_self]

/-- **The Gram matrices at `-q`.** The Gram matrix of the Specht module `S^p(-q)` is that of
`S^p(q)` multiplied on both sides by the diagonal matrix of the signs `ε(t) = (-1)^ℓ(d(t))`. -/
theorem gramMatrix_murphyCellularBasis_neg (p : (n.Partition)ᵒᵈ)
    (t u : StandardYoungTableau (ofPartition (ofDual p))) :
    (murphyCellularBasis (-q) n).gramMatrix p t u =
      murphySign R t.toTableau * murphySign R u.toTableau *
        (murphyCellularBasis q n).gramMatrix p t u := by
  have h := (murphyCellularBasis q n).gramMatrix_map (negEquiv R q n) p
  rw [map_negEquiv_murphyCellularBasis] at h
  rw [← h, CellularBasis.gramMatrix_rescale_apply]
  grind [val_murphySign_mul_self]

/-- **The Gram determinants at `q` and `-q` agree.** -/
theorem det_gramMatrix_murphyCellularBasis_neg (p : (n.Partition)ᵒᵈ) :
    ((murphyCellularBasis (-q) n).gramMatrix p).det =
      ((murphyCellularBasis q n).gramMatrix p).det := by
  have h := congrArg Matrix.det ((murphyCellularBasis q n).gramMatrix_map (negEquiv R q n) p)
  rw [map_negEquiv_murphyCellularBasis, CellularBasis.det_gramMatrix_rescale, ← Finset.prod_pow]
    at h
  rw [← h]
  simp only [sq, val_murphySign_mul_self, Finset.prod_const_one, one_mul]

/-- **The heads at `q` and `-q`.** The bilinear form of the Specht module `S^p(-q)` vanishes, that
is, its head `D^p(-q)` is zero, exactly when the same holds at the parameter `q`. -/
@[simp]
theorem cellForm_murphyCellularBasis_neg_eq_zero_iff (p : (n.Partition)ᵒᵈ) :
    (murphyCellularBasis (-q) n).cellForm p = 0 ↔ (murphyCellularBasis q n).cellForm p = 0 := by
  rw [← (murphyCellularBasis q n).cellForm_map_eq_zero_iff (negEquiv R q n),
    map_negEquiv_murphyCellularBasis, CellularBasis.cellForm_rescale_eq_zero_iff]

/-- **The Specht modules at `q` and `-q`.** The isomorphism `S^p(q) ≃ S^p(-q)` of the Specht
modules at the parameters `q` and `-q` that multiplies the coordinate of the standard tableau `t`
by the sign `ε(t) = (-1)^ℓ(d(t))`. It is the transport of cell modules along the sign twist,
followed by the identification of `TauCeti.TypeAHeckeAlgebra.map_negEquiv_murphyCellularBasis`
and the inverse of the rescaling of cell modules by the signs. It intertwines the action of `a`
on `S^p(q)` with the action of the sign twist of `a` on `S^p(-q)`
(`TauCeti.TypeAHeckeAlgebra.murphyCellModuleNegEquiv_smul`), and it preserves the cell forms. -/
noncomputable def murphyCellModuleNegEquiv (p : (n.Partition)ᵒᵈ) :
    (murphyCellularBasis q n).CellModule p ≃ₗ[R] (murphyCellularBasis (-q) n).CellModule p :=
  ((murphyCellularBasis q n).mapCellModuleEquiv (negEquiv R q n) p).trans <|
    ((CellularBasis.cellModuleEquivOfEq (map_negEquiv_murphyCellularBasis q n) p).trans
      ((murphyCellularBasis (-q) n).rescaleCellModuleEquiv _ p).symm).restrictScalars R

/-- The coordinates of the image of `x` under `murphyCellModuleNegEquiv` are those of `x`
multiplied by the signs `ε(t) = (-1)^ℓ(d(t))`. -/
@[simp]
theorem cellModuleEquiv_murphyCellModuleNegEquiv (p : (n.Partition)ᵒᵈ)
    (x : (murphyCellularBasis q n).CellModule p)
    (t : StandardYoungTableau (ofPartition (ofDual p))) :
    (murphyCellularBasis (-q) n).cellModuleEquiv p (murphyCellModuleNegEquiv q n p x) t =
      murphySign R t.toTableau * (murphyCellularBasis q n).cellModuleEquiv p x t := by
  simp [murphyCellModuleNegEquiv]

/-- The coordinates of the inverse image of `x` under `murphyCellModuleNegEquiv` are those of `x`
multiplied by the signs `ε(t) = (-1)^ℓ(d(t))`. -/
@[simp]
theorem cellModuleEquiv_murphyCellModuleNegEquiv_symm (p : (n.Partition)ᵒᵈ)
    (x : (murphyCellularBasis (-q) n).CellModule p)
    (t : StandardYoungTableau (ofPartition (ofDual p))) :
    (murphyCellularBasis q n).cellModuleEquiv p ((murphyCellModuleNegEquiv q n p).symm x) t =
      murphySign R t.toTableau * (murphyCellularBasis (-q) n).cellModuleEquiv p x t := by
  conv_rhs => rw [← (murphyCellModuleNegEquiv q n p).apply_symm_apply x]
  rw [cellModuleEquiv_murphyCellModuleNegEquiv, ← mul_assoc, val_murphySign_mul_self, one_mul]

/-- `murphyCellModuleNegEquiv` sends the standard basis vector of `t` to `ε(t)` times the standard
basis vector of `t`. -/
@[simp]
theorem murphyCellModuleNegEquiv_cellBasis (p : (n.Partition)ᵒᵈ)
    (t : StandardYoungTableau (ofPartition (ofDual p))) :
    murphyCellModuleNegEquiv q n p ((murphyCellularBasis q n).cellBasis p t) =
      (murphySign R t.toTableau : R) • (murphyCellularBasis (-q) n).cellBasis p t := by
  simp [murphyCellModuleNegEquiv]

/-- The inverse of `murphyCellModuleNegEquiv` sends the standard basis vector of `t` to `ε(t)`
times the standard basis vector of `t`. -/
@[simp]
theorem murphyCellModuleNegEquiv_symm_cellBasis (p : (n.Partition)ᵒᵈ)
    (t : StandardYoungTableau (ofPartition (ofDual p))) :
    (murphyCellModuleNegEquiv q n p).symm ((murphyCellularBasis (-q) n).cellBasis p t) =
      (murphySign R t.toTableau : R) • (murphyCellularBasis q n).cellBasis p t := by
  rw [LinearEquiv.symm_apply_eq, map_smul, murphyCellModuleNegEquiv_cellBasis, smul_smul,
    val_murphySign_mul_self, one_smul]

/-- `murphyCellModuleNegEquiv` intertwines the action of `a` on `S^p(q)` with the action of its
sign twist on `S^p(-q)`. -/
@[simp]
theorem murphyCellModuleNegEquiv_smul (p : (n.Partition)ᵒᵈ) (a : TypeAHeckeAlgebra R q n)
    (x : (murphyCellularBasis q n).CellModule p) :
    murphyCellModuleNegEquiv q n p (a • x) =
      negEquiv R q n a • murphyCellModuleNegEquiv q n p x := by
  simp [murphyCellModuleNegEquiv]

/-- The inverse of `murphyCellModuleNegEquiv` intertwines the action of `b` on `S^p(-q)` with the
action of the inverse sign twist of `b` on `S^p(q)`. -/
@[simp]
theorem murphyCellModuleNegEquiv_symm_smul (p : (n.Partition)ᵒᵈ) (b : TypeAHeckeAlgebra R (-q) n)
    (x : (murphyCellularBasis (-q) n).CellModule p) :
    (murphyCellModuleNegEquiv q n p).symm (b • x) =
      (negEquiv R q n).symm b • (murphyCellModuleNegEquiv q n p).symm x := by
  rw [LinearEquiv.symm_apply_eq, murphyCellModuleNegEquiv_smul, AlgEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- `murphyCellModuleNegEquiv` is an isometry for the cell forms of `S^p(q)` and `S^p(-q)`. -/
@[simp]
theorem cellForm_murphyCellModuleNegEquiv (p : (n.Partition)ᵒᵈ)
    (x y : (murphyCellularBasis q n).CellModule p) :
    (murphyCellularBasis (-q) n).cellForm p (murphyCellModuleNegEquiv q n p x)
        (murphyCellModuleNegEquiv q n p y) =
      (murphyCellularBasis q n).cellForm p x y := by
  simp [murphyCellModuleNegEquiv]

end TauCeti.TypeAHeckeAlgebra
