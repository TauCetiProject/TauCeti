/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.Hermitian
public import TauCeti.Algebra.TemperleyLieb.Category.Adjoint
public import TauCeti.Algebra.TemperleyLieb.Category.Cellular.Basic

/-!
# Hermitian cell forms of the Temperley–Lieb diagram algebras

Let `R` be a commutative star ring, for instance `ℂ`, and `δ : R` a self-adjoint loop value, for
instance a real number. The cell module of the cell `k` of the diagram algebra
`TauCeti.TLAlg R δ n` is the free module on the half-diagrams on `n` points with `k` defects
(`TauCeti.TLAlg.cellularBasis`). Its **Hermitian cell form** is the bilinear cell form of
half-diagrams with the coefficients of the first argument conjugated,
`⟨u, v⟩ = cellForm (star u) v` (`TauCeti.CellularBasis.cellSesqForm`). In the half-diagram basis
its matrix is the bilinear Gram matrix itself, so the Hermitian and the bilinear Gram
determinants agree.

* Every entry of the Gram matrix is `0` or a power `δ ^ e` of the loop value
  (`TauCeti.TLAlg.gramMatrix_cellularBasis`), hence self-adjoint, so the Hermitian cell form is
  Hermitian (`TauCeti.TLAlg.isSymm_cellSesqForm_cellularBasis`).
* The cellular bases consist of diagrams, which coefficient conjugation
  `κ : TLAlg R δ n → TLAlg R δ' n` (for `star δ = δ'`) carries to the same diagrams, so the cell
  representation of `κ a` is the entrywise conjugate of that of `a`
  (`TauCeti.TLAlg.cellRep_cellularBasis_conjEquivOfStarEq`). Since the anti-involution of the
  cellular basis is vertical reflection and the diagram adjoint is `a ↦ star (κ a)`
  (`TauCeti.TLAlg.adjoint`), the Hermitian cell form is invariant under the adjoint:
  `⟨a • u, v⟩ = ⟨u, adjoint a • v⟩` (`TauCeti.TLAlg.cellSesqForm_cellularBasis_smul`). Since the
  comparison map carries the analytic adjoint `x⋆` of the presented algebra to the diagram
  adjoint (`TauCeti.TemperleyLieb.toTLAlg_star`), the presented algebra acts with
  `⟨x • u, v⟩ = ⟨u, x⋆ • v⟩` (`TauCeti.TemperleyLieb.cellSesqForm_cellularBasis_toTLAlg_smul`).

## Main results

* `TauCeti.TLAlg.isSelfAdjoint_gramMatrix_cellularBasis`: the Gram matrices of the cellular
  basis have self-adjoint entries.
* `TauCeti.TLAlg.isSymm_cellSesqForm_cellularBasis`: the Hermitian cell forms are Hermitian.
* `TauCeti.TLAlg.cellRep_cellularBasis_conjEquivOfStarEq`: coefficient conjugation from loop
  value `δ` to `star δ` conjugates the cell representations entrywise.
* `TauCeti.TLAlg.cellSesqForm_cellularBasis_smul`,
  `TauCeti.TemperleyLieb.cellSesqForm_cellularBasis_toTLAlg_smul`: the Hermitian cell forms are
  invariant under the diagram adjoint, and under the analytic adjoint of the presented algebra.

## References

* D. Ridout and Y. Saint-Aubin, *Standard modules, induction and the structure of the
  Temperley–Lieb algebra*, Adv. Theor. Math. Phys. 18 (2014), 957–1041, §3 (the Gram bilinear
  form of the standard modules).
* D. Penneys, *Unitary Quantum Symmetries Lite*, Chapter 4, for the adjoint of the
  Temperley–Lieb algebras.
-/

public section

namespace TauCeti

namespace TLAlg

variable {R : Type*} [CommRing R] [StarRing R] {δ : R} {n : ℕ}

/-- At a self-adjoint loop value, every entry of a Gram matrix of the cellular basis is
self-adjoint: it is `0` or a power of `δ`. -/
theorem isSelfAdjoint_gramMatrix_cellularBasis (hδ : IsSelfAdjoint δ) (k : Fin (n + 1))
    (t u : HalfDiagram n k) : IsSelfAdjoint ((cellularBasis R δ n).gramMatrix k t u) := by
  rw [gramMatrix_cellularBasis]
  split_ifs
  · exact hδ.pow _
  · exact .zero R

/-- **The Hermitian cell forms of the Temperley–Lieb diagram algebra are Hermitian** at a
self-adjoint loop value: `star ⟨u, v⟩ = ⟨v, u⟩`. -/
theorem isSymm_cellSesqForm_cellularBasis (hδ : IsSelfAdjoint δ) (k : Fin (n + 1)) :
    ((cellularBasis R δ n).cellSesqForm k).IsSymm :=
  ((cellularBasis R δ n).isSymm_cellSesqForm_iff k).2
    (isSelfAdjoint_gramMatrix_cellularBasis hδ k)

/-- Coefficient conjugation `κ : TLAlg R δ n → TLAlg R δ' n`, for `star δ = δ'`, conjugates the
cell representations entrywise, since it carries the diagrams forming the cellular basis at `δ`
to the same diagrams forming the cellular basis at `δ'`. -/
theorem cellRep_cellularBasis_conjEquivOfStarEq {δ' : R} (h : star δ = δ') (k : Fin (n + 1))
    (a : TLAlg R δ n) :
    (cellularBasis R δ' n).cellRep k (conjEquivOfStarEq h n a) =
      ((cellularBasis R δ n).cellRep k a).map star :=
  (cellularBasis R δ n).cellRep_eq_map_star (κ := (conjEquivOfStarEq h n).toRingHom)
    (conjEquivOfStarEq_smul _) (fun ⟨k, s, t⟩ ↦ by
      rw [cellularBasis_basis, cellularBasis_basis]
      exact conjEquivOfStarEq_of_diagBasis _ _) k a

/-- Conjugating half-diagram coordinates intertwines the action with coefficient conjugation
on diagrams at a self-adjoint loop value. -/
@[simp]
theorem star_smul_cellularBasis (hδ : IsSelfAdjoint δ) (k : Fin (n + 1)) (a : TLAlg R δ n)
    (x : (cellularBasis R δ n).CellModule k) :
    star (a • x) = conjEquivOfStarEq hδ.star_eq n a • star x :=
  (cellularBasis R δ n).star_smul_of_cellRep_eq_map_star
    (cellRep_cellularBasis_conjEquivOfStarEq hδ.star_eq k a) x

variable [hδ : Fact (IsSelfAdjoint δ)]

/-- **Invariance of the Hermitian cell forms under the adjoint**: at a self-adjoint loop value,
`⟨a • u, v⟩ = ⟨u, adjoint a • v⟩` on every cell module of the diagram algebra, where
`TauCeti.TLAlg.adjoint` is the diagram adjoint, vertical reflection composed with coefficient
conjugation. -/
theorem cellSesqForm_cellularBasis_smul (k : Fin (n + 1)) (a : TLAlg R δ n)
    (u v : (cellularBasis R δ n).CellModule k) :
    (cellularBasis R δ n).cellSesqForm k (a • u) v =
      (cellularBasis R δ n).cellSesqForm k u (adjoint a • v) := by
  rw [(cellularBasis R δ n).cellSesqForm_smul_of_cellRep_eq_map_star
    (cellRep_cellularBasis_conjEquivOfStarEq hδ.out.star_eq k a),
    cellularBasis_antiInvolution_apply, MulOpposite.unop_op, adjoint_eq_star_conjEquivOfStarEq]

end TLAlg

namespace TemperleyLieb

variable {R : Type*} [CommRing R] [StarRing R] {δ : R} [Fact (IsSelfAdjoint δ)] {n : ℕ}

/-- **Invariance of the Hermitian cell forms under the analytic adjoint**: for `x` in the
presented algebra at a self-adjoint loop value, acting through the comparison map `toTLAlg`,
`⟨x • u, v⟩ = ⟨u, x⋆ • v⟩` on every cell module of the diagram algebra. -/
theorem cellSesqForm_cellularBasis_toTLAlg_smul (k : Fin (n + 1)) (x : TemperleyLieb R δ n)
    (u v : (TLAlg.cellularBasis R δ n).CellModule k) :
    (TLAlg.cellularBasis R δ n).cellSesqForm k (toTLAlg R δ n x • u) v =
      (TLAlg.cellularBasis R δ n).cellSesqForm k u (toTLAlg R δ n (star x) • v) := by
  rw [toTLAlg_star, TLAlg.cellSesqForm_cellularBasis_smul]

end TemperleyLieb

end TauCeti
