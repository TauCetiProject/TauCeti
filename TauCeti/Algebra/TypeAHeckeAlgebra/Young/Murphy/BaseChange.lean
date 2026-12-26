/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.BaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.BaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.BaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.Cellular

/-!
# Specialization of Murphy's cellular basis

Let `S` be a commutative `R`-algebra in which the Hecke parameter `q : Rˣ` maps to `q' : Sˣ`.
Murphy's cellular basis of `H_n(q')` over `S` is the extension of scalars of Murphy's cellular
basis of `H_n(q)` over `R`, transported along the base-change isomorphism
`S ⊗[R] H_n(q) ≃ H_n(q')` (`TauCeti.TypeAHeckeAlgebra.algebraTensorAlgEquiv`). Consequently the
cell representations, the Gram matrices and the Gram determinants of the Specht modules over `S`
are the images under `algebraMap R S` of those over `R`, and the Specht module `S^p` over `S` is
the extension of scalars `S ⊗[R] S^p` of the Specht module over `R`, compatibly with the Hecke
actions and the cell forms.

Taking for `R` a generic coefficient ring such as the Laurent polynomials `ℤ[v, v⁻¹]` with
`q = v`, this describes the Specht modules, their bilinear forms and their Gram determinants at
every specialization of the parameter, roots of unity included, as reductions of the generic
ones: a Gram determinant computed generically specializes to the Gram determinant at `q'`, and
the head `D^p = S^p / rad S^p` at `q'` is computed from the reduction of the generic Specht module
and its reduced form. No quantum integer is inverted.

## Main results

* `TauCeti.TypeAHeckeAlgebra.map_murphyFamily`: coefficient change maps each standard Murphy
  element to the standard Murphy element with the same indices.
* `TauCeti.TypeAHeckeAlgebra.map_baseChange_murphyCellularBasis`: Murphy's cellular basis over `S`
  is the base change of Murphy's cellular basis over `R`.
* `TauCeti.TypeAHeckeAlgebra.cellRep_murphyCellularBasis_map`,
  `TauCeti.TypeAHeckeAlgebra.gramMatrix_murphyCellularBasis_eq_map`,
  `TauCeti.TypeAHeckeAlgebra.det_gramMatrix_murphyCellularBasis_eq_algebraMap`: the cell
  representations, Gram matrices and Gram determinants specialize along `algebraMap R S`.
* `TauCeti.TypeAHeckeAlgebra.murphyCharacter_map`: the characters of the Specht modules are
  compatible with coefficient change.
* `TauCeti.TypeAHeckeAlgebra.murphyCellModuleBaseChangeEquiv`: the `S`-linear equivalence
  `S ⊗[R] S^p ≃ S^p` from the extended integral Specht module to the Specht module over `S`, with
  `TauCeti.TypeAHeckeAlgebra.map_smul_murphyCellModuleBaseChangeEquiv_tmul` (it intertwines the
  Hecke actions) and `TauCeti.TypeAHeckeAlgebra.cellForm_murphyCellModuleBaseChangeEquiv` (it
  carries the extended cell form to the cell form).

## References

* G. E. Murphy, *The representations of Hecke algebras of type `A_n`*, J. Algebra 173 (1995),
  97–121.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Sections 3.2–3.3 and 6.1.
* J. J. Graham and G. I. Lehrer, *Cellular algebras*, Invent. Math. 123 (1996), 1–34,
  Section 1.8.
-/

public section

open scoped TensorProduct

namespace TauCeti.TypeAHeckeAlgebra

open YoungDiagram (ofPartition)
open OrderDual (ofDual)
open scoped TauCeti.PartitionLex

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {q : Rˣ} {q' : Sˣ} (h : algebraMap R S q = q') (n : ℕ)

/-- Coefficient change maps each standard Murphy element `m_st` to the standard Murphy element
with the same shape and tableaux. -/
@[simp]
theorem map_murphyFamily (x : Σ p : n.Partition,
    StandardYoungTableau (ofPartition p) × StandardYoungTableau (ofPartition p)) :
    map n h (murphyFamily q n x) = murphyFamily q' n x := by
  obtain ⟨p, s, t⟩ := x
  rw [murphyFamily_apply, murphyFamily_apply, map_cast, map_murphyElement]

/-- **Specialization of Murphy's cellular basis.** Extending the scalars of Murphy's cellular
basis of `H_n(q)` from `R` to `S` and transporting it along the base-change isomorphism
`S ⊗[R] H_n(q) ≃ H_n(q')` gives Murphy's cellular basis of `H_n(q')`. -/
theorem map_baseChange_murphyCellularBasis :
    ((murphyCellularBasis q n).baseChange S).map (algebraTensorAlgEquiv n h) =
      murphyCellularBasis q' n := by
  ext ⟨p, s, t⟩
  simp

/-- The cell representations of Murphy's cellular basis specialize: the matrix of `map h a` on the
Specht module `S^p` over `S` is the image under `algebraMap R S` of the matrix of `a` on `S^p`
over `R`. -/
@[simp]
theorem cellRep_murphyCellularBasis_map (p : (n.Partition)ᵒᵈ) (a : TypeAHeckeAlgebra R q n) :
    (murphyCellularBasis q' n).cellRep p (map n h a) =
      ((murphyCellularBasis q n).cellRep p a).map (algebraMap R S) := by
  rw [← map_baseChange_murphyCellularBasis h, CellularBasis.cellRep_map,
    algebraTensorAlgEquiv_symm_map, CellularBasis.cellRep_baseChange_tmul, one_smul]

/-- **The characters of the Specht modules are compatible with coefficient change.** -/
@[simp]
theorem murphyCharacter_map (μ : n.Partition) (x : TypeAHeckeAlgebra R q n) :
    murphyCharacter q' μ (map n h x) = algebraMap R S (murphyCharacter q μ x) := by
  rw [murphyCharacter_apply, murphyCharacter_apply, cellRep_murphyCellularBasis_map,
    AddMonoidHom.map_trace (algebraMap R S)]

include h in
/-- The Gram matrices of Murphy's cellular basis specialize: the Gram matrix of the Specht module
`S^p` over `S` is the image under `algebraMap R S` of the Gram matrix over `R`. -/
theorem gramMatrix_murphyCellularBasis_eq_map (p : (n.Partition)ᵒᵈ) :
    (murphyCellularBasis q' n).gramMatrix p =
      ((murphyCellularBasis q n).gramMatrix p).map (algebraMap R S) := by
  rw [← map_baseChange_murphyCellularBasis h, CellularBasis.gramMatrix_map,
    CellularBasis.gramMatrix_baseChange]

include h in
/-- The Gram determinants of Murphy's cellular basis specialize: the Gram determinant of the
Specht module `S^p` over `S` is the image under `algebraMap R S` of the Gram determinant over
`R`. -/
theorem det_gramMatrix_murphyCellularBasis_eq_algebraMap (p : (n.Partition)ᵒᵈ) :
    ((murphyCellularBasis q' n).gramMatrix p).det =
      algebraMap R S ((murphyCellularBasis q n).gramMatrix p).det := by
  rw [← map_baseChange_murphyCellularBasis h, CellularBasis.gramMatrix_map,
    CellularBasis.det_gramMatrix_baseChange]

/-- **Specialization of the Specht modules.** The `S`-linear equivalence from the extension of
scalars `S ⊗[R] S^p` of the Specht module over `R` to the Specht module `S^p` over `S`. It is the
base change of cell modules `TauCeti.CellularBasis.baseChangeCellModuleEquiv` followed by the
transport along the base-change isomorphism `S ⊗[R] H_n(q) ≃ H_n(q')`, and it sends `s ⊗ v_t` to
`s • v_t` on the standard basis vectors of the standard tableaux `t`. -/
noncomputable def murphyCellModuleBaseChangeEquiv (p : (n.Partition)ᵒᵈ) :
    S ⊗[R] (murphyCellularBasis q n).CellModule p ≃ₗ[S]
      (murphyCellularBasis q' n).CellModule p :=
  ((murphyCellularBasis q n).baseChangeCellModuleEquiv S p).trans <|
    (((murphyCellularBasis q n).baseChange S).mapCellModuleEquiv (algebraTensorAlgEquiv n h)
      p).trans <|
        (CellularBasis.cellModuleEquiv _ p).trans
          ((murphyCellularBasis q' n).cellModuleEquiv p).symm

/-- In standard coordinates, `murphyCellModuleBaseChangeEquiv` is the base change of cell modules
followed by the transport along the base-change isomorphism. -/
private theorem cellModuleEquiv_murphyCellModuleBaseChangeEquiv (p : (n.Partition)ᵒᵈ)
    (x : S ⊗[R] (murphyCellularBasis q n).CellModule p) :
    (murphyCellularBasis q' n).cellModuleEquiv p (murphyCellModuleBaseChangeEquiv h n p x) =
      (((murphyCellularBasis q n).baseChange S).map (algebraTensorAlgEquiv n h)).cellModuleEquiv p
        (((murphyCellularBasis q n).baseChange S).mapCellModuleEquiv (algebraTensorAlgEquiv n h) p
          ((murphyCellularBasis q n).baseChangeCellModuleEquiv S p x)) := by
  simp [murphyCellModuleBaseChangeEquiv]

/-- `murphyCellModuleBaseChangeEquiv` sends `s ⊗ v_t` to `s • v_t`. -/
@[simp]
theorem murphyCellModuleBaseChangeEquiv_tmul_cellBasis (p : (n.Partition)ᵒᵈ) (s : S)
    (t : StandardYoungTableau (ofPartition (ofDual p))) :
    murphyCellModuleBaseChangeEquiv h n p (s ⊗ₜ (murphyCellularBasis q n).cellBasis p t) =
      s • (murphyCellularBasis q' n).cellBasis p t := by
  classical
  apply ((murphyCellularBasis q' n).cellModuleEquiv p).injective
  simp [cellModuleEquiv_murphyCellModuleBaseChangeEquiv]

/-- The inverse of `murphyCellModuleBaseChangeEquiv` sends `v_t` to `1 ⊗ v_t`. -/
@[simp]
theorem murphyCellModuleBaseChangeEquiv_symm_cellBasis (p : (n.Partition)ᵒᵈ)
    (t : StandardYoungTableau (ofPartition (ofDual p))) :
    (murphyCellModuleBaseChangeEquiv h n p).symm ((murphyCellularBasis q' n).cellBasis p t) =
      1 ⊗ₜ (murphyCellularBasis q n).cellBasis p t := by
  rw [LinearEquiv.symm_apply_eq, murphyCellModuleBaseChangeEquiv_tmul_cellBasis, one_smul]

/-- **The specialized Specht module is the reduction of the integral one.**
`murphyCellModuleBaseChangeEquiv` intertwines the action of `a` on `S^p` over `R`, extended to
`S ⊗[R] S^p`, with the action of its specialization `map h a` on `S^p` over `S`. -/
@[simp]
theorem map_smul_murphyCellModuleBaseChangeEquiv_tmul (p : (n.Partition)ᵒᵈ)
    (a : TypeAHeckeAlgebra R q n) (s : S) (x : (murphyCellularBasis q n).CellModule p) :
    map n h a • murphyCellModuleBaseChangeEquiv h n p (s ⊗ₜ x) =
      murphyCellModuleBaseChangeEquiv h n p (s ⊗ₜ (a • x)) := by
  have hrep : (murphyCellularBasis q' n).cellRep p =
      (((murphyCellularBasis q n).baseChange S).map (algebraTensorAlgEquiv n h)).cellRep p := by
    rw [map_baseChange_murphyCellularBasis]
  have he : algebraTensorAlgEquiv n h (1 ⊗ₜ a) = map n h a := by simp
  apply ((murphyCellularBasis q' n).cellModuleEquiv p).injective
  -- In coordinates, `map h a` acts as `1 ⊗ a` on the extended Specht module.
  calc _ =
        (((murphyCellularBasis q n).baseChange S).map (algebraTensorAlgEquiv n h)).cellModuleEquiv p
          (algebraTensorAlgEquiv n h (1 ⊗ₜ a) •
            ((murphyCellularBasis q n).baseChange S).mapCellModuleEquiv (algebraTensorAlgEquiv n h)
              p ((murphyCellularBasis q n).baseChangeCellModuleEquiv S p (s ⊗ₜ x))) := by
        simp only [CellularBasis.cellModuleEquiv_smul,
          cellModuleEquiv_murphyCellModuleBaseChangeEquiv, hrep, he]
    _ = _ := by
        simp only [← CellularBasis.mapCellModuleEquiv_smul,
          CellularBasis.tmul_smul_baseChangeCellModuleEquiv_tmul, one_mul,
          cellModuleEquiv_murphyCellModuleBaseChangeEquiv]

/-- **The specialized cell form is the extended integral cell form.**
`murphyCellModuleBaseChangeEquiv` carries the extension of scalars of the bilinear form of `S^p`
over `R` to the bilinear form of `S^p` over `S`. -/
@[simp]
theorem cellForm_murphyCellModuleBaseChangeEquiv (p : (n.Partition)ᵒᵈ)
    (x y : S ⊗[R] (murphyCellularBasis q n).CellModule p) :
    (murphyCellularBasis q' n).cellForm p (murphyCellModuleBaseChangeEquiv h n p x)
        (murphyCellModuleBaseChangeEquiv h n p y) =
      ((murphyCellularBasis q n).cellForm p).baseChange S x y := by
  have hgram : (murphyCellularBasis q' n).gramMatrix p =
      (((murphyCellularBasis q n).baseChange S).map (algebraTensorAlgEquiv n h)).gramMatrix p := by
    rw [map_baseChange_murphyCellularBasis]
  -- Both cell forms have the same Gram matrix, so the left side is the form of the transported
  -- basis on the transported vectors.
  calc _ = (((murphyCellularBasis q n).baseChange S).map (algebraTensorAlgEquiv n h)).cellForm p
          (((murphyCellularBasis q n).baseChange S).mapCellModuleEquiv (algebraTensorAlgEquiv n h) p
            ((murphyCellularBasis q n).baseChangeCellModuleEquiv S p x))
          (((murphyCellularBasis q n).baseChange S).mapCellModuleEquiv (algebraTensorAlgEquiv n h) p
            ((murphyCellularBasis q n).baseChangeCellModuleEquiv S p y)) := by
        simp only [CellularBasis.cellForm_apply, cellModuleEquiv_murphyCellModuleBaseChangeEquiv,
          hgram]
    _ = _ := by
        rw [CellularBasis.cellForm_mapCellModuleEquiv,
          CellularBasis.cellForm_baseChangeCellModuleEquiv]

end TauCeti.TypeAHeckeAlgebra
