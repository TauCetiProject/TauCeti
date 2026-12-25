/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Free
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MoritaK1

/-!
# The matrix Morita equivalence on free modules

For a ring `R` and a nonempty finite type `ι`, the matrix Morita equivalence
`TauCeti.FiniteProjectiveRight.matrixEquivalence R ι` sends a finitely generated projective right
`R`-module `P` to the module `P^ι` of rows over `Matrix ι ι R`. It sends the free module
`R^(κ × ι)` to the free right module `(Matrix ι ι R)^κ`, by sending a row `F` of columns to the
column of matrices `k ↦ (a, b) ↦ F b (k, a)`, and under this identification it sends the action of
an invertible matrix `w` over `R` to the action of the block matrix `(compGL κ ι R).symm w` whose
flattening is `w`.

## Main definitions

* `TauCeti.FiniteProjectiveRight.matrixEquivalenceFreeIso R ι κ`: the image of `R^(κ × ι)` under
  the matrix Morita equivalence is the free right module `(Matrix ι ι R)^κ`.

## Main results

* `TauCeti.FiniteProjectiveRight.matrixEquivalenceFreeIso_inv_comp_map_comp_hom_apply`: under
  these identifications, the image of a map of free modules, entry by entry.
* `TauCeti.FiniteProjectiveRight.autFreeEquiv_compGL_symm`: under this identification the
  Morita equivalence sends the action of `w` to the action of `(compGL κ ι R).symm w`.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter III, Lemma 1.6,
  for the Morita equivalence on invertible matrices, and Chapter II, Example 2.1.2, for the Morita
  equivalence of finitely generated projective modules over `R` and `Mₙ(R)`.
-/

public noncomputable section

open CategoryTheory Matrix MulOpposite

namespace TauCeti

universe u

variable (R : Type u) [Ring R] (ι κ : Type)

namespace FiniteProjectiveRight

/-- Rows of columns indexed by `κ × ι` are columns of `ι × ι` matrices indexed by `κ`: the row
`F` goes to the column `k ↦ (a, b) ↦ F b (k, a)`. -/
private def rowsAddEquiv : (ι → κ × ι → R) ≃+ (κ → Matrix ι ι R) where
  toFun F k a b := F b (k, a)
  invFun G b p := G p.1 p.2 b
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem rowsAddEquiv_apply (F : ι → κ × ι → R) (k : κ) (a b : ι) :
    rowsAddEquiv R ι κ F k a b = F b (k, a) :=
  (rfl)

private theorem rowsAddEquiv_symm_apply (G : κ → Matrix ι ι R) (b : ι) (p : κ × ι) :
    (rowsAddEquiv R ι κ).symm G b p = G p.1 p.2 b :=
  (rfl)

variable [Fintype ι] [DecidableEq ι]

/-- `rowsAddEquiv` carries the action of `Matrix ι ι R` on rows to right multiplication. -/
private theorem rowsAddEquiv_smul (A : Matrix ι ι R) (F : ι → κ × ι → R) :
    rowsAddEquiv R ι κ (fun j ↦ ∑ i, op (A i j) • F i) = op A • rowsAddEquiv R ι κ F := by
  ext k a b
  simp [rowsAddEquiv_apply, Matrix.mul_apply, MulOpposite.smul_eq_mul_unop]

variable [Nonempty ι]

/-- The matrix Morita equivalence sends the free right `R`-module `R^(κ × ι)` to the free right
`Matrix ι ι R`-module `(Matrix ι ι R)^κ`: a row `F` of columns goes to the column of matrices
`k ↦ (a, b) ↦ F b (k, a)`. -/
def matrixEquivalenceFreeIso [Finite κ] :
    (matrixEquivalence R ι).functor.obj (free R (κ × ι)) ≅ free (Matrix ι ι R) κ :=
  matrixEquivalenceObjIso _ _ (rowsAddEquiv R ι κ) (rowsAddEquiv_smul R ι κ)

variable {R ι κ} in
/-- **The matrix Morita equivalence on maps of free modules.** Read through the identifications
`TauCeti.FiniteProjectiveRight.matrixEquivalenceFreeIso`, the image of a map
`f : R^(κ × ι) ⟶ R^(κ' × ι)` under the matrix Morita equivalence sends a column `G` of matrices to
the column whose `k`-th matrix has `(a, b)` entry the `(k, a)` coordinate of `f` applied to the
column `(k', a') ↦ G k' a' b`. -/
theorem matrixEquivalenceFreeIso_inv_comp_map_comp_hom_apply {κ' : Type} [Finite κ] [Finite κ']
    (f : free R (κ × ι) ⟶ free R (κ' × ι)) (G : κ → Matrix ι ι R) (k : κ') (a b : ι) :
    ((matrixEquivalenceFreeIso R ι κ).inv ≫ (matrixEquivalence R ι).functor.map f ≫
        (matrixEquivalenceFreeIso R ι κ').hom).hom.hom G k a b =
      f.hom.hom (fun p ↦ G p.1 p.2 b) (k, a) := by
  rw [matrixEquivalenceFreeIso, matrixEquivalenceFreeIso,
    matrixEquivalenceObjIso_inv_comp_map_comp_hom_apply]
  rfl

section Free

variable {R ι κ} [Fintype κ] [DecidableEq κ]

/-- **The matrix Morita equivalence on invertible matrices.** Under the identification
`matrixEquivalenceFreeIso R ι κ` of the image of `R^(κ × ι)` with `(Matrix ι ι R)^κ`, the matrix
Morita equivalence sends the action of `w ∈ GL_(κ × ι)(R)` to the action of the invertible
`κ × κ` block matrix `(compGL κ ι R).symm w` whose flattening is `w`. -/
theorem autFreeEquiv_compGL_symm (w : GL (κ × ι) R) :
    (autFreeEquiv (Matrix ι ι R) κ ((compGL κ ι R).symm w)).asIso =
      (matrixEquivalenceFreeIso R ι κ).symm ≪≫
        (matrixEquivalence R ι).functor.mapIso (autFreeEquiv R (κ × ι) w).asIso ≪≫
          matrixEquivalenceFreeIso R ι κ := by
  refine Iso.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)))
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, matrixEquivalenceFreeIso,
    matrixEquivalenceObjIso_inv_comp_map_comp_hom_apply]
  ext k a b
  simp [rowsAddEquiv_apply, rowsAddEquiv_symm_apply, mulVec, dotProduct, Matrix.mul_apply,
    Fintype.sum_prod_type]

end Free

end FiniteProjectiveRight

end TauCeti
