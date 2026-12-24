/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.BassK1
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MoritaK1

/-!
# The Morita isomorphism of `K₁` comes from the Morita equivalence

For a ring `R` and a nonempty finite type `ι`, two Morita isomorphisms relate `R` with the matrix
ring `Matrix ι ι R`. On `K₀`, `TauCeti.KZero.matrixEquiv` is induced by the matrix Morita
equivalence `TauCeti.FiniteProjectiveRight.matrixEquivalence`, which sends a finitely generated
projective right `R`-module `P` to the module `P^ι` of rows. On `K₁`,
`TauCeti.AlgebraicK1.matrixEquiv` flattens invertible block matrices. This file shows that the
second is induced by the same equivalence of categories: through the identification
`TauCeti.FiniteProjectiveRight.bassK1Equiv` of Bass's `K₁` of finitely generated projective right
modules with algebraic `K₁`, the map that the equivalence induces on Bass's `K₁` is the inverse of
`TauCeti.AlgebraicK1.matrixEquiv`.

The key computation is on free modules. The equivalence sends `R^(κ × ι)` to the free right
module `(Matrix ι ι R)^κ`, by sending a row `F` of columns to the column of matrices
`k ↦ (a, b) ↦ F b (k, a)`, and under this identification it sends the action of an invertible
matrix `w` over `R` to the action of the block matrix `(compGL κ ι R).symm w` whose flattening is
`w`.

## Main definitions

* `TauCeti.FiniteProjectiveRight.matrixEquivalenceFreeIso R ι κ`: the image of `R^(κ × ι)` under
  the matrix Morita equivalence is the free right module `(Matrix ι ι R)^κ`.

## Main results

* `TauCeti.FiniteProjectiveRight.autFreeEquiv_compGL_symm`: under this identification the
  Morita equivalence sends the action of `w` to the action of `(compGL κ ι R).symm w`.
* `TauCeti.FiniteProjectiveRight.bassK1Equiv_mapEquiv_matrixEquivalence` and
  `TauCeti.FiniteProjectiveRight.mapEquiv_matrixEquivalence_bassK1Equiv_symm_ofMul`: Bass's `K₁`
  of the matrix Morita equivalence is the inverse of the Morita isomorphism
  `TauCeti.AlgebraicK1.matrixEquiv` of algebraic `K₁`.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter III, Lemma 1.6,
  Corollary 1.6.3 and §1, for Morita invariance of `K₁`, and Chapter II, Example 2.1.2, for the
  Morita equivalence of finitely generated projective modules over `R` and `Mₙ(R)`.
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

variable {R ι}

/-- **The Morita isomorphism of `K₁` is induced by the Morita equivalence.** Under the
identifications `TauCeti.FiniteProjectiveRight.bassK1Equiv` of Bass's `K₁` of finitely generated
projective right modules with algebraic `K₁`, the isomorphism of Bass groups induced by the matrix
Morita equivalence `TauCeti.FiniteProjectiveRight.matrixEquivalence` is the inverse of the Morita
isomorphism `TauCeti.AlgebraicK1.matrixEquiv`, which flattens invertible block matrices. -/
theorem bassK1Equiv_mapEquiv_matrixEquivalence (x : BassK1 (FiniteProjectiveRight R)) :
    bassK1Equiv (Matrix ι ι R) (BassK1.mapEquiv (matrixEquivalence R ι) x) =
      .ofMul ((AlgebraicK1.matrixEquiv R ι).symm (bassK1Equiv R x).toMul) := by
  -- Represent `x` by the action on `R^(Fin n × ι)` of the flattening of a block matrix `v`.
  obtain ⟨n, v, hv⟩ :=
    AlgebraicK1.exists_mk ((AlgebraicK1.matrixEquiv R ι).symm (bassK1Equiv R x).toMul)
  obtain rfl : x = BassK1.of (autFreeEquiv R (Fin n × ι) (compGL (Fin n) ι R v)).asIso := by
    rw [← bassK1Equiv_symm_ofMul_mkOfFintype, ← AlgebraicK1.matrixEquiv_mkOfFintype,
      AlgebraicK1.mkOfFintype_fin, hv, MulEquiv.apply_symm_apply, ofMul_toMul,
      AddEquiv.symm_apply_apply]
  rw [← hv, BassK1.mapEquiv_of, ← BassK1.of_conjugate (matrixEquivalenceFreeIso R ι (Fin n)),
    ← autFreeEquiv_compGL_symm, MulEquiv.symm_apply_apply, bassK1Equiv_of_autFreeEquiv,
    AlgebraicK1.mkOfFintype_fin]

/-- `TauCeti.FiniteProjectiveRight.bassK1Equiv_mapEquiv_matrixEquivalence` for the inverse
isomorphism, on the class of `x ∈ K₁(R)`: the matrix Morita equivalence sends the Bass class of `x`
to the Bass class of `(TauCeti.AlgebraicK1.matrixEquiv R ι).symm x ∈ K₁(Matrix ι ι R)`. -/
@[simp]
theorem mapEquiv_matrixEquivalence_bassK1Equiv_symm_ofMul (x : AlgebraicK1 R) :
    BassK1.mapEquiv (matrixEquivalence R ι) ((bassK1Equiv R).symm (.ofMul x)) =
      (bassK1Equiv (Matrix ι ι R)).symm (.ofMul ((AlgebraicK1.matrixEquiv R ι).symm x)) := by
  rw [AddEquiv.eq_symm_apply, bassK1Equiv_mapEquiv_matrixEquivalence, AddEquiv.apply_symm_apply,
    toMul_ofMul]

end FiniteProjectiveRight

end TauCeti
