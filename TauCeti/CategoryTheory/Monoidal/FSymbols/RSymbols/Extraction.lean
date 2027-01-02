/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Hexagon
import TauCeti.LinearAlgebra.Matrix.Kronecker.BlockDiagonal
import TauCeti.LinearAlgebra.Matrix.Module

/-!
# Extraction of R-symbols

Let `S : ι → C` be a split simple family in a braided monoidal `R`-linear category, with a fusion
basis `φ`. The morphisms `(β_ (S a) (S b)).hom ≫ φ^{ba→c}_j` form a second basis of the fusion space
`S a ⊗ S b ⟶ S c`, and the R-matrix `R^{ab}_c` expresses the basis `φ^{ab→c}` in it. The two hexagon
axioms of `C` give the two hexagon equations. So `C` determines exactly one
`TauCeti.RSymbols` for the F-symbols extracted in the same fusion basis.

In this convention the braiding acts on the fusion bases by the inverse R-matrix:
`(β_ (S a) (S b)).hom ≫ φ^{ba→c}_j = ∑ i, (R^{ab}_c)⁻¹[j,i] • φ^{ab→c}_i`. For example, if the
space `S a ⊗ S a ⟶ S c` has rank one and the braiding multiplies its basis vector by the imaginary
unit, then `R^{aa}_c` is the negative of the imaginary unit.

Each hexagon equation is a comparison of two ways to express one fusion basis of a triple tensor
product in another. The matrix of a composite of structure morphisms is the product of their
matrices, so the hexagon axiom becomes the matrix identity of
`TauCeti.CategoryTheory.Monoidal.FSymbols.Hexagon`.

## Main definitions

* `TauCeti.FusionBasis.rSymbols`: the R-symbols of a split simple family in a fusion basis.

## Main results

* `TauCeti.FusionBasis.basis_eq_rSymbols`: the defining property of the extracted R-symbols.
* `TauCeti.FusionBasis.braiding_comp_basis_eq_rSymbols` and
  `TauCeti.FusionBasis.braiding_inv_comp_basis_eq_rSymbols`: the braiding and its inverse act on the
  fusion bases by the inverse R-matrix and by the R-matrix.
* `TauCeti.FusionBasis.existsUnique_rSymbols`: the R-symbols with this property are unique.
* `TauCeti.FusionBasis.congrIso_rSymbols_R`: transporting the fusion basis along isomorphisms of the
  family does not change the extracted R-matrices.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.3, eq. (207) and Fig. 20.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Module Matrix

universe w v u u'

namespace TauCeti.FusionBasis

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
variable [MonoidalCategory C] [BraidedCategory C]
variable {ι : Type u'} {S : ι → C} {N : FusionRules ι} (φ : FusionBasis R S N)

/-- The braided fusion basis `(β_ (S a) (S b)).hom ≫ φ^{ba→c}_j` of `S a ⊗ S b ⟶ S c`. -/
def braidedBasis (a b c : ι) : Basis (Fin (N.N b a c)) R (S a ⊗ S b ⟶ S c) :=
  (φ.basis b a c).map (Linear.homCongr R (β_ (S a) (S b)).symm (Iso.refl _))

@[simp]
theorem braidedBasis_apply (a b c : ι) (j : Fin (N.N b a c)) :
    φ.braidedBasis a b c j = (β_ (S a) (S b)).hom ≫ φ.basis b a c j := by
  simp [braidedBasis, Linear.homCongr_apply]

/-- The R-matrix: the coordinates of the fusion basis in the braided fusion basis. -/
private def rMatrix (a b c : ι) : Matrix (Fin (N.N a b c)) (Fin (N.N b a c)) R :=
  ((φ.braidedBasis a b c).toMatrix (φ.basis a b c)).transpose

/-- The inverse R-matrix: the coordinates of the braided fusion basis in the fusion basis. -/
private def rInvMatrix (a b c : ι) : Matrix (Fin (N.N b a c)) (Fin (N.N a b c)) R :=
  ((φ.basis a b c).toMatrix (φ.braidedBasis a b c)).transpose

private theorem basis_eq_rMatrix (a b c : ι) (i : Fin (N.N a b c)) :
    φ.basis a b c i =
      ∑ j, φ.rMatrix a b c i j • ((β_ (S a) (S b)).hom ≫ φ.basis b a c j) := by
  conv_lhs => rw [← (φ.braidedBasis a b c).sum_repr (φ.basis a b c i)]
  simp [rMatrix, Basis.toMatrix_apply]

variable [Fintype ι] [DecidableEq ι]

/-- The coordinates of a fusion basis in the braided fusion basis, as pre-R-symbols. They do not
depend on the F-symbols `P`. -/
private def preRSymbols (P : FSymbols R N) : PreRSymbols P where
  R := φ.rMatrix
  Rinv := φ.rInvMatrix
  R_mul_Rinv a b c := by
    rw [rMatrix, rInvMatrix, ← Matrix.transpose_mul, Basis.toMatrix_mul_toMatrix_flip,
      Matrix.transpose_one]
  Rinv_mul_R a b c := by
    rw [rMatrix, rInvMatrix, ← Matrix.transpose_mul, Basis.toMatrix_mul_toMatrix_flip,
      Matrix.transpose_one]

variable (P : FSymbols R N)

/-! The four matrices of a braiding in the hexagons express one fusion basis of a triple tensor
product in another one, across the corresponding morphism of `C`. -/

private theorem left_eq_braidWhiskerRight [MonoidalPreadditive C] [MonoidalLinear R C]
    (a b c d : ι) (x : N.Left a b c d) :
    φ.left a b c d x = (β_ (S a) (S b)).hom ▷ S c ≫
      ∑ y, (φ.preRSymbols P).braidWhiskerRight a b c d x y • φ.left b a c d y := by
  obtain ⟨e, i, j⟩ := x
  rw [PreRSymbols.braidWhiskerRight_eq, Matrix.sum_blockDiagonal'_kronecker_one_smul, left_mk,
    φ.basis_eq_rMatrix a b e i]
  simp [preRSymbols, sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
    Preadditive.comp_sum]

private theorem right_eq_braidWhiskerLeft [MonoidalPreadditive C] [MonoidalLinear R C]
    (a b c d : ι) (x : N.Right a b c d) :
    φ.right a b c d x = S a ◁ (β_ (S b) (S c)).hom ≫
      ∑ y, (φ.preRSymbols P).braidWhiskerLeft a b c d x y • φ.right a c b d y := by
  obtain ⟨f, k, l⟩ := x
  rw [PreRSymbols.braidWhiskerLeft_eq, Matrix.sum_blockDiagonal'_kronecker_one_smul, right_mk,
    φ.basis_eq_rMatrix b c f k]
  simp [preRSymbols, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Preadditive.comp_sum]

private theorem right_eq_braidTensorRight (a b c d : ι) (x : N.Right a b c d) :
    φ.right a b c d x = (β_ (S a) (S b ⊗ S c)).hom ≫
      ∑ y, (φ.preRSymbols P).braidTensorRight a b c d x y • φ.left b c a d y := by
  obtain ⟨f, k, l⟩ := x
  rw [PreRSymbols.braidTensorRight_eq, Matrix.sum_blockDiagonal'_one_kronecker_smul, right_mk,
    φ.basis_eq_rMatrix a f d l]
  simp [preRSymbols, Preadditive.comp_sum]

private theorem left_eq_braidTensorLeft (a b c d : ι) (x : N.Left a b c d) :
    φ.left a b c d x = (β_ (S a ⊗ S b) (S c)).hom ≫
      ∑ y, (φ.preRSymbols P).braidTensorLeft a b c d x y • φ.right c a b d y := by
  obtain ⟨e, i, j⟩ := x
  rw [PreRSymbols.braidTensorLeft_eq, Matrix.sum_blockDiagonal'_one_kronecker_smul, left_mk,
    φ.basis_eq_rMatrix e c d j]
  simp [preRSymbols, Preadditive.comp_sum]

variable [MonoidalPreadditive C] [MonoidalLinear R C] [HasFiniteBiproducts C]
  (hS : IsSplitSimpleFamily R S)

omit [BraidedCategory C] in
private theorem right_eq_Finv (a b c d : ι) (y : N.Right a b c d) :
    φ.right a b c d y = (α_ (S a) (S b) (S c)).inv ≫
      ∑ x, (φ.fSymbols hS).Finv a b c d y x • φ.left a b c d x := by
  rw [← associator_comp_right_eq_fSymbols, Iso.inv_hom_id_assoc]

/-- **The R-symbols of a fusion basis.** For a split simple family with a fusion basis in a braided
category, `R^{ab}_c` is the matrix of coordinates of the basis `φ^{ab→c}` in the braided basis
`(β_ (S a) (S b)).hom ≫ φ^{ba→c}` (`TauCeti.FusionBasis.basis_eq_rSymbols`). -/
def rSymbols : RSymbols (φ.fSymbols hS) where
  toPreRSymbols := φ.preRSymbols _
  hexagon_forward a b c := by
    refine (PreRSymbols.hexagonForwardAt_iff_mul _ a b c).mpr fun d ↦ ?_
    ext x y
    -- The two sides of the hexagon express the left basis of `(S a ⊗ S b) ⊗ S c` in the right basis
    -- of `S b ⊗ (S c ⊗ S a)`, through the two products of matrices.
    have h₁ := φ.left_eq_fSymbols hS a b c d x
    have h₂ := φ.left_eq_braidWhiskerRight (φ.fSymbols hS) a b c d x
    simp only [φ.right_eq_braidTensorRight (φ.fSymbols hS) a b c d, φ.left_eq_fSymbols hS b c a d,
      ← Linear.comp_smul, ← Preadditive.comp_sum, ← Matrix.sum_mul_apply_smul] at h₁
    simp only [φ.left_eq_fSymbols hS b a c d, φ.right_eq_braidWhiskerLeft (φ.fSymbols hS) b a c d,
      ← Linear.comp_smul, ← Preadditive.comp_sum, ← Matrix.sum_mul_apply_smul] at h₂
    rw [← BraidedCategory.hexagon_forward_assoc, h₁] at h₂
    simp only [cancel_epi, ← coe_rightBasis φ hS] at h₂
    simpa only [Basis.repr_sum_self, Matrix.mul_assoc] using
      congrArg (fun f ↦ (φ.rightBasis hS b c a d).repr f y) h₂
  hexagon_reverse a b c := by
    refine (PreRSymbols.hexagonReverseAt_iff_mul _ a b c).mpr fun d ↦ ?_
    ext x y
    have h₁ := φ.right_eq_Finv hS a b c d x
    have h₂ := φ.right_eq_braidWhiskerLeft (φ.fSymbols hS) a b c d x
    simp only [φ.left_eq_braidTensorLeft (φ.fSymbols hS) a b c d, φ.right_eq_Finv hS c a b d,
      ← Linear.comp_smul, ← Preadditive.comp_sum, ← Matrix.sum_mul_apply_smul] at h₁
    simp only [φ.right_eq_Finv hS a c b d, φ.left_eq_braidWhiskerRight (φ.fSymbols hS) a c b d,
      ← Linear.comp_smul, ← Preadditive.comp_sum, ← Matrix.sum_mul_apply_smul] at h₂
    rw [← BraidedCategory.hexagon_reverse_assoc, h₁] at h₂
    simp only [cancel_epi, ← coe_leftBasis φ hS] at h₂
    simpa only [Basis.repr_sum_self, Matrix.mul_assoc] using
      congrArg (fun f ↦ (φ.leftBasis hS c a b d).repr f y) h₂

private theorem rSymbols_R : (φ.rSymbols hS).R = φ.rMatrix := (rfl)

private theorem rSymbols_Rinv : (φ.rSymbols hS).Rinv = φ.rInvMatrix := (rfl)

/-- **The defining property of the extracted R-symbols**: each fusion basis is expressed in the
braided one by the R-matrix. -/
theorem basis_eq_rSymbols (a b c : ι) (i : Fin (N.N a b c)) :
    φ.basis a b c i =
      ∑ j, (φ.rSymbols hS).R a b c i j • ((β_ (S a) (S b)).hom ≫ φ.basis b a c j) :=
  rSymbols_R φ hS ▸ φ.basis_eq_rMatrix a b c i

/-- The braided fusion basis in terms of the fusion basis, through the inverse R-matrix. -/
theorem braiding_comp_basis_eq_rSymbols (a b c : ι) (j : Fin (N.N b a c)) :
    (β_ (S a) (S b)).hom ≫ φ.basis b a c j =
      ∑ i, (φ.rSymbols hS).Rinv a b c j i • φ.basis a b c i := by
  rw [← braidedBasis_apply]
  conv_lhs => rw [← (φ.basis a b c).sum_repr (φ.braidedBasis a b c j)]
  simp only [rSymbols_Rinv, rInvMatrix, Matrix.transpose_apply, Basis.toMatrix_apply]

/-- The inverse braiding acts on the fusion bases by the R-matrix. -/
theorem braiding_inv_comp_basis_eq_rSymbols (a b c : ι) (i : Fin (N.N a b c)) :
    (β_ (S a) (S b)).inv ≫ φ.basis a b c i =
      ∑ j, (φ.rSymbols hS).R a b c i j • φ.basis b a c j := by
  rw [φ.basis_eq_rSymbols hS a b c i, Preadditive.comp_sum]
  simp only [Linear.comp_smul, Iso.inv_hom_id_assoc]

/-- A matrix expressing a fusion basis in the braided one is the extracted R-matrix. -/
theorem eq_rSymbols_R_of_basis_eq {a b c : ι} {M : Matrix (Fin (N.N a b c)) (Fin (N.N b a c)) R}
    (h : ∀ i, φ.basis a b c i = ∑ j, M i j • ((β_ (S a) (S b)).hom ≫ φ.basis b a c j)) :
    M = (φ.rSymbols hS).R a b c := by
  ext i j
  have h' := (h i).symm.trans (φ.basis_eq_rSymbols hS a b c i)
  simp only [← braidedBasis_apply] at h'
  simpa only [Basis.repr_sum_self] using
    congrArg (fun f ↦ (φ.braidedBasis a b c).repr f j) h'

/-- Transporting the fusion basis along isomorphisms of the family does not change the extracted
R-matrices. The statement is about `R`, because the two systems of R-symbols belong to F-symbols
that are equal only by `TauCeti.FusionBasis.congrIso_fSymbols`. -/
@[simp]
theorem congrIso_rSymbols_R {T : ι → C} (e : ∀ a, S a ≅ T a) (hT : IsSplitSimpleFamily R T) :
    ((φ.congrIso e).rSymbols hT).R = (φ.rSymbols hS).R := by
  symm
  refine funext₃ fun a b c ↦ (φ.congrIso e).eq_rSymbols_R_of_basis_eq hT fun i ↦ ?_
  simp only [congrIso_basis, φ.basis_eq_rSymbols hS a b c i, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, Category.assoc,
    BraidedCategory.braiding_naturality_assoc]

/-- R-symbols expressing each fusion basis in the braided one are the extracted R-symbols. -/
theorem eq_rSymbols_of_basis_eq {Q : RSymbols (φ.fSymbols hS)}
    (h : ∀ a b c i, φ.basis a b c i =
      ∑ j, Q.R a b c i j • ((β_ (S a) (S b)).hom ≫ φ.basis b a c j)) :
    Q = φ.rSymbols hS :=
  RSymbols.ext (funext₃ fun a b c ↦ φ.eq_rSymbols_R_of_basis_eq hS (h a b c))

/-- **Extraction of R-symbols.** For a split simple family with a fusion basis in a braided monoidal
linear category, there is exactly one R-symbols for the extracted F-symbols expressing each fusion
basis `φ^{ab→c}` in the braided one `(β_ (S a) (S b)).hom ≫ φ^{ba→c}`. -/
theorem existsUnique_rSymbols :
    ∃! Q : RSymbols (φ.fSymbols hS), ∀ a b c i, φ.basis a b c i =
      ∑ j, Q.R a b c i j • ((β_ (S a) (S b)).hom ≫ φ.basis b a c j) :=
  ⟨φ.rSymbols hS, φ.basis_eq_rSymbols hS, fun _ ↦ φ.eq_rSymbols_of_basis_eq hS⟩

end TauCeti.FusionBasis

end
