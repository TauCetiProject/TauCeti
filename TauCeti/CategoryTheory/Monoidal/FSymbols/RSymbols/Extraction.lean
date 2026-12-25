/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Hexagon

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
* `TauCeti.FusionBasis.existsUnique_rSymbols`: the R-symbols with this property are unique.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.3, eq. (207) and Fig. 20.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Module Matrix

open scoped Kronecker

universe w v u u'

namespace TauCeti.FusionBasis

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

section Expresses

variable {I J K : Type*} [Fintype J] [Fintype K] {U V W D : C}

/-- The matrix `M` expresses the family `u` in the family `v` across the morphism `s`. -/
private def Expresses (s : U ⟶ V) (u : I → (U ⟶ D)) (v : J → (V ⟶ D)) (M : Matrix I J R) : Prop :=
  ∀ i, u i = s ≫ ∑ j, M i j • v j

/-- The matrix of a composite is the product of the matrices. -/
private theorem Expresses.comp {s : U ⟶ V} {t : V ⟶ W} {u : I → (U ⟶ D)} {v : J → (V ⟶ D)}
    {w : K → (W ⟶ D)} {M : Matrix I J R} {M' : Matrix J K R} (h : Expresses s u v M)
    (h' : Expresses t v w M') : Expresses (s ≫ t) u w (M * M') := by
  intro i
  rw [h i, Category.assoc]
  congr 1
  simp only [h' _, ← Linear.comp_smul, ← Preadditive.comp_sum, Finset.smul_sum, smul_smul,
    Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

/-- Two matrices expressing the same family in a basis across an isomorphism are equal. -/
private theorem Expresses.unique {s : U ⟶ V} [IsIso s] {u : I → (U ⟶ D)} (b : Basis J R (V ⟶ D))
    {M M' : Matrix I J R} (h : Expresses s u b M) (h' : Expresses s u b M') : M = M' := by
  ext i j
  have hi := (cancel_epi s).mp ((h i).symm.trans (h' i))
  simpa only [Basis.repr_sum_self] using congrArg (fun f ↦ b.repr f j) hi

end Expresses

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

private theorem expresses_braidWhiskerRight [MonoidalPreadditive C] [MonoidalLinear R C]
    (a b c d : ι) :
    Expresses ((β_ (S a) (S b)).hom ▷ S c) (φ.left a b c d) (φ.left b a c d)
      ((φ.preRSymbols P).braidWhiskerRight a b c d) := by
  rintro ⟨e, i, j⟩
  rw [Fintype.sum_sigma, Fintype.sum_eq_single e fun e' he ↦ Fintype.sum_eq_zero _ fun x ↦ by
    rw [PreRSymbols.braidWhiskerRight_eq, blockDiagonal'_apply_ne _ _ _ he.symm, zero_smul],
    Fintype.sum_prod_type, left_mk, φ.basis_eq_rMatrix a b e i]
  simp [PreRSymbols.braidWhiskerRight_eq, kroneckerMap_apply, Matrix.one_apply, preRSymbols,
    left_mk, sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
    Preadditive.comp_sum, comp_whiskerRight]

private theorem expresses_braidWhiskerLeft [MonoidalPreadditive C] [MonoidalLinear R C]
    (a b c d : ι) :
    Expresses (S a ◁ (β_ (S b) (S c)).hom) (φ.right a b c d) (φ.right a c b d)
      ((φ.preRSymbols P).braidWhiskerLeft a b c d) := by
  rintro ⟨f, k, l⟩
  rw [Fintype.sum_sigma, Fintype.sum_eq_single f fun f' hf ↦ Fintype.sum_eq_zero _ fun x ↦ by
    rw [PreRSymbols.braidWhiskerLeft_eq, blockDiagonal'_apply_ne _ _ _ hf.symm, zero_smul],
    Fintype.sum_prod_type, right_mk, φ.basis_eq_rMatrix b c f k]
  simp [PreRSymbols.braidWhiskerLeft_eq, kroneckerMap_apply, Matrix.one_apply, preRSymbols,
    right_mk, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Preadditive.comp_sum]

private theorem expresses_braidTensorRight (a b c d : ι) :
    Expresses (β_ (S a) (S b ⊗ S c)).hom (φ.right a b c d) (φ.left b c a d)
      ((φ.preRSymbols P).braidTensorRight a b c d) := by
  rintro ⟨f, k, l⟩
  rw [Fintype.sum_sigma, Fintype.sum_eq_single f fun f' hf ↦ Fintype.sum_eq_zero _ fun x ↦ by
    rw [PreRSymbols.braidTensorRight_eq, blockDiagonal'_apply_ne _ _ _ hf.symm, zero_smul],
    Fintype.sum_prod_type, Fintype.sum_eq_single k fun k' hk ↦ Fintype.sum_eq_zero _ fun m ↦ by
      simp [PreRSymbols.braidTensorRight_eq, hk.symm],
    right_mk, φ.basis_eq_rMatrix a f d l]
  simp [PreRSymbols.braidTensorRight_eq, kroneckerMap_apply, preRSymbols, left_mk,
    Preadditive.comp_sum]

private theorem expresses_braidTensorLeft (a b c d : ι) :
    Expresses (β_ (S a ⊗ S b) (S c)).hom (φ.left a b c d) (φ.right c a b d)
      ((φ.preRSymbols P).braidTensorLeft a b c d) := by
  rintro ⟨e, i, j⟩
  rw [Fintype.sum_sigma, Fintype.sum_eq_single e fun e' he ↦ Fintype.sum_eq_zero _ fun x ↦ by
    rw [PreRSymbols.braidTensorLeft_eq, blockDiagonal'_apply_ne _ _ _ he.symm, zero_smul],
    Fintype.sum_prod_type, Fintype.sum_eq_single i fun i' hi ↦ Fintype.sum_eq_zero _ fun m ↦ by
      simp [PreRSymbols.braidTensorLeft_eq, hi.symm],
    left_mk, φ.basis_eq_rMatrix e c d j]
  simp [PreRSymbols.braidTensorLeft_eq, kroneckerMap_apply, preRSymbols, right_mk,
    Preadditive.comp_sum]

variable [MonoidalPreadditive C] [MonoidalLinear R C] [HasFiniteBiproducts C]
  (hS : IsSplitSimpleFamily R S)

omit [BraidedCategory C] in
private theorem expresses_F (a b c d : ι) :
    Expresses (α_ (S a) (S b) (S c)).hom (φ.left a b c d) (φ.right a b c d)
      ((φ.fSymbols hS).F a b c d) :=
  φ.left_eq_fSymbols hS a b c d

omit [BraidedCategory C] in
private theorem expresses_Finv (a b c d : ι) :
    Expresses (α_ (S a) (S b) (S c)).inv (φ.right a b c d) (φ.left a b c d)
      ((φ.fSymbols hS).Finv a b c d) := fun y ↦ by
  rw [← associator_comp_right_eq_fSymbols, Iso.inv_hom_id_assoc]

/-- **The R-symbols of a fusion basis.** For a split simple family with a fusion basis in a braided
category, `R^{ab}_c` is the matrix of coordinates of the basis `φ^{ab→c}` in the braided basis
`(β_ (S a) (S b)).hom ≫ φ^{ba→c}` (`TauCeti.FusionBasis.basis_eq_rSymbols`). -/
def rSymbols : RSymbols (φ.fSymbols hS) where
  toPreRSymbols := φ.preRSymbols _
  hexagon_forward a b c := by
    refine (PreRSymbols.hexagonForwardAt_iff_mul _ a b c).mpr fun d ↦ ?_
    have h₁ := ((φ.expresses_F hS a b c d).comp
      (φ.expresses_braidTensorRight (φ.fSymbols hS) a b c d)).comp
        (φ.expresses_F hS b c a d)
    have h₂ := ((φ.expresses_braidWhiskerRight (φ.fSymbols hS) a b c d).comp
      (φ.expresses_F hS b a c d)).comp
        (φ.expresses_braidWhiskerLeft (φ.fSymbols hS) b a c d)
    rw [Category.assoc, ← BraidedCategory.hexagon_forward, ← Category.assoc] at h₂
    rw [← coe_rightBasis φ hS] at h₁ h₂
    exact Expresses.unique _ h₁ h₂
  hexagon_reverse a b c := by
    refine (PreRSymbols.hexagonReverseAt_iff_mul _ a b c).mpr fun d ↦ ?_
    have h₁ := ((φ.expresses_Finv hS a b c d).comp
      (φ.expresses_braidTensorLeft (φ.fSymbols hS) a b c d)).comp
        (φ.expresses_Finv hS c a b d)
    have h₂ := ((φ.expresses_braidWhiskerLeft (φ.fSymbols hS) a b c d).comp
      (φ.expresses_Finv hS a c b d)).comp
        (φ.expresses_braidWhiskerRight (φ.fSymbols hS) a c b d)
    rw [Category.assoc, ← BraidedCategory.hexagon_reverse, ← Category.assoc] at h₂
    rw [← coe_leftBasis φ hS] at h₁ h₂
    exact Expresses.unique _ h₁ h₂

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

/-- A matrix expressing a fusion basis in the braided one is the extracted R-matrix. -/
theorem eq_rSymbols_R_of_basis_eq {a b c : ι} {M : Matrix (Fin (N.N a b c)) (Fin (N.N b a c)) R}
    (h : ∀ i, φ.basis a b c i = ∑ j, M i j • ((β_ (S a) (S b)).hom ≫ φ.basis b a c j)) :
    M = (φ.rSymbols hS).R a b c := by
  ext i j
  have h' := (h i).symm.trans (φ.basis_eq_rSymbols hS a b c i)
  simp only [← braidedBasis_apply] at h'
  simpa only [Basis.repr_sum_self] using
    congrArg (fun f ↦ (φ.braidedBasis a b c).repr f j) h'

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
