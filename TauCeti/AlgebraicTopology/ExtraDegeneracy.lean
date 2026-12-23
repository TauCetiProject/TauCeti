/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Extra degeneracies: constant objects, contracting homotopies and exactness

This file supplements `Mathlib.AlgebraicTopology.ExtraDegeneracy` with:
* `ExtraDegeneracy.const_homotopyEquiv_hom`, `ExtraDegeneracy.const_homotopyEquiv_inv`,
  `ExtraDegeneracy.const_homotopyEquiv_inv_naturality`: component formulas and naturality for the
  homotopy equivalence `(ExtraDegeneracy.const X).homotopyEquiv`.
* `ExtraDegeneracy.constAugment`, `ExtraDegeneracy.constSection`,
  `ExtraDegeneracy.constSection_comp_constAugment`: the natural retraction of
  `SimplicialObject.const C ⋙ alternatingFaceMapComplex C` onto `ChainComplex.single₀ C`.
* `ExtraDegeneracy.homotopy_zero`, `ExtraDegeneracy.homotopy_succ`: degree-`0` and
  positive-degree contracting homotopy identities for an arbitrary extra degeneracy in a
  preadditive category.
* `ExtraDegeneracy.exactAt_succ`, `ExtraDegeneracy.exact_d_hom_app_zero`: in an abelian category,
  an extra degeneracy makes the augmented alternating face map complex exact.
-/

public noncomputable section

universe v u

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy

/-- The forward map of `(ExtraDegeneracy.const X).homotopyEquiv` is the canonical augmentation
`AlternatingFaceMapComplex.ε.app (SimplicialObject.Augmented.const.obj X)`. -/
@[simp]
lemma const_homotopyEquiv_hom {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    (X : C) : (const X).homotopyEquiv.hom =
      AlgebraicTopology.AlternatingFaceMapComplex.ε.app
        (SimplicialObject.Augmented.const.obj X) := rfl

/-- The backward map of `(ExtraDegeneracy.const X).homotopyEquiv` is the canonical section
`(ChainComplex.fromSingle₀Equiv _ X).symm (𝟙 X)`. -/
@[simp]
lemma const_homotopyEquiv_inv {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    (X : C) : (const X).homotopyEquiv.inv = (ChainComplex.fromSingle₀Equiv
      ((AlgebraicTopology.alternatingFaceMapComplex C).obj
        ((SimplicialObject.const C).obj X)) X).symm (𝟙 X) := rfl

/-- Naturality of the inverse homotopy equivalence `(ExtraDegeneracy.const X).homotopyEquiv.inv`
with respect to morphisms `f : X ⟶ Y`. -/
@[reassoc]
lemma const_homotopyEquiv_inv_naturality {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] {X Y : C} (f : X ⟶ Y) :
    (ChainComplex.single₀ C).map f ≫ (const Y).homotopyEquiv.inv = (const X).homotopyEquiv.inv ≫
      (AlgebraicTopology.alternatingFaceMapComplex C).map ((SimplicialObject.const C).map f) := by
  ext; erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  simp only [const_homotopyEquiv_inv]
  rw [ChainComplex.fromSingle₀Equiv_symm_apply_f_zero,
    ChainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  simp only [ChainComplex.single₀_map_f_zero]; erw [Category.comp_id, Category.id_comp]; rfl

/-- The natural augmentation from the alternating face map complex of a constant simplicial
object to `ChainComplex.single₀`. -/
def constAugment {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] :
    SimplicialObject.const C ⋙ AlgebraicTopology.alternatingFaceMapComplex C ⟶
      ChainComplex.single₀ C :=
  Functor.whiskerLeft SimplicialObject.Augmented.const AlgebraicTopology.AlternatingFaceMapComplex.ε

/-- At `X : C`, `constAugment` evaluates to the canonical augmentation on `const.obj X`. -/
@[simp]
lemma constAugment_app {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] (X : C) :
    (constAugment (C := C)).app X =
      AlgebraicTopology.AlternatingFaceMapComplex.ε.app
        (SimplicialObject.Augmented.const.obj X) := (rfl)

/-- The natural section from `ChainComplex.single₀` into the alternating face map complex of a
constant simplicial object, given componentwise by `(ExtraDegeneracy.const X).homotopyEquiv.inv`. -/
def constSection {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] :
    ChainComplex.single₀ C ⟶
      SimplicialObject.const C ⋙ AlgebraicTopology.alternatingFaceMapComplex C where
  app X := (const X).homotopyEquiv.inv
  naturality _ _ f := const_homotopyEquiv_inv_naturality f

/-- At `X : C`, `constSection` evaluates to `(ChainComplex.fromSingle₀Equiv _ X).symm (𝟙 X)`. -/
@[simp]
lemma constSection_app {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] (X : C) :
    (constSection (C := C)).app X = (ChainComplex.fromSingle₀Equiv
      ((AlgebraicTopology.alternatingFaceMapComplex C).obj
        ((SimplicialObject.const C).obj X)) X).symm (𝟙 X) := (rfl)

/-- `constSection` is a right inverse to `constAugment`. -/
@[reassoc (attr := simp)]
lemma constSection_comp_constAugment {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] : (constSection (C := C)) ≫ constAugment = 𝟙 (ChainComplex.single₀ C) := by
  refine NatTrans.ext (funext fun X ↦ ?_); ext
  rw [NatTrans.comp_app, HomologicalComplex.comp_f, constSection_app, constAugment_app,
    ChainComplex.fromSingle₀Equiv_symm_apply_f_zero,
    AlgebraicTopology.AlternatingFaceMapComplex.ε_app_f_zero]; simp

/-- Degree-`0` contracting homotopy identity for an extra degeneracy on an augmented simplicial
object in a preadditive category. -/
lemma homotopy_zero {C : Type u} [Category.{v} C] [Preadditive C]
    {X : SimplicialObject.Augmented C} (ed : ExtraDegeneracy X) :
    (X.hom.app (op ⦋0⦌) ≫ ed.s' : X.left _⦋0⦌ ⟶ X.left _⦋0⦌) +
      (ed.s 0 ≫ (AlgebraicTopology.AlternatingFaceMapComplex.obj X.left).d 1 0 :
        X.left _⦋0⦌ ⟶ X.left _⦋0⦌) =
      𝟙 (X.left _⦋0⦌) := by
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  simp [Fin.sum_univ_two, ed.s_comp_δ₀, ed.s₀_comp_δ₁]

/-- Positive-degree contracting homotopy identity for an extra degeneracy on an augmented simplicial
object in a preadditive category. -/
lemma homotopy_succ {C : Type u} [Category.{v} C] [Preadditive C]
    {X : SimplicialObject.Augmented C} (ed : ExtraDegeneracy X) (m : ℕ) :
    ((AlgebraicTopology.AlternatingFaceMapComplex.obj X.left).d (m + 1) m ≫ ed.s m :
        X.left _⦋m + 1⦌ ⟶ X.left _⦋m + 1⦌) +
      (ed.s (m + 1) ≫ (AlgebraicTopology.AlternatingFaceMapComplex.obj X.left).d (m + 2) (m + 1) :
        X.left _⦋m + 1⦌ ⟶ X.left _⦋m + 1⦌) =
      𝟙 (X.left _⦋m + 1⦌) := by
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq,
    AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  simp [Fin.sum_univ_succ (n := m + 2), Preadditive.sum_comp, Preadditive.comp_sum,
    ed.s_comp_δ₀, ed.s_comp_δ, pow_succ]

/-- The augmentation of an augmented simplicial object vanishes on the boundaries of its alternating
face map complex. -/
@[reassoc]
lemma _root_.AlgebraicTopology.AlternatingFaceMapComplex.d_comp_hom_app_zero {C : Type u}
    [Category.{v} C] [Preadditive C] (X : SimplicialObject.Augmented C) :
    (AlgebraicTopology.AlternatingFaceMapComplex.obj X.left).d 1 0 ≫ X.hom.app (op ⦋0⦌) = 0 := by
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq, Fin.sum_univ_two, Fin.val_zero,
    pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, one_smul, Preadditive.add_comp,
    Preadditive.neg_comp, SimplicialObject.δ_naturality, SimplicialObject.δ_naturality]
  -- Both faces of the constant simplicial object `X.right` are the identity.
  exact add_neg_cancel _

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] {X : SimplicialObject.Augmented C}

/-- If an augmented simplicial object of an abelian category has an extra degeneracy, then its
alternating face map complex is exact in positive degrees. -/
lemma exactAt_succ (ed : ExtraDegeneracy X) (n : ℕ) :
    (AlgebraicTopology.AlternatingFaceMapComplex.obj X.left).ExactAt (n + 1) :=
  (exactAt_iff_of_quasiIsoAt ed.homotopyEquiv.hom (n + 1)).2
    (ChainComplex.exactAt_succ_single_obj _ n)

/-- If an augmented simplicial object of an abelian category has an extra degeneracy, then its
alternating face map complex is exact in degree zero, at the kernel of the augmentation. -/
lemma exact_d_hom_app_zero (ed : ExtraDegeneracy X) :
    (ShortComplex.mk _ _
      (AlgebraicTopology.AlternatingFaceMapComplex.d_comp_hom_app_zero X)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A x hx
  refine ⟨A, 𝟙 A, inferInstance, x ≫ ed.s 0, ?_⟩
  have h := congrArg (x ≫ ·) (homotopy_zero ed)
  simp only [Preadditive.comp_add] at h
  rw [← Category.assoc x, hx, zero_comp, zero_add] at h
  exact (Category.id_comp x).trans
    ((Category.comp_id x).symm.trans (h.symm.trans (Category.assoc _ _ _).symm))

end Abelian

end CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy
