/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.CategoryTheory.Monoidal.Closed.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed

/-!
# Duals of line bundles

The internal-Hom dual of an invertible sheaf is again invertible. Evaluation identifies the
tensor product of a line bundle with its dual with the trivial line bundle, so tensoring on the
right by `L.dual` is an autoequivalence of `X.Modules`. Twisting a morphism `φ : L₁ ⟶ L₂` of line
bundles by `L₂.dual` therefore yields an `𝒪_X`-linear functional `L₁ ⊗ L₂.dual ⟶ 𝒪_X` that vanishes
or is a monomorphism exactly when `φ` does, and whose cokernel is `(cokernel φ) ⊗ L₂.dual`.

## Main declarations

* `InvertibleSheaf.dual` is the dual line bundle;
* `InvertibleSheaf.dualCongr` transports an isomorphism through duality;
* `InvertibleSheaf.evaluationDualIsoSheaf` and `InvertibleSheaf.evaluationDualIso` package
  internal-Hom evaluation as isomorphisms into the structure sheaf;
* `InvertibleSheaf.evaluationEquiv` identifies global sections with functionals on the dual;
* `InvertibleSheaf.tensorDualIso` identifies `L ⊗ L.dual` with the trivial line bundle;
* `InvertibleSheaf.tensorDualIhomIso` identifies `N ⊗ L.dual` with `𝓗om(L, N)`, and
  `InvertibleSheaf.tensorDualEvaluation` evaluates this internal Hom on the line bundle;
* `AlgebraicGeometry.Scheme.Modules.monoidalIsInvertible`: an invertible `𝒪_X`-module is an
  invertible object of the monoidal category `X.Modules`;
* `InvertibleSheaf.tensorRightDualEquivalence` is the autoequivalence `- ⊗ L.dual` of `X.Modules`;
* `InvertibleSheaf.homEquivUnitHom` identifies morphisms `L ⟶ M` with morphisms
  `𝒪_X ⟶ M ⊗ L.dual`;
* `InvertibleSheaf.twistedToUnit` twists a morphism `φ : L₁.obj ⟶ L₂.obj` into a functional
  `(L₁ ⊗ L₂.dual).obj ⟶ 𝟙_ X.Modules`, with `twistedToUnit_eq_zero_iff`, `mono_twistedToUnit_iff`,
  and `cokernelTwistedToUnitIso`.

These constructions supply inverses for the Picard group of a scheme and relate morphisms of line
bundles to ideal sheaves.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed TopologicalSpace

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

/-- The internal Hom from an invertible `𝒪_X`-module to `𝒪_X` is invertible. This specializes
`SheafOfModules.IsInvertible.dual` to `X.Modules` for typeclass search. -/
instance (priority := 100) _root_.AlgebraicGeometry.Scheme.Modules.isInvertible_ihom_unit
    {X : Scheme.{u}} (M : X.Modules) [SheafOfModules.isInvertible X M] :
    SheafOfModules.isInvertible X ((ihom M).obj (𝟙_ X.Modules)) :=
  SheafOfModules.IsInvertible.dual M

namespace InvertibleSheaf

variable {X : Scheme.{u}}

/-- The dual line bundle, defined as the internal Hom into the structure sheaf. -/
def dual (L : InvertibleSheaf X) : InvertibleSheaf X := by
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  exact ⟨L.obj.dual, SheafOfModules.IsInvertible.dual L.obj⟩

/-- The underlying sheaf of the dual line bundle is the internal-Hom dual. -/
@[simp]
lemma dual_obj (L : InvertibleSheaf X) :
    (dual L).obj = L.obj.dual :=
  (rfl)

/-- The sheaf isomorphism underlying transport through duality. -/
def dualCongrIso {L K : InvertibleSheaf X} (e : L ≅ K) :
    @Iso X.Modules _ (dual L).obj (dual K).obj :=
  eqToIso (dual_obj L) ≪≫
    ((SheafOfModules.isInvertible X).ι.mapIso e).ihomCongrLeft.app (𝟙_ X.Modules) ≪≫
    (eqToIso (dual_obj K)).symm

/-- The forward map of `dualCongrIso` is the internal-Hom map induced by precomposition with the
inverse isomorphism, transported to the underlying sheaves of the dual line bundles. -/
lemma dualCongrIso_hom {L K : InvertibleSheaf X} (e : L ≅ K) :
    (dualCongrIso e).hom =
      (eqToIso (dual_obj L)).hom ≫
        (((SheafOfModules.isInvertible X).ι.mapIso e).ihomCongrLeft.app (𝟙_ X.Modules)).hom ≫
        (eqToIso (dual_obj K)).inv :=
  (rfl)

/-- The inverse map of `dualCongrIso` is the internal-Hom map induced by precomposition with the
forward isomorphism, transported to the underlying sheaves of the dual line bundles. -/
lemma dualCongrIso_inv {L K : InvertibleSheaf X} (e : L ≅ K) :
    (dualCongrIso e).inv =
      (eqToIso (dual_obj K)).hom ≫
        (((SheafOfModules.isInvertible X).ι.mapIso e).ihomCongrLeft.app (𝟙_ X.Modules)).inv ≫
        (eqToIso (dual_obj L)).inv :=
  (rfl)

/-- An isomorphism of line bundles induces an isomorphism of their duals. -/
def dualCongr {L K : InvertibleSheaf X} (e : L ≅ K) : dual L ≅ dual K :=
  ObjectProperty.isoMk _ (dualCongrIso e)

@[simp]
lemma dualCongr_hom_hom {L K : InvertibleSheaf X} (e : L ≅ K) :
    (dualCongr e).hom.hom = (dualCongrIso e).hom :=
  (rfl)

@[simp]
lemma dualCongr_inv_hom {L K : InvertibleSheaf X} (e : L ≅ K) :
    (dualCongr e).inv.hom = (dualCongrIso e).inv :=
  (rfl)

/-- Transport through duality preserves identity isomorphisms. -/
@[simp]
lemma dualCongr_refl (L : InvertibleSheaf X) :
    dualCongr (Iso.refl L) = Iso.refl L.dual := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp only [dualCongr_hom_hom, dualCongrIso_hom, Functor.mapIso_refl, Iso.ihomCongrLeft_refl]
  -- The transports along `dual_obj` are identities by the definition of the dual bundle.
  rfl

/-- Transport through duality preserves composition of isomorphisms. -/
@[simp]
lemma dualCongr_trans {L K M : InvertibleSheaf X} (e : L ≅ K) (e' : K ≅ M) :
    dualCongr (e ≪≫ e') = dualCongr e ≪≫ dualCongr e' := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp only [dualCongr_hom_hom, dualCongrIso_hom, Iso.trans_hom,
    ObjectProperty.FullSubcategory.comp_hom, Functor.mapIso_trans,
    Iso.ihomCongrLeft_trans, NatIso.trans_app]
  -- The transports along `dual_obj` are identities by the definition of the dual bundle.
  rfl

/-- Evaluation of a line bundle against its internal-Hom dual, as an isomorphism of sheaves. -/
def evaluationDualIsoSheaf (L : InvertibleSheaf X) :
    L.obj ⊗ L.obj.dual ≅ SheafOfModules.unit X.ringCatSheaf :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let evaluation := (ihom.ev L.obj).app (SheafOfModules.unit X.ringCatSheaf)
  @asIso _ _ _ _ evaluation
    (SheafOfModules.isIso_evaluation_dual_of_isInvertible (R := X.sheaf) L.obj)

/-- The forward map of `evaluationDualIsoSheaf` is internal-Hom evaluation. -/
@[simp]
lemma evaluationDualIsoSheaf_hom (L : InvertibleSheaf X) :
    (evaluationDualIsoSheaf L).hom =
      (ihom.ev L.obj).app (SheafOfModules.unit X.ringCatSheaf) :=
  (rfl)

/-- The sheaf isomorphism underlying evaluation of a line bundle against its dual. -/
def tensorDualIsoSheaf (L : InvertibleSheaf X) :
    @Iso (SheafOfModules X.ringCatSheaf) _
      (tensorProduct L (dual L)).obj (trivial X).obj :=
  eqToIso (tensorProduct_obj L (dual L)) ≪≫
    SheafOfModules.tensorProductCongrRight X.sheaf (eqToIso (dual_obj L)) ≪≫
    SheafOfModules.tensorProductIso X.sheaf L.obj L.obj.dual ≪≫
    (L.obj.tensorUnderlyingIso L.obj.dual).symm ≪≫ evaluationDualIsoSheaf L ≪≫
    (trivialObjIsoUnit X).symm

/-- The forward map of `tensorDualIsoSheaf` is the tensor comparison followed by internal-Hom
evaluation and the identification of the tensor unit with the trivial line bundle. -/
lemma tensorDualIsoSheaf_hom (L : InvertibleSheaf X) :
    (tensorDualIsoSheaf L).hom =
      (eqToIso (tensorProduct_obj L (dual L))).hom ≫
        (SheafOfModules.tensorProductCongrRight X.sheaf (eqToIso (dual_obj L))).hom ≫
        (SheafOfModules.tensorProductIso X.sheaf L.obj L.obj.dual).hom ≫
        (L.obj.tensorUnderlyingIso L.obj.dual).inv ≫
        (ihom.ev L.obj).app (SheafOfModules.unit X.ringCatSheaf) ≫
        (trivialObjIsoUnit X).inv :=
  (rfl)

/-- The inverse map of `tensorDualIsoSheaf` is the inverse evaluation map, transported back
through the tensor and trivial-bundle comparisons. -/
lemma tensorDualIsoSheaf_inv (L : InvertibleSheaf X) :
    (tensorDualIsoSheaf L).inv =
      (trivialObjIsoUnit X).hom ≫ (evaluationDualIsoSheaf L).inv ≫
        (L.obj.tensorUnderlyingIso L.obj.dual).hom ≫
        (SheafOfModules.tensorProductIso X.sheaf L.obj L.obj.dual).inv ≫
        (SheafOfModules.tensorProductCongrRight X.sheaf (eqToIso (dual_obj L))).inv ≫
        (eqToIso (tensorProduct_obj L (dual L))).inv :=
  (rfl)

/-- Tensoring a line bundle with its dual gives the trivial line bundle. -/
def tensorDualIso (L : InvertibleSheaf X) : tensorProduct L (dual L) ≅ trivial X :=
  ObjectProperty.isoMk _ (tensorDualIsoSheaf L)

@[simp]
lemma tensorDualIso_hom_hom (L : InvertibleSheaf X) :
    (tensorDualIso L).hom.hom = (tensorDualIsoSheaf L).hom :=
  (rfl)

@[simp]
lemma tensorDualIso_inv_hom (L : InvertibleSheaf X) :
    (tensorDualIso L).inv.hom = (tensorDualIsoSheaf L).inv :=
  (rfl)

/-- Evaluation of a line bundle against its dual, as an isomorphism `L ⊗ L∨ ≅ 𝒪_X` in
`X.Modules`. -/
def evaluationDualIso (L : InvertibleSheaf X) :
    L.obj ⊗ (dual L).obj ≅ 𝟙_ X.Modules :=
  eqToIso (congrArg (L.obj ⊗ ·) (dual_obj L)) ≪≫ evaluationDualIsoSheaf L

/-- The forward map of `evaluationDualIso` is internal-Hom evaluation transported along
`dual_obj`. -/
lemma evaluationDualIso_hom (L : InvertibleSheaf X) :
    (evaluationDualIso L).hom =
      (eqToIso (congrArg (L.obj ⊗ ·) (dual_obj L))).hom ≫ (evaluationDualIsoSheaf L).hom :=
  (rfl)

/-- The inverse map of `evaluationDualIso` is the inverse of internal-Hom evaluation transported
along `dual_obj`. -/
lemma evaluationDualIso_inv (L : InvertibleSheaf X) :
    (evaluationDualIso L).inv =
      (evaluationDualIsoSheaf L).inv ≫ (eqToIso (congrArg (L.obj ⊗ ·) (dual_obj L))).inv :=
  (rfl)

private theorem evaluation_congr (M N : X.Modules) (e : M ≅ N) {M' N' : X.Modules}
    (hM : M' = (ihom M).obj (𝟙_ X.Modules)) (hN : N' = (ihom N).obj (𝟙_ X.Modules)) :
    (e.hom ⊗ₘ (eqToHom hM ≫ e.ihomCongrLeft.hom.app (𝟙_ X.Modules) ≫ eqToHom hN.symm)) ≫
        eqToHom (congrArg (N ⊗ ·) hN) ≫ (ihom.ev N).app (𝟙_ X.Modules) =
      eqToHom (congrArg (M ⊗ ·) hM) ≫ (ihom.ev M).app (𝟙_ X.Modules) := by
  subst M' N'
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
    e.ihomCongrLeft_hom_app_comp_ev (𝟙_ X.Modules)

/-- Evaluation on underlying modules commutes with transport by a line bundle isomorphism
and the induced isomorphism of its duals. -/
@[reassoc]
theorem evaluationDualIso_naturality {L K : InvertibleSheaf X} (e : L ≅ K) :
    (e.hom.hom ⊗ₘ (dualCongr e).hom.hom) ≫ (evaluationDualIso K).hom =
      (evaluationDualIso L).hom := by
  simp only [dualCongr_hom_hom, dualCongrIso_hom, Iso.app_hom,
    evaluationDualIso_hom, evaluationDualIsoSheaf_hom, eqToIso.hom]
  exact evaluation_congr L.obj K.obj ((SheafOfModules.isInvertible X).ι.mapIso e)
    (dual_obj L) (dual_obj K)

section Evaluation

open _root_.AlgebraicGeometry.Scheme.Modules

variable (L : InvertibleSheaf X)

/-- Global sections of a line bundle correspond to functionals on its internal-Hom dual by
evaluation at the section. -/
def evaluationEquiv :
    Γ(L.obj, ⊤) ≃ ((ihom L.obj).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules) :=
  L.obj.unitHomEquivTop.symm.trans (dualHomUnitEquiv L.obj).symm

/-- Evaluation at a section is obtained by identifying the section with a morphism out of the
structure sheaf and then dualizing that morphism. -/
theorem evaluationEquiv_apply (s : Γ(L.obj, ⊤)) :
    L.evaluationEquiv s = (dualHomUnitEquiv L.obj).symm (L.obj.unitHomEquivTop.symm s) :=
  (rfl)

open Opposite in
/-- Evaluation at a global section applies a local functional to its restriction. -/
theorem evaluationEquiv_app (s : Γ(L.obj, ⊤)) (U : X.Opens)
    (φ : Γ((ihom L.obj).obj (𝟙_ X.Modules), U)) :
    (L.evaluationEquiv s).app U φ =
      (L.obj.ihomObjEquiv (𝟙_ X.Modules) U φ).val.app (op (Over.mk (𝟙 U)))
        (L.obj.presheaf.map U.leTop.op s) := by
  let D := (ihom L.obj).obj (𝟙_ X.Modules)
  have hunit : (λ_ D).inv.app U φ = tmulRight (𝟙_ X.Modules) φ (1 : Γ(X, U)) := by
    apply (ConcreteCategory.bijective_of_isIso ((λ_ D).hom.app U)).injective
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.inv_hom_id, Hom.id_app,
      ConcreteCategory.id_apply]
    simp only [leftUnitor_hom_app_tmulRight, one_smul]
  let t : 𝟙_ X.Modules ⟶ L.obj := L.obj.unitHomEquivTop.symm s
  have he : L.evaluationEquiv s = (λ_ D).inv ≫ t ▷ D ≫ (ihom.ev L.obj).app (𝟙_ X.Modules) :=
    (L.evaluationEquiv_apply s).trans (dualHomUnitEquiv_symm_apply L.obj t)
  rw [he, Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, hunit]
  refine (congrArg (((ihom.ev L.obj).app (𝟙_ X.Modules)).app U)
    (whiskerRight_app_tmulRight (𝟙_ X.Modules) t φ (1 : Γ(X, U)))).trans ?_
  have ht : t.app U (1 : Γ(X, U)) = L.obj.presheaf.map U.leTop.op s :=
    (L.obj.unitHomEquivTop_symm_val_app s U 1).trans (one_smul _ _)
  rw [ht, tmulRight_apply]
  exact SheafOfModules.ihom_ev_app_tmul (R := X.sheaf) L.obj (𝟙_ X.Modules) U _ φ

/-- The global section corresponding to a functional on the internal-Hom dual is obtained by
dualizing the functional to a morphism out of the structure sheaf and taking its corresponding
global section. -/
theorem evaluationEquiv_symm_apply (φ : (ihom L.obj).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules) :
    L.evaluationEquiv.symm φ = L.obj.unitHomEquivTop (dualHomUnitEquiv L.obj φ) :=
  (rfl)

/-- Evaluation at the zero section is the zero functional. -/
@[simp]
theorem evaluationEquiv_zero : L.evaluationEquiv 0 = 0 := by
  apply L.evaluationEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  exact ((congrArg L.obj.unitHomEquivTop (dualHomUnitEquiv_zero L.obj)).trans
    (unitHomEquivTop_zero L.obj)).symm

/-- Evaluation at `a • s` is evaluation at `s` followed by multiplication by `a`. -/
theorem evaluationEquiv_smul (a : Γ(X, ⊤)) (s : Γ(L.obj, ⊤)) :
    L.evaluationEquiv (a • s) = L.evaluationEquiv s ≫ globalSectionsSmul _ a := by
  let t := L.obj.unitHomEquivTop.symm s
  have h : L.obj.unitHomEquivTop.symm (a • s) = t ≫ L.obj.globalSectionsSmul a := by
    rw [unitHomEquivTop_symm_comp, globalSectionsSmul_app_top_apply]
  -- The two sides are compared in `𝟙_ X.Modules ⟶ L.obj`, which `rw` does not identify with the
  -- type of morphisms out of `SheafOfModules.unit`.
  refine (congrArg (dualHomUnitEquiv L.obj).symm h).trans
    ((dualHomUnitEquiv L.obj).symm_apply_eq.mpr ?_)
  exact ((dualHomUnitEquiv_comp_globalSectionsSmul L.obj _ a).trans
    (congrArg (· ≫ L.obj.globalSectionsSmul a) ((dualHomUnitEquiv L.obj).apply_symm_apply t))).symm

end Evaluation

/-- The dual-tensor comparison identifies `N ⊗ L⁻¹` with `𝓗om(L, N)`. -/
def tensorDualIhomIso (L : InvertibleSheaf X) (N : X.Modules) :
    N ⊗ L.dual.obj ≅ (ihom (C := X.Modules) L.obj).obj N :=
  have : L.obj.IsLocallyFree := Scheme.Modules.isLocallyFree_of_isInvertible L.obj
  have : IsIso (dualTensorIhom (C := X.Modules) L.obj) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree L.obj
  (β_ N L.dual.obj) ≪≫ eqToIso (congrArg (· ⊗ N) (dual_obj L)) ≪≫
    (asIso (dualTensorIhom (C := X.Modules) L.obj)).app N

/-- The forward map braids the tensor factors and applies the dual-tensor comparison. -/
lemma tensorDualIhomIso_hom (L : InvertibleSheaf X) (N : X.Modules) :
    (L.tensorDualIhomIso N).hom =
      (β_ N L.dual.obj).hom ≫ eqToHom (congrArg (· ⊗ N) (dual_obj L)) ≫
        (dualTensorIhom (C := X.Modules) L.obj).app N :=
  (rfl)

/-- The dual-tensor comparison is natural in the target of the internal Hom. -/
@[reassoc]
lemma tensorDualIhomIso_hom_naturality (L : InvertibleSheaf X) {M N : X.Modules} (g : M ⟶ N) :
    g ▷ L.dual.obj ≫ (L.tensorDualIhomIso N).hom =
      (L.tensorDualIhomIso M).hom ≫ (ihom (C := X.Modules) L.obj).map g := by
  simp only [tensorDualIhomIso_hom, Category.assoc, BraidedCategory.braiding_naturality_left_assoc]
  -- The dual and the internal Hom use definitionally equal presentations of the module sheaf.
  erw [eqToHom_naturality_assoc (fun D : X.Modules ↦ D ◁ g) (dual_obj L),
    Category.assoc (eqToHom (congrArg (· ⊗ M) (dual_obj L))),
    (dualTensorIhom (C := X.Modules) L.obj).naturality g]
  erw [eqToHom_refl, Category.id_comp, Category.assoc]

/-- Evaluation of the twisted dual of `L` on `L`. -/
def tensorDualEvaluation (L : InvertibleSheaf X) (N : X.Modules) :
    L.obj ⊗ (N ⊗ L.dual.obj) ⟶ N :=
  L.obj ◁ (L.tensorDualIhomIso N).hom ≫ (ihom.ev (C := X.Modules) L.obj).app N

/-- Evaluation of the twisted dual uses the dual-tensor comparison followed by internal-Hom
evaluation. -/
lemma tensorDualEvaluation_def (L : InvertibleSheaf X) (N : X.Modules) :
    L.tensorDualEvaluation N =
      L.obj ◁ (L.tensorDualIhomIso N).hom ≫ (ihom.ev (C := X.Modules) L.obj).app N :=
  (rfl)

/-- An invertible `𝒪_X`-module is an invertible object of the monoidal category `X.Modules`: its
tensor inverse is the dual. -/
instance (priority := 100) _root_.AlgebraicGeometry.Scheme.Modules.monoidalIsInvertible
    (M : X.Modules) [SheafOfModules.isInvertible X M] :
    MonoidalCategory.IsInvertible (C := X.Modules) M :=
  let L : InvertibleSheaf X := ⟨M, inferInstance⟩
  .of_tensorIso (evaluationDualIso L) (β_ L.dual.obj M ≪≫ evaluationDualIso L)

/-- Tensoring on the right by the dual of a line bundle is an autoequivalence of `X.Modules`,
with inverse given by tensoring on the right by the line bundle itself. -/
def tensorRightDualEquivalence (L : InvertibleSheaf X) : X.Modules ≌ X.Modules :=
  MonoidalCategory.tensorRightEquivalenceOfIso
    (β_ (dual L).obj L.obj ≪≫ evaluationDualIso L) (evaluationDualIso L)

/-- The forward functor of `tensorRightDualEquivalence L` is tensoring on the right by
`(dual L).obj`. -/
@[simp]
lemma tensorRightDualEquivalence_functor (L : InvertibleSheaf X) :
    (tensorRightDualEquivalence L).functor = tensorRight (dual L).obj :=
  (rfl)

/-- The inverse functor of `tensorRightDualEquivalence L` is tensoring on the right by `L.obj`. -/
@[simp]
lemma tensorRightDualEquivalence_inverse (L : InvertibleSheaf X) :
    (tensorRightDualEquivalence L).inverse = tensorRight L.obj :=
  (rfl)

/-- Tensoring on the right by a line bundle is an equivalence. -/
instance (L : InvertibleSheaf X) : (tensorRight L.obj).IsEquivalence := by
  rw [← tensorRightDualEquivalence_inverse]
  infer_instance

/-- Tensoring with the dual of a line bundle `L` identifies morphisms `L ⟶ M` with morphisms
`𝒪_X ⟶ M ⊗ L^∨`, that is with global sections of the twist `M ⊗ L^∨`. -/
def homEquivUnitHom (L : InvertibleSheaf X) (M : X.Modules) :
    (L.obj ⟶ M) ≃ (𝟙_ X.Modules ⟶ M ⊗ L.dual.obj) :=
  curryHomEquiv'.trans ((Iso.refl _).homCongr (L.tensorDualIhomIso M).symm)

/-- A morphism from a line bundle is curried and transported through the dual-tensor comparison. -/
lemma homEquivUnitHom_apply (L : InvertibleSheaf X) {M : X.Modules} (f : L.obj ⟶ M) :
    L.homEquivUnitHom M f = curry' f ≫ (L.tensorDualIhomIso M).inv := by
  simp [homEquivUnitHom]

/-- A morphism into the dual twist is sent to the morphism from the line bundle obtained by
tensoring with it and evaluating. -/
lemma homEquivUnitHom_symm_apply (L : InvertibleSheaf X) {M : X.Modules}
    (t : 𝟙_ X.Modules ⟶ M ⊗ L.dual.obj) :
    (L.homEquivUnitHom M).symm t = (ρ_ L.obj).inv ≫ L.obj ◁ t ≫ L.tensorDualEvaluation M := by
  simp [homEquivUnitHom, uncurry', uncurry_eq, tensorDualEvaluation_def, whiskerLeft_comp]

/-- The identity of a line bundle corresponds under the Hom comparison to the inverse of
evaluation. -/
@[simp]
theorem homEquivUnitHom_id (L : InvertibleSheaf X) :
    L.homEquivUnitHom L.obj (𝟙 L.obj) = (evaluationDualIso L).inv := by
  apply (L.homEquivUnitHom L.obj).symm.injective
  rw [Equiv.symm_apply_apply, homEquivUnitHom_symm_apply, tensorDualEvaluation_def,
    tensorDualIhomIso_hom]
  simp only [whiskerLeft_comp, Category.assoc]
  -- The dual and the internal-Hom dual are definitionally equal, so the transport
  -- introduced by `tensorDualIhomIso_hom` is an identity in the sheaf category.
  erw [eqToHom_refl, Category.id_comp,
    TauCeti.whiskerLeft_dualTensorIhom_app_comp_ev]
  -- The braiding moves the first factor past the inverse evaluation; its self-braiding
  -- is the identity, so the hexagon reduces to the evaluation followed by a unitor.
  let e := evaluationDualIso L
  have hb : (β_ L.obj (L.obj ⊗ L.dual.obj)).hom =
      L.obj ◁ (β_ L.obj L.dual.obj).hom ≫ (α_ L.obj L.dual.obj L.obj).inv := by
    simp only [BraidedCategory.braiding_tensor_right_hom, braiding_self_hom, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id_assoc]
  have he := BraidedCategory.braiding_naturality_right L.obj e.hom
  rw [braiding_tensorUnit_right] at he
  have hEval : e.hom = (ihom.ev L.obj).app (𝟙_ X.Modules) := by
    dsimp only [e]
    rw [evaluationDualIso_hom, evaluationDualIsoSheaf_hom]
    -- The line-bundle dual is definitionally the internal Hom into the tensor unit.
    erw [eqToIso.hom, eqToHom_refl, Category.id_comp]
    -- The tensor unit of scheme modules is the unit sheaf of modules.
    rfl
  rw [← hEval]
  -- Express the composite using the evaluation isomorphism and its inverse.
  change _ = (ρ_ L.obj).inv ≫ L.obj ◁ e.inv ≫
    L.obj ◁ (β_ L.obj L.dual.obj).hom ≫ (α_ L.obj L.dual.obj L.obj).inv ≫
      e.hom ▷ L.obj ≫ (λ_ L.obj).hom
  rw [← Category.assoc (L.obj ◁ (β_ L.obj L.dual.obj).hom), ← hb, ← reassoc_of% he]
  simp only [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
    Category.id_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- The trivialization of the tensor product with the dual is the tensor comparison followed
by evaluation and the identification of the tensor unit. -/
theorem tensorDualIsoSheaf_eq (L : InvertibleSheaf X) :
    tensorDualIsoSheaf L =
      tensorProductObjIso L L.dual ≪≫ evaluationDualIso L ≪≫ (trivialObjIsoUnit X).symm := by
  have hc : SheafOfModules.tensorProductCongrRight X.sheaf (M := L.obj)
      (eqToIso (dual_obj L)) = Iso.refl _ :=
    -- Transport the reflexive dual isomorphism through the right-factor congruence.
    -- The explicit type of `e` fixes the sheaf and module-category presentations,
    -- which are definitionally equal but do not match under `rw`'s transparency.
    (congrArg (fun e : L.dual.obj ≅ L.dual.obj ↦
      SheafOfModules.tensorProductCongrRight X.sheaf (M := L.obj) e)
      (eqToIso_refl (dual_obj L))).trans
      (SheafOfModules.tensorProductCongrRight_refl X.sheaf L.obj L.dual.obj)
  have hr : eqToIso (congrArg (L.obj ⊗ ·) (dual_obj L)) =
      Iso.refl (L.obj ⊗ L.dual.obj) := eqToIso_refl _
  apply Iso.ext
  rw [tensorDualIsoSheaf_hom, Iso.trans_hom, Iso.trans_hom, tensorProductObjIso_hom,
    evaluationDualIso_hom]
  simp only [hc, hr, Iso.symm_hom, Iso.refl_hom, evaluationDualIsoSheaf_hom]
  -- The equations use both `X.Modules` and its underlying sheaf category presentation.
  erw [Category.id_comp, Category.id_comp, eqToIso.hom]
  symm
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- The tensor comparison identifies inverse evaluation with the inverse trivialization. -/
theorem homEquivUnitHom_id_comp_tensorProductObjIso_inv (L : InvertibleSheaf X) :
    L.homEquivUnitHom L.obj (𝟙 L.obj) ≫ (tensorProductObjIso L L.dual).inv =
      (trivialObjIsoUnit X).inv ≫ (tensorDualIso L).inv.hom := by
  rw [homEquivUnitHom_id, tensorDualIso_inv_hom, tensorDualIsoSheaf_eq]
  simp only [Iso.trans_inv, Iso.symm_inv, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp]

/-- The inverse of `homEquivUnitHom` is natural in the target. -/
@[simp]
lemma homEquivUnitHom_symm_comp (L : InvertibleSheaf X) {M N : X.Modules}
    (t : 𝟙_ X.Modules ⟶ M ⊗ L.dual.obj) (g : M ⟶ N) :
    (L.homEquivUnitHom N).symm (t ≫ g ▷ L.dual.obj) =
      (L.homEquivUnitHom M).symm t ≫ g := by
  simp only [homEquivUnitHom, Equiv.symm_trans_apply, Iso.homCongr_symm, Iso.homCongr_apply,
    Iso.symm_inv, Iso.refl_hom, Iso.symm_hom, Category.id_comp, curryHomEquiv'_symm_apply,
    uncurry', Category.assoc, tensorDualIhomIso_hom_naturality]
  rw [← Category.assoc t, uncurry_natural_right]

/-- `homEquivUnitHom` is natural in the target. -/
@[simp]
lemma homEquivUnitHom_comp (L : InvertibleSheaf X) {M N : X.Modules} (f : L.obj ⟶ M)
    (g : M ⟶ N) :
    L.homEquivUnitHom N (f ≫ g) = L.homEquivUnitHom M f ≫ g ▷ L.dual.obj := by
  apply (L.homEquivUnitHom N).symm.injective
  rw [Equiv.symm_apply_apply, homEquivUnitHom_symm_comp, Equiv.symm_apply_apply]

/-- Morphisms `A ⟶ B` of line bundles are equivalent to global sections of the line bundle
`B ⊗ A^∨`. -/
def homEquivSectionsTensorProductDual (A B : InvertibleSheaf X) :
    (A.obj ⟶ B.obj) ≃ Γ((tensorProduct B A.dual).obj, ⊤) :=
  (A.homEquivUnitHom B.obj).trans <|
    ((Iso.refl _).homCongr (tensorProductObjIso B A.dual).symm).trans
      (tensorProduct B A.dual).obj.unitHomEquivTop

/-- The section corresponding to a morphism is obtained by transporting its unit morphism
to the underlying sheaf of the tensor product line bundle. -/
lemma homEquivSectionsTensorProductDual_apply (A B : InvertibleSheaf X) (f : A.obj ⟶ B.obj) :
    A.homEquivSectionsTensorProductDual B f =
      (tensorProduct B A.dual).obj.unitHomEquivTop
        (A.homEquivUnitHom B.obj f ≫ (tensorProductObjIso B A.dual).inv) :=
  (rfl)

/-- The morphism corresponding to a section is obtained by transporting its unit morphism
along the underlying tensor product isomorphism and applying the inverse Hom comparison. -/
lemma homEquivSectionsTensorProductDual_symm_apply (A B : InvertibleSheaf X)
    (s : Γ((tensorProduct B A.dual).obj, ⊤)) :
    (A.homEquivSectionsTensorProductDual B).symm s =
      (A.homEquivUnitHom B.obj).symm
        ((tensorProduct B A.dual).obj.unitHomEquivTop.symm s ≫
          (tensorProductObjIso B A.dual).hom) :=
  (rfl)

/-- Twist a morphism `φ : L₁.obj ⟶ L₂.obj` of line bundles by `L₂.dual`, producing an
`𝒪_X`-linear functional `(L₁ ⊗ L₂.dual).obj ⟶ 𝟙_ X.Modules`. -/
def twistedToUnit (L₁ L₂ : InvertibleSheaf X) (φ : L₁.obj ⟶ L₂.obj) :
    (tensorProduct L₁ (dual L₂)).obj ⟶ 𝟙_ X.Modules :=
  (tensorProductObjIso L₁ (dual L₂)).hom ≫
    whiskerRight φ (dual L₂).obj ≫
    (evaluationDualIso L₂).hom

/-- Defining equation for `twistedToUnit`. -/
lemma twistedToUnit_def (L₁ L₂ : InvertibleSheaf X) (φ : L₁.obj ⟶ L₂.obj) :
    twistedToUnit L₁ L₂ φ =
      (tensorProductObjIso L₁ (dual L₂)).hom ≫
        whiskerRight φ (dual L₂).obj ≫
        (evaluationDualIso L₂).hom :=
  (rfl)

/-- Twisting a morphism of line bundles by the dual of the target preserves and reflects
vanishing. -/
@[simp]
theorem twistedToUnit_eq_zero_iff (L₁ L₂ : InvertibleSheaf X) (φ : L₁.obj ⟶ L₂.obj) :
    twistedToUnit L₁ L₂ φ = 0 ↔ φ = 0 := by
  let : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  let E := tensorRightDualEquivalence L₂
  have : E.functor.PreservesZeroMorphisms := ⟨fun _ _ ↦ by simp [E]⟩
  dsimp only [twistedToUnit]
  rw [Limits.comp_eq_zero_iff_of_epi (tensorProductObjIso L₁ (dual L₂)).hom,
    Limits.comp_eq_zero_iff_of_mono (evaluationDualIso L₂).hom]
  exact Functor.map_eq_zero_iff E.functor

/-- Twisting a morphism of line bundles by the dual of the target preserves and reflects
monomorphisms. -/
@[simp]
theorem mono_twistedToUnit_iff (L₁ L₂ : InvertibleSheaf X) (φ : L₁.obj ⟶ L₂.obj) :
    Mono (twistedToUnit L₁ L₂ φ) ↔ Mono φ := by
  let E := tensorRightDualEquivalence L₂
  constructor
  · intro h
    have : Mono (twistedToUnit L₁ L₂ φ) := h
    have hmap : Mono (φ ▷ (dual L₂).obj) := by
      have heq : (tensorProductObjIso L₁ (dual L₂)).inv ≫
          twistedToUnit L₁ L₂ φ ≫ (evaluationDualIso L₂).inv = φ ▷ (dual L₂).obj := by
        simp [twistedToUnit]
      rw [← heq]
      infer_instance
    exact E.functor.mono_of_mono_map hmap
  · intro h
    have : Mono (φ ▷ (dual L₂).obj) := E.functor.map_mono φ
    dsimp only [twistedToUnit]
    infer_instance

/-- Twisting a monomorphism of line bundles by the dual of the target yields a monomorphism into
the structure sheaf. -/
instance mono_twistedToUnit (L₁ L₂ : InvertibleSheaf X) (φ : L₁.obj ⟶ L₂.obj) [Mono φ] :
    Mono (twistedToUnit L₁ L₂ φ) :=
  (mono_twistedToUnit_iff L₁ L₂ φ).mpr ‹_›

open Limits in
/-- The cokernel of `twistedToUnit L₁ L₂ φ` is canonically isomorphic to
`cokernel φ ⊗ (dual L₂).obj`. -/
def cokernelTwistedToUnitIso (L₁ L₂ : InvertibleSheaf X) (φ : L₁.obj ⟶ L₂.obj) :
    cokernel (twistedToUnit L₁ L₂ φ) ≅ cokernel φ ⊗ (dual L₂).obj :=
  (cokernel.mapIso (twistedToUnit L₁ L₂ φ) ((tensorRight (dual L₂).obj).map φ)
      (tensorProductObjIso L₁ (dual L₂))
      (evaluationDualIso L₂).symm (by
        dsimp [twistedToUnit]
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id])) ≪≫
    (PreservesCokernel.iso (tensorRight (dual L₂).obj) φ).symm

open Limits in
/-- `cokernelTwistedToUnitIso` intertwines `cokernel.π (twistedToUnit L₁ L₂ φ)` with
`(evaluationDualIso L₂).inv` followed by `cokernel.π φ ▷ (dual L₂).obj`. -/
@[reassoc (attr := simp)]
lemma π_comp_cokernelTwistedToUnitIso_hom (L₁ L₂ : InvertibleSheaf X) (φ : L₁.obj ⟶ L₂.obj) :
    cokernel.π (twistedToUnit L₁ L₂ φ) ≫ (cokernelTwistedToUnitIso L₁ L₂ φ).hom =
      (evaluationDualIso L₂).inv ≫ cokernel.π φ ▷ (dual L₂).obj := by
  dsimp [cokernelTwistedToUnitIso]
  rw [cokernel.mapIso_hom, cokernel.π_desc_assoc, Category.assoc, PreservesCokernel.iso_inv]
  exact congrArg ((evaluationDualIso L₂).inv ≫ ·)
    (π_comp_cokernelComparison φ (tensorRight (dual L₂).obj))

open Limits in
/-- The inverse of `cokernelTwistedToUnitIso` intertwines `cokernel.π φ ▷ (dual L₂).obj` with
`(evaluationDualIso L₂).hom` followed by `cokernel.π (twistedToUnit L₁ L₂ φ)`. -/
@[reassoc (attr := simp)]
lemma π_comp_cokernelTwistedToUnitIso_inv (L₁ L₂ : InvertibleSheaf X) (φ : L₁.obj ⟶ L₂.obj) :
    cokernel.π φ ▷ (dual L₂).obj ≫ (cokernelTwistedToUnitIso L₁ L₂ φ).inv =
      (evaluationDualIso L₂).hom ≫ cokernel.π (twistedToUnit L₁ L₂ φ) := by
  rw [Iso.comp_inv_eq, Category.assoc, π_comp_cokernelTwistedToUnitIso_hom, Iso.hom_inv_id_assoc]

end InvertibleSheaf

end

end AlgebraicGeometry

end TauCeti
