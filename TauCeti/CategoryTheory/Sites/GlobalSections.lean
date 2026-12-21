/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Limits
public import TauCeti.Algebra.Homology.HomotopyCategory.HomComplex.Basic
public import TauCeti.CategoryTheory.Adjunction.Additive
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Global sections: additivity, linearity and the terminal restriction

Global sections are additive for abelian coefficients: constant sheaves are additive and
additivity passes to the right adjoint (`CategoryTheory.Sheaf.additive_Γ`). The canonical
identification with sections at a terminal object is the actual global-section restriction map,
with its inverse cancellation formula. Global sections preserve a short exact sequence whose
last map is epimorphic on sections at a terminal object
(`CategoryTheory.ShortComplex.ShortExact.map_Γ_of_epi_sections`).

For abelian sheaves, the constant integer sheaf corepresents global sections
(`CategoryTheory.Sheaf.constantIntegersCoyonedaIsoΓ`). Consequently the Hom complex from
this sheaf in degree zero is the complex of global sections
(`CategoryTheory.Sheaf.homComplexConstantIntegersIsoΓ`). These comparisons use the native
`Sheaf.Γ` and its adjunction and apply to every complex, with no boundedness or injectivity
hypothesis. The sections are lifted to the universe of sheaf morphisms.

This comparison is adapted from Paul-Lez/HodgeConjecture,
commit 2ead713179628a3c738197d5996f51c8a9c886ac,
`HodgeConjecture/Definitions/AlgebraicGeometry/Cohomology/GlobalSections.lean`.

For a linear category `A` of coefficients, the category of `A`-valued sheaves on a site is linear,
as a full subcategory of the linear category of presheaves. On a site with a terminal object `T`,
the global sections functor `Sheaf.Γ` is isomorphic to evaluation at `T`
(`CategoryTheory.Sheaf.ΓNatIsoSheafSections`), so it is linear
(`CategoryTheory.Sheaf.linear_Γ`). For sheaves of `R`-modules this says that the `R`-module
structure on global sections is the one induced by the scalar endomorphisms of the sheaf, and it
makes the right derived functors of global sections `R`-linear.
-/

public noncomputable section

open CategoryTheory Limits Opposite

universe u v u' v'

namespace CategoryTheory.Sheaf
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (A : Type u') [Category.{v'} A]
/-- Global sections with abelian coefficients are additive by the constant-sheaf adjunction. -/
instance additive_Γ [Abelian A] [HasSheafify J A] [HasGlobalSectionsFunctor J A] :
    (Γ J A).Additive :=
  (constantSheafΓAdj J A).right_adjoint_additive
end CategoryTheory.Sheaf

namespace CategoryTheory.Sheaf
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (A : Type u') [Category.{v'} A] [HasWeakSheafify J A] [HasTerminal C]
/-- The global-sections identification is the native restriction to the terminal object. -/
@[simp]
lemma ΓNatIsoSheafSections_hom_app_eq_ΓRes {T : C} (hT : IsTerminal T) (F : Sheaf J A) :
    (Sheaf.ΓNatIsoSheafSections J A hT).hom.app F = F.ΓRes (op T) := by
  have h := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app
    (constantSheafΓAdj J A) (constantSheafAdj J A hT) F
  rw [Equiv.symm_apply_eq] at h
  refine h.trans ?_
  rw [constantSheafAdj_homEquiv_apply]
  -- The global-sections cone is the adjunction counit viewed as a presheaf map.
  change (((sheafificationAdjunction J A).homEquiv _ _)
    ((constantSheafΓAdj J A).counit.app F)).app (op T) =
    (((sheafificationAdjunction J A).homEquiv _ _)
      (((constantSheafΓAdj J A).homEquiv _ _).symm (𝟙 _))).app (op T)
  rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
  -- The identity functor on sheaves has object `F`.
  dsimp only [Functor.id_obj]
/-- Restriction to a terminal object is the canonical identification of global sections. -/
lemma natTransΓRes_eq_ΓNatIsoSheafSections_hom {T : C} (hT : IsTerminal T) :
    Sheaf.natTransΓRes J A (op T) = (Sheaf.ΓNatIsoSheafSections J A hT).hom := by
  apply NatTrans.ext
  funext F
  exact (ΓNatIsoSheafSections_hom_app_eq_ΓRes J A hT F).symm

/-- Terminal restriction followed by the inverse comparison is the identity. -/
@[reassoc (attr := simp)]
lemma ΓRes_ΓNatIsoSheafSections_inv_app {T : C} (hT : IsTerminal T) (F : Sheaf J A) :
    F.ΓRes (op T) ≫ (ΓNatIsoSheafSections J A hT).inv.app F = 𝟙 _ := by
  rw [← ΓNatIsoSheafSections_hom_app_eq_ΓRes J A hT F]
  exact (ΓNatIsoSheafSections J A hT).hom_inv_id_app F

/-- Restriction cancels the inverse terminal global-sections comparison. -/
@[reassoc (attr := simp)]
lemma ΓNatIsoSheafSections_inv_app_ΓRes {T : C} (hT : IsTerminal T) (F : Sheaf J A) :
    (ΓNatIsoSheafSections J A hT).inv.app F ≫ F.ΓRes (op T) = 𝟙 _ := by
  rw [← ΓNatIsoSheafSections_hom_app_eq_ΓRes J A hT F]
  exact (ΓNatIsoSheafSections J A hT).inv_hom_id_app F

end CategoryTheory.Sheaf

namespace CategoryTheory
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (A : Type u') [Category.{v'} A] [Preadditive A]
/-- Evaluation of sheaves is additive, by the underlying-presheaf and evaluation functors. -/
instance sheafSections_additive (T : Cᵒᵖ) : ((sheafSections J A).obj T).Additive :=
  inferInstanceAs (sheafToPresheaf J A ⋙ (evaluation Cᵒᵖ A).obj T).Additive
end CategoryTheory

namespace CategoryTheory.Sheaf

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) (R : Type*) [Semiring R]
  (A : Type*) [Category* A] [Preadditive A] [Linear R A] [HasWeakSheafify J A] [HasTerminal C]

/-- On a site with a terminal object, the global sections functor is linear. -/
instance linear_Γ : (Γ J A).Linear R where
  map_smul {F G} f a := by
    let e := ΓNatIsoSheafSections J A terminalIsTerminal
    -- scalar multiplication of sheaf morphisms is that of the underlying presheaf morphisms
    have h : (a • f).hom = a • f.hom :=
      (sheafToPresheaf J A).map_smul a f
    rw [← cancel_mono (e.hom.app G), e.hom.naturality, Linear.smul_comp, e.hom.naturality]
    simp [h, NatTrans.app_smul, Linear.comp_smul]

end CategoryTheory.Sheaf

namespace CategoryTheory.ShortComplex.ShortExact

/-- Global sections preserve a short exact sequence when its final map is epimorphic
on sections at a terminal object of the site. -/
theorem map_Γ_of_epi_sections {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {A : Type*} [Category* A] [Abelian A] [HasSheafify J A] [HasTerminal C]
    {T : C} (hT : IsTerminal T) {S : ShortComplex (Sheaf J A)} (hS : S.ShortExact)
    [Epi (((sheafSections J A).obj (Opposite.op T)).map S.g)] :
    (S.map (Sheaf.Γ J A)).ShortExact := by
  have : Epi ((Sheaf.Γ J A).map S.g) := by
    rw [← NatIso.naturality_2 (Sheaf.ΓNatIsoSheafSections J A hT) S.g]
    infer_instance
  exact hS.map_of_epi _

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.Sheaf

universe w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

local instance : HasZeroObject (Sheaf J AddCommGrpCat.{w}) :=
  hasZeroObject_of_hasTerminal_object

variable [HasWeakSheafify J AddCommGrpCat.{w}]

variable [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]

local instance : (constantSheaf J AddCommGrpCat.{w}).Additive :=
  (constantSheafΓAdj J AddCommGrpCat.{w}).left_adjoint_additive

/-- Morphisms from the constant integer sheaf are global sections. The universe lift
puts the sections in the universe of sheaf morphisms without restricting the site. -/
def constantIntegersCoyonedaIsoΓ :
    preadditiveCoyoneda.obj
        (op ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) ≅
      Γ J AddCommGrpCat.{w} ⋙ AddCommGrpCat.uliftFunctor.{u} :=
  NatIso.ofComponents
    (fun F ↦ (((constantSheafΓAdj J AddCommGrpCat.{w}).homAddEquiv
      (AddCommGrpCat.of (ULift.{w} ℤ)) F).trans
        ((AddCommGrpCat.uliftZMultiplesAddEquiv _).trans AddEquiv.ulift.symm)).toAddCommGrpIso)
    (fun f ↦ by
      apply AddCommGrpCat.hom_ext
      ext g
      apply ULift.ext
      exact congrArg (fun h ↦ h (ULift.up 1))
        ((constantSheafΓAdj J AddCommGrpCat.{w}).homEquiv_naturality_right g f))

/-- The comparison evaluates the adjoint morphism of abelian groups at the integer one. -/
@[simp]
lemma constantIntegersCoyonedaIsoΓ_hom_app_apply
    (F : Sheaf J AddCommGrpCat.{w})
    (f : (constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ F) :
    DFunLike.coe
      (F := ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ F) →+
        ULift.{u} ((Γ J AddCommGrpCat.{w}).obj F))
      ((constantIntegersCoyonedaIsoΓ J).hom.app F).hom f =
      ULift.up (((constantSheafΓAdj J AddCommGrpCat.{w}).homEquiv _ _ f) (ULift.up 1)) := by
  rfl

/-- The inverse comparison takes a section to its adjoint constant-integer sheaf morphism. -/
@[simp]
lemma constantIntegersCoyonedaIsoΓ_inv_app_apply
    (F : Sheaf J AddCommGrpCat.{w})
    (s : ULift.{u} ((Γ J AddCommGrpCat.{w}).obj F)) :
    DFunLike.coe
      (F := ULift.{u} ((Γ J AddCommGrpCat.{w}).obj F) →+
        ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ F))
      ((constantIntegersCoyonedaIsoΓ J).inv.app F).hom s =
      ((constantSheafΓAdj J AddCommGrpCat.{w}).homEquiv _ _).symm
        ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm s.down) := by
  rfl

/-- The Hom complex from the constant integer sheaf in degree zero is the complex of
global sections, lifted to the universe of sheaf morphisms. This holds for every complex. -/
def homComplexConstantIntegersIsoΓ
    (K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ) :
    CochainComplex.HomComplex
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{w}) 0).obj
          ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K ≅
      (Functor.mapHomologicalComplex
        (Γ J AddCommGrpCat.{w} ⋙ AddCommGrpCat.uliftFunctor.{u}) (.up ℤ)).obj K :=
  CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda _ K ≪≫
    (NatIso.mapHomologicalComplex (constantIntegersCoyonedaIsoΓ J) (.up ℤ)).app K

/-- On cochains, the comparison takes the degree-zero source component and evaluates
its adjoint at the integer one. -/
@[simp]
lemma homComplexConstantIntegersIsoΓ_hom_f_apply
    (K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ) (n : ℤ)
    (z : CochainComplex.HomComplex.Cochain
      ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{w}) 0).obj
        ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n) :
    DFunLike.coe
      (F := CochainComplex.HomComplex.Cochain
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{w}) 0).obj
          ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n →+
        ULift.{u} ((Γ J AddCommGrpCat.{w}).obj (K.X n)))
      ((homComplexConstantIntegersIsoΓ J K).hom.f n).hom z =
      ULift.up (((constantSheafΓAdj J AddCommGrpCat.{w}).homEquiv _ _
        (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n) z)) (ULift.up 1)) := by
  -- Mapping the natural isomorphism acts degreewise after the single-source comparison.
  change (constantIntegersCoyonedaIsoΓ J).hom.app (K.X n)
    ((CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda _ K).hom.f n z) = _
  exact (congrArg
    (fun f : _ ⟶ K.X n ↦ (constantIntegersCoyonedaIsoΓ J).hom.app (K.X n) f)
    (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda_hom_f_apply _ K n z)).trans
      (constantIntegersCoyonedaIsoΓ_hom_app_apply J (K.X n)
        (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n) z))

/-- The inverse comparison turns a section into the cochain supported on the degree-zero
source term, via the constant-sheaf adjunction. -/
@[simp]
lemma homComplexConstantIntegersIsoΓ_inv_f_apply
    (K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ) (n : ℤ)
    (s : ULift.{u} ((Γ J AddCommGrpCat.{w}).obj (K.X n))) :
    DFunLike.coe
      (F := ULift.{u} ((Γ J AddCommGrpCat.{w}).obj (K.X n)) →+
        CochainComplex.HomComplex.Cochain
          ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{w}) 0).obj
            ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n)
      ((homComplexConstantIntegersIsoΓ J K).inv.f n).hom s =
      CochainComplex.HomComplex.Cochain.fromSingleMk
        (((constantSheafΓAdj J AddCommGrpCat.{w}).homEquiv _ _).symm
          ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm s.down)) (zero_add n) := by
  -- The inverse mapped natural isomorphism acts before the inverse single-source comparison.
  change (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda _ K).inv.f n
    ((constantIntegersCoyonedaIsoΓ J).inv.app (K.X n) s) = _
  exact (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda_inv_f_apply _ K n
    ((constantIntegersCoyonedaIsoΓ J).inv.app (K.X n) s)).trans
      (congrArg (fun f ↦ CochainComplex.HomComplex.Cochain.fromSingleMk f (zero_add n))
        (constantIntegersCoyonedaIsoΓ_inv_app_apply J (K.X n) s))

end CategoryTheory.Sheaf
