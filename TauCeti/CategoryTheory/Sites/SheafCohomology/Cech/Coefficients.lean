/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import TauCeti.CategoryTheory.Preadditive.Yoneda.Limits
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.Ab
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Čech complexes under a change of coefficients

Let `F : A ⥤ B` be an additive functor between preadditive categories with products, and let
`U : ι → C` be a family in a category with finite products. The degree `n` term of the Čech
complex `Č(U, P)` of a presheaf `P : Cᵒᵖ ⥤ A` is a product indexed by `Fin (n + 1) → ι`.
The product comparisons give a natural map from applying `F` termwise to `Č(U, P)` to the
Čech complex `Č(U, P ⋙ F)` (`TauCeti.CategoryTheory.cechComplexFunctorMap`). This is an
isomorphism if `F` preserves these products (`TauCeti.CategoryTheory.cechComplexFunctorMapIso`).

Typical uses are the forgetful functor from modules over a ring to abelian groups, which preserves
all products, and an additive functor such as extension of scalars, which preserves finite products,
for a finite family `U`. For instance, the Čech complex of a presheaf of modules is a complex of
modules whose underlying complex of abelian groups is the Čech complex of the underlying presheaf
of abelian groups.

If `F` also preserves homology, then `F` applied to the cohomology of `Č(U, P)` is the cohomology
of `Č(U, P ⋙ F)` (`TauCeti.CategoryTheory.cechComplexFunctorMapHomologyIso`), naturally in `P`
and compatibly with the maps induced by morphisms of families. For a faithful `F`, the cohomology
of `Č(U, P)` vanishes exactly when that of `Č(U, P ⋙ F)` does.

When `A` is linear over a ring `R`, the Čech complex functor is `R`-linear
(`TauCeti.CategoryTheory.cechComplexFunctor_linear`): multiplying a morphism of presheaves by a
scalar multiplies the induced map of Čech complexes by that scalar.

## Main definitions

* `TauCeti.CategoryTheory.cechComplexFunctorMap`: the natural coefficient comparison.
* `TauCeti.CategoryTheory.cechComplexFunctorMapIso`: the natural isomorphism between `F` applied
  to the Čech complex of `P` and the Čech complex of `P ⋙ F`.
* `TauCeti.CategoryTheory.cechComplexFunctorMapHomologyIso`: the isomorphism between `F` applied
  to the cohomology of the Čech complex of `P` and the cohomology of the Čech complex of `P ⋙ F`.

## Main results

* `TauCeti.CategoryTheory.cechComplexFunctorMap_app_f_π`: its factors are the images
  under `F` of the projections of the products.
* `TauCeti.CategoryTheory.cechComplexFunctorMap_app_natTrans`: it is natural in the functor `F`,
  and so is its inverse (`TauCeti.CategoryTheory.cechComplexFunctorMapIso_inv_app_natTrans`).
* `TauCeti.CategoryTheory.map_cechAugmentation_f_zero_comp_cechComplexFunctorMap`:
  it carries the image of the ordinary Čech augmentation to the augmentation for `P ⋙ F`. The same
  holds for `TauCeti.CategoryTheory.cechAugmentation₀`
  (`TauCeti.CategoryTheory.map_cechAugmentation₀_comp_cechComplexFunctorMap`).
* `TauCeti.CategoryTheory.map_cechAugmentation_comp_cechComplexFunctorMap`: the same for the
  augmentations as cochain maps from single complexes.
* `TauCeti.CategoryTheory.cechComplexFunctorMap_app_comp_cechComplexMap`: it commutes
  with the maps induced by morphisms of families, and so does its inverse
  (`TauCeti.CategoryTheory.cechComplexMap_comp_cechComplexFunctorMapIso_inv_app`).
* `TauCeti.CategoryTheory.cechComplexFunctorMapHomologyIso_hom_comp_homologyMap_cechComplexMap`:
  the isomorphism on cohomology commutes with the maps induced by morphisms of families.
* `TauCeti.CategoryTheory.cechComplexFunctorMapHomologyIso_hom_naturality`: it is natural in the
  presheaf.
* `TauCeti.CategoryTheory.isZero_homology_cechComplex_comp_iff`: for a faithful `F`, the cohomology
  of `Č(U, P ⋙ F)` vanishes exactly when that of `Č(U, P)` does.
* `TauCeti.CategoryTheory.quasiIso_cechAugmentation_comp_iff`: for an `F` which preserves
  homology and the products of the Čech complexes and reflects isomorphisms, the augmented Čech
  complex of `P ⋙ F` is exact exactly when that of `P` is.
* `TauCeti.CategoryTheory.quasiIso_cechAugmentation_of_forall_preadditiveCoyoneda`: the augmented
  Čech complex of `P` is exact if that of `Hom(G, P(-))` is for every object `G` of `A`.
* `TauCeti.CategoryTheory.quasiIso_cechAugmentation_of_forall_comp`: the augmented Čech complex of
  `P` is exact if that of `P ⋙ F` is for all additive functors `F` to abelian groups which preserve
  products.
* `TauCeti.CategoryTheory.cechComplexFunctor_linear`: the Čech complex functor is linear.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w v v' v'' u u' u''

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type u'} [Category.{v'} A] [Preadditive A] [HasProducts.{w} A]
  {B : Type u''} [Category.{v''} B] [Preadditive B] [HasProducts.{w} B]
  {ι : Type w} (U : ι → C) (F : A ⥤ B)

/-- The comparison on the product in degree `n`. -/
private def cechComplexFunctorMapX (P : Cᵒᵖ ⥤ A) (n : ℕ) :
    F.obj (((cechComplexFunctor U).obj P).X n) ⟶ ((cechComplexFunctor U).obj (P ⋙ F)).X n :=
  F.map (cechXIso U P n).hom ≫
    piComparison F (fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) ≫
    (cechXIso U (P ⋙ F) n).inv

/-- The factors of the coefficient comparison are the images of the projections. -/
@[reassoc]
private lemma cechComplexFunctorMapX_π (P : Cᵒᵖ ⥤ A) (n : ℕ) (a : Fin (n + 1) → ι) :
    cechComplexFunctorMapX U F P n ≫ (cechXIso U (P ⋙ F) n).hom ≫ Pi.π _ a =
      F.map ((cechXIso U P n).hom ≫ Pi.π _ a) := by
  simp [cechComplexFunctorMapX, piComparison_comp_π]

/-- The components are natural in the presheaf. -/
private lemma cechComplexFunctorMapX_naturality {P Q : Cᵒᵖ ⥤ A} (α : P ⟶ Q) (n : ℕ) :
    F.map (((cechComplexFunctor U).map α).f n) ≫ cechComplexFunctorMapX U F Q n =
      cechComplexFunctorMapX U F P n ≫
        ((cechComplexFunctor U).map (Functor.whiskerRight α F)).f n := by
  rw [← cancel_mono (cechXIso U (Q ⋙ F) n).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  simp only [Category.assoc]
  rw [cechComplexFunctorMapX_π, ← F.map_comp, cechComplexFunctor_map_f_comp_cechXIso_hom_π,
    cechComplexFunctor_map_f_comp_cechXIso_hom_π]
  dsimp only [Functor.comp_obj, Functor.whiskerRight_app]
  rw [cechComplexFunctorMapX_π_assoc]
  simp only [Functor.map_comp, Category.assoc]

variable [F.Additive]

/-- The components commute with the differentials. -/
private lemma cechComplexFunctorMapX_comp_d (P : Cᵒᵖ ⥤ A) (n : ℕ) :
    cechComplexFunctorMapX U F P n ≫ ((cechComplexFunctor U).obj (P ⋙ F)).d n (n + 1) =
      F.map (((cechComplexFunctor U).obj P).d n (n + 1)) ≫
        cechComplexFunctorMapX U F P (n + 1) := by
  rw [← cancel_mono (cechXIso U (P ⋙ F) (n + 1)).hom]
  refine Pi.hom_ext _ _ fun k ↦ ?_
  simp only [Category.assoc]
  rw [cechComplexFunctor_obj_d_comp_cechXIso_hom_π, cechComplexFunctorMapX_π,
    ← F.map_comp, cechComplexFunctor_obj_d_comp_cechXIso_hom_π, F.map_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Preadditive.comp_zsmul, F.map_zsmul]
  dsimp only [Functor.comp_obj, Functor.comp_map]
  rw [cechComplexFunctorMapX_π_assoc]
  simp only [Functor.map_comp, Category.assoc]

/-- Applying an additive functor termwise to a Čech complex maps to the Čech complex of the
mapped presheaf. Each component is the comparison for the corresponding product. -/
def cechComplexFunctorMap :
    cechComplexFunctor U ⋙ F.mapHomologicalComplex (ComplexShape.up ℕ) ⟶
      (Functor.whiskeringRight Cᵒᵖ A B).obj F ⋙ cechComplexFunctor U where
  app P :=
    { f := cechComplexFunctorMapX U F P
      comm' := fun n _ h ↦ by
        obtain rfl : n + 1 = _ := h
        exact cechComplexFunctorMapX_comp_d U F P n }
  naturality _ _ α := by
    ext n : 2
    exact cechComplexFunctorMapX_naturality U F α n

/-- The projection of the coefficient comparison is the mapped original projection. -/
@[reassoc]
theorem cechComplexFunctorMap_app_f_π (P : Cᵒᵖ ⥤ A) (n : ℕ) (a : Fin (n + 1) → ι) :
    ((cechComplexFunctorMap U F).app P).f n ≫ Pi.π _ a =
      F.map (Pi.π (fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) a) :=
  (_ ≫= (cechXIso_hom_π U (P ⋙ F) n a).symm).trans <|
    (cechComplexFunctorMapX_π U F P n a).trans
      (congrArg F.map (cechXIso_hom_π U P n a))

/-- **The coefficient comparison is natural in the functor.** For a natural transformation
`τ : F ⟶ G` of additive functors, applying `τ` termwise to the Čech complex of `P` and then
comparing with the Čech complex of `P ⋙ G` is comparing with the Čech complex of `P ⋙ F` and then
applying the map of Čech complexes induced by the morphism of presheaves `P ⋙ F ⟶ P ⋙ G`. -/
@[reassoc]
theorem cechComplexFunctorMap_app_natTrans {G : A ⥤ B} [G.Additive] (τ : F ⟶ G)
    (P : Cᵒᵖ ⥤ A) :
    (NatTrans.mapHomologicalComplex τ _).app ((cechComplexFunctor U).obj P) ≫
        (cechComplexFunctorMap U G).app P =
      (cechComplexFunctorMap U F).app P ≫ (cechComplexFunctor U).map (Functor.whiskerLeft P τ) := by
  ext n : 1
  refine Pi.hom_ext _ _ fun a ↦ ?_
  have h₁ := cechComplexFunctorMap_app_f_π U G P n a
  have h₂ := cechComplexFunctorMap_app_f_π U F P n a
  have h₃ := cechComplexFunctor_map_f_π U (P ⋙ F) (Functor.whiskerLeft P τ) n a
  -- the factors of the Čech terms are only defeq to the products they are projected from, so the
  -- steps are composed as terms rather than rewrites
  exact (Category.assoc _ _ _).trans ((_ ≫= h₁).trans ((τ.naturality _).symm.trans
    ((h₂ =≫ _).symm.trans ((Category.assoc _ _ _).trans
      ((_ ≫= h₃.symm).trans (Category.assoc _ _ _).symm)))))

/-- Applying the coefficient functor to the degree-zero Čech augmentation and then the
coefficient comparison is the degree-zero augmentation for the mapped presheaf. This equation
expresses compatibility with the augmentation without choosing a comparison of single complexes.
-/
@[reassoc]
theorem map_cechAugmentation_f_zero_comp_cechComplexFunctorMap
    [HasZeroObject A] [HasZeroObject B] {T : C} (hT : IsTerminal T) (P : Cᵒᵖ ⥤ A) :
    F.map ((cechAugmentation U hT P).f 0) ≫
        ((cechComplexFunctorMap U F).app P).f 0 =
      (cechAugmentation U hT (P ⋙ F)).f 0 := by
  refine Pi.hom_ext _ _ fun a ↦ ?_
  have h₁ := cechComplexFunctorMap_app_f_π U F P 0 a
  have h₂ := congrArg F.map (cechAugmentation_f_zero_comp_π U hT P a)
  have h₃ := cechAugmentation_f_zero_comp_π U hT (P ⋙ F) a
  -- the factors of the Čech terms are only defeq to the products they are projected from, so the
  -- steps are composed as terms rather than rewrites
  exact (Category.assoc _ _ _).trans <| (_ ≫= h₁).trans <|
    (F.map_comp _ _).symm.trans <| h₂.trans h₃.symm

/-- The coefficient comparison carries the image of the degree-zero augmentation
`cechAugmentation₀` of `P` to that of `P ⋙ F`. -/
@[reassoc]
theorem map_cechAugmentation₀_comp_cechComplexFunctorMap
    [HasZeroObject A] [HasZeroObject B] {T : C} (hT : IsTerminal T) (P : Cᵒᵖ ⥤ A) :
    F.map (cechAugmentation₀ U hT P) ≫ ((cechComplexFunctorMap U F).app P).f 0 =
      cechAugmentation₀ U hT (P ⋙ F) := by
  rw [cechAugmentation₀_eq_f_zero, cechAugmentation₀_eq_f_zero]
  exact map_cechAugmentation_f_zero_comp_cechComplexFunctorMap U F hT P

/-- Applying the coefficient functor to the Čech augmentation and then the coefficient comparison is
the augmentation for the mapped presheaf, under the comparison
`HomologicalComplex.singleMapHomologicalComplex` of single complexes. -/
@[reassoc]
theorem map_cechAugmentation_comp_cechComplexFunctorMap
    [HasZeroObject A] [HasZeroObject B] {T : C} (hT : IsTerminal T) (P : Cᵒᵖ ⥤ A) :
    (F.mapHomologicalComplex _).map (cechAugmentation U hT P) ≫
        (cechComplexFunctorMap U F).app P =
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).hom.app
        (P.obj (op T)) ≫ cechAugmentation U hT (P ⋙ F) := by
  rw [← cancel_epi ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).inv.app
    (P.obj (op T))), Iso.inv_hom_id_app_assoc]
  refine HomologicalComplex.from_single_hom_ext ?_
  rw [← map_cechAugmentation_f_zero_comp_cechComplexFunctorMap]
  simp

/-- **The coefficient comparison commutes with refinement maps.** For a morphism `φ` from the
family `U` to a family `V`, applying `F` to the map `Č(V, P) ⟶ Č(U, P)` induced by `φ` and then
comparing with `Č(U, P ⋙ F)` is comparing with `Č(V, P ⋙ F)` and then applying the map induced by
`φ`. -/
@[reassoc]
theorem cechComplexFunctorMap_app_comp_cechComplexMap {κ : Type w} {V : κ → C} (P : Cᵒᵖ ⥤ A)
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    (F.mapHomologicalComplex _).map (cechComplexMap P φ) ≫
        (cechComplexFunctorMap U F).app P =
      (cechComplexFunctorMap V F).app P ≫ cechComplexMap (P ⋙ F) φ := by
  ext n : 1
  refine Pi.hom_ext _ _ fun a ↦ ?_
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
  have h₁ := cechComplexFunctorMap_app_f_π U F P n a
  have h₂ := cechComplexMap_f_π (P ⋙ F) φ n a
  have h₃ := cechComplexFunctorMap_app_f_π V F P n (φ.f ∘ a)
  have h₄ := (F.map_comp _ _).symm.trans
    ((congrArg F.map (cechComplexMap_f_π P φ n a)).trans (F.map_comp _ _))
  -- the factors of the Čech terms are only defeq to the products they are projected from, so the
  -- steps are composed as terms rather than rewrites
  exact ((Category.assoc _ _ _).trans ((F.map _ ≫= h₁).trans h₄)).trans
    ((h₃ =≫ _).symm.trans ((Category.assoc _ _ _).trans
      ((_ ≫= h₂.symm).trans (Category.assoc _ _ _).symm)))

variable [∀ n : ℕ, PreservesLimitsOfShape (Discrete (Fin (n + 1) → ι)) F]

/-- The coefficient comparison is invertible when the functor preserves the chart products. -/
theorem isIso_cechComplexFunctorMap_app (P : Cᵒᵖ ⥤ A) :
    IsIso ((cechComplexFunctorMap U F).app P) := by
  have (n : ℕ) : IsIso (((cechComplexFunctorMap U F).app P).f n) := by
    dsimp only [cechComplexFunctorMap, cechComplexFunctorMapX]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- **Čech complexes under a change of coefficients.** For an additive functor `F : A ⥤ B`
preserving the products indexed by `Fin (n + 1) → ι` for every `n`, applying `F` to the Čech
complex of a presheaf `P` for the family `U` gives the Čech complex of `P ⋙ F`, naturally in `P`.
Its factors are the images under `F` of the projections of the products
(`cechComplexFunctorMap_app_f_π`). -/
def cechComplexFunctorMapIso :
    cechComplexFunctor U ⋙ F.mapHomologicalComplex (ComplexShape.up ℕ) ≅
      (Functor.whiskeringRight Cᵒᵖ A B).obj F ⋙ cechComplexFunctor U :=
  letI (P : Cᵒᵖ ⥤ A) := isIso_cechComplexFunctorMap_app U F P
  letI := NatIso.isIso_of_isIso_app (cechComplexFunctorMap U F)
  asIso (cechComplexFunctorMap U F)

/-- The forward map of the coefficient isomorphism is the termwise coefficient comparison. -/
@[simp]
theorem cechComplexFunctorMapIso_hom :
    (cechComplexFunctorMapIso U F).hom = cechComplexFunctorMap U F := by
  simp only [cechComplexFunctorMapIso, asIso_hom]

/-- The inverse of `cechComplexFunctorMapIso` is natural in the coefficient functor. -/
@[reassoc]
theorem cechComplexFunctorMapIso_inv_app_natTrans {G : A ⥤ B} [G.Additive]
    [∀ n : ℕ, PreservesLimitsOfShape (Discrete (Fin (n + 1) → ι)) G] (τ : F ⟶ G) (P : Cᵒᵖ ⥤ A) :
    (cechComplexFunctorMapIso U F).inv.app P ≫
        (NatTrans.mapHomologicalComplex τ _).app ((cechComplexFunctor U).obj P) =
      (cechComplexFunctor U).map (Functor.whiskerLeft P τ) ≫
        (cechComplexFunctorMapIso U G).inv.app P := by
  have sq : CommSq ((cechComplexFunctorMapIso U F).app P).hom
      ((NatTrans.mapHomologicalComplex τ _).app ((cechComplexFunctor U).obj P))
      ((cechComplexFunctor U).map (Functor.whiskerLeft P τ))
      ((cechComplexFunctorMapIso U G).app P).hom :=
    ⟨by simpa using (cechComplexFunctorMap_app_natTrans U F τ P).symm⟩
  exact sq.horiz_inv.w

/-- The inverse of `cechComplexFunctorMapIso` commutes with refinement maps. -/
@[reassoc]
theorem cechComplexMap_comp_cechComplexFunctorMapIso_inv_app {κ : Type w} {V : κ → C}
    [∀ n : ℕ, PreservesLimitsOfShape (Discrete (Fin (n + 1) → κ)) F] (P : Cᵒᵖ ⥤ A)
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    cechComplexMap (P ⋙ F) φ ≫ (cechComplexFunctorMapIso U F).inv.app P =
      (cechComplexFunctorMapIso V F).inv.app P ≫
        (F.mapHomologicalComplex _).map (cechComplexMap P φ) := by
  have sq : CommSq ((F.mapHomologicalComplex _).map (cechComplexMap P φ))
      ((cechComplexFunctorMapIso V F).app P).hom ((cechComplexFunctorMapIso U F).app P).hom
      (cechComplexMap (P ⋙ F) φ) :=
    ⟨by simpa using cechComplexFunctorMap_app_comp_cechComplexMap U F P φ⟩
  exact sq.vert_inv.w

section Homology

variable [CategoryWithHomology A] [CategoryWithHomology B] [F.PreservesHomology]

/-- **Čech cohomology under a change of coefficients.** For an additive functor `F : A ⥤ B`
preserving homology and the products indexed by `Fin (n + 1) → ι` for every `n`, applying `F` to
the degree `n` cohomology of the Čech complex of a presheaf `P` for the family `U` gives the degree
`n` cohomology of the Čech complex of `P ⋙ F`: homology commutes with `F`
(`CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso`), and `F` applied to the
Čech complex of `P` is the Čech complex of `P ⋙ F` (`cechComplexFunctorMapIso`). -/
def cechComplexFunctorMapHomologyIso (P : Cᵒᵖ ⥤ A) (n : ℕ) :
    F.obj (((cechComplexFunctor U).obj P).homology n) ≅
      ((cechComplexFunctor U).obj (P ⋙ F)).homology n :=
  ((F.mapHomologicalComplexCompHomologyFunctorIso _ n).app _).symm ≪≫
    HomologicalComplex.homologyMapIso ((cechComplexFunctorMapIso U F).app P) n

/-- The forward map of `cechComplexFunctorMapHomologyIso`: the comparison map of `F` with the
cohomology of the Čech complex, followed by the map on cohomology induced by
`cechComplexFunctorMapIso`. -/
theorem cechComplexFunctorMapHomologyIso_hom (P : Cᵒᵖ ⥤ A) (n : ℕ) :
    (cechComplexFunctorMapHomologyIso U F P n).hom =
      (F.mapHomologicalComplexCompHomologyFunctorIso _ n).inv.app ((cechComplexFunctor U).obj P) ≫
        HomologicalComplex.homologyMap ((cechComplexFunctorMapIso U F).hom.app P) n :=
  (rfl)

/-- **`cechComplexFunctorMapHomologyIso` commutes with refinement maps.** For a morphism `φ` from
the family `U` to a family `V`, applying `F` to the map `Hⁿ(Č(V, P)) ⟶ Hⁿ(Č(U, P))` induced by `φ`
and then identifying with `Hⁿ(Č(U, P ⋙ F))` is identifying with `Hⁿ(Č(V, P ⋙ F))` and then
applying the map induced by `φ`. -/
@[reassoc]
theorem cechComplexFunctorMapHomologyIso_hom_comp_homologyMap_cechComplexMap {κ : Type w}
    {V : κ → C} [∀ n : ℕ, PreservesLimitsOfShape (Discrete (Fin (n + 1) → κ)) F] (P : Cᵒᵖ ⥤ A)
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) (n : ℕ) :
    F.map (HomologicalComplex.homologyMap (cechComplexMap P φ) n) ≫
        (cechComplexFunctorMapHomologyIso U F P n).hom =
      (cechComplexFunctorMapHomologyIso V F P n).hom ≫
        HomologicalComplex.homologyMap (cechComplexMap (P ⋙ F) φ) n := by
  have ha := (F.mapHomologicalComplexCompHomologyFunctorIso _ n).inv.naturality
    (cechComplexMap P φ)
  have h := congrArg (HomologicalComplex.homologyMap · n)
    (cechComplexFunctorMap_app_comp_cechComplexMap U F P φ)
  simp only [HomologicalComplex.homologyMap_comp] at h
  rw [cechComplexFunctorMapHomologyIso_hom, cechComplexFunctorMapHomologyIso_hom,
    cechComplexFunctorMapIso_hom, cechComplexFunctorMapIso_hom]
  -- `ha` is stated for the composite functors, whose objects and maps unfold to the ones in the
  -- goal, so the steps are combined as terms
  exact ((reassoc_of% ha) _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)

/-- **`cechComplexFunctorMapHomologyIso` is natural in the presheaf.** For a morphism of
presheaves `f : P ⟶ Q`, applying `F` to the map `Hⁿ(Č(U, P)) ⟶ Hⁿ(Č(U, Q))` induced by `f` and
then identifying with `Hⁿ(Č(U, Q ⋙ F))` is identifying with `Hⁿ(Č(U, P ⋙ F))` and then applying
the map induced by `whiskerRight f F`. -/
@[reassoc]
theorem cechComplexFunctorMapHomologyIso_hom_naturality {P Q : Cᵒᵖ ⥤ A} (f : P ⟶ Q) (n : ℕ) :
    F.map (HomologicalComplex.homologyMap ((cechComplexFunctor U).map f) n) ≫
        (cechComplexFunctorMapHomologyIso U F Q n).hom =
      (cechComplexFunctorMapHomologyIso U F P n).hom ≫
        HomologicalComplex.homologyMap
          ((cechComplexFunctor U).map (Functor.whiskerRight f F)) n := by
  have ha := (F.mapHomologicalComplexCompHomologyFunctorIso _ n).inv.naturality
    ((cechComplexFunctor U).map f)
  have h := congrArg (HomologicalComplex.homologyMap · n)
    ((cechComplexFunctorMapIso U F).hom.naturality f)
  simp only [HomologicalComplex.homologyMap_comp] at h
  rw [cechComplexFunctorMapHomologyIso_hom, cechComplexFunctorMapHomologyIso_hom]
  exact ((reassoc_of% ha) _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)

/-- **Vanishing of Čech cohomology under a faithful change of coefficients.** For a faithful
functor `F`, the degree `n` cohomology of the Čech complex of `P ⋙ F` for the family `U` vanishes
if and only if that of the Čech complex of `P` does. -/
theorem isZero_homology_cechComplex_comp_iff [F.Faithful] (P : Cᵒᵖ ⥤ A) (n : ℕ) :
    IsZero (((cechComplexFunctor U).obj (P ⋙ F)).homology n) ↔
      IsZero (((cechComplexFunctor U).obj P).homology n) := by
  rw [← (cechComplexFunctorMapHomologyIso U F P n).isZero_iff]
  exact ⟨F.isZero_of_isZero_obj, F.map_isZero⟩

/-- **Čech acyclicity under a change of coefficients.** For a functor `F` which preserves homology
and the products of the Čech complexes and reflects isomorphisms, the augmented Čech complex of
`P ⋙ F` for the family `U` is exact if and only if that of `P` is. -/
theorem quasiIso_cechAugmentation_comp_iff [HasZeroObject A] [HasZeroObject B]
    [F.ReflectsIsomorphisms] {T : C} (hT : IsTerminal T) (P : Cᵒᵖ ⥤ A) :
    QuasiIso (cechAugmentation U hT (P ⋙ F)) ↔ QuasiIso (cechAugmentation U hT P) := by
  rw [← quasiIso_iff_comp_left ((HomologicalComplex.singleMapHomologicalComplex F
      (ComplexShape.up ℕ) 0).hom.app (P.obj (op T))),
    ← map_cechAugmentation_comp_cechComplexFunctorMap, ← cechComplexFunctorMapIso_hom,
    quasiIso_iff_comp_right,
    HomologicalComplex.quasiIso_map_iff_of_preservesHomology]

end Homology

/-! ### Testing acyclicity in abelian groups -/

section HomFunctor

/-- The functor `Hom(G, -)` to abelian groups, lifted to a universe in which products indexed by
types in `Type w` exist. The elements of its value at `X` are, by definition, the lifts `ULift.up x`
of the morphisms `x : G ⟶ X`. -/
private abbrev homFunctor (G : A) : A ⥤ AddCommGrpCat.{max w v'} :=
  preadditiveCoyoneda.obj (op G) ⋙ AddCommGrpCat.uliftFunctor.{w}

variable (P : Cᵒᵖ ⥤ A) (G : A)

/-- The Čech cochain of `Hom(G, P)` given by a morphism from `G` to a term of `Č(U, P)`. -/
private def homCochain {n : ℕ} (x : G ⟶ ((cechComplexFunctor U).obj P).X n) :
    ((cechComplexFunctor U).obj (P ⋙ homFunctor.{w} G)).X n :=
  ((cechComplexFunctorMap U (homFunctor.{w} G)).app P).f n (ULift.up x)

private lemma homCochain_bijective (n : ℕ) : Function.Bijective (homCochain U P G (n := n)) := by
  have := isIso_cechComplexFunctorMap_app U (homFunctor.{w} G) P
  exact (ConcreteCategory.bijective_of_isIso
    (((cechComplexFunctorMap U (homFunctor.{w} G)).app P).f n)).comp ULift.up_bijective

private lemma d_homCochain {i j : ℕ} (x : G ⟶ ((cechComplexFunctor U).obj P).X i) :
    ((cechComplexFunctor U).obj (P ⋙ homFunctor.{w} G)).d i j (homCochain U P G x) =
      homCochain U P G (x ≫ ((cechComplexFunctor U).obj P).d i j) :=
  (ConcreteCategory.congr_hom (((cechComplexFunctorMap U (homFunctor.{w} G)).app P).comm i j)
    (ULift.up x)).trans <|
      congrArg (ConcreteCategory.hom (((cechComplexFunctorMap U (homFunctor.{w} G)).app P).f j))
        (preadditiveCoyoneda_obj_comp_uliftFunctor_map_up _ _ x)

private lemma homCochain_zero (n : ℕ) :
    homCochain U P G (0 : G ⟶ ((cechComplexFunctor U).obj P).X n) = 0 :=
  -- `ULift.up 0` is by definition the zero of the lifted group
  map_zero (((cechComplexFunctorMap U (homFunctor.{w} G)).app P).f n).hom

private lemma cechAugmentation₀_homFunctor [HasZeroObject A] {T : C} (hT : IsTerminal T)
    (s : G ⟶ P.obj (op T)) :
    cechAugmentation₀ U hT (P ⋙ homFunctor.{w} G) (ULift.up s) =
      homCochain U P G (s ≫ cechAugmentation₀ U hT P) :=
  (ConcreteCategory.congr_hom (map_cechAugmentation₀_comp_cechComplexFunctorMap U
    (homFunctor.{w} G) hT P) (ULift.up s)).symm.trans <|
      congrArg (ConcreteCategory.hom (((cechComplexFunctorMap U (homFunctor.{w} G)).app P).f 0))
        (preadditiveCoyoneda_obj_comp_uliftFunctor_map_up _ _ s)

variable {P}

/-- **Čech acyclicity can be tested on the functors `Hom(G, -)`.** If the augmented Čech complex of
the presheaf of abelian groups `Hom(G, P(-))` for the family `U` is exact for every object `G` of
the coefficient category, then so is that of `P`. The groups `Hom(G, P(X))` are lifted to a universe
with the products needed. -/
theorem quasiIso_cechAugmentation_of_forall_preadditiveCoyoneda [HasZeroObject A]
    [CategoryWithHomology A] {T : C} (hT : IsTerminal T)
    (h : ∀ G : A, QuasiIso (cechAugmentation U hT
      (P ⋙ preadditiveCoyoneda.obj (op G) ⋙ AddCommGrpCat.uliftFunctor.{w}))) :
    QuasiIso (cechAugmentation U hT P) := by
  -- the argument of `HomologicalComplex.acyclic_of_isSeparating`, for a complex which need not be
  -- acyclic in degree `0`
  rw [quasiIso_cechAugmentation_iff, ← quasiIsoAt_cechAugmentation_zero_iff,
    quasiIsoAt_cechAugmentation_zero_iff_isLimit]
  refine ⟨⟨Fork.IsLimit.ofExistsUnique fun s ↦ ?_⟩, fun n ↦ ?_⟩
  · -- in degree `0`, a morphism `G ⟶ Č⁰(U, P)` killed by the differential is a cocycle
    have hs := (h s.pt).quasiIsoAt 0
    have hinj := (homCochain_bijective U P s.pt 0).1
    obtain ⟨t, ht⟩ := exists_cechAugmentation₀_eq_of_d_eq_zero U hT _ hs (homCochain U P _ s.ι)
      (by rw [d_homCochain, KernelFork.condition s, homCochain_zero])
    refine ⟨t.down, hinj ((cechAugmentation₀_homFunctor ..).symm.trans ht), fun t' ht' ↦ ?_⟩
    have := mono_cechAugmentation₀_of_quasiIsoAt U hT _ hs
    exact ULift.up_injective <| (AddCommGrpCat.mono_iff_injective _).1 this <|
      (cechAugmentation₀_homFunctor ..).trans ((congrArg _ ht').trans ht.symm)
  · -- in positive degrees, the inclusion of the cocycles lifts along the differential
    let S := ((cechComplexFunctor U).obj P).sc' n (n + 1) (n + 2)
    have hex := ((quasiIso_cechAugmentation_iff U hT _).1 (h S.cycles)).2 n
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)] at hex ⊢
    obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).1 hex (homCochain U P _ S.iCycles)
      ((d_homCochain ..).trans ((congrArg _ S.iCycles_g).trans (homCochain_zero ..)))
    obtain ⟨t, rfl⟩ := (homCochain_bijective U P _ n).2 y
    have ht : t ≫ S.f = S.iCycles :=
      (homCochain_bijective U P _ (n + 1)).1 ((d_homCochain ..).symm.trans hy)
    have : IsSplitEpi S.toCycles := .mk' ⟨t, by simp [← cancel_mono S.iCycles, ht]⟩
    exact S.exact_iff_epi_toCycles.2 inferInstance

/-- **Čech acyclicity can be tested in abelian groups.** If the augmented Čech complex of `P ⋙ F`
for the family `U` is exact for every additive functor `F` to abelian groups which preserves
products, then so is that of `P`. The functors `F` need not be exact: the functors `Hom(G, -)`
suffice (`quasiIso_cechAugmentation_of_forall_preadditiveCoyoneda`). -/
theorem quasiIso_cechAugmentation_of_forall_comp [HasZeroObject A] [CategoryWithHomology A]
    {T : C} (hT : IsTerminal T)
    (h : ∀ (F : A ⥤ AddCommGrpCat.{max w v'}) [F.Additive]
      [∀ J : Type w, PreservesLimitsOfShape (Discrete J) F],
      QuasiIso (cechAugmentation U hT (P ⋙ F))) :
    QuasiIso (cechAugmentation U hT P) :=
  quasiIso_cechAugmentation_of_forall_preadditiveCoyoneda U hT fun G ↦ h (homFunctor G)

end HomFunctor

omit [HasProducts.{w} B] in
/-- The Čech complex functor of a family is linear when the coefficient category is. -/
instance cechComplexFunctor_linear (R : Type*) [Semiring R] [Linear R A] :
    (cechComplexFunctor (A := A) U).Linear R where
  map_smul {P Q} α r := by
    ext n : 1
    refine Pi.hom_ext _ _ fun a ↦ ?_
    rw [HomologicalComplex.smul_f_apply]
    erw [cechComplexFunctor_map_f_π]
    rw [NatTrans.app_smul]
    exact (Linear.comp_smul _ _ _ _ _ _).trans <| (congrArg (r • ·)
      (cechComplexFunctor_map_f_π U P α n a).symm).trans (Linear.smul_comp _ _ _ _ _ _).symm

end TauCeti.CategoryTheory
