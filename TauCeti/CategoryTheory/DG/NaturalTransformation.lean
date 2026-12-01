/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Functor.Basic
public import TauCeti.CategoryTheory.DG.FullSubcategory
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.CategoryTheory.Enriched.NaturalTransformation

/-!
# DG natural transformations and their components

A DG natural transformation has closed degree-zero components that commute with every homogeneous
arrow. Mathlib's unit-graded `GradedNatTrans` supplies closed degree-zero components and naturality
on all degrees. Passing the components to cohomology gives a natural transformation between the
induced functors on `H⁰`.

The enriched naturality square is equivalent to its elementwise form: for every homogeneous
morphism `f` of degree `n`, `F f` followed by the component at the target equals the component at
the source followed by `G f`, with no sign since the components have degree zero
(`TauCeti.DGNatTrans.dgComp_dgMap_dgApp`).  Conversely, closed degree-zero components satisfying
this condition define a DG natural transformation (`TauCeti.DGNatTrans.ofDGApp`), and a DG
natural transformation is determined by its components (`TauCeti.DGNatTrans.ext_dgApp`).
DG natural transformations and isomorphisms restrict to full DG subcategories which the functors
map into one another (`TauCeti.DGFullSubcategory.restrictNatTrans` and
`TauCeti.DGFullSubcategory.restrictIso`), with the ambient components.

## Reference

* B. Keller, *Deriving DG categories*, Section 1.
-/

public section

open CategoryTheory MonoidalCategory

universe v u₁ u₂

namespace TauCeti

variable {R : Type v} [CommRing R] {C : Type u₁} {D : Type u₂}
variable [TauCeti.DGCategory R C] [TauCeti.DGCategory R D]

/-- Closed degree-zero DG natural transformations, using Mathlib's graded enriched
natural transformations at the monoidal unit. -/
abbrev DGNatTrans
    (F G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :=
  UnitGradedNatTrans F G

namespace DGNatTrans

/-- The identity DG natural transformation. -/
noncomputable def id (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    DGNatTrans F F := UnitGradedNatTrans.id F

/-- Composition of DG natural transformations. -/
noncomputable def comp {F G H : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (α : DGNatTrans F G) (β : DGNatTrans G H) : DGNatTrans F H :=
  UnitGradedNatTrans.comp α β

/-- The component of the identity DG natural transformation. -/
@[simp]
theorem id_app (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (X : C) : (id F).app X = eId _ (F.obj X) := by
  simp only [id, UnitGradedNatTrans.id_app]
  rfl

/-- The component of a composite DG natural transformation. -/
@[simp]
theorem comp_app {F G H : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (α : DGNatTrans F G) (β : DGNatTrans G H) (X : C) :
    (comp α β).app X = eHomEquiv _
      (ForgetEnrichment.homOf _ (α.app X) ≫ ForgetEnrichment.homOf _ (β.app X)) := by
  simp only [comp, UnitGradedNatTrans.comp_app]
  rfl

/-! ### Components as closed degree-zero morphisms -/

/-- The degree-zero element of a complex named by a map out of the tensor unit. -/
private noncomputable def unitElem {K : CochainComplex (ModuleCat.{v} R) ℤ}
    (a : 𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ) ⟶ K) : K.X 0 :=
  (a.f 0).hom ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (𝟙_ (ModuleCat.{v} R))).inv 1)

/-- On a degree-`n` element, the right unitor followed by composition with a map out of the
tensor unit is composition with the closed degree-zero morphism that map names. -/
private theorem rightUnitor_inv_tensorHom_eComp_apply {X Y Z : D}
    {W : CochainComplex (ModuleCat.{v} R) ℤ} (φ : W ⟶ dgHomComplex R X Y)
    (a : 𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ) ⟶ dgHomComplex R Y Z) (n : ℤ) (w : W.X n) :
    (((ρ_ W).inv ≫ (φ ⊗ₘ a) ≫ eComp _ X Y Z).f n).hom w =
      dgComp R ((φ.f n).hom w) (unitElem a) (add_zero n) := by
  simp only [HomologicalComplex.comp_f, HomologicalComplex.rightUnitor_inv_f,
    Category.assoc, tensorHom_def',
    HomologicalComplex.ι_whiskerRight_assoc, HomologicalComplex.ι_whiskerLeft_assoc,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.MonoidalCategory.whiskerRight_apply]
  rw [unitElem, ← dgCompMap_tmul, dgCompMap_def]
  rfl

/-- On a degree-`n` element, the left unitor followed by composition after a map out of the
tensor unit is composition after the closed degree-zero morphism that map names. -/
private theorem leftUnitor_inv_tensorHom_eComp_apply {X Y Z : D}
    {W : CochainComplex (ModuleCat.{v} R) ℤ}
    (a : 𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ) ⟶ dgHomComplex R X Y)
    (φ : W ⟶ dgHomComplex R Y Z) (n : ℤ) (w : W.X n) :
    (((λ_ W).inv ≫ (a ⊗ₘ φ) ≫ eComp _ X Y Z).f n).hom w =
      dgComp R (unitElem a) ((φ.f n).hom w) (zero_add n) := by
  simp only [HomologicalComplex.comp_f, HomologicalComplex.leftUnitor_inv_f,
    Category.assoc, tensorHom_def,
    HomologicalComplex.ι_whiskerRight_assoc, HomologicalComplex.ι_whiskerLeft_assoc,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.MonoidalCategory.whiskerRight_apply]
  rw [unitElem, ← dgCompMap_tmul, dgCompMap_def]
  rfl

/-- The naturality square of a family of maps out of the tensor unit holds exactly when the
closed degree-zero morphisms they name commute with the actions of the two functors on
homogeneous morphisms of every degree. -/
private theorem naturality_iff {F G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    {X Y : C} (aX : 𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ) ⟶ dgHomComplex R (F.obj X) (G.obj X))
    (aY : 𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ) ⟶ dgHomComplex R (F.obj Y) (G.obj Y)) :
    (β_ (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) (dgHomComplex R X Y)).hom ≫
        (F.map X Y ⊗ₘ aY) ≫ eComp _ (F.obj X) (F.obj Y) (G.obj Y) =
      (aX ⊗ₘ G.map X Y) ≫ eComp _ (F.obj X) (G.obj X) (G.obj Y) ↔
    ∀ (n : ℤ) (f : DGHom R n X Y),
      dgComp R (F.dgMap n f) (unitElem aY) (add_zero n) =
        dgComp R (unitElem aX) (G.dgMap n f) (zero_add n) := by
  -- Precomposing with the left unitor turns the braiding of the tensor unit into the right
  -- unitor, after which both sides are evaluated on homogeneous morphisms.
  rw [← cancel_epi (λ_ (dgHomComplex R X Y)).inv, leftUnitor_inv_braiding_assoc]
  constructor
  · intro h n f
    have key := congrArg (fun φ ↦ (φ.f n).hom f) h
    simpa only [rightUnitor_inv_tensorHom_eComp_apply, leftUnitor_inv_tensorHom_eComp_apply,
      EnrichedFunctor.dgMap_apply] using key
  · intro h
    ext n f
    rw [rightUnitor_inv_tensorHom_eComp_apply, leftUnitor_inv_tensorHom_eComp_apply]
    simpa only [EnrichedFunctor.dgMap_apply] using h n f

/-- The element named by the underlying morphism of a closed degree-zero morphism is that
morphism. -/
private theorem unitElem_eHomEquiv_dgClosedHomOf {X Y : D} (f : DGHom R 0 X Y)
    (hf : f ∈ dgCycles R X Y) :
    unitElem (K := dgHomComplex R X Y)
      (eHomEquiv (CochainComplex (ModuleCat.{v} R) ℤ) (dgClosedHomOf R f hf)) = f :=
  (dgClosedHom_def R _).symm.trans (dgClosedHom_dgClosedHomOf R f hf)

variable {F G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}

/-- The **component** of a DG natural transformation at an object, as a closed degree-zero
morphism. -/
noncomputable def dgApp (α : DGNatTrans F G) (X : C) : DGHom R 0 (F.obj X) (G.obj X) :=
  unitElem (α.app X)

/-- The component of a DG natural transformation is the closed degree-zero morphism underlying its
enriched component. -/
theorem dgApp_eq_dgClosedHom (α : DGNatTrans F G) (X : C) :
    α.dgApp X = dgClosedHom R (ForgetEnrichment.homOf _ (α.app X)) :=
  (dgClosedHom_def R _).symm

/-- The component of a DG natural transformation is closed. -/
theorem dgApp_mem_dgCycles (α : DGNatTrans F G) (X : C) :
    α.dgApp X ∈ dgCycles R (F.obj X) (G.obj X) := by
  rw [dgApp_eq_dgClosedHom]
  exact dgClosedHom_mem_dgCycles R _

/-- **Naturality of a DG natural transformation** on homogeneous morphisms of every degree: for
`f` of degree `n`, `F f` followed by the component at the target is the component at the source
followed by `G f`. -/
theorem dgComp_dgMap_dgApp (α : DGNatTrans F G) {X Y : C} {n : ℤ} (f : DGHom R n X Y) :
    dgComp R (F.dgMap n f) (α.dgApp Y) (add_zero n) =
      dgComp R (α.dgApp X) (G.dgMap n f) (zero_add n) :=
  (naturality_iff (α.app X) (α.app Y)).1 (α.naturality X Y) n f

/-- DG natural transformations are determined by their components. -/
theorem ext_dgApp {α β : DGNatTrans F G} (h : ∀ X, α.dgApp X = β.dgApp X) : α = β := by
  apply GradedNatTrans.ext
  funext X
  have := congrArg (ForgetEnrichment.homTo (CochainComplex (ModuleCat.{v} R) ℤ))
    (dgClosedHom_injective R (by simpa only [dgApp_eq_dgClosedHom] using h X))
  -- `homTo` and `homOf` are mutually inverse identifications of the same morphisms.
  exact this

/-- The **DG natural transformation with prescribed components**: closed degree-zero morphisms
`η X : F X ⟶ G X` which commute with the actions of `F` and `G` on homogeneous morphisms of every
degree. -/
noncomputable def ofDGApp (η : ∀ X, DGHom R 0 (F.obj X) (G.obj X))
    (hη : ∀ X, η X ∈ dgCycles R (F.obj X) (G.obj X))
    (naturality : ∀ {X Y : C} (n : ℤ) (f : DGHom R n X Y),
      dgComp R (F.dgMap n f) (η Y) (add_zero n) = dgComp R (η X) (G.dgMap n f) (zero_add n)) :
    DGNatTrans F G where
  app X := eHomEquiv _ (dgClosedHomOf R (η X) (hη X))
  naturality X Y := by
    dsimp only [Center.ofBraided, Center.ofBraidedObj]
    refine (naturality_iff _ _).2 fun n f ↦ ?_
    rw [unitElem_eHomEquiv_dgClosedHomOf, unitElem_eHomEquiv_dgClosedHomOf]
    exact naturality n f

/-- The components of the DG natural transformation with prescribed components are the
prescribed ones. -/
@[simp]
theorem dgApp_ofDGApp (η : ∀ X, DGHom R 0 (F.obj X) (G.obj X))
    (hη : ∀ X, η X ∈ dgCycles R (F.obj X) (G.obj X))
    (naturality : ∀ {X Y : C} (n : ℤ) (f : DGHom R n X Y),
      dgComp R (F.dgMap n f) (η Y) (add_zero n) = dgComp R (η X) (G.dgMap n f) (zero_add n))
    (X : C) :
    (ofDGApp η hη naturality).dgApp X = η X :=
  unitElem_eHomEquiv_dgClosedHomOf (η X) (hη X)

/-- The components of the identity DG natural transformation are identities. -/
@[simp]
theorem dgApp_id (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) (X : C) :
    (DGNatTrans.id F).dgApp X = dgId R (F.obj X) := by
  rw [dgApp_eq_dgClosedHom, id_app, ForgetEnrichment.homOf_eId, dgClosedHom_id]
  -- `ForgetEnrichment.to` is the identity on objects.
  rfl

/-- The components of a composite DG natural transformation are the composites of the
components. -/
@[simp]
theorem dgApp_comp {H : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (α : DGNatTrans F G) (β : DGNatTrans G H) (X : C) :
    (comp α β).dgApp X = dgCompZero R (α.dgApp X) (β.dgApp X) := by
  simp only [dgApp_eq_dgClosedHom, comp_app]
  -- `eHomEquiv` is the identity on the underlying category of the enrichment.
  exact dgClosedHom_comp (C := D) R _ _

end DGNatTrans

/-- DG functors with closed degree-zero DG natural transformations as morphisms. -/
@[ext]
structure DGFunctor (R : Type v) [CommRing R] (C : Type u₁) (D : Type u₂)
    [TauCeti.DGCategory R C] [TauCeti.DGCategory R D] where
  /-- The underlying functor enriched in cochain complexes. -/
  toEnrichedFunctor : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D

noncomputable instance : Category (DGFunctor R C D) where
  Hom F G := DGNatTrans F.toEnrichedFunctor G.toEnrichedFunctor
  id F := DGNatTrans.id F.toEnrichedFunctor
  comp α β := DGNatTrans.comp α β
  id_comp := by
    intro F G α
    apply GradedNatTrans.ext
    funext X
    simp [DGNatTrans.comp_app, DGNatTrans.id_app, eHomEquiv]
    rfl
  comp_id := by
    intro F G α
    apply GradedNatTrans.ext
    funext X
    simp [DGNatTrans.comp_app, DGNatTrans.id_app, eHomEquiv]
    rfl
  assoc := by
    intro F G H I α β γ
    apply GradedNatTrans.ext
    funext X
    simp only [DGNatTrans.comp_app, eHomEquiv]
    -- Composition of unit-shaped components reduces to ordinary composition in `Z⁰`.
    change (ForgetEnrichment.homOf _ (α.app X) ≫
        ForgetEnrichment.homOf _ (β.app X)) ≫
        ForgetEnrichment.homOf _ (γ.app X) =
      ForgetEnrichment.homOf _ (α.app X) ≫
        (ForgetEnrichment.homOf _ (β.app X) ≫
          ForgetEnrichment.homOf _ (γ.app X))
    exact Category.assoc _ _ _

namespace DGFunctor

/-- Pointwise isomorphisms of closed morphisms that commute with all homogeneous maps
assemble into a DG natural isomorphism. -/
noncomputable def isoOfComponents
    {F G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (e : ∀ X, ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ) (F.obj X) ≅
      ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ) (G.obj X))
    (naturality : ∀ {X Y : C} (n : ℤ) (f : DGHom R n X Y),
      dgComp R (F.dgMap n f) (dgClosedHom R (e Y).hom) (add_zero n) =
        dgComp R (dgClosedHom R (e X).hom) (G.dgMap n f) (zero_add n)) :
    (⟨F⟩ : DGFunctor R C D) ≅ ⟨G⟩ where
  hom := DGNatTrans.ofDGApp (fun X ↦ dgClosedHom R (e X).hom)
    (fun X ↦ dgClosedHom_mem_dgCycles R _) naturality
  inv := DGNatTrans.ofDGApp (fun X ↦ dgClosedHom R (e X).inv)
    (fun X ↦ dgClosedHom_mem_dgCycles R _) (fun {X Y} n f ↦ by
      apply dgComp_inv_naturality R _ _ _ _ _ _ _ _ (naturality n f)
      · simpa only [dgClosedHom_comp, dgClosedHom_id, dgCompZero_def, ForgetEnrichment.to_of] using
          congrArg (dgClosedHom R) (e X).inv_hom_id
      · simpa only [dgClosedHom_comp, dgClosedHom_id, dgCompZero_def, ForgetEnrichment.to_of] using
          congrArg (dgClosedHom R) (e Y).hom_inv_id)
  hom_inv_id := by
    -- Morphisms of DGFunctor compose by DGNatTrans.comp.
    change DGNatTrans.comp _ _ = DGNatTrans.id _
    apply DGNatTrans.ext_dgApp
    intro X
    simp only [DGNatTrans.dgApp_comp, DGNatTrans.dgApp_ofDGApp, DGNatTrans.dgApp_id]
    exact (dgClosedHom_comp R _ _).symm.trans
      ((congrArg (dgClosedHom R) (e X).hom_inv_id).trans (dgClosedHom_id R _))
  inv_hom_id := by
    -- Morphisms of DGFunctor compose by DGNatTrans.comp.
    change DGNatTrans.comp _ _ = DGNatTrans.id _
    apply DGNatTrans.ext_dgApp
    intro X
    simp only [DGNatTrans.dgApp_comp, DGNatTrans.dgApp_ofDGApp, DGNatTrans.dgApp_id]
    exact (dgClosedHom_comp R _ _).symm.trans
      ((congrArg (dgClosedHom R) (e X).inv_hom_id).trans (dgClosedHom_id R _))

/-- The forward components of the pointwise DG isomorphism are the prescribed closed maps. -/
@[simp]
theorem dgApp_isoOfComponents_hom
    {F G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (e : ∀ X, ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ) (F.obj X) ≅
      ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ) (G.obj X))
    (naturality : ∀ {X Y : C} (n : ℤ) (f : DGHom R n X Y),
      dgComp R (F.dgMap n f) (dgClosedHom R (e Y).hom) (add_zero n) =
        dgComp R (dgClosedHom R (e X).hom) (G.dgMap n f) (zero_add n)) (X : C) :
    (isoOfComponents e naturality).hom.dgApp X = dgClosedHom R (e X).hom := by
  unfold isoOfComponents
  exact DGNatTrans.dgApp_ofDGApp _ _ naturality X

/-- The inverse components of the pointwise DG isomorphism are the prescribed inverses. -/
@[simp]
theorem dgApp_isoOfComponents_inv
    {F G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (e : ∀ X, ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ) (F.obj X) ≅
      ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ) (G.obj X))
    (naturality : ∀ {X Y : C} (n : ℤ) (f : DGHom R n X Y),
      dgComp R (F.dgMap n f) (dgClosedHom R (e Y).hom) (add_zero n) =
        dgComp R (dgClosedHom R (e X).hom) (G.dgMap n f) (zero_add n)) (X : C) :
    (isoOfComponents e naturality).inv.dgApp X = dgClosedHom R (e X).inv := by
  unfold isoOfComponents
  -- Keep the constructor’s inverse-naturality proof available to the component lemma.
  generalize_proofs
  apply DGNatTrans.dgApp_ofDGApp
  assumption

end DGFunctor

namespace DGNatTrans

/-- The component of a DG natural transformation on the homotopy category is the
homotopy class of its closed degree-zero component. -/
noncomputable def mapDGHomotopyCategory
    {F G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (α : DGNatTrans F G) :
    F.mapDGHomotopyCategory ⟶ G.mapDGHomotopyCategory where
  app X := (TauCeti.dgClosedToHomotopy (C := D) R).map
    (ForgetEnrichment.homOf (C := D) (CochainComplex (ModuleCat.{v} R) ℤ)
      (α.app (TauCeti.DGHomotopyCategory.underlying R X)))
  naturality := by
    intro X Y f
    rcases X with ⟨X⟩
    rcases Y with ⟨Y⟩
    obtain ⟨g, hg, rfl⟩ := TauCeti.exists_dgHomotopyClass_eq R f
    have h := congrArg (fun q => (TauCeti.dgClosedToHomotopy (C := D) R).map q)
      ((UnitGradedNatTrans.toOrdinary α).naturality
        (TauCeti.dgClosedHomOf R g hg))
    simp only [UnitGradedNatTrans.toOrdinary_app] at h
    rw [Functor.map_comp, Functor.map_comp] at h
    have hmap (J : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
        (TauCeti.dgClosedToHomotopy (C := D) R).map
          (J.forget.map (TauCeti.dgClosedHomOf R g hg)) =
          J.mapDGHomotopyCategory.map (TauCeti.dgHomotopyClass R g hg) := by
      simp only [EnrichedFunctor.forget_map]
      simp only [TauCeti.dgClosedToHomotopy_map, TauCeti.DGHomotopyCategory.homOf_def]
      simp only [J.dgClosedHom_forget_map]
      simp only [TauCeti.dgClosedHom_dgClosedHomOf, J.mapDGHomotopyCategory_map,
        TauCeti.homologyMap_dgHomotopyClass, J.dgMap_apply, ForgetEnrichment.to_of]
      rfl
    rw [← hmap F, ← hmap G]
    -- The forgetful object wrappers reduce to the same DG objects.
    exact h

/-- On an object, the induced transformation is the homotopy class of the closed component. -/
@[simp]
theorem mapDGHomotopyCategory_app
    {F G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (α : DGNatTrans F G)
    (X : C) :
    (mapDGHomotopyCategory α).app (TauCeti.DGHomotopyCategory.of R X) =
      TauCeti.DGHomotopyCategory.homOf R
        (TauCeti.dgClosedHom R
          (ForgetEnrichment.homOf (C := D) (CochainComplex (ModuleCat.{v} R) ℤ)
            (α.app X)))
        (TauCeti.dgClosedHom_mem_dgCycles R _) := by
  unfold mapDGHomotopyCategory
  dsimp only [TauCeti.DGHomotopyCategory.underlying_of]
  exact TauCeti.dgClosedToHomotopy_map R _

/-- On an object, the induced transformation is the homotopy class of the component
`TauCeti.DGNatTrans.dgApp`. -/
theorem mapDGHomotopyCategory_app_eq_homOf_dgApp
    {F G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (α : DGNatTrans F G) (X : C) :
    (mapDGHomotopyCategory α).app (TauCeti.DGHomotopyCategory.of R X) =
      TauCeti.DGHomotopyCategory.homOf R (α.dgApp X) (α.dgApp_mem_dgCycles X) := by
  rw [mapDGHomotopyCategory_app]
  congr 1
  exact (dgApp_eq_dgClosedHom α X).symm

/-- A component of the induced transformation vanishes exactly when the corresponding closed
degree-zero DG morphism is a boundary. -/
-- This remains outside `simp`: `mapDGHomotopyCategory_app` already reduces its left side.
theorem mapDGHomotopyCategory_app_eq_zero_iff
    {F G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (α : DGNatTrans F G)
    (X : C) :
    (mapDGHomotopyCategory α).app (TauCeti.DGHomotopyCategory.of R X) = 0 ↔
      TauCeti.dgClosedHom R
        (ForgetEnrichment.homOf (C := D) (CochainComplex (ModuleCat.{v} R) ℤ)
          (α.app X)) ∈
          TauCeti.dgBoundaries R (F.obj X) (G.obj X) := by
  unfold mapDGHomotopyCategory
  dsimp only [TauCeti.DGHomotopyCategory.underlying_of]
  exact TauCeti.dgClosedToHomotopy_map_eq_zero_iff (C := D) R _

/-- Passing the identity DG transformation to `H⁰` gives the identity transformation. -/
@[simp]
theorem mapDGHomotopyCategory_id
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    mapDGHomotopyCategory (DGNatTrans.id F) = 𝟙 F.mapDGHomotopyCategory := by
  ext X
  rcases X with ⟨X⟩
  simp only [mapDGHomotopyCategory, NatTrans.id_app, DGNatTrans.id_app]
  -- The identity component is the enriched identity after forgetting enrichment.
  exact (TauCeti.dgClosedToHomotopy (C := D) R).map_id _

/-- Passing a composite of DG transformations to `H⁰` composes their images. -/
@[simp]
theorem mapDGHomotopyCategory_comp
    {F G H : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (α : DGNatTrans F G) (β : DGNatTrans G H) :
    mapDGHomotopyCategory (DGNatTrans.comp α β) =
      mapDGHomotopyCategory α ≫ mapDGHomotopyCategory β := by
  ext X
  rcases X with ⟨X⟩
  simp only [mapDGHomotopyCategory, NatTrans.comp_app, DGNatTrans.comp_app]
  -- The composite's unit-graded component is ordinary composition under `homOf`.
  exact (TauCeti.dgClosedToHomotopy (C := D) R).map_comp _ _

end DGNatTrans

/-- Taking `H⁰` sends DG functors and DG natural transformations to ordinary functors and
natural transformations. -/
@[expose]
noncomputable def mapDGHomotopyCategoryFunctor :
    DGFunctor R C D ⥤
      (TauCeti.DGHomotopyCategory R C ⥤ TauCeti.DGHomotopyCategory R D) where
  obj F := F.toEnrichedFunctor.mapDGHomotopyCategory
  map α := DGNatTrans.mapDGHomotopyCategory α
  map_id F := DGNatTrans.mapDGHomotopyCategory_id F.toEnrichedFunctor
  map_comp α β := DGNatTrans.mapDGHomotopyCategory_comp α β

/-- On objects, the functor takes a DG functor to its induced functor on `H⁰`. -/
@[simp]
theorem mapDGHomotopyCategoryFunctor_obj (F : DGFunctor R C D) :
    mapDGHomotopyCategoryFunctor.obj F = F.toEnrichedFunctor.mapDGHomotopyCategory :=
  (rfl)

/-- On morphisms, the functor takes a DG transformation to its induced transformation on `H⁰`. -/
@[simp]
theorem mapDGHomotopyCategoryFunctor_map {F G : DGFunctor R C D} (α : F ⟶ G) :
    mapDGHomotopyCategoryFunctor.map α = DGNatTrans.mapDGHomotopyCategory α :=
  (rfl)

namespace DGFunctor

/-- A DG natural isomorphism induces a natural isomorphism of the induced functors on `H⁰`.
This is the image of `e` under `TauCeti.mapDGHomotopyCategoryFunctor`, stated between the
induced functors. -/
noncomputable def mapDGHomotopyCategoryIso {F G : DGFunctor R C D} (e : F ≅ G) :
    F.toEnrichedFunctor.mapDGHomotopyCategory ≅ G.toEnrichedFunctor.mapDGHomotopyCategory :=
  mapDGHomotopyCategoryFunctor.mapIso e

/-- The forward transformation of the induced isomorphism on `H⁰`. -/
@[simp]
theorem mapDGHomotopyCategoryIso_hom {F G : DGFunctor R C D} (e : F ≅ G) :
    (mapDGHomotopyCategoryIso e).hom = DGNatTrans.mapDGHomotopyCategory e.hom :=
  (rfl)

/-- The inverse transformation of the induced isomorphism on `H⁰`. -/
@[simp]
theorem mapDGHomotopyCategoryIso_inv {F G : DGFunctor R C D} (e : F ≅ G) :
    (mapDGHomotopyCategoryIso e).inv = DGNatTrans.mapDGHomotopyCategory e.inv :=
  (rfl)

end DGFunctor

namespace DGFullSubcategory

variable {P : C → Prop} {Q : D → Prop}
  {F G H : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
  {hF : ∀ X, P X → Q (F.obj X)} {hG : ∀ X, P X → Q (G.obj X)} {hH : ∀ X, P X → Q (H.obj X)}

variable (hF hG) in
/-- The ambient components of a DG natural transformation commute with the restricted DG
functors. -/
private theorem dgComp_restrict_dgMap_dgApp (α : DGNatTrans F G) {X Y : DGFullSubcategory P}
    (n : ℤ) (f : DGHom R n X Y) :
    dgComp (C := DGFullSubcategory Q) R ((restrict R F hF).dgMap n f) (α.dgApp Y.obj)
        (add_zero n) =
      dgComp (C := DGFullSubcategory Q) R (Y := (restrict R G hG).obj X) (α.dgApp X.obj)
        ((restrict R G hG).dgMap n f) (zero_add n) := by
  refine (dgComp_eq (P := Q) R _ _ _).trans (Eq.trans ?_ (dgComp_eq (P := Q)
    (Y := (restrict R G hG).obj X) R _ _ _).symm)
  rw [restrict_dgMap, restrict_dgMap]
  exact α.dgComp_dgMap_dgApp (X := X.obj) (Y := Y.obj) f

variable (hF hG) in
/-- The restriction of a DG natural transformation to full DG subcategories which both DG
functors map into one another. Its components are the ambient components. -/
noncomputable def restrictNatTrans (α : DGNatTrans F G) :
    DGNatTrans (restrict R F hF) (restrict R G hG) :=
  DGNatTrans.ofDGApp (fun X ↦ α.dgApp X.obj)
    (fun X ↦ (mem_dgCycles R).2 ((dgDifferential_eq R 0 _).trans
      ((mem_dgCycles R).1 (α.dgApp_mem_dgCycles X.obj))))
    (dgComp_restrict_dgMap_dgApp hF hG α)

/-- The components of a restricted DG natural transformation are the ambient components. -/
@[simp]
theorem dgApp_restrictNatTrans (α : DGNatTrans F G) (X : DGFullSubcategory P) :
    (restrictNatTrans hF hG α).dgApp X = α.dgApp X.obj := by
  unfold restrictNatTrans
  exact DGNatTrans.dgApp_ofDGApp _ _ (dgComp_restrict_dgMap_dgApp hF hG α) X

/-- Restriction preserves identity DG natural transformations. -/
@[simp]
theorem restrictNatTrans_id :
    restrictNatTrans hF hF (DGNatTrans.id F) = DGNatTrans.id (restrict R F hF) :=
  DGNatTrans.ext_dgApp fun X ↦ by
    rw [dgApp_restrictNatTrans, DGNatTrans.dgApp_id, DGNatTrans.dgApp_id]
    exact (dgId_eq (P := Q) R ((restrict R F hF).obj X)).symm

/-- Restriction preserves composites of DG natural transformations. -/
@[simp]
theorem restrictNatTrans_comp (α : DGNatTrans F G) (β : DGNatTrans G H) :
    restrictNatTrans hF hH (DGNatTrans.comp α β) =
      DGNatTrans.comp (restrictNatTrans hF hG α) (restrictNatTrans hG hH β) :=
  DGNatTrans.ext_dgApp fun X ↦ by
    rw [dgApp_restrictNatTrans, DGNatTrans.dgApp_comp, DGNatTrans.dgApp_comp,
      dgApp_restrictNatTrans, dgApp_restrictNatTrans, dgCompZero_def]
    exact ((dgCompZero_def (X := (restrict R F hF).obj X) (Y := (restrict R G hG).obj X)
      (Z := (restrict R H hH).obj X) R _ _).trans (dgComp_eq (P := Q) R _ _ (zero_add 0))).symm

variable (hF hG) in
/-- The restriction of a DG natural isomorphism to full DG subcategories which both DG functors
map into one another. Its components are the ambient components. -/
noncomputable def restrictIso (e : (⟨F⟩ : DGFunctor R C D) ≅ ⟨G⟩) :
    (⟨restrict R F hF⟩ : DGFunctor R (DGFullSubcategory P) (DGFullSubcategory Q)) ≅
      ⟨restrict R G hG⟩ where
  hom := restrictNatTrans hF hG e.hom
  inv := restrictNatTrans hG hF e.inv
  hom_inv_id := (restrictNatTrans_comp e.hom e.inv).symm.trans
    ((congrArg (restrictNatTrans hF hF) e.hom_inv_id).trans restrictNatTrans_id)
  inv_hom_id := (restrictNatTrans_comp e.inv e.hom).symm.trans
    ((congrArg (restrictNatTrans hG hG) e.inv_hom_id).trans restrictNatTrans_id)

/-- The forward components of a restricted DG natural isomorphism are the ambient ones. -/
@[simp]
theorem dgApp_restrictIso_hom (e : (⟨F⟩ : DGFunctor R C D) ≅ ⟨G⟩) (X : DGFullSubcategory P) :
    (restrictIso hF hG e).hom.dgApp X = e.hom.dgApp X.obj :=
  dgApp_restrictNatTrans e.hom X

/-- The inverse components of a restricted DG natural isomorphism are the ambient ones. -/
@[simp]
theorem dgApp_restrictIso_inv (e : (⟨F⟩ : DGFunctor R C D) ≅ ⟨G⟩) (X : DGFullSubcategory P) :
    (restrictIso hF hG e).inv.dgApp X = e.inv.dgApp X.obj :=
  dgApp_restrictNatTrans e.inv X

end DGFullSubcategory

end TauCeti
