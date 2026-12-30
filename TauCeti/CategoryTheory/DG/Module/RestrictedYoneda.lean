/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Functor.Closed
public import TauCeti.CategoryTheory.DG.Yoneda

/-!
# Restricted DG Yoneda

Given a DG functor `F : C ⥤ D`, each `D(F(-), T)` defines a right `C`-module.
When `C` is small, these restricted representables form a DG functor from `D` to right
`C`-modules, with Hom complexes of modules indexed by the objects of `C`. The construction uses
the precomposition and postcomposition maps of `TauCeti.dgRepresentable` and `TauCeti.dgYoneda`.

## References

* B. Keller, *On differential graded categories*, Sections 3.1 and 4.5.
-/

public section

noncomputable section

namespace CategoryTheory.EnrichedFunctor

open TauCeti Opposite CochainComplex.HomComplex

universe v u₁ u₂

attribute [local implicit_reducible] EnrichedFunctor.comp

section Representable

variable {R : Type v} [CommRing R] {C : Type u₁} {D : Type u₂}
  [DGCategory R C] [DGCategory R D]

variable (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)

-- The object projection of this composite must reduce in the homogeneous component formulas.
/-- The right module whose value at `X` is the Hom complex from `F X` to `T`. -/
@[expose]
def dgRestrictedRepresentable (T : D) :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) Cᵒᵖ
      (CochainComplex (ModuleCat.{v} R) ℤ) :=
  F.op.comp _ (dgRepresentable R T)

/-- The value of a restricted representable is a Hom complex in the target category. -/
@[simp]
theorem dgRestrictedRepresentable_obj (T : D) (X : C) :
    (F.dgRestrictedRepresentable T).obj (Opposite.op X) = dgHomComplex R (F.obj X) T :=
  (rfl)

/-- The module action is precomposition with the image of the base morphism. -/
@[simp]
theorem dgRestrictedRepresentable_dgMap (T : D) {X Y : C} {n : ℤ} (f : DGHom R n Y X) :
    (F.dgRestrictedRepresentable T).dgMap n (X := Opposite.op X) (Y := Opposite.op Y) f =
      dgPrecomp R T n (F.dgMap n f) := by
  unfold dgRestrictedRepresentable
  rw [comp_dgMap, op_dgMap]
  exact dgRepresentable_dgMap R T (F.dgMap n f)

/-- The comparison from the representable at `X` to the restricted representable at `F X`,
induced by the maps of `F` on Hom complexes. -/
def dgRestrictedRepresentableHom (X : C) :
    (⟨dgRepresentable R X⟩ : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) ⟶
      ⟨F.dgRestrictedRepresentable (F.obj X)⟩ :=
  (dgYonedaEquiv X (F.dgRestrictedRepresentable (F.obj X))).symm
    ⟨dgId R (F.obj X), LinearMap.mem_ker.mpr (dgDifferential_dgId R _)⟩

private theorem dgRestrictedRepresentableHom_dgApp_v (X Y : C) (n : ℤ) (f : DGHom R n Y X) :
    (((F.dgRestrictedRepresentableHom X).dgApp (Opposite.op Y) :
      Cochain (dgHomComplex R Y X) (dgHomComplex R (F.obj Y) (F.obj X)) 0).v
        n n (add_zero n)).hom f = F.dgMap n f := by
  unfold dgRestrictedRepresentableHom
  erw [dgApp_dgYonedaEquiv_symm_v, dgRestrictedRepresentable_dgMap, dgPrecomp_v, dgComp_dgId]

/-- The component of the representable comparison is the enriched map on Hom complexes. -/
@[simp]
theorem dgRestrictedRepresentableHom_app (X Y : C) :
    ForgetEnrichment.homOf (CochainComplex (ModuleCat.{v} R) ℤ)
      ((F.dgRestrictedRepresentableHom X).app (Opposite.op Y)) =
    (cochainComplexToDGClosed R (ModuleCat.{v} R)).map (F.map Y X) := by
  apply dgClosedHom_injective R
  rw [← DGNatTrans.dgApp_eq_dgClosedHom]
  refine Cochain.ext₀ _ _ fun n ↦ ?_
  ext f
  erw [dgRestrictedRepresentableHom_dgApp_v, dgClosedHom_cochainComplexToDGClosed_map_v]
  exact F.dgMap_apply f

private def restrictedComponentIso (X : C) [hF : ∀ Y : C, IsIso (F.map Y X)] (Y : Cᵒᵖ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ) ((dgRepresentable R X).obj Y) ≅
      ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ)
        ((F.dgRestrictedRepresentable (F.obj X)).obj Y) :=
  (cochainComplexToDGClosed R (ModuleCat.{v} R)).mapIso
    (@asIso _ _ _ _ (F.map Y.unop X) (hF Y.unop))

private theorem dgClosedHom_restrictedComponentIso_hom (X : C)
    [∀ Y : C, IsIso (F.map Y X)] (Y : Cᵒᵖ) :
    dgClosedHom R (F.restrictedComponentIso X Y).hom =
      (F.dgRestrictedRepresentableHom X).dgApp Y := by
  induction Y with
  | op Y =>
    rw [DGNatTrans.dgApp_eq_dgClosedHom, dgRestrictedRepresentableHom_app]
    rfl

private theorem restrictedComponentIso_naturality (X : C)
    [∀ Y : C, IsIso (F.map Y X)] {Y Z : Cᵒᵖ} (n : ℤ) (f : DGHom R n Y Z) :
    dgComp R ((dgRepresentable R X).dgMap n f) (dgClosedHom R (F.restrictedComponentIso X Z).hom)
        (add_zero n) =
      dgComp R (dgClosedHom R (F.restrictedComponentIso X Y).hom)
        ((F.dgRestrictedRepresentable (F.obj X)).dgMap n f) (zero_add n) := by
  rw [dgClosedHom_restrictedComponentIso_hom, dgClosedHom_restrictedComponentIso_hom]
  exact (F.dgRestrictedRepresentableHom X).dgComp_dgMap_dgApp (X := Y) (Y := Z) f

/-- If a DG functor is an isomorphism on Hom complexes into `X`, then the restricted
representable at `F X` is isomorphic to the original representable at `X`.
The comparison is induced by the functor's maps on Hom complexes. -/
def dgRestrictedRepresentableIso (X : C) [∀ Y : C, IsIso (F.map Y X)] :
    (⟨dgRepresentable R X⟩ : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) ≅
      ⟨F.dgRestrictedRepresentable (F.obj X)⟩ :=
  DGFunctor.isoOfComponents (F.restrictedComponentIso X) (F.restrictedComponentIso_naturality X)

/-- The isomorphism of representables has the canonical comparison as its forward map. -/
@[simp]
theorem dgRestrictedRepresentableIso_hom (X : C) [∀ Y : C, IsIso (F.map Y X)] :
    (F.dgRestrictedRepresentableIso X).hom = F.dgRestrictedRepresentableHom X := by
  apply DGNatTrans.ext_dgApp
  intro Y
  unfold dgRestrictedRepresentableIso
  exact (DGFunctor.dgApp_isoOfComponents_hom (F.restrictedComponentIso X)
    (F.restrictedComponentIso_naturality X) Y).trans
    (F.dgClosedHom_restrictedComponentIso_hom X Y)

end Representable

variable {R : Type v} [CommRing R] {C : Type v} {D : Type u₂}
  [DGCategory R C] [DGCategory R D]
  (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)

-- The object projection reduces to the restricted representable in the dependent component rule.
/-- Restricted Yoneda sends a target object to its representable restricted along `F` and
acts on morphisms by postcomposition. -/
@[expose]
def dgRestrictedYoneda :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) D
      (DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) := by
  refine DGFunctor.ofDGMapComponents R (fun T ↦ ⟨F.dgRestrictedRepresentable T⟩)
    (fun n X ↦ dgPostcomp R (F.op.obj X) n) (fun {T U} n f ↦ ?_)
    (fun _ f X ↦ dgPostcomp_dgDifferential R (F.op.obj X) f)
    (fun T X ↦ dgPostcomp_dgId R (F.op.obj X) T)
    (fun f g h X ↦ dgPostcomp_dgComp R (F.op.obj X) f g h)
  refine DGFunctor.isNatural_iff.2 fun X Y p g ↦ ?_
  change dgComp R ((F.op.comp _ (dgRepresentable R T)).dgMap p g)
      (dgPostcomp R (F.op.obj Y) n f) rfl =
    (p * n).negOnePow • dgComp R (dgPostcomp R (F.op.obj X) n f)
      ((F.op.comp _ (dgRepresentable R U)).dgMap p g) (add_comm n p)
  erw [comp_dgMap, comp_dgMap]
  exact dgComp_dgMap_dgPostcomp R (F.op.dgMap p g) f rfl (add_comm n p)

/-- Restricted Yoneda takes objects to their restricted representables. -/
@[simp]
theorem dgRestrictedYoneda_obj (T : D) :
    (F.dgRestrictedYoneda.obj T).toEnrichedFunctor = F.dgRestrictedRepresentable T :=
  (rfl)

/-- The component of the image of a homogeneous map is postcomposition at the image object. -/
@[simp]
theorem dgApp_dgRestrictedYoneda_dgMap {T U : D} {n : ℤ} (f : DGHom R n T U) (X : C) :
    DGFunctor.dgApp R n (Opposite.op X) (F.dgRestrictedYoneda.dgMap n f) =
      dgPostcomp R (Opposite.op (F.obj X)) n f := by
  unfold dgRestrictedYoneda
  erw [dgMap_apply]
  exact DGFunctor.dgApp_dgHomOfComponents (C := Cᵒᵖ) R _ _ f _

/-- Precomposition with the comparison of representables followed by Yoneda evaluation
is a left inverse to restricted Yoneda on Hom complexes from `F X`. -/
theorem dgRestrictedYoneda_map_comp_yoneda (X : C) (T : D) :
    F.dgRestrictedYoneda.map (F.obj X) T ≫
        eHomWhiskerRight (CochainComplex (ModuleCat.{v} R) ℤ)
          ((DGFunctor.toDGClosed R Cᵒᵖ _).map (F.dgRestrictedRepresentableHom X))
          (ForgetEnrichment.of _ (F.dgRestrictedYoneda.obj T)) ≫
        (dgRepresentableHomIso R X (F.dgRestrictedRepresentable T)).hom = 𝟙 _ := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.id_f]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [← dgMap_apply, eHomWhiskerRight_f_apply, dgRepresentableHomIso_hom_f_apply]
  -- Read the result as evaluation of the composite module transformation.
  change dgRepresentableHomEquiv R X (F.dgRestrictedRepresentable T) n
      (dgComp R (dgClosedHom R ((DGFunctor.toDGClosed R Cᵒᵖ _).map
        (F.dgRestrictedRepresentableHom X))) (F.dgRestrictedYoneda.dgMap n f) (zero_add n)) = f
  erw [DGFunctor.dgClosedHom_toDGClosed_map, dgRepresentableHomEquiv_apply,
    DGFunctor.dgApp_dgComp, DGFunctor.dgApp_homEquivDGCycles_apply,
    dgRestrictedRepresentableHom_app, dgApp_dgRestrictedYoneda_dgMap]
  erw [dgComp_degree_zero_left, Cochain.comp_v _ _ (zero_add n) 0 0 n (add_zero 0) (zero_add n)]
  erw [ModuleCat.hom_comp, LinearMap.comp_apply, dgClosedHom_cochainComplexToDGClosed_map_v,
    ← dgMap_apply, dgMap_dgId, dgPostcomp_v]
  simp only [zero_mul, Int.negOnePow_zero, one_smul, dgId_dgComp]
  rfl

/-- Restricted Yoneda induces an isomorphism on Hom complexes from an image object if
the original functor induces isomorphisms on Hom complexes into the corresponding
source object. The inverse uses evaluation at the identity, as in the DG Yoneda lemma. -/
theorem isIso_dgRestrictedYoneda_map_obj (X : C) [∀ Y : C, IsIso (F.map Y X)] (T : D) :
    IsIso (F.dgRestrictedYoneda.map (F.obj X) T) := by
  let α := F.dgRestrictedRepresentableIso X
  let N := F.dgRestrictedYoneda.obj T
  let W := CochainComplex (ModuleCat.{v} R) ℤ
  let e := (DGFunctor.toDGClosed R Cᵒᵖ _).mapIso α
  let pre := eHomWhiskerRight W e.hom (ForgetEnrichment.of W N)
  have hpre : IsIso pre := by
    dsimp only [pre]
    exact (((evaluation _ W).obj (ForgetEnrichment.of W N)).mapIso
      ((eHomFunctor W _).mapIso e.op)).isIso_hom
  have : IsIso (F.dgRestrictedYoneda.map (F.obj X) T ≫
      pre ≫ (dgRepresentableHomIso R X (F.dgRestrictedRepresentable T)).hom) := by
    dsimp only [pre, e, α, Functor.mapIso_hom]
    erw [dgRestrictedRepresentableIso_hom, F.dgRestrictedYoneda_map_comp_yoneda X T]
    exact IsIso.id _
  exact @IsIso.of_isIso_comp_right _ _ _ _ _
    (F.dgRestrictedYoneda.map (F.obj X) T)
    (pre ≫ (dgRepresentableHomIso R X (F.dgRestrictedRepresentable T)).hom)
    (IsIso.comp_isIso' hpre (dgRepresentableHomIso R X (F.dgRestrictedRepresentable T)).isIso_hom)
    this

end CategoryTheory.EnrichedFunctor
