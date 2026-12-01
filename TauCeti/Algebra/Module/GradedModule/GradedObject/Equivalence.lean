/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.GradedObject

/-!
# Internal gradings and graded objects

The category `InternalGradedModule` of modules with an `InternalGrading` is equivalent to
Mathlib’s `GradedObject` category via `InternalGradedModule.toGradedObjectEquivalence`.
The functors use the object comparisons from `InternalGrading.toGradedObject` and
`InternalGrading.ofGradedObjectToGradedObjectIso`.
-/

public section

open CategoryTheory
open scoped DirectSum

namespace TauCeti

universe u v w

/-- A bundled module with an internal grading indexed by `ι`. -/
structure InternalGradedModule (R : Type u) [Ring R] (ι : Type w) [DecidableEq ι] where
  /-- The total module. -/
  toModuleCat : ModuleCat.{v} R
  /-- The internal grading on the total module. -/
  grading : InternalGrading R toModuleCat ι

namespace InternalGradedModule

variable {R : Type u} [Ring R] {ι : Type w} [DecidableEq ι]

/-- A morphism of `InternalGradedModule`s is a linear map preserving each homogeneous piece. -/
@[ext]
structure Hom (X Y : InternalGradedModule.{u, v, w} R ι) where
  /-- The linear map on the total modules. -/
  hom : X.toModuleCat →ₗ[R] Y.toModuleCat
  /-- The degree-preservation condition. -/
  map_mem : ∀ i {x}, x ∈ X.grading.piece i → hom x ∈ Y.grading.piece i

instance : Category (InternalGradedModule.{u, v, w} R ι) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ _ hx ↦ hx⟩
  comp f g := ⟨g.hom.comp f.hom, fun i _ hx ↦ g.map_mem i (f.map_mem i hx)⟩

/-- The identity of an internally graded module acts by the identity linear map. -/
@[simp] theorem id_hom (X : InternalGradedModule.{u, v, w} R ι) :
    (𝟙 X : X ⟶ X).hom = LinearMap.id := (rfl)

/-- Composition of internally graded morphisms composes their underlying linear maps. -/
@[simp] theorem comp_hom {X Y Z : InternalGradedModule.{u, v, w} R ι}
    (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom.comp f.hom := (rfl)

/-- Internally graded morphisms are determined by their underlying linear maps. -/
@[ext] theorem hom_ext {X Y : InternalGradedModule.{u, v, w} R ι}
    {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

open InternalGrading

variable (R ι)

/-- Take homogeneous pieces and restrict degree-preserving maps to them. -/
abbrev toGradedObjectFunctor :
    InternalGradedModule.{u, v, w} R ι ⥤ GradedObject ι (ModuleCat.{v} R) where
  obj X := X.grading.toGradedObject
  map f i := ModuleCat.ofHom (f.hom.restrict fun _ hx ↦ f.map_mem i hx)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The object part of `toGradedObjectFunctor` is the family of homogeneous pieces. -/
@[simp] theorem toGradedObjectFunctor_obj (X : InternalGradedModule.{u, v, w} R ι) :
    (toGradedObjectFunctor R ι).obj X = X.grading.toGradedObject := (rfl)

/-- On degree `i`, the forward functor restricts the linear map to the `i`th piece. -/
@[simp] theorem toGradedObjectFunctor_map
    {X Y : InternalGradedModule.{u, v, w} R ι} (f : X ⟶ Y) (i : ι) :
    (toGradedObjectFunctor R ι).map f i =
      ModuleCat.ofHom (f.hom.restrict fun _ hx ↦ f.map_mem i hx) := (rfl)

/-- Bundle the external direct sum of `X` with its canonical internal grading. -/
noncomputable abbrev _root_.CategoryTheory.GradedObject.toInternalGradedModule
    {R : Type u} [Ring R] {ι : Type w} [DecidableEq ι]
    (X : GradedObject ι (ModuleCat.{max v w} R)) :
    InternalGradedModule.{u, max v w, w} R ι :=
  ⟨ModuleCat.of R (⨁ i : ι, X i), ofGradedObject R X⟩

/-- The total module of `toInternalGradedModule` is the external direct sum. -/
@[simp] theorem _root_.CategoryTheory.GradedObject.toInternalGradedModule_toModuleCat
    {R : Type u} [Ring R] {ι : Type w} [DecidableEq ι]
    (X : GradedObject ι (ModuleCat.{max v w} R)) :
    X.toInternalGradedModule.toModuleCat = ModuleCat.of R (⨁ i : ι, X i) := (rfl)

/-- The grading of `toInternalGradedModule` is the canonical grading on the direct sum. -/
@[simp] theorem _root_.CategoryTheory.GradedObject.toInternalGradedModule_grading
    {R : Type u} [Ring R] {ι : Type w} [DecidableEq ι]
    (X : GradedObject ι (ModuleCat.{max v w} R)) :
    X.toInternalGradedModule.grading = ofGradedObject R X := (rfl)

/-- Take the external direct sum with its canonical internal grading. -/
noncomputable abbrev ofGradedObjectFunctor :
    GradedObject ι (ModuleCat.{max v w} R) ⥤ InternalGradedModule.{u, max v w, w} R ι where
  obj X := X.toInternalGradedModule
  map {X} {Y} f :=
    ⟨DirectSum.lmap fun i ↦ (f i).hom, by
      intro i x hx
      obtain ⟨y, rfl⟩ := (mem_ofGradedObject_piece_iff R X).1 hx
      rw [DirectSum.lmap_lof]
      exact lof_mem_ofGradedObject_piece R Y i (f i y)⟩
  map_id _ := hom_ext DirectSum.lmap_id
  map_comp f g := hom_ext (DirectSum.lmap_comp (fun i ↦ (f i).hom) (fun i ↦ (g i).hom))

/-- The object part of `ofGradedObjectFunctor` is the canonically graded direct sum. -/
@[simp] theorem ofGradedObjectFunctor_obj
    (X : GradedObject ι (ModuleCat.{max v w} R)) :
    (ofGradedObjectFunctor R ι).obj X = X.toInternalGradedModule := (rfl)

/-- The sum functor acts on morphisms by the direct sum of their component maps. -/
@[simp] theorem ofGradedObjectFunctor_map_hom {X Y : GradedObject ι (ModuleCat.{max v w} R)}
    (f : X ⟶ Y) : ((ofGradedObjectFunctor R ι).map f).hom =
      DirectSum.lmap fun i ↦ (f i).hom := (rfl)

variable {R ι} in
/-- Recomposition identifies the external sum of the homogeneous pieces with the original
internally graded module. -/
noncomputable def recomposeIso
    (X : InternalGradedModule.{u, max v w, w} R ι) :
    X.grading.toGradedObject.toInternalGradedModule ≅ X :=
  let e := DirectSum.decomposeLinearEquiv X.grading.piece
  { hom := ⟨e.symm.toLinearMap, by
      intro i x hx
      obtain ⟨y, rfl⟩ := (mem_ofGradedObject_piece_iff R X.grading.toGradedObject).1 hx
      dsimp only [e]
      rw [LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_symm_lof]
      exact y.property⟩
    inv := ⟨e.toLinearMap, by
      intro i x hx
      dsimp only [e]
      rw [LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply_coe
        X.grading.piece i ⟨x, hx⟩]
      exact lof_mem_ofGradedObject_piece R X.grading.toGradedObject i ⟨x, hx⟩⟩
    hom_inv_id := hom_ext (LinearMap.ext e.apply_symm_apply)
    inv_hom_id := hom_ext (LinearMap.ext e.symm_apply_apply) }

variable {R ι} in
/-- The underlying linear map of `recomposeIso` is recomposition in the internal direct sum. -/
@[simp] theorem recomposeIso_hom
    (X : InternalGradedModule.{u, max v w, w} R ι) :
    X.recomposeIso.hom.hom =
      (DirectSum.decomposeLinearEquiv X.grading.piece).symm.toLinearMap := by rfl

variable {R ι} in
/-- The inverse of `recomposeIso` decomposes an element into its homogeneous pieces. -/
@[simp] theorem recomposeIso_inv (X : InternalGradedModule.{u, max v w, w} R ι) :
    X.recomposeIso.inv.hom = (DirectSum.decomposeLinearEquiv X.grading.piece).toLinearMap := (rfl)

/-- Degreewise restriction and external direct sum give an equivalence when the module universe
contains the index universe, so the external sum stays in that universe. -/
noncomputable abbrev toGradedObjectEquivalence :
    InternalGradedModule.{u, max v w, w} R ι ≌ GradedObject ι (ModuleCat.{max v w} R) where
  functor := toGradedObjectFunctor R ι
  inverse := ofGradedObjectFunctor R ι
  unitIso := (NatIso.ofComponents recomposeIso (by
    intro X Y f
    refine hom_ext (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦ ?_)
    simp only [comp_hom, Functor.comp_map, Functor.id_map, recomposeIso_hom,
      LinearMap.comp_apply, LinearEquiv.coe_coe, ModuleCat.hom_ofHom]
    rw [DirectSum.lmap_lof (fun j ↦ f.hom.restrict fun _ hx ↦ f.map_mem j hx) i x,
      DirectSum.decomposeLinearEquiv_symm_lof, DirectSum.decomposeLinearEquiv_symm_lof,
      LinearMap.coe_restrict_apply])).symm
  counitIso := (NatIso.ofComponents (fun X ↦ (ofGradedObjectToGradedObjectIso R X).symm) (by
    intro X Y f
    apply GradedObject.hom_ext
    intro i
    ext x
    apply Subtype.ext
    simp only [GradedObject.categoryOfGradedObjects_comp, Functor.id_map, Functor.comp_map,
      Iso.symm_hom, ModuleCat.comp_apply]
    rw [ModuleCat.ofHom_apply, LinearMap.coe_restrict_apply,
      ofGradedObjectToGradedObjectIso_inv_apply, ofGradedObjectToGradedObjectIso_inv_apply,
      DirectSum.lmap_lof])).symm
  functor_unitIso_comp X := by
    let e := ofGradedObjectToGradedObjectIso R X.grading.toGradedObject
    have h : (toGradedObjectFunctor R ι).map X.recomposeIso.inv = e.inv := by
      refine GradedObject.hom_ext _ _ fun i ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      apply Subtype.ext
      rw [toGradedObjectFunctor_map]
      simp only [ModuleCat.hom_ofHom, LinearMap.coe_restrict_apply, recomposeIso_inv,
        LinearEquiv.coe_coe]
      rw [DirectSum.decomposeLinearEquiv_apply_coe, ofGradedObjectToGradedObjectIso_inv_apply]
    simp only [Iso.symm_hom, Iso.symm_inv, NatIso.ofComponents_inv_app]
    exact (congrArg (· ≫ e.hom) h).trans e.inv_hom_id

/-- The forward functor of `toGradedObjectEquivalence` takes homogeneous pieces. -/
@[simp] theorem toGradedObjectEquivalence_functor :
    (toGradedObjectEquivalence.{u, v, w} R ι).functor = toGradedObjectFunctor R ι := (rfl)

/-- The inverse functor of `toGradedObjectEquivalence` takes the external direct sum. -/
@[simp] theorem toGradedObjectEquivalence_inverse :
    (toGradedObjectEquivalence.{u, v, w} R ι).inverse = ofGradedObjectFunctor R ι := (rfl)

/-- The unit of the equivalence decomposes a module into its homogeneous pieces. -/
@[simp] theorem toGradedObjectEquivalence_unitIso_app
    (X : InternalGradedModule.{u, max v w, w} R ι) :
    (toGradedObjectEquivalence R ι).unitIso.app X = X.recomposeIso.symm := (rfl)

/-- The counit of the equivalence recovers the original graded object degreewise. -/
@[simp] theorem toGradedObjectEquivalence_counitIso_app
    (X : GradedObject ι (ModuleCat.{max v w} R)) :
    (toGradedObjectEquivalence R ι).counitIso.app X = ofGradedObjectToGradedObjectIso R X := (rfl)

end InternalGradedModule

end TauCeti
