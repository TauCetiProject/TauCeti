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
Mathlib’s `GradedObject` category via `InternalGrading.toGradedObjectEquivalence`.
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

end InternalGradedModule

namespace InternalGrading

variable (R : Type u) [Ring R] (ι : Type w) [DecidableEq ι]

/-- Take homogeneous pieces and restrict degree-preserving maps to them. -/
def toGradedObjectFunctor :
    InternalGradedModule.{u, v, w} R ι ⥤ GradedObject ι (ModuleCat.{v} R) where
  obj X := X.grading.toGradedObject
  map f i := ModuleCat.ofHom (f.hom.restrict fun _ hx ↦ f.map_mem i hx)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The object part of `toGradedObjectFunctor` is the family of homogeneous pieces. -/
@[simp] theorem toGradedObjectFunctor_obj (X : InternalGradedModule.{u, v, w} R ι) :
    (toGradedObjectFunctor R ι).obj X = X.grading.toGradedObject := (rfl)

/-- Bundle the external direct sum of `X` with its canonical internal grading. -/
noncomputable abbrev _root_.CategoryTheory.GradedObject.toInternalGradedModule
    {R : Type u} [Ring R] {ι : Type w} [DecidableEq ι]
    (X : GradedObject ι (ModuleCat.{max v w} R)) :
    InternalGradedModule.{u, max v w, w} R ι :=
  ⟨ModuleCat.of R (⨁ i : ι, X i), ofGradedObject R X⟩

/-- Take the external direct sum with its canonical internal grading. -/
noncomputable def ofGradedObjectFunctor :
    GradedObject ι (ModuleCat.{max v w} R) ⥤ InternalGradedModule.{u, max v w, w} R ι where
  obj X := X.toInternalGradedModule
  map {X} {Y} f :=
    ⟨DirectSum.lmap fun i ↦ (f i).hom, by
      intro i x hx
      have hx' : x ∈ (ofGradedObject R X).piece i := hx
      rw [ofGradedObject_piece] at hx'
      obtain ⟨y, rfl⟩ := hx'
      have hy : DirectSum.lmap (fun j ↦ (f j).hom) (DirectSum.lof R ι (fun j ↦ X j) i y) ∈
          gradedObjectPiece R Y i :=
        ⟨f i y, (DirectSum.lmap_lof (fun j ↦ (f j).hom) i y).symm⟩
      exact (ofGradedObject_piece R Y i).symm ▸ hy⟩
  map_id _ := InternalGradedModule.Hom.ext DirectSum.lmap_id
  map_comp f g :=
    InternalGradedModule.Hom.ext (DirectSum.lmap_comp (fun i ↦ (f i).hom) (fun i ↦ (g i).hom))

/-- The object part of `ofGradedObjectFunctor` is the canonically graded direct sum. -/
@[simp] theorem ofGradedObjectFunctor_obj (X : GradedObject ι (ModuleCat.{max v w} R)) :
    (ofGradedObjectFunctor R ι).obj X = X.toInternalGradedModule := (rfl)

end InternalGrading

open InternalGrading in
/-- Recomposition identifies the external sum of the homogeneous pieces with the original
internally graded module. -/
noncomputable def InternalGradedModule.recomposeIso
    {R : Type u} [Ring R] {ι : Type w} [DecidableEq ι]
    (X : InternalGradedModule.{u, max v w, w} R ι) :
    X.grading.toGradedObject.toInternalGradedModule ≅ X :=
  let e := DirectSum.decomposeLinearEquiv X.grading.piece
  { hom := ⟨e.symm.toLinearMap, by
      intro i x hx
      have hx' : x ∈ (ofGradedObject R X.grading.toGradedObject).piece i := hx
      rw [ofGradedObject_piece] at hx'
      obtain ⟨y, rfl⟩ := hx'
      have he : e.symm (DirectSum.lof R ι (fun j ↦ X.grading.piece j) i y) = y :=
        DirectSum.decomposeLinearEquiv_symm_lof X.grading.piece i y
      exact he ▸ y.property⟩
    inv := ⟨e.toLinearMap, by
      intro i x hx
      have he : e x = DirectSum.lof R ι (fun j ↦ X.grading.piece j) i ⟨x, hx⟩ :=
        DirectSum.decomposeLinearEquiv_apply_coe X.grading.piece i ⟨x, hx⟩
      have hm : e x ∈ gradedObjectPiece R X.grading.toGradedObject i := ⟨⟨x, hx⟩, he.symm⟩
      exact (ofGradedObject_piece R X.grading.toGradedObject i).symm ▸ hm⟩
    hom_inv_id := InternalGradedModule.Hom.ext (LinearMap.ext e.apply_symm_apply)
    inv_hom_id := InternalGradedModule.Hom.ext (LinearMap.ext e.symm_apply_apply) }

/-- The underlying linear map of `recomposeIso` is recomposition in the internal direct sum. -/
@[simp] theorem InternalGradedModule.recomposeIso_hom
    {R : Type u} [Ring R] {ι : Type w} [DecidableEq ι]
    (X : InternalGradedModule.{u, max v w, w} R ι) :
    X.recomposeIso.hom.hom =
      (DirectSum.decomposeLinearEquiv X.grading.piece).symm.toLinearMap := by rfl

namespace InternalGrading

variable (R : Type u) [Ring R] (ι : Type w) [DecidableEq ι]

/-- Recomposition is natural for degree-preserving linear maps. -/
private noncomputable def toGradedObjectFunctorCompIso :
    toGradedObjectFunctor R ι ⋙ ofGradedObjectFunctor R ι ≅ 𝟭 _ :=
  NatIso.ofComponents InternalGradedModule.recomposeIso (by
    intro X Y f
    apply InternalGradedModule.Hom.ext
    apply DirectSum.linearMap_ext R
    intro i
    apply LinearMap.ext
    intro x
    let φ (j : ι) : X.grading.piece j →ₗ[R] Y.grading.piece j :=
      f.hom.restrict fun _ hx ↦ f.map_mem j hx
    suffices h :
        (DirectSum.decomposeLinearEquiv Y.grading.piece).symm
          (DirectSum.lmap φ (DirectSum.lof R ι (fun j ↦ X.grading.piece j) i x)) =
          f.hom ((DirectSum.decomposeLinearEquiv X.grading.piece).symm
            (DirectSum.lof R ι (fun j ↦ X.grading.piece j) i x)) from h
    calc
      _ = (DirectSum.decomposeLinearEquiv Y.grading.piece).symm
          (DirectSum.lof R ι (fun j ↦ Y.grading.piece j) i (φ i x)) :=
        congrArg _ (DirectSum.lmap_lof φ i x)
      _ = (φ i x : Y.toModuleCat) :=
        DirectSum.decomposeLinearEquiv_symm_lof Y.grading.piece i (φ i x)
      _ = f.hom (x : X.grading.piece i).val := rfl
      _ = _ := congrArg f.hom
        (DirectSum.decomposeLinearEquiv_symm_lof X.grading.piece i x).symm)

/-- The canonical inclusions into the external sum are natural in the graded object. -/
private noncomputable def ofGradedObjectFunctorCompIso :
    𝟭 _ ≅ ofGradedObjectFunctor R ι ⋙ toGradedObjectFunctor R ι :=
  NatIso.ofComponents (fun X ↦ (ofGradedObjectToGradedObjectIso R X).symm) (by
    intro X Y f
    apply GradedObject.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    suffices h :
        ((ofGradedObjectToGradedObjectIso R Y).inv i (f i x) : ⨁ j : ι, Y j) =
          DirectSum.lmap (fun j ↦ (f j).hom) ((ofGradedObjectToGradedObjectIso R X).inv i x) from h
    rw [ofGradedObjectToGradedObjectIso_inv_apply R Y i (f i x),
      ofGradedObjectToGradedObjectIso_inv_apply R X i x, DirectSum.lmap_lof])

/-- Degreewise restriction and external direct sum give an equivalence when the module universe
contains the index universe, so the external sum stays in that universe. -/
noncomputable def toGradedObjectEquivalence :
    InternalGradedModule.{u, max v w, w} R ι ≌ GradedObject ι (ModuleCat.{max v w} R) :=
  CategoryTheory.Equivalence.mk _ _ (toGradedObjectFunctorCompIso R ι).symm
    (ofGradedObjectFunctorCompIso R ι).symm

/-- The forward functor of `toGradedObjectEquivalence` takes homogeneous pieces. -/
@[simp] theorem toGradedObjectEquivalence_functor :
    (toGradedObjectEquivalence.{u, v, w} R ι).functor = toGradedObjectFunctor R ι := (rfl)

/-- The inverse functor of `toGradedObjectEquivalence` takes the external direct sum. -/
@[simp] theorem toGradedObjectEquivalence_inverse :
    (toGradedObjectEquivalence.{u, v, w} R ι).inverse = ofGradedObjectFunctor R ι := (rfl)

end InternalGrading

end TauCeti
