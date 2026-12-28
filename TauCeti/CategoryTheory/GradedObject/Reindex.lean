/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.GradedObject

/-!
# Injective reindexing of graded objects

Reindexing a family by coproducts along an injection recovers the original object
in each image degree: the fibre over an image degree is a singleton, so the coproduct is
identified with its only summand by `CategoryTheory.Limits.coproductUniqueIso`. No zero-object
assumption on the component category is needed.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.GradedObject

variable {I J C : Type*} [Category* C] (X : GradedObject I C) (f : I → J)
  [X.HasMap f] (hf : Function.Injective f)

/-- The fibre of an injective function over the image of `i` consists of `i` alone. -/
@[expose, instance_reducible]
def uniqueFibreOfInjective (i : I) : Unique (f ⁻¹' {f i}) where
  default := ⟨i, rfl⟩
  uniq j := Subtype.ext (hf j.property)

/-- Reindexing by coproducts along an injective function retains the component at
each original degree: the coproduct is indexed by the singleton fibre. The inverse is the
canonical coproduct inclusion. -/
@[expose]
def mapObjIsoOfInjective (i : I) : X.mapObj f (f i) ≅ X i :=
  letI := uniqueFibreOfInjective f hf i
  coproductUniqueIso (X.mapObjFun f (f i))

/-- The inverse component comparison is the canonical coproduct inclusion. -/
@[simp]
theorem mapObjIsoOfInjective_inv (i : I) :
    (X.mapObjIsoOfInjective f hf i).inv = X.ιMapObj f i (f i) rfl :=
  letI := uniqueFibreOfInjective f hf i
  coproductUniqueIso_inv (X.mapObjFun f (f i))

/-- The component comparison sends each coproduct inclusion to degree transport. -/
@[reassoc (attr := simp)]
theorem ι_mapObjIsoOfInjective_hom (i j : I) (h : f j = f i) :
    X.ιMapObj f j (f i) h ≫ (X.mapObjIsoOfInjective f hf i).hom =
      eqToHom (congrArg X (hf h)) :=
  letI := uniqueFibreOfInjective f hf i
  ι_coproductUniqueIso_hom (X.mapObjFun f (f i)) ⟨j, h⟩

/-- The component comparison is natural in every morphism of graded objects. -/
@[reassoc]
theorem mapObjIsoOfInjective_naturality {Y : GradedObject I C} [Y.HasMap f]
    (φ : X ⟶ Y) (i : I) :
    mapMap φ f (f i) ≫ (Y.mapObjIsoOfInjective f hf i).hom =
      (X.mapObjIsoOfInjective f hf i).hom ≫ φ i := by
  apply (cancel_epi (X.mapObjIsoOfInjective f hf i).inv).1
  simp [ι_mapMap_assoc]

/-- Reindexing the fibre inclusions and then descending from the reindexed image
family gives the identity in every image degree. -/
theorem mapObjIsoOfInjective_triangle
    [HasMap (fun i ↦ X.mapObj f (f i)) f] (i : I) :
    mapMap (fun j ↦ (X.mapObjIsoOfInjective f hf j).inv) f (f i) ≫
      (mapObjIsoOfInjective (fun j ↦ X.mapObj f (f j)) f hf i).hom =
        𝟙 (X.mapObj f (f i)) := by
  apply X.mapObj_ext f
  intro j hj
  obtain rfl := hf hj
  simp [ι_mapMap_assoc]

end CategoryTheory.GradedObject
