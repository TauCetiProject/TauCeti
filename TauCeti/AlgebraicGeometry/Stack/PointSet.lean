/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.ModuliFunctor
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

import TauCeti.Algebra.TensorProduct.CommonOverfield
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Field-valued objects and the point set of a stack

A field-valued object of a pseudofunctor on schemes is a field together with an object over its
spectrum. The point set identifies two such objects if their restrictions to a common field
extension are isomorphic. Transitivity uses a common overfield of the two witness fields over the
field of the middle object. A strong transformation induces a function on point sets, and
invertible modifications induce equal functions. A point lies in the image precisely when
its representative belongs to the essential image after a field extension. A strong transformation
which is fully faithful over the spectrum of every field is injective on point sets, and one which
is essentially surjective over the spectrum of every field is surjective. For stacks this is the
carrier of the underlying topological space.

For a fixed field `k`, sending the isomorphism class of an object over `Spec k` to the point it
represents gives the map `π₀ X(Spec k) → |X|`, `SchPseudofunctor.pointOfObject`, where
`π₀ X(Spec k)` is the value at `Spec k` of the functor of fibre isomorphism classes
`CategoryTheory.Pseudofunctor.moduliFunctor`. It is natural in `X` and compatible with pullback
along field extensions; its image consists of the points with a representative defined over `k`,
and two objects have the same image exactly when their pullbacks along two field homomorphisms
`k → Ω` into a common field are isomorphic. The map is in general neither injective nor
surjective: two non-isomorphic objects over `Spec k` can become isomorphic over an extension, and
a point need not have a representative defined over `k`.

## References

* [Stacks Project, Definition 100.4.2](https://stacks.math.columbia.edu/tag/04XG)
* [Stacks Project, Lemma 100.8.5, Tag 0500](https://stacks.math.columbia.edu/tag/0500)
-/

public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.SchPseudofunctor

open _root_.AlgebraicGeometry

universe u v

/-- A field together with an object of `X` over its spectrum. -/
structure FieldValuedObject (X : SchPseudofunctor.{u}) where
  /-- The field of definition of the object. -/
  K : Type u
  /-- The field structure on the field of definition. -/
  [fieldK : Field K]
  /-- The object in the fibre over the field spectrum. -/
  obj : X.obj (.mk (op (Spec (CommRingCat.of K))))

attribute [instance] FieldValuedObject.fieldK

variable {X : SchPseudofunctor.{u}}

namespace FieldValuedObject

/-- Pullback along the spectrum map of a ring homomorphism. -/
abbrev restrictFunctor (X : SchPseudofunctor.{u}) {K L : Type u} [CommRing K] [CommRing L]
    (f : K →+* L) :
    X.obj (.mk (op (Spec (CommRingCat.of K)))) ⥤ X.obj (.mk (op (Spec (CommRingCat.of L)))) :=
  (X.map (Spec.map (CommRingCat.ofHom f)).op.toLoc).toFunctor

/-- The pullback of a field-valued object to an affine scheme over its field of definition. -/
abbrev restrict (x : X.FieldValuedObject) {L : Type u} [CommRing L] (f : x.K →+* L) :
    X.obj (.mk (op (Spec (CommRingCat.of L)))) :=
  (restrictFunctor X f).obj x.obj

/-- The new field-valued representative obtained by extending the field of definition. -/
def extend (x : X.FieldValuedObject) {L : Type u} [Field L] (f : x.K →+* L) : X.FieldValuedObject :=
  { K := L, obj := x.restrict f }

/-- The field of definition of the extended representative is the target field. -/
@[simp]
theorem extend_K (x : X.FieldValuedObject) {L : Type u} [Field L] (f : x.K →+* L) :
    (x.extend f).K = L :=
  (rfl)

/-- The extended representative has the pullback object over the target field. -/
theorem extend_obj (x : X.FieldValuedObject) {L : Type u} [Field L] (f : x.K →+* L) :
    HEq (x.extend f).obj (x.restrict f) :=
  (HEq.rfl)

/-- The pullback of `x` to an extension `L` of its field of definition, regarded as a field-valued
object, is `x.extend f`. -/
@[simp]
theorem mk_restrict (x : X.FieldValuedObject) {L : Type u} [Field L] (f : x.K →+* L) :
    (⟨L, x.restrict f⟩ : X.FieldValuedObject) = x.extend f :=
  (rfl)

/-- Restricting along the identity field homomorphism gives back the original object. -/
def restrictIdIso (x : X.FieldValuedObject) : x.restrict (RingHom.id x.K) ≅ x.obj := by
  unfold restrict restrictFunctor
  have h : (Spec.map (CommRingCat.ofHom (RingHom.id x.K))).op =
      𝟙 (op (Spec (CommRingCat.of x.K))) := by simp
  rw [h]
  exact X.idIso x.obj

/-- Restricting along a composite ring homomorphism agrees with successive restriction. -/
def restrictCompIso (x : X.FieldValuedObject) {L M : Type u} [CommRing L] [CommRing M]
    (f : x.K →+* L) (g : L →+* M) :
    x.restrict (g.comp f) ≅ (restrictFunctor X g).obj (x.restrict f) :=
  X.compIso (Spec.map (CommRingCat.ofHom f)).op (Spec.map (CommRingCat.ofHom g)).op
    (Spec.map (CommRingCat.ofHom (g.comp f))).op (by simp [← op_comp]) x.obj

/-- Two field-valued objects are related if they become isomorphic over a common extension. -/
def Related (x y : X.FieldValuedObject) : Prop :=
  ∃ (L : Type u) (_ : Field L) (f : x.K →+* L) (g : y.K →+* L),
    Nonempty (x.restrict f ≅ y.restrict g)

/-- A relation witness consists of a common extension field, maps from both fields of
definition and an isomorphism of the two pullbacks. -/
theorem related_iff {x y : X.FieldValuedObject} :
    x.Related y ↔ ∃ (L : Type u) (_ : Field L) (f : x.K →+* L) (g : y.K →+* L),
      Nonempty (x.restrict f ≅ y.restrict g) :=
  Iff.rfl

/-- Every field-valued object is related to itself. -/
theorem Related.refl (x : X.FieldValuedObject) : Related x x :=
  ⟨x.K, inferInstance, RingHom.id x.K, RingHom.id x.K, ⟨Iso.refl _⟩⟩

/-- The common-extension relation is symmetric. -/
theorem Related.symm {x y : X.FieldValuedObject} (h : Related x y) : Related y x := by
  obtain ⟨L, _, f, g, ⟨e⟩⟩ := h
  -- Swap the field embeddings and invert the comparison on their pullbacks.
  exact ⟨L, inferInstance, g, f, ⟨e.symm⟩⟩

/-- The common-extension relation is transitive. -/
theorem Related.trans {x y z : X.FieldValuedObject} (hxy : Related x y) (hyz : Related y z) :
    Related x z := by
  obtain ⟨L, _, f, g, ⟨e⟩⟩ := hxy
  obtain ⟨M, _, g', k, ⟨e'⟩⟩ := hyz
  -- Compare both witness fields over the middle field of definition, then compose
  -- the two isomorphisms after extending to the common overfield.
  obtain ⟨Ω, _, i, j, hMiddle⟩ := g.exists_comp_eq_comp g'
  refine ⟨Ω, inferInstance, i.comp f, j.comp k, ⟨?_⟩⟩
  exact x.restrictCompIso f i ≪≫ (restrictFunctor X i).mapIso e ≪≫ (y.restrictCompIso g i).symm ≪≫
    eqToIso (congrArg y.restrict hMiddle) ≪≫
    y.restrictCompIso g' j ≪≫ (restrictFunctor X j).mapIso e' ≪≫ (z.restrictCompIso k j).symm

/-- The equivalence relation defining the point set, witnessed by common field extensions. -/
abbrev setoid (X : SchPseudofunctor.{u}) : Setoid X.FieldValuedObject :=
  ⟨Related, ⟨Related.refl, Related.symm, Related.trans⟩⟩

end FieldValuedObject

/-- The set of points of a stack, obtained by identifying isomorphic objects over common
field extensions. The same definition applies to any pseudofunctor on schemes. -/
def pointSet (X : SchPseudofunctor.{u}) : Type (u + 1) :=
  Quotient (FieldValuedObject.setoid X)

/-- The point represented by a field-valued object. -/
def FieldValuedObject.toPoint (x : X.FieldValuedObject) : X.pointSet :=
  Quotient.mk (FieldValuedObject.setoid X) x

/-- Prove a property of points by proving it for all field-valued representatives. -/
@[elab_as_elim, induction_eliminator]
theorem pointSetInductionOn {P : X.pointSet → Prop} (p : X.pointSet)
    (h : ∀ x : X.FieldValuedObject, P x.toPoint) : P p :=
  Quotient.inductionOn p h

/-- A function of the representatives which respects common extensions descends to points. -/
def pointSetLift {A : Sort v} (f : X.FieldValuedObject → A)
    (hf : ∀ x y, x.Related y → f x = f y) : X.pointSet → A :=
  Quotient.lift f hf

/-- The descended function is the given function on each representative. -/
@[simp]
theorem pointSetLift_toPoint {A : Sort v} (f : X.FieldValuedObject → A)
    (hf : ∀ x y, x.Related y → f x = f y) (x : X.FieldValuedObject) :
    pointSetLift f hf x.toPoint = f x :=
  (rfl)

/-- Every point has a field-valued representative. -/
theorem FieldValuedObject.toPoint_surjective (X : SchPseudofunctor.{u}) :
    Function.Surjective (FieldValuedObject.toPoint (X := X)) :=
  Quotient.mk_surjective

/-- Two field-valued representatives define the same point precisely when a common extension
makes their pullbacks isomorphic. -/
theorem FieldValuedObject.toPoint_eq_iff {x y : X.FieldValuedObject} :
    x.toPoint = y.toPoint ↔ x.Related y :=
  ⟨Quotient.exact, @Quotient.sound _ (FieldValuedObject.setoid X) x y⟩

/-- Extending the field of definition does not change the represented point. -/
@[simp]
theorem FieldValuedObject.toPoint_extend (x : X.FieldValuedObject) {L : Type u} [Field L]
    (f : x.K →+* L) : (x.extend f).toPoint = x.toPoint := by
  apply FieldValuedObject.toPoint_eq_iff.mpr
  exact ⟨L, inferInstance, RingHom.id L, f, ⟨(x.extend f).restrictIdIso⟩⟩

section Map

variable {Y Z : SchPseudofunctor.{u}}

namespace FieldValuedObject

/-- Apply a strong transformation in the fibre over the representative's field. -/
abbrev map (f : X ⟶ Y) (x : X.FieldValuedObject) : Y.FieldValuedObject :=
  { K := x.K, obj := (f.app (.mk (op (Spec (CommRingCat.of x.K))))).toFunctor.obj x.obj }

/-- A strong transformation preserves the common-extension relation. -/
theorem Related.map (f : X ⟶ Y) {x y : X.FieldValuedObject} (h : x.Related y) :
    (x.map f).Related (y.map f) := by
  obtain ⟨L, _, i, j, ⟨e⟩⟩ := h
  exact ⟨L, inferInstance, i, j,
    ⟨(f.naturalityObjIso (Spec.map (CommRingCat.ofHom i)).op.toLoc x.obj).symm ≪≫
      (f.app (.mk (op (Spec (CommRingCat.of L))))).toFunctor.mapIso e ≪≫
        f.naturalityObjIso (Spec.map (CommRingCat.ofHom j)).op.toLoc y.obj⟩⟩

end FieldValuedObject

/-- The function on point sets induced by a strong transformation on schemes. -/
def pointSetMap (f : X ⟶ Y) : X.pointSet → Y.pointSet :=
  Quotient.map (FieldValuedObject.map f) (fun _ _ h ↦ h.map f)

/-- The map on point sets is computed by applying the transformation to a representative. -/
@[simp]
theorem pointSetMap_toPoint (f : X ⟶ Y) (x : X.FieldValuedObject) :
    pointSetMap f x.toPoint = (x.map f).toPoint := by
  unfold pointSetMap
  rfl

/-- If the images of field-valued objects `x` of `X` and `y` of `Y` under `f : X ⟶ Z` and
`g : Y ⟶ Z` represent the same point of `Z`, then the images of the pullbacks of `x` and `y` to some
common field extension `Ω` are isomorphic. -/
theorem exists_iso_restrict_of_pointSetMap_toPoint_eq (f : X ⟶ Z) (g : Y ⟶ Z)
    {x : X.FieldValuedObject} {y : Y.FieldValuedObject}
    (h : pointSetMap f x.toPoint = pointSetMap g y.toPoint) :
    ∃ (Ω : Type u) (_ : Field Ω) (i : x.K →+* Ω) (j : y.K →+* Ω),
      Nonempty ((f.app (.mk (op (Spec (.of Ω))))).toFunctor.obj (x.restrict i) ≅
        (g.app (.mk (op (Spec (.of Ω))))).toFunctor.obj (y.restrict j)) := by
  rw [pointSetMap_toPoint, pointSetMap_toPoint, FieldValuedObject.toPoint_eq_iff,
    FieldValuedObject.related_iff] at h
  obtain ⟨Ω, _, i, j, ⟨e⟩⟩ := h
  -- Pulling back commutes with `f` and `g` up to isomorphism.
  exact ⟨Ω, inferInstance, i, j,
    ⟨f.naturalityObjIso (Spec.map (CommRingCat.ofHom i)).op.toLoc x.obj ≪≫ e ≪≫
      (g.naturalityObjIso (Spec.map (CommRingCat.ofHom j)).op.toLoc y.obj).symm⟩⟩

/-- A strong transformation which is fully faithful over the spectrum of every field is injective
on point sets: if the images of two field-valued objects become isomorphic over a common field
extension `L`, then so do the objects themselves (Stacks, Lemma 100.8.5). -/
theorem pointSetMap_injective (f : X ⟶ Y)
    (hf : ∀ (L : Type u) [Field L], (f.app (.mk (op (Spec (CommRingCat.of L))))).toFunctor.Full ∧
      (f.app (.mk (op (Spec (CommRingCat.of L))))).toFunctor.Faithful) :
    Function.Injective (pointSetMap f) := by
  intro p q hpq
  induction p using pointSetInductionOn with | _ x =>
  induction q using pointSetInductionOn with | _ y =>
  obtain ⟨L, _, i, j, ⟨e⟩⟩ := exists_iso_restrict_of_pointSetMap_toPoint_eq f f hpq
  have := (hf L).1
  have := (hf L).2
  -- `e` compares the images of the two pulled-back objects, and the fully faithful component of `f`
  -- over `Spec L` lifts it.
  exact FieldValuedObject.toPoint_eq_iff.2 <| FieldValuedObject.related_iff.2 ⟨L, inferInstance,
    i, j, ⟨(f.app (.mk (op (Spec (CommRingCat.of L))))).toFunctor.preimageIso e⟩⟩

/-- The identity transformation induces the identity function on point sets. -/
@[simp]
theorem pointSetMap_id (X : SchPseudofunctor.{u}) :
    pointSetMap (𝟙 X) = id := by
  funext p
  induction p using pointSetInductionOn with
  | _ x =>
    rw [pointSetMap_toPoint]
    cases x
    rfl

/-- The point-set map of a composite is the composite of the point-set maps. -/
theorem pointSetMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pointSetMap (f ≫ g) = pointSetMap g ∘ pointSetMap f := by
  funext p
  induction p using pointSetInductionOn with
  | _ x =>
    simp only [pointSetMap_toPoint]
    rfl

/-- Strong transformations related by an invertible modification induce the same point map. -/
theorem pointSetMap_eq_of_iso {f g : X ⟶ Y} (e : f ≅ g) : pointSetMap f = pointSetMap g := by
  funext p
  induction p using pointSetInductionOn with
  | _ x =>
    rw [pointSetMap_toPoint, pointSetMap_toPoint]
    apply FieldValuedObject.toPoint_eq_iff.mpr
    refine ⟨x.K, inferInstance, RingHom.id x.K, RingHom.id x.K, ⟨?_⟩⟩
    exact (x.map f).restrictIdIso ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e _)).app x.obj ≪≫
        (x.map g).restrictIdIso.symm

end Map

section PointOfObject

open Pseudofunctor

/-- The map `π₀ X(Spec k) → |X|` sending the isomorphism class of an object of `X` over the
spectrum of a field `k` to the point it represents (Stacks, discussion after Definition 100.4.2).
Isomorphic objects represent the same point, the identity of `k` witnessing the relation. -/
def pointOfObject (X : SchPseudofunctor.{u}) (k : Type u) [Field k] :
    X.moduliFunctor.obj (op (Spec (CommRingCat.of k))) → X.pointSet :=
  X.moduliLift (fun x ↦ FieldValuedObject.toPoint ⟨k, x⟩) fun x y ⟨e⟩ ↦
    FieldValuedObject.toPoint_eq_iff.2 ⟨k, inferInstance, RingHom.id k, RingHom.id k,
      ⟨FieldValuedObject.restrictIdIso ⟨k, x⟩ ≪≫ e ≪≫
        (FieldValuedObject.restrictIdIso ⟨k, y⟩).symm⟩⟩

variable (k : Type u) [Field k]

/-- The isomorphism class of an object `x` over `Spec k` maps to the point represented by the
field-valued object `(k, x)`. -/
@[simp]
theorem pointOfObject_moduliClass (x : X.obj (.mk (op (Spec (CommRingCat.of k))))) :
    X.pointOfObject k (X.moduliClass x) = FieldValuedObject.toPoint ⟨k, x⟩ :=
  moduliLift_moduliClass _ _ _ x

/-- Every point of `X` is the image of an isomorphism class of objects over the spectrum of some
field. -/
theorem exists_pointOfObject_eq (p : X.pointSet) :
    ∃ (K : Type u) (_ : Field K) (c : X.moduliFunctor.obj (op (Spec (CommRingCat.of K)))),
      X.pointOfObject K c = p := by
  obtain ⟨⟨K, x⟩, rfl⟩ := FieldValuedObject.toPoint_surjective X p
  exact ⟨K, inferInstance, X.moduliClass x, pointOfObject_moduliClass K x⟩

variable {k}

/-- **Compatibility with field extensions.** Pulling a field-valued object `x` back along a field
homomorphism `i : x.K →+* k` gives an object over `Spec k` representing the same point as `x`. -/
theorem FieldValuedObject.pointOfObject_moduliClass_restrict (x : X.FieldValuedObject)
    (i : x.K →+* k) : X.pointOfObject k (X.moduliClass (x.restrict i)) = x.toPoint := by
  rw [pointOfObject_moduliClass]
  -- The field-valued object `(k, x.restrict i)` is `x.extend i` by definition.
  exact x.toPoint_extend i

/-- **Compatibility with field extensions.** For a field homomorphism `i : k →+* k'`, the map
`π₀ X(Spec k) → π₀ X(Spec k')` given by pullback along `Spec k' ⟶ Spec k` commutes with the maps
to the point set. -/
@[simp]
theorem pointOfObject_moduliFunctor_map {k' : Type u} [Field k'] (i : k →+* k')
    (c : X.moduliFunctor.obj (op (Spec (CommRingCat.of k)))) :
    X.pointOfObject k' (X.moduliFunctor.map (Spec.map (CommRingCat.ofHom i)).op c) =
      X.pointOfObject k c := by
  obtain ⟨x, rfl⟩ := X.moduliClass_surjective _ c
  rw [moduliFunctor_map_moduliClass, pointOfObject_moduliClass k x]
  exact FieldValuedObject.pointOfObject_moduliClass_restrict (X := X) ⟨k, x⟩ i

/-- **Naturality.** For a strong transformation `f : X ⟶ Y`, the map on isomorphism classes of
objects over `Spec k` induced by `f` commutes with the maps to point sets. -/
@[simp]
theorem pointSetMap_pointOfObject {Y : SchPseudofunctor.{u}} (f : X ⟶ Y)
    (c : X.moduliFunctor.obj (op (Spec (CommRingCat.of k)))) :
    pointSetMap f (X.pointOfObject k c) =
      Y.pointOfObject k (f.moduliFunctorMap.app (op (Spec (CommRingCat.of k))) c) := by
  obtain ⟨x, rfl⟩ := X.moduliClass_surjective _ c
  rw [StrongTrans.moduliFunctorMap_app_moduliClass, pointOfObject_moduliClass,
    pointOfObject_moduliClass, pointSetMap_toPoint]

/-- A field-valued object in the essential image over its own field represents a point
in the image of the induced map on point sets. -/
theorem toPoint_mem_range_pointSetMap_of_essImage (f : X ⟶ Y) (y : Y.FieldValuedObject)
    (hy : (f.app (.mk (op (Spec (.of y.K))))).toFunctor.essImage y.obj) :
    y.toPoint ∈ Set.range (pointSetMap f) := by
  obtain ⟨x, ⟨e⟩⟩ := hy
  refine ⟨X.pointOfObject y.K (X.moduliClass x), ?_⟩
  rw [pointSetMap_pointOfObject, StrongTrans.moduliFunctorMap_app_moduliClass,
    Y.moduliClass_eq_iff.mpr ⟨e⟩, pointOfObject_moduliClass]

/-- Isomorphic objects over the spectrum of a field represent the same point. -/
theorem FieldValuedObject.toPoint_eq_of_iso {K : Type u} [Field K]
    {x y : X.obj (.mk (op (Spec (.of K))))} (e : x ≅ y) :
    toPoint (X := X) ⟨K, x⟩ = toPoint ⟨K, y⟩ := by
  rw [← pointOfObject_moduliClass, X.moduliClass_eq_iff.2 ⟨e⟩, pointOfObject_moduliClass]

/-- A morphism which is essentially surjective over the spectrum of every field is surjective on
points. -/
theorem pointSetMap_surjective_of_essSurj {Y : SchPseudofunctor.{u}} (f : X ⟶ Y)
    (hf : ∀ (K : Type u) [Field K], (f.app (.mk (op (Spec (.of K))))).toFunctor.EssSurj) :
    Function.Surjective (pointSetMap f) := fun p ↦ by
  induction p using pointSetInductionOn with | _ y =>
  exact toPoint_mem_range_pointSetMap_of_essImage f y ((hf y.K).mem_essImage y.obj)

/-- A morphism whose components are equivalences is bijective on points. -/
theorem pointSetMap_bijective_of_isEquivalence {Y : SchPseudofunctor.{u}} (f : X ⟶ Y)
    [∀ S, (f.app S).toFunctor.IsEquivalence] : Function.Bijective (pointSetMap f) :=
  ⟨pointSetMap_injective f fun _ _ ↦ ⟨inferInstance, inferInstance⟩,
    pointSetMap_surjective_of_essSurj f fun _ _ ↦ inferInstance⟩

/-- A point lies in the image of a strong transformation exactly when its representative
belongs to the essential image after some field extension. -/
theorem toPoint_mem_range_pointSetMap_iff_exists_essImage (f : X ⟶ Y)
    (y : Y.FieldValuedObject) :
    y.toPoint ∈ Set.range (pointSetMap f) ↔
      ∃ (L : Type u) (_ : Field L) (j : y.K →+* L),
        (f.app (.mk (op (Spec (.of L))))).toFunctor.essImage (y.restrict j) := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨x, rfl⟩ := FieldValuedObject.toPoint_surjective _ p
    rw [pointSetMap_toPoint, FieldValuedObject.toPoint_eq_iff,
      FieldValuedObject.related_iff] at hp
    obtain ⟨L, _, i, j, ⟨e⟩⟩ := hp
    exact ⟨L, inferInstance, j, x.restrict i,
      ⟨f.naturalityObjIso (Spec.map (CommRingCat.ofHom i)).op.toLoc x.obj ≪≫ e⟩⟩
  · rintro ⟨L, _, j, hj⟩
    rw [← y.toPoint_extend j]
    exact toPoint_mem_range_pointSetMap_of_essImage f (y.extend j) hj

/-- **The image.** A point of `X` is the image of an isomorphism class of objects over `Spec k`
exactly when it has a field-valued representative whose field of definition is isomorphic to
`k`. -/
theorem mem_range_pointOfObject_iff {p : X.pointSet} :
    p ∈ Set.range (X.pointOfObject k) ↔
      ∃ x : X.FieldValuedObject, x.toPoint = p ∧ Nonempty (x.K ≃+* k) := by
  refine ⟨?_, fun ⟨x, hx, ⟨e⟩⟩ ↦ ⟨X.moduliClass (x.restrict e.toRingHom), ?_⟩⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨x, rfl⟩ := X.moduliClass_surjective _ c
    exact ⟨⟨k, x⟩, (pointOfObject_moduliClass k x).symm, ⟨RingEquiv.refl k⟩⟩
  · rw [FieldValuedObject.pointOfObject_moduliClass_restrict, hx]

/-- **The fibres.** Two objects `x` and `y` of `X` over `Spec k` represent the same point exactly
when there are a field `Ω` and field homomorphisms `a b : k →+* Ω` such that the pullbacks of `x`
along `Spec a` and of `y` along `Spec b` are isomorphic. The two homomorphisms may differ: for
an automorphism `σ` of `k`, the object `x` and its pullback along `Spec σ` always represent the
same point, by `pointOfObject_moduliFunctor_map`. -/
theorem pointOfObject_moduliClass_eq_pointOfObject_moduliClass_iff
    {x y : X.obj (.mk (op (Spec (CommRingCat.of k))))} :
    X.pointOfObject k (X.moduliClass x) = X.pointOfObject k (X.moduliClass y) ↔
      ∃ (Ω : Type u) (_ : Field Ω) (a b : k →+* Ω),
        Nonempty ((FieldValuedObject.restrictFunctor X a).obj x ≅
          (FieldValuedObject.restrictFunctor X b).obj y) := by
  rw [pointOfObject_moduliClass, pointOfObject_moduliClass, FieldValuedObject.toPoint_eq_iff,
    FieldValuedObject.related_iff]

/-- Two objects of `X` over `Spec k` which become isomorphic after pullback along a single field
extension `i : k →+* k'` represent the same point. -/
theorem pointOfObject_moduliClass_eq_of_iso {k' : Type u} [Field k'] (i : k →+* k')
    {x y : X.obj (.mk (op (Spec (CommRingCat.of k))))}
    (e : (FieldValuedObject.restrictFunctor X i).obj x ≅
      (FieldValuedObject.restrictFunctor X i).obj y) :
    X.pointOfObject k (X.moduliClass x) = X.pointOfObject k (X.moduliClass y) :=
  pointOfObject_moduliClass_eq_pointOfObject_moduliClass_iff.2 ⟨k', inferInstance, i, i, ⟨e⟩⟩

end PointOfObject

end TauCeti.AlgebraicGeometry.SchPseudofunctor
