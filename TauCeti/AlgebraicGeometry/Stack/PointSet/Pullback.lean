/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import TauCeti.AlgebraicGeometry.Stack.PointSet
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-!
# Points of a 2-fibre product

The projections of a 2-fibre product induce a surjection onto the fibre product of point sets.
Indeed, if two points have the same image, a common field extension makes their images
isomorphic, and this isomorphism supplies the third component of an object in the 2-fibre
product. The resulting image formula for base change also applies to subsets of the source,
such as open subsets of an atlas.

## References

* [Stacks Project, Lemma 100.4.3](https://stacks.math.columbia.edu/tag/04XH)
* [Stacks Project, Lemma 100.4.7](https://stacks.math.columbia.edu/tag/04XL)
-/

public noncomputable section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.SchPseudofunctor

open _root_.AlgebraicGeometry
open Stack.twoFiberProduct

universe u

variable {X Y Z : SchPseudofunctor.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The canonical map from points of the 2-fibre product to the fibre product of point sets. -/
def pointSetPullbackComparison : pointSet (Stack.twoFiberProduct.{u + 1, u} f g) →
    Types.PullbackObj (↾(pointSetMap f)) (↾(pointSetMap g)) := fun p ↦
  ⟨(pointSetMap (fst.{u + 1, u} f g) p, pointSetMap (snd.{u + 1, u} f g) p), by
    have h := pointSetMap_eq_of_iso (Stack.twoFiberProduct.iso.{u + 1, u} f g)
    rw [pointSetMap_comp, pointSetMap_comp] at h
    exact congrFun h p⟩

/-- The first coordinate of the comparison is the point map of the first projection. -/
@[simp]
theorem pointSetPullbackComparison_fst (p : pointSet (Stack.twoFiberProduct.{u + 1, u} f g)) :
    (pointSetPullbackComparison f g p).val.1 = pointSetMap (fst.{u + 1, u} f g) p :=
  (rfl)

/-- The second coordinate of the comparison is the point map of the second projection. -/
@[simp]
theorem pointSetPullbackComparison_snd (p : pointSet (Stack.twoFiberProduct.{u + 1, u} f g)) :
    (pointSetPullbackComparison f g p).val.2 = pointSetMap (snd.{u + 1, u} f g) p :=
  (rfl)

/-- Every pair of points agreeing in the target comes from a point of the 2-fibre product. -/
@[stacks 04XH]
theorem pointSetPullbackComparison_surjective :
    Function.Surjective (pointSetPullbackComparison f g) := by
  rintro ⟨⟨x, y⟩, h⟩
  obtain ⟨x, rfl⟩ := FieldValuedObject.toPoint_surjective X x
  obtain ⟨y, rfl⟩ := FieldValuedObject.toPoint_surjective Y y
  have hxy : pointSetMap f x.toPoint = pointSetMap g y.toPoint := h
  simp only [pointSetMap_toPoint, FieldValuedObject.toPoint_eq_iff,
    FieldValuedObject.related_iff] at hxy
  obtain ⟨L, _, i, j, ⟨e⟩⟩ := hxy
  let xIso := f.naturalityObjIso (Spec.map (CommRingCat.ofHom i)).op.toLoc x.obj
  let yIso := g.naturalityObjIso (Spec.map (CommRingCat.ofHom j)).op.toLoc y.obj
  -- The fibre of the pseudofunctor pullback is the categorical pullback at `Spec L`.
  let p : FieldValuedObject (Stack.twoFiberProduct.{u + 1, u} f g) :=
    { K := L, obj := ⟨x.restrict i, y.restrict j, xIso ≪≫ e ≪≫ yIso.symm⟩ }
  refine ⟨p.toPoint, Subtype.ext (Prod.ext ?_ ?_)⟩
  -- The categorical projections of the triple are the two restricted objects.
  · rw [pointSetPullbackComparison_fst, pointSetMap_toPoint, FieldValuedObject.toPoint_eq_iff,
      FieldValuedObject.related_iff]
    exact ⟨L, inferInstance, RingHom.id L, i, ⟨(p.map (fst.{u + 1, u} f g)).restrictIdIso⟩⟩
  · rw [pointSetPullbackComparison_snd, pointSetMap_toPoint, FieldValuedObject.toPoint_eq_iff,
      FieldValuedObject.related_iff]
    exact ⟨L, inferInstance, RingHom.id L, j, ⟨(p.map (snd.{u + 1, u} f g)).restrictIdIso⟩⟩

/-- Pulling back the image of a subset of the left factor gives the image of its inverse
image in the 2-fibre product. -/
theorem pointSetMap_snd_image_preimage (s : Set X.pointSet) :
    pointSetMap (snd.{u + 1, u} f g) '' (pointSetMap (fst.{u + 1, u} f g) ⁻¹' s) =
      pointSetMap g ⁻¹' (pointSetMap f '' s) := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨_, hp, ?_⟩
    simpa only [TypeCat.ofHom_apply, pointSetPullbackComparison_fst,
      pointSetPullbackComparison_snd] using
      (pointSetPullbackComparison f g p).property
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨p, hp⟩ := pointSetPullbackComparison_surjective f g ⟨(x, y), hxy⟩
    have hp' : (pointSetPullbackComparison f g p).val = (x, y) := congrArg Subtype.val hp
    have hfst : pointSetMap (fst.{u + 1, u} f g) p = x := by
      simpa only [pointSetPullbackComparison_fst] using congrArg Prod.fst hp'
    have hsnd : pointSetMap (snd.{u + 1, u} f g) p = y := by
      simpa only [pointSetPullbackComparison_snd] using congrArg Prod.snd hp'
    exact ⟨p, by simpa only [Set.mem_preimage, hfst], hsnd⟩

/-- The image of the base change of `f` along `g` is the inverse image of the image of `f`. -/
@[simp]
theorem range_pointSetMap_snd :
    Set.range (pointSetMap (snd.{u + 1, u} f g)) = pointSetMap g ⁻¹' Set.range (pointSetMap f) := by
  simpa only [Set.preimage_univ, Set.image_univ] using
    pointSetMap_snd_image_preimage f g Set.univ

end TauCeti.AlgebraicGeometry.SchPseudofunctor
