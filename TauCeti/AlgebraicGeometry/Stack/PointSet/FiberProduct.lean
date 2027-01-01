/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.PointSet
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import Mathlib.Data.Set.Operations

/-!
# The points of a 2-fibre product

For morphisms `f : X ⟶ Z` and `g : Y ⟶ Z` of stacks, the points of the 2-fibre product map onto the
fibre product of the point sets: `|X ×_Z Y| → |X| ×_{|Z|} |Y|` is surjective (Stacks, Lemma 100.4.3
(04XH)). Two objects over spectra of fields with the same image in `|Z|` become isomorphic in `Z`
over a common field `Ω`, and such an isomorphism is an object of `X ×_Z Y` over `Spec Ω`. The map is
not injective in general, since the isomorphism can be chosen in different ways.

It follows that the image of the base change `X ×_Z Y ⟶ X` of `g` is the inverse image under
`|X| → |Z|` of the image of `g`.

The statements hold for all pseudofunctors on schemes.

## Main results

* `TauCeti.AlgebraicGeometry.SchPseudofunctor.exists_pointSetMap_fst_eq_pointSetMap_snd_eq`,
  `TauCeti.AlgebraicGeometry.SchPseudofunctor.pointSetMap_fst_pointSetMap_snd_surjective`: the
  points of `X ×_Z Y` map onto the fibre product of the point sets.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.range_pointSetMap_fst`: the image of a base change.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.pointSetMap_snd_surjective_iff`: surjectivity on
  points may be tested after a base change which is surjective on points.

## References

* [Stacks Project, Lemma 100.4.3](https://stacks.math.columbia.edu/tag/04XH)
-/

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.SchPseudofunctor

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

variable {X Y Z : SchPseudofunctor.{u}}

/-- **Points of a 2-fibre product** (Stacks, Lemma 100.4.3 (04XH)). Points of `X` and `Y` with the
same image in `Z` come from a point of the 2-fibre product `X ×_Z Y`. -/
@[stacks 04XH]
theorem exists_pointSetMap_fst_eq_pointSetMap_snd_eq (f : X ⟶ Z) (g : Y ⟶ Z) {p : X.pointSet}
    {q : Y.pointSet} (h : pointSetMap f p = pointSetMap g q) :
    ∃ r : pointSet (twoFiberProduct.{u + 1, u} f g),
      pointSetMap (twoFiberProduct.fst.{u + 1, u} f g) r = p ∧
        pointSetMap (twoFiberProduct.snd.{u + 1, u} f g) r = q := by
  induction p using pointSetInductionOn with | _ x =>
  induction q using pointSetInductionOn with | _ y =>
  obtain ⟨Ω, _, i, j, ⟨e⟩⟩ := exists_iso_restrict_of_pointSetMap_toPoint_eq f g h
  -- The pullbacks of `x` and `y` to `Spec Ω`, with the isomorphism `e` of their images in `Z`.
  refine ⟨FieldValuedObject.toPoint (X := twoFiberProduct.{u + 1, u} f g)
    ⟨Ω, ⟨x.restrict i, y.restrict j, e⟩⟩, ?_, ?_⟩
  · have hx : FieldValuedObject.toPoint ⟨Ω, x.restrict i⟩ = x.toPoint := by simp
    exact (pointSetMap_toPoint _ _).trans hx
  · have hy : FieldValuedObject.toPoint ⟨Ω, y.restrict j⟩ = y.toPoint := by simp
    exact (pointSetMap_toPoint _ _).trans hy

/-- The two projections of a point of a 2-fibre product have the same image. -/
theorem pointSetMap_fst_eq_pointSetMap_snd (f : X ⟶ Z) (g : Y ⟶ Z)
    (r : pointSet (twoFiberProduct.{u + 1, u} f g)) :
    pointSetMap f (pointSetMap (twoFiberProduct.fst.{u + 1, u} f g) r) =
      pointSetMap g (pointSetMap (twoFiberProduct.snd.{u + 1, u} f g) r) := by
  have h := congrFun (pointSetMap_eq_of_iso (twoFiberProduct.iso.{u + 1, u} f g)) r
  rwa [pointSetMap_comp, pointSetMap_comp] at h

/-- **Points of a 2-fibre product** (Stacks, Lemma 100.4.3 (04XH)): the canonical map
`|X ×_Z Y| → |X| ×_{|Z|} |Y|` is surjective. -/
@[stacks 04XH]
theorem pointSetMap_fst_pointSetMap_snd_surjective (f : X ⟶ Z) (g : Y ⟶ Z) :
    Function.Surjective fun r : pointSet (twoFiberProduct.{u + 1, u} f g) ↦
      (⟨(pointSetMap (twoFiberProduct.fst.{u + 1, u} f g) r,
        pointSetMap (twoFiberProduct.snd.{u + 1, u} f g) r),
        pointSetMap_fst_eq_pointSetMap_snd f g r⟩ :
        Function.Pullback (pointSetMap f) (pointSetMap g)) := by
  rintro ⟨⟨p, q⟩, h⟩
  obtain ⟨r, rfl, rfl⟩ := exists_pointSetMap_fst_eq_pointSetMap_snd_eq f g h
  exact ⟨r, rfl⟩

/-- The image in `|X|` of the inverse image in `|X ×_Z Y|` of a set of points `W` of `Y` is the
inverse image under `|f|` of the image of `W` under `|g|`. -/
theorem image_pointSetMap_fst_preimage_snd (f : X ⟶ Z) (g : Y ⟶ Z) (W : Set Y.pointSet) :
    pointSetMap (twoFiberProduct.fst.{u + 1, u} f g) ''
        (pointSetMap (twoFiberProduct.snd.{u + 1, u} f g) ⁻¹' W) =
      pointSetMap f ⁻¹' (pointSetMap g '' W) := by
  ext p
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, hr, (pointSetMap_fst_eq_pointSetMap_snd f g r).symm⟩
  · rintro ⟨q, hq, hqp⟩
    obtain ⟨r, rfl, rfl⟩ := exists_pointSetMap_fst_eq_pointSetMap_snd_eq f g hqp.symm
    exact ⟨r, hq, rfl⟩

/-- **The image of a base change.** The image in `|X|` of the base change `X ×_Z Y ⟶ X` of
`g : Y ⟶ Z` along `f : X ⟶ Z` is the inverse image under `|f|` of the image of `|g|`. -/
theorem range_pointSetMap_fst (f : X ⟶ Z) (g : Y ⟶ Z) :
    Set.range (pointSetMap (twoFiberProduct.fst.{u + 1, u} f g)) =
      pointSetMap f ⁻¹' Set.range (pointSetMap g) := by
  simpa only [Set.preimage_univ, Set.image_univ] using image_pointSetMap_fst_preimage_snd f g .univ

/-- The projection `X ×_Z Y ⟶ X` is surjective on points if `Y ⟶ Z` is. -/
theorem pointSetMap_fst_surjective (f : X ⟶ Z) {g : Y ⟶ Z}
    (hg : Function.Surjective (pointSetMap g)) :
    Function.Surjective (pointSetMap (twoFiberProduct.fst.{u + 1, u} f g)) := by
  rw [← Set.range_eq_univ, range_pointSetMap_fst, hg.range_eq, Set.preimage_univ]

/-- The projection `X ×_Z Y ⟶ Y` is surjective on points if `X ⟶ Z` is. -/
theorem pointSetMap_snd_surjective {f : X ⟶ Z} (hf : Function.Surjective (pointSetMap f))
    (g : Y ⟶ Z) :
    Function.Surjective (pointSetMap (twoFiberProduct.snd.{u + 1, u} f g)) := fun q ↦
  let ⟨_, hp⟩ := hf (pointSetMap g q)
  let ⟨r, _, hr⟩ := exists_pointSetMap_fst_eq_pointSetMap_snd_eq f g hp
  ⟨r, hr⟩

/-- Surjectivity on points may be tested after a base change which is surjective on points. -/
theorem pointSetMap_snd_surjective_iff (f : X ⟶ Z) {g : Y ⟶ Z}
    (hg : Function.Surjective (pointSetMap g)) :
    Function.Surjective (pointSetMap (twoFiberProduct.snd.{u + 1, u} f g)) ↔
      Function.Surjective (pointSetMap f) := by
  refine ⟨fun h z ↦ ?_, fun h ↦ pointSetMap_snd_surjective h g⟩
  obtain ⟨q, rfl⟩ := hg z
  obtain ⟨r, rfl⟩ := h q
  exact ⟨_, pointSetMap_fst_eq_pointSetMap_snd f g r⟩

end TauCeti.AlgebraicGeometry.SchPseudofunctor
