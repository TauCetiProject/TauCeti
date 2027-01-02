/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.Fibers.GenericPoint
import TauCeti.AlgebraicGeometry.Fibers.Algebraic
import TauCeti.AlgebraicGeometry.Fibers.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Finite fibres

For a morphism of schemes `f : X ⟶ Y` and a point `y` of `Y`, this file relates finiteness of
the fibre morphism `f⁻¹(y) ⟶ Spec κ(y)` to the set-theoretic fibre `f ⁻¹' {y}`. When the fibre
morphism is finite, the scheme-theoretic fibre is Artinian, the set-theoretic fibre is finite
and discrete, and a morphism locally of finite type is quasi-finite at each point of that fibre.
For `f` locally of finite type, the fibre morphism at `y` is finite exactly when the
set-theoretic fibre is finite.

These are pointwise forms of Mathlib's
`AlgebraicGeometry.locallyQuasiFinite_iff_isFinite_fiber` and
`AlgebraicGeometry.locallyQuasiFinite_iff_finite_preimage_singleton`, which concern all fibres at
once. They are used for morphisms that are only controlled over some points of the target,
such as alterations over the generic points of their target.

Base change of a quasi-compact, locally quasi-finite morphism to a field is finite.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isFinite_fiberToSpecResidueField_of_comp`:
  finiteness of a composite fibre implies finiteness of the first morphism's fibre.
* `AlgebraicGeometry.Scheme.Hom.isFinite_pullback_snd_of_field`:
  base change of a quasi-compact, locally quasi-finite morphism to a field is finite.
* `AlgebraicGeometry.Scheme.Hom.isArtinianScheme_fiber_of_isFinite_fiberToSpecResidueField`:
  a fibre that is finite over the residue field of its point is an Artinian scheme.
* `AlgebraicGeometry.Scheme.Hom.isDiscrete_preimage_singleton_of_isFinite_fiberToSpecResidueField`
  and `AlgebraicGeometry.Scheme.Hom.finite_preimage_singleton_of_isFinite_fiberToSpecResidueField`:
  a finite fibre morphism has a discrete and finite set-theoretic fibre.
* `AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_of_isFinite_fiberToSpecResidueField`: a morphism
  locally of finite type is quasi-finite at each point of a fibre whose fibre morphism is finite.
* `AlgebraicGeometry.Scheme.Hom.isFinite_fiberToSpecResidueField_iff_finite_preimage_singleton`:
  for morphisms locally of finite type, the fibre morphism is finite exactly when the
  set-theoretic fibre is finite.
* `AlgebraicGeometry.Scheme.Hom.isFiberGenericPoint_of_locallyQuasiFinite`: every point is a
  generic point of its fibre under a locally quasi-finite morphism.
* `AlgebraicGeometry.Scheme.Hom.eq_of_specializes_of_mem_range`: if `i ≫ f` is locally quasi-finite,
  then a point in the image of `i` has no proper specialization in its fibre under `f`.
* `AlgebraicGeometry.Scheme.Hom.isClosed_singleton_of_fiberι_mem_range`: if `i ≫ f` is locally
  quasi-finite, then the points in the image of `i` are closed in the fibres of `f`.
* `AlgebraicGeometry.Scheme.Hom.eq_closedPoint_of_fromSpecStalk_mem_range`: in the same situation,
  the local scheme of `X` at a point `x` has no point other than the closed one in the image of `i`
  and in the fibre of `f` through `x`.
-/

public section

open CategoryTheory hiding IsDiscrete
open Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y Z : Scheme.{u}}

/-- If the fibre of `f ≫ g` over `g y` is finite, then the fibre of `f` over `y` is finite. -/
theorem isFinite_fiberToSpecResidueField_of_comp (f : X ⟶ Y) (g : Y ⟶ Z) (y : Y)
    [IsFinite ((f ≫ g).fiberToSpecResidueField (g y))] :
    IsFinite (f.fiberToSpecResidueField y) := by
  -- Extend the composite fibre to κ(y), then pull back along the closed rational section.
  let a := Y.fromSpecResidueField y ≫ g
  let p := pullback.snd (f ≫ g) a
  have hp : IsFinite p := by
    have h := (IsPullback.of_hasPullback (f ≫ g) (Z.fromSpecResidueField (g y)))
    have h' : IsPullback (pullback.fst (f ≫ g) a) p (f ≫ g)
        (Spec.map (g.residueFieldMap y) ≫ Z.fromSpecResidueField (g y)) := by
      simpa only [g.SpecMap_residueFieldMap_fromSpecResidueField] using
        (IsPullback.of_hasPullback (f ≫ g) a)
    exact MorphismProperty.of_isPullback (h'.of_right' h)
      ‹IsFinite ((f ≫ g).fiberToSpecResidueField (g y))›
  let s : Spec (Y.residueField y) ⟶ pullback g a :=
    pullback.lift (Y.fromSpecResidueField y) (𝟙 _) (by simp [a])
  have hs : IsClosedImmersion s :=
    isClosedImmersion_of_comp_eq_id (pullback.snd g a) s (by simp [s])
  let k : pullback (f ≫ g) a ⟶ pullback g a := pullback.lift (pullback.fst (f ≫ g) a ≫ f) p
    (by simpa [p, Category.assoc] using (pullback.condition (f := f ≫ g) (g := a)))
  have hk : IsPullback (pullback.fst (f ≫ g) a) k f (pullback.fst g a) := by
    apply IsPullback.of_bot (h₂₁ := pullback.fst g a) (v₂₁ := pullback.snd g a)
      (v₂₂ := g) ?_ ?_ (IsPullback.of_hasPullback g a)
    · simpa [k, p] using (IsPullback.of_hasPullback (f ≫ g) a)
    · simp [k]
  let i : f.fiber y ⟶ pullback (f ≫ g) a := pullback.lift (f.fiberι y) (f.fiberToSpecResidueField y)
    (by simpa [a, Category.assoc] using congrArg (· ≫ g) (f.fiber_fac y))
  have hi : IsPullback i (f.fiberToSpecResidueField y) k s := by
    apply IsPullback.of_right (h₁₂ := pullback.fst (f ≫ g) a)
      (h₂₂ := pullback.fst g a) ?_ ?_ hk
    · simpa [i, s, fiber, fiberι, fiberToSpecResidueField] using
        (IsPullback.of_hasPullback f (Y.fromSpecResidueField y))
    · apply pullback.hom_ext <;> simp [i, k, s, p, f.fiber_fac y]
  have : IsClosedImmersion i := MorphismProperty.of_isPullback hi.flip hs
  have : IsFinite (i ≫ p) := inferInstance
  simpa [i, p] using this

/-- The base change of a quasi-compact, locally quasi-finite morphism to a field is finite. -/
instance isFinite_pullback_snd_of_field (f : X ⟶ Y) [LocallyQuasiFinite f] [QuasiCompact f]
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ Y) : IsFinite (pullback.snd f g) := by
  have : IsLocallyArtinian (Spec (.of K)) := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
  exact IsFinite.of_locallyQuasiFinite _

/-- The scheme-theoretic fibre of `f` at `y` is an Artinian scheme when it is finite over
`Spec κ(y)`. -/
theorem isArtinianScheme_fiber_of_isFinite_fiberToSpecResidueField (f : X ⟶ Y) (y : Y)
    [IsFinite (f.fiberToSpecResidueField y)] : IsArtinianScheme (f.fiber y) where
  toIsLocallyArtinian := .of_locallyQuasiFinite (f.fiberToSpecResidueField y)
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (f.fiberToSpecResidueField y)

/-- If the fibre morphism `f⁻¹(y) ⟶ Spec κ(y)` is finite, the fibre `f ⁻¹' {y}` is
discrete. -/
theorem isDiscrete_preimage_singleton_of_isFinite_fiberToSpecResidueField (f : X ⟶ Y) (y : Y)
    [IsFinite (f.fiberToSpecResidueField y)] : IsDiscrete (f ⁻¹' {y}) := by
  have := f.isArtinianScheme_fiber_of_isFinite_fiberToSpecResidueField y
  simpa [range_fiberι] using
    (isDiscrete_univ_iff.mpr inferInstance).image (f.fiberι y).isEmbedding.toIsInducing

/-- If the fibre morphism `f⁻¹(y) ⟶ Spec κ(y)` is finite, the fibre `f ⁻¹' {y}` is a finite
set. -/
theorem finite_preimage_singleton_of_isFinite_fiberToSpecResidueField (f : X ⟶ Y) (y : Y)
    [IsFinite (f.fiberToSpecResidueField y)] : (f ⁻¹' {y}).Finite := by
  have := f.isArtinianScheme_fiber_of_isFinite_fiberToSpecResidueField y
  simpa [range_fiberι] using Set.finite_univ.image (f.fiberι y)

/-- A morphism locally of finite type is quasi-finite at every point of a fibre that is finite
over the residue field of the target point. -/
theorem quasiFiniteAt_of_isFinite_fiberToSpecResidueField {f : X ⟶ Y} [LocallyOfFiniteType f]
    {x : X} [IsFinite (f.fiberToSpecResidueField (f x))] : f.QuasiFiniteAt x := by
  have := f.isArtinianScheme_fiber_of_isFinite_fiberToSpecResidueField (f x)
  exact quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

/-- For a morphism locally of finite type, the fibre morphism `f⁻¹(y) ⟶ Spec κ(y)` is finite
exactly when the fibre `f ⁻¹' {y}` is a finite set. -/
theorem isFinite_fiberToSpecResidueField_iff_finite_preimage_singleton (f : X ⟶ Y)
    [LocallyOfFiniteType f] (y : Y) :
    IsFinite (f.fiberToSpecResidueField y) ↔ (f ⁻¹' {y}).Finite := by
  refine ⟨fun _ ↦
    f.finite_preimage_singleton_of_isFinite_fiberToSpecResidueField y, fun h ↦ ?_⟩
  have : Finite (f.fiber y) := have := h.to_subtype; .of_equiv _ (f.fiberHomeo y).symm.toEquiv
  have : LocallyOfFiniteType (f.fiberToSpecResidueField y) :=
    MorphismProperty.of_isPullback (.of_hasPullback _ _) ‹_›
  have : LocallyQuasiFinite (f.fiberToSpecResidueField y) :=
    .of_finite_preimage_singleton _ fun _ ↦ Set.toFinite _
  exact .of_locallyQuasiFinite _

/-- Every point is a generic point of its fibre under a locally quasi-finite morphism, whose fibres
are discrete. -/
@[simp]
lemma isFiberGenericPoint_of_locallyQuasiFinite (f : X ⟶ Y) [LocallyQuasiFinite f] (x : X) :
    f.IsFiberGenericPoint x :=
  (f.isFiberGenericPoint_iff_forall_specializes x).mpr fun _ hz hzx ↦
    (f.isDiscrete_preimage_singleton (f x)).eq_of_specializes hzx hz rfl

/-- Let `i : Z ⟶ X` and `f : X ⟶ Y` be morphisms with `i ≫ f` locally quasi-finite, for instance
`i` the inclusion of a subscheme which is quasi-finite over `Y`. Then a point `x` in the image of
`i` has no proper specialization in its fibre under `f`, since its residue field is algebraic over
that of `f x`. -/
theorem eq_of_specializes_of_mem_range (i : Z ⟶ X) (f : X ⟶ Y) [LocallyQuasiFinite (i ≫ f)]
    {x y : X} (hx : x ∈ Set.range i) (h : x ⤳ y) (hf : f y = f x) : x = y := by
  obtain ⟨z, rfl⟩ := hx
  refine f.eq_of_specializes_of_isAlgebraic h hf ?_
  have hz : ((i ≫ f).residueFieldMap z).hom.Finite := (i ≫ f).finite_residueField z
  rw [residueFieldMap_comp] at hz
  let := (f.residueFieldMap (i z)).hom.toAlgebra
  exact ⟨fun a ↦ IsIntegral.isAlgebraic (RingHom.IsIntegral.tower_bot _
    (i.residueFieldMap z).hom (RingHom.injective _) hz.to_isIntegral a)⟩

/-- Let `i : Z ⟶ X` and `f : X ⟶ Y` be morphisms with `i ≫ f` locally quasi-finite. Then every
point of a fibre of `f` that lies in the image of `i` is closed in this fibre. -/
theorem isClosed_singleton_of_fiberι_mem_range (i : Z ⟶ X) (f : X ⟶ Y)
    [LocallyQuasiFinite (i ≫ f)] {y : Y} {x : f.fiber y} (hx : f.fiberι y x ∈ Set.range i) :
    IsClosed {x} :=
  isClosed_of_closure_subset fun w hw ↦ ((f.fiberι y).isEmbedding.injective
    (eq_of_specializes_of_mem_range i f hx
      ((specializes_iff_mem_closure.2 hw).map (f.fiberι y).continuous)
      (by rw [f.apply_fiberι, f.apply_fiberι]))).symm

/-- Let `i : Z ⟶ X` and `f : X ⟶ Y` be morphisms with `i ≫ f` locally quasi-finite, and `x` a point
of `X`. At most the closed point of `Spec 𝒪_{X,x}` lies in the image of `i` and in the fibre of `f`
through `x`, since such a point specializes to `x`. -/
theorem eq_closedPoint_of_fromSpecStalk_mem_range (i : Z ⟶ X) (f : X ⟶ Y)
    [LocallyQuasiFinite (i ≫ f)] {x : X} {p : Spec (X.presheaf.stalk x)}
    (hp : X.fromSpecStalk x p ∈ Set.range i)
    (hpf : Spec.map (f.stalkMap x) p = IsLocalRing.closedPoint (Y.presheaf.stalk (f x))) :
    p = IsLocalRing.closedPoint (X.presheaf.stalk x) := by
  have hx : X.fromSpecStalk x (IsLocalRing.closedPoint (X.presheaf.stalk x)) = x :=
    Scheme.fromSpecStalk_closedPoint
  refine (X.fromSpecStalk x).isEmbedding.injective (eq_of_specializes_of_mem_range i f hp
    ((IsLocalRing.specializes_closedPoint p).map (X.fromSpecStalk x).continuous) ?_)
  rw [hx, ← Scheme.Hom.comp_apply, ← Scheme.SpecMap_stalkMap_fromSpecStalk f,
    Scheme.Hom.comp_apply, hpf]
  exact Scheme.fromSpecStalk_closedPoint.symm

end AlgebraicGeometry.Scheme.Hom
