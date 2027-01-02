/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.Fibers.GenericPoint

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
* `AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_iff_exists_isOpen_inter_eq_singleton`: a morphism
  locally of finite type is quasi-finite at a point exactly when the point is isolated in its fibre.
* `AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenMap`: quasi-finiteness at a point
  can be checked after composition with a locally quasi-finite open map.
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

/-- A morphism locally of finite type is quasi-finite at `x` exactly when `x` is isolated in its
fibre, that is, some open subset of the source meets the fibre through `x` in `x` alone. This is
Mathlib's `AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber` without the
scheme-theoretic fibre. -/
theorem quasiFiniteAt_iff_exists_isOpen_inter_eq_singleton {f : X ⟶ Y} [LocallyOfFiniteType f]
    {x : X} : f.QuasiFiniteAt x ↔ ∃ U : Set X, IsOpen U ∧ U ∩ f ⁻¹' {f x} = {x} := by
  rw [quasiFiniteAt_iff_isOpen_singleton_asFiber,
    (f.fiberι (f x)).isEmbedding.isInducing.isOpen_iff]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ ?_
  rw [← (f.fiberι (f x)).isEmbedding.injective.image_injective.eq_iff,
    Set.image_preimage_eq_inter_range, Set.image_singleton, fiberι_asFiber, range_fiberι]

/-- Quasi-finiteness at a point can be tested after composing with an open, locally quasi-finite
morphism, for instance an étale one: if `f` is open and locally quasi-finite, then `f ≫ g` is
quasi-finite at `x` exactly when `g` is quasi-finite at `f x`. -/
theorem quasiFiniteAt_comp_iff_of_isOpenMap {Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    [LocallyQuasiFinite f] [LocallyOfFiniteType f] [LocallyOfFiniteType g] (hf : IsOpenMap f)
    {x : X} : (f ≫ g).QuasiFiniteAt x ↔ g.QuasiFiniteAt (f x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- If `U` isolates `x` in the fibre of `f ≫ g`, then `f '' U` isolates `f x`.
    obtain ⟨U, hU, hUx⟩ := quasiFiniteAt_iff_exists_isOpen_inter_eq_singleton.mp h
    refine quasiFiniteAt_iff_exists_isOpen_inter_eq_singleton.mpr ⟨f '' U, hf U hU, ?_⟩
    rw [← Set.image_inter_preimage, ← Set.preimage_comp, ← TopCat.coe_comp, ← comp_base,
      ← comp_apply, hUx, Set.image_singleton]
  · rw [QuasiFiniteAt, stalkMap_comp]
    exact (f.quasiFiniteAt x).comp h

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

end AlgebraicGeometry.Scheme.Hom
