/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.MorphismProperty.Descent

import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.SourceDescent
import TauCeti.RingTheory.Finiteness.SourceDescent

/-!
# Descent of locally quasi-finite morphisms

If the base change of a morphism `f` along a morphism whose image contains the image of `f` is
locally quasi-finite, then `f` is locally quasi-finite
(`AlgebraicGeometry.LocallyQuasiFinite.of_isPullback_of_range_subset`), so being locally
quasi-finite descends along surjective morphisms
(`AlgebraicGeometry.LocallyQuasiFinite.descendsAlong_surjective`). Neither flatness nor
quasi-compactness is needed. The condition on the images also allows the base change of `f` along
`f` itself.

Being locally quasi-finite can be checked on the fibres
(`AlgebraicGeometry.LocallyQuasiFinite.of_fiberToSpecResidueField`). If `p y'` is the image of a
point `y'`, the fibre of the base change at `y'` is the base change of the fibre of `f` at `p y'`
along the extension of residue fields `Spec κ(y') ⟶ Spec κ(p y')`. Over a field, a scheme is
locally quasi-finite when its affine opens are finite, and finiteness descends along this
extension, which is surjective, flat and quasi-compact. The fibres of `f` at points
outside the image of `p` are empty.

Locally quasi-finite morphisms also descend along flat, universally open surjections of the source
(`AlgebraicGeometry.LocallyQuasiFinite.of_comp_surjective`), since the fibres of an algebra embed
into those of a faithfully flat extension. Neither condition can be omitted over a field `k`. The
surjection `Spec k ⟶ Spec A` onto the spectrum of an infinite-dimensional local `k`-algebra with
nilpotent maximal ideal and residue field `k` is universally open and not flat, and for a
pro-finite set `T` the surjection to `Spec C(T, k)` from the disjoint union of its points is flat,
and open only for `T` finite.

## References

* [Stacks Project, Lemma 35.23.26](https://stacks.math.columbia.edu/tag/02VI)
-/

public section

open CategoryTheory Limits MorphismProperty

universe u

namespace AlgebraicGeometry

variable {P X Y Y' : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y'} {f : X ⟶ Y} {p : Y' ⟶ Y}

/-- **Descent of locally quasi-finite morphisms.** If the base change of `f` along a morphism whose
image contains the image of `f` is locally quasi-finite, then `f` is locally quasi-finite. -/
theorem LocallyQuasiFinite.of_isPullback_of_range_subset (h : IsPullback fst snd f p)
    (hfp : Set.range f ⊆ Set.range p) [LocallyQuasiFinite snd] : LocallyQuasiFinite f := by
  have : IsZariskiLocalAtSource @LocallyQuasiFinite.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine .of_fiberToSpecResidueField f fun y ↦ ?_
  by_cases hy : y ∈ Set.range p
  swap
  · have : IsEmpty (f.fiber y) := ⟨fun x ↦ hy <| hfp ⟨f.fiberι y x, (f.range_fiberι y).le ⟨x, rfl⟩⟩⟩
    infer_instance
  obtain ⟨y', rfl⟩ := hy
  -- The fibre of `snd` at `y'` is the base change of the fibre of `f` at `p y'` along `e`.
  let e := Spec.map (p.residueFieldMap y')
  have : Surjective e := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ _⟩⟩
  have : Flat e := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact .of_isField (Field.toIsField _) _
  have : LocallyQuasiFinite (snd.fiberToSpecResidueField y') :=
    inferInstanceAs (LocallyQuasiFinite (pullback.snd _ _))
  have hy := isPullback_fiberToSpecResidueField_of_isPullback h y'
  -- Over a field, it suffices that each affine open is finite, and finiteness descends along `e`.
  refine IsZariskiLocalAtSource.of_openCover (f.fiber (p y')).affineCover fun i ↦ ?_
  let ι := (f.fiber (p y')).affineCover.f i
  let g : snd.fiber y' ⟶ f.fiber (p y') := pullback.map _ _ _ _ fst e p h.w.symm (by simp [e])
  have hi := ((IsPullback.of_hasPullback g ι).flip.paste_vert hy).flip
  have : QuasiCompact (pullback.fst g ι ≫ snd.fiberToSpecResidueField y') :=
    MorphismProperty.of_isPullback hi.flip inferInstance
  have : IsFinite (pullback.fst g ι ≫ snd.fiberToSpecResidueField y') := .of_locallyQuasiFinite _
  have : IsFinite (ι ≫ f.fiberToSpecResidueField (p y')) :=
    of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hi
      ⟨⟨‹_›, ‹_›⟩, inferInstance⟩ this
  infer_instance

/-- **Locally quasi-finite morphisms descend along surjections.** If the base change of `f` along a
surjective morphism is locally quasi-finite, then `f` is locally quasi-finite. -/
theorem LocallyQuasiFinite.of_isPullback_of_surjective (h : IsPullback fst snd f p)
    [Surjective p] [LocallyQuasiFinite snd] : LocallyQuasiFinite f :=
  .of_isPullback_of_range_subset h (by simp [p.surjective.range_eq])

/-- **Being locally quasi-finite descends along surjective morphisms.** -/
instance LocallyQuasiFinite.descendsAlong_surjective :
    DescendsAlong @LocallyQuasiFinite.{u} @Surjective where
  of_isPullback h hf hfst :=
    have := hf
    have := hfst
    .of_isPullback_of_surjective h.flip

/-- **Local quasi-finiteness descends along flat, universally open surjections of the source**, for
instance along étale surjections. The cover `u` need not be quasi-compact. -/
theorem LocallyQuasiFinite.of_comp_surjective {X' X S : Scheme.{u}} (u : X' ⟶ X) (f : X ⟶ S)
    [Flat u] [UniversallyOpen u] [Surjective u] [LocallyQuasiFinite (u ≫ f)] :
    LocallyQuasiFinite f := by
  -- Instance search does not find these through `HasRingHomProperty`.
  have : IsZariskiLocalAtSource @Flat.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  have : IsZariskiLocalAtTarget @Flat.{u} := HasRingHomProperty.instIsZariskiLocalAtTarget _
  have : IsZariskiLocalAtSource (@Flat.{u} ⊓ @UniversallyOpen.{u}) := IsLocalAtSource.inf _ _
  have : IsZariskiLocalAtTarget (@Flat.{u} ⊓ @UniversallyOpen.{u}) := IsLocalAtTarget.inf _ _
  refine HasRingHomProperty.of_comp_surjective (P := @LocallyQuasiFinite)
    (W := @Flat ⊓ @UniversallyOpen) inf_le_right (fun {R A B} φ ψ hψ hψ' h ↦ ?_) u f ⟨‹_›, ‹_›⟩ ‹_›
  have hff := (flat_and_surjective_SpecMap_iff ψ).1 ⟨hψ.1, hψ'⟩
  algebraize [φ.hom, ψ.hom, ψ.hom.comp φ.hom]
  exact Algebra.QuasiFinite.of_faithfullyFlat (A := A) B

end AlgebraicGeometry
