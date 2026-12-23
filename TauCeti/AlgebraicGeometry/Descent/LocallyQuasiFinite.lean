/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.CategoryTheory.MorphismProperty.Descent

import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty

/-!
# Descent of locally quasi-finite morphisms

If the base change of a morphism `f` along a surjective morphism is locally quasi-finite, then `f`
is locally quasi-finite (`AlgebraicGeometry.LocallyQuasiFinite.of_isPullback_of_surjective`), so
being locally quasi-finite descends along surjective morphisms
(`AlgebraicGeometry.LocallyQuasiFinite.descendsAlong_surjective`). Neither flatness nor
quasi-compactness is needed.

Being locally quasi-finite can be checked on the fibres
(`AlgebraicGeometry.LocallyQuasiFinite.of_fiberToSpecResidueField`). If `p y'` is the image of a
point `y'`, the fibre of the base change at `y'` is the base change of the fibre of `f` at `p y'`
along the extension of residue fields `Spec κ(y') ⟶ Spec κ(p y')`. Over a field, a scheme is
locally quasi-finite when its affine opens are finite, and finiteness descends along this
extension, which is surjective, flat and quasi-compact.

## References

* [Stacks Project, Lemma 35.23.26](https://stacks.math.columbia.edu/tag/02VI)
-/

public section

open CategoryTheory Limits MorphismProperty

universe u

namespace AlgebraicGeometry

variable {P X Y Y' : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y'} {f : X ⟶ Y} {p : Y' ⟶ Y}

/-- **Locally quasi-finite morphisms descend along surjections.** If the base change of `f` along a
surjective morphism is locally quasi-finite, then `f` is locally quasi-finite. -/
theorem LocallyQuasiFinite.of_isPullback_of_surjective (h : IsPullback fst snd f p)
    [Surjective p] [LocallyQuasiFinite snd] : LocallyQuasiFinite f := by
  have : IsZariskiLocalAtSource @LocallyQuasiFinite.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine .of_fiberToSpecResidueField f fun y ↦ ?_
  obtain ⟨y', rfl⟩ := p.surjective y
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

/-- **Being locally quasi-finite descends along surjective morphisms.** -/
instance LocallyQuasiFinite.descendsAlong_surjective :
    DescendsAlong @LocallyQuasiFinite.{u} @Surjective where
  of_isPullback h hf hfst :=
    have := hf
    have := hfst
    .of_isPullback_of_surjective h.flip

end AlgebraicGeometry
