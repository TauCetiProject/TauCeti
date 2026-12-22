/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.CategoryTheory.MorphismProperty.Descent

import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Descent of locally quasi-finite morphisms

If the base change of a morphism `f` locally of finite type along a surjective morphism is locally
quasi-finite, then `f` is locally quasi-finite
(`AlgebraicGeometry.LocallyQuasiFinite.of_isPullback_of_surjective`). Neither flatness nor
quasi-compactness is needed: between affine schemes, being quasi-finite means having finite fibres,
and a fibre of the base change maps onto the corresponding fibre of `f`.

With Mathlib's fpqc descent of local finite type, this shows that being locally quasi-finite in the
sense of the Stacks Project, which includes local finite type, descends along surjective, flat,
quasi-compact morphisms
(`AlgebraicGeometry.LocallyQuasiFinite.descendsAlong_surjective_inf_flat_inf_quasiCompact`).

## References

* [Stacks Project, Lemma 35.23.26](https://stacks.math.columbia.edu/tag/02VI)
-/

public section

open CategoryTheory Limits MorphismProperty

universe u

namespace AlgebraicGeometry

variable {P X Y Y' : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y'} {f : X ⟶ Y} {p : Y' ⟶ Y}

-- The quasi-compact case, where quasi-finiteness is finiteness of the fibres.
private theorem LocallyQuasiFinite.of_isPullback_of_quasiCompact (h : IsPullback fst snd f p)
    [Surjective p] [LocallyOfFiniteType f] [QuasiCompact f] [LocallyQuasiFinite snd] :
    LocallyQuasiFinite f := by
  have : QuasiCompact snd := MorphismProperty.of_isPullback h inferInstance
  refine .of_finite_preimage_singleton f fun y ↦ ?_
  obtain ⟨y', rfl⟩ := p.surjective y
  refine ((snd.finite_preimage_singleton y').image fst).subset fun x hx ↦ ?_
  obtain ⟨z, hz, hz'⟩ := Scheme.exists_preimage_of_isPullback h x y' hx
  exact ⟨z, hz', hz⟩

/-- **Locally quasi-finite morphisms descend along surjections.** If `f` is locally of finite type
and its base change along a surjective morphism is locally quasi-finite, then `f` is locally
quasi-finite. -/
theorem LocallyQuasiFinite.of_isPullback_of_surjective (h : IsPullback fst snd f p)
    [Surjective p] [LocallyOfFiniteType f] [LocallyQuasiFinite snd] : LocallyQuasiFinite f := by
  have : IsZariskiLocalAtTarget @LocallyQuasiFinite.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyQuasiFinite
  have : IsZariskiLocalAtSource @LocallyQuasiFinite.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : IsStableUnderBaseChange @LocallyQuasiFinite.{u} :=
    HasRingHomProperty.isStableUnderBaseChange RingHom.QuasiFinite.isStableUnderBaseChange
  -- Both localizations below need a morphism between affine schemes.
  wlog hY : IsAffine Y generalizing P X Y Y' with H
  · refine IsZariskiLocalAtTarget.of_openCover (P := @LocallyQuasiFinite) Y.affineCover fun i ↦ ?_
    let ι := Y.affineCover.f i
    change LocallyQuasiFinite (pullback.snd f ι)
    have h₁ : IsPullback (pullback.fst snd (pullback.fst p ι) ≫ fst)
        (pullback.snd snd (pullback.fst p ι)) f (pullback.snd p ι ≫ ι) :=
      pullback.condition (f := p) (g := ι) ▸
        (IsPullback.of_hasPullback snd (pullback.fst p ι)).paste_horiz h
    have : LocallyQuasiFinite (pullback.snd snd (pullback.fst p ι)) :=
      IsStableUnderBaseChange.of_isPullback (P := @LocallyQuasiFinite) (.of_hasPullback _ _) ‹_›
    exact H (.of_right' h₁ (.of_hasPullback f ι)) inferInstance
  wlog hX : IsAffine X generalizing P X with H
  · refine IsZariskiLocalAtSource.of_openCover (P := @LocallyQuasiFinite) X.affineCover fun i ↦ ?_
    have : LocallyQuasiFinite (pullback.fst fst (X.affineCover.f i) ≫ snd) :=
      comp_mem @LocallyQuasiFinite _ _ inferInstance ‹_›
    exact H ((IsPullback.of_hasPullback fst (X.affineCover.f i)).flip.paste_vert h)
      inferInstance
  exact of_isPullback_of_quasiCompact h

/-- **Being locally quasi-finite descends along surjective, flat, quasi-compact morphisms**, where
locally quasi-finite morphisms are locally of finite type, as in the Stacks Project. -/
instance LocallyQuasiFinite.descendsAlong_surjective_inf_flat_inf_quasiCompact :
    DescendsAlong (@LocallyOfFiniteType.{u} ⊓ @LocallyQuasiFinite)
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) where
  of_isPullback {A X Y Z fst snd f g} h hf hfst := by
    have : LocallyOfFiniteType g :=
      of_isPullback_of_descendsAlong (P := @LocallyOfFiniteType) h hf hfst.1
    have : Surjective f := hf.1.1
    have : LocallyQuasiFinite fst := hfst.2
    exact ⟨‹_›, .of_isPullback_of_surjective h.flip⟩

end AlgebraicGeometry
