/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.Morphisms.SourceDescent
import TauCeti.RingTheory.Finiteness.SourceDescent

/-!
# Local finite presentation along smooth surjections of the source

A morphism `f : X ⟶ S` is locally of finite presentation as soon as `u ≫ f` is, for some smooth
surjection `u : X' ⟶ X` (`AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_surjective`).
Together with stability under composition, being locally of finite presentation is local on the
source for the smooth topology, in particular for the étale topology. No quasi-compactness is
asked of the cover.

This is the case of local finite presentation in
`AlgebraicGeometry.HasRingHomProperty.of_comp_surjective`: for ring maps `R → A → B` with `B` smooth
and faithfully flat over `A` and of finite presentation over `R`, the `R`-algebra `A` is of finite
presentation by `Algebra.FinitePresentation.of_smooth_of_faithfullyFlat`.

## Main results

* `AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_surjective`: local finite presentation
  descends along smooth surjections of the source.
* `AlgebraicGeometry.locallyOfFinitePresentation_iff_comp_of_smooth_of_surjective`: the iff form.

## References

* The Stacks Project, Descent, Section *Properties of morphisms local in the fppf topology on the
  source*: being locally of finite presentation is fppf local on the source.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- **Local finite presentation descends along smooth surjections of the source.** If
`u : X' ⟶ X` is smooth and surjective and `u ≫ f` is locally of finite presentation, then so is
`f`. The cover `u` need not be quasi-compact. -/
theorem LocallyOfFinitePresentation.of_comp_surjective {X' X S : Scheme.{u}} (u : X' ⟶ X)
    (f : X ⟶ S) [Smooth u] [Surjective u] [LocallyOfFinitePresentation (u ≫ f)] :
    LocallyOfFinitePresentation f := by
  -- Instance search does not find these through `HasRingHomProperty`.
  have : IsZariskiLocalAtSource @Smooth.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  have : IsZariskiLocalAtTarget @Smooth.{u} := HasRingHomProperty.instIsZariskiLocalAtTarget _
  refine HasRingHomProperty.of_comp_surjective (P := @LocallyOfFinitePresentation) (W := @Smooth)
    (fun _ _ _ (_ : Smooth _) ↦ inferInstance) (fun {R A B} φ ψ hψ hψ' h ↦ ?_) u f ‹_› ‹_›
  have hff := (flat_and_surjective_SpecMap_iff ψ).1 ⟨inferInstance, hψ'⟩
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at hψ
  algebraize [φ.hom, ψ.hom, ψ.hom.comp φ.hom]
  exact Algebra.FinitePresentation.of_smooth_of_faithfullyFlat (A := A) (B := B)

/-- Being locally of finite presentation can be checked after a smooth surjection of the
source. -/
theorem locallyOfFinitePresentation_iff_comp_of_smooth_of_surjective {X' X S : Scheme.{u}}
    (u : X' ⟶ X) (f : X ⟶ S) [Smooth u] [Surjective u] :
    LocallyOfFinitePresentation f ↔ LocallyOfFinitePresentation (u ≫ f) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ .of_comp_surjective u f⟩

end AlgebraicGeometry
