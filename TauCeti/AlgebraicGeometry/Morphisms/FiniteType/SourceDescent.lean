/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.SourceDescent
import TauCeti.RingTheory.Finiteness.SourceDescent

/-!
# Local finite type along smooth surjections of the source

A morphism `f : X ⟶ S` is locally of finite type as soon as `u ≫ f` is, for some smooth surjection
`u : X' ⟶ X` (`AlgebraicGeometry.LocallyOfFiniteType.of_comp_surjective`). Together with stability
under composition, being locally of finite type is local on the source for the smooth topology, in
particular for the étale topology. No quasi-compactness is asked of the cover.

This is the case of local finite type in
`AlgebraicGeometry.HasRingHomProperty.of_comp_surjective_of_smooth`: for ring maps `R → A → B` with
`B` smooth and faithfully flat over `A` and of finite type over `R`, the `R`-algebra `A` is of
finite type by `Algebra.FiniteType.of_smooth_of_faithfullyFlat`.

## Main results

* `AlgebraicGeometry.LocallyOfFiniteType.of_comp_surjective`: local finite type descends along
  smooth surjections of the source.
* `AlgebraicGeometry.locallyOfFiniteType_iff_comp_of_smooth_of_surjective`: the iff form.

## References

* The Stacks Project, Descent, Section *Properties of morphisms local in the fppf topology on the
  source*.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Local finite type descends along smooth surjections of the source.** If `u : X' ⟶ X` is
smooth and surjective and `u ≫ f` is locally of finite type, then so is `f`. The cover `u` need not
be quasi-compact. -/
theorem LocallyOfFiniteType.of_comp_surjective {X' X S : Scheme.{u}} (u : X' ⟶ X) (f : X ⟶ S)
    [Smooth u] [Surjective u] [LocallyOfFiniteType (u ≫ f)] : LocallyOfFiniteType f := by
  refine HasRingHomProperty.of_comp_surjective_of_smooth (P := @LocallyOfFiniteType)
    (fun {R A B} _ _ _ _ _ _ _ _ _ h ↦ ?_) u f ‹_›
  rw [RingHom.finiteType_algebraMap] at h ⊢
  exact .of_smooth_of_faithfullyFlat B

/-- Being locally of finite type can be checked after a smooth surjection of the source. -/
theorem locallyOfFiniteType_iff_comp_of_smooth_of_surjective {X' X S : Scheme.{u}}
    (u : X' ⟶ X) (f : X ⟶ S) [Smooth u] [Surjective u] :
    LocallyOfFiniteType f ↔ LocallyOfFiniteType (u ≫ f) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ .of_comp_surjective u f⟩

end AlgebraicGeometry
