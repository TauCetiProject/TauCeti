/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Constructors
import TauCeti.AlgebraicGeometry.Morphisms.Universally
import TauCeti.Topology.LocalAtTarget

/-!
# Submersive morphisms of schemes

A morphism of schemes is *submersive* when the underlying map of topological spaces is a quotient
map, and *universally submersive* when every base change is submersive. In the language of Mathlib
these are the morphism properties `topologically IsQuotientMap` and
`(topologically IsQuotientMap).universally`. This file proves that being submersive is local on the
target, and that a morphism of affine schemes is universally submersive as soon as its base changes
to affine schemes are submersive. The second statement is the case of submersive morphisms in
`AlgebraicGeometry.universally_specAlgebraMap`.

## Main results

* `AlgebraicGeometry.isZariskiLocalAtTarget_isQuotientMap`: being submersive is local on the target.
* `AlgebraicGeometry.universally_isQuotientMap_specAlgebraMap`: a criterion for `Spec S ⟶ Spec R` to
  be universally submersive.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, §15.7.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

/-- Being submersive is invariant under isomorphisms. -/
instance respectsIso_isQuotientMap : (topologically @Topology.IsQuotientMap).RespectsIso :=
  topologically_respectsIso _ (fun e ↦ e.isQuotientMap) fun _ _ hf hg ↦ hg.comp hf

/-- Being submersive is local on the target. -/
instance isZariskiLocalAtTarget_isQuotientMap :
    IsZariskiLocalAtTarget (topologically @Topology.IsQuotientMap) :=
  topologically_isZariskiLocalAtTarget' _ fun _ _ _ hU hf ↦ hU.isQuotientMap_iff_restrictPreimage hf

/-- **Universal submersiveness of a morphism of affine schemes** can be tested on affine base
changes: `Spec S ⟶ Spec R` is universally submersive if `Spec (B ⊗[R] S) → Spec B` is a quotient map
for every commutative `R`-algebra `B`. -/
theorem universally_isQuotientMap_specAlgebraMap {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (h : ∀ (B : Type u) [CommRing B] [Algebra R B],
      Topology.IsQuotientMap (PrimeSpectrum.comap (algebraMap B (B ⊗[R] S)))) :
    (topologically @Topology.IsQuotientMap).universally (Spec.algebraMap R S) :=
  universally_specAlgebraMap _ fun B _ _ ↦ by
    have hmap : ⇑(Spec.algebraMap B (B ⊗[R] S)) =
        PrimeSpectrum.comap (algebraMap B (B ⊗[R] S)) :=
      funext fun x ↦ by rw [Spec.algebraMap, Spec.map_apply, CommRingCat.hom_ofHom]
    simp only [topologically]
    rw [hmap]
    exact h B

end AlgebraicGeometry
