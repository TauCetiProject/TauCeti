/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Constructors
import TauCeti.Topology.LocalAtTarget

/-!
# Submersive morphisms of schemes

A morphism of schemes is *submersive* when the underlying map of topological spaces is a quotient
map, and *universally submersive* when every base change is submersive. In the language of Mathlib
these are the morphism properties `topologically IsQuotientMap` and
`(topologically IsQuotientMap).universally`. This file proves that being submersive is local on the
target, and that a morphism of affine schemes is universally submersive as soon as its base changes
to affine schemes are submersive. The reduction to affine base changes holds for every property of
morphisms that is local on the target.

## Main results

* `AlgebraicGeometry.isZariskiLocalAtTarget_isQuotientMap`: being submersive is local on the target.
* `AlgebraicGeometry.universally_specAlgebraMap`: for a property local on the target, a morphism of
  affine schemes satisfies it universally if its base changes to affine schemes satisfy it.
* `AlgebraicGeometry.universally_isQuotientMap_specAlgebraMap`: a criterion for `Spec S ⟶ Spec R` to
  be universally submersive.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, §15.7.
-/

public section

open CategoryTheory Limits MorphismProperty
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

/-- **A property local on the target can be tested universally on affine base changes**: if
`Spec (B ⊗[R] S) ⟶ Spec B` has `P` for every commutative `R`-algebra `B`, then `Spec S ⟶ Spec R`
has `P` universally. -/
theorem universally_specAlgebraMap (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (h : ∀ (B : Type u) [CommRing B] [Algebra R B], P (Spec.algebraMap B (B ⊗[R] S))) :
    P.universally (Spec.algebraMap R S) := by
  -- A base change along a morphism from an affine scheme is the spectrum of a tensor product.
  have key {B : CommRingCat.{u}} {X : Scheme.{u}} {g : Spec B ⟶ Spec (CommRingCat.of R)}
      {p : X ⟶ Spec B} {q : X ⟶ Spec (CommRingCat.of S)}
      (sq : IsPullback p q g (Spec.algebraMap R S)) : P p := by
    obtain ⟨φ, rfl⟩ := Spec.map_surjective g
    let := φ.hom.toAlgebra
    have hφ : Spec.map φ = Spec.algebraMap R B := by
      rw [Spec.algebraMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
    rw [hφ] at sq
    rw [← sq.isoPullback_hom_fst, ← pullbackSpecIso_hom_fst',
      MorphismProperty.cancel_left_of_respectsIso P, MorphismProperty.cancel_left_of_respectsIso P]
    exact h B
  -- By definition, `P.universally` asks for `P` on every morphism in a pullback square over the map.
  intro X' Y' i₁ i₂ f' sq
  refine IsZariskiLocalAtTarget.of_openCover (P := P) Y'.affineCover fun i ↦ ?_
  -- The members of `Y'.affineCover` are spectra by definition, so `key` applies.
  exact key ((IsPullback.of_hasPullback f' (Y'.affineCover.f i)).flip.paste_vert sq)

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
