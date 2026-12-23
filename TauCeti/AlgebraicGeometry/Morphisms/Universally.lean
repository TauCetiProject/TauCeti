/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Constructors
public import Mathlib.AlgebraicGeometry.Pullbacks
import TauCeti.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# Testing universal properties of morphisms on affine base changes

A morphism of schemes has a property `P` *universally* when every base change of it has `P`. For a
property `P` that is local on the target and a morphism `Spec S ⟶ Spec R` of affine schemes, it is
enough to test the base changes along morphisms from affine schemes. These are the morphisms
`Spec (B ⊗[R] S) ⟶ Spec B` for the commutative `R`-algebras `B`.

The main example is universal submersiveness, the property
`(topologically IsQuotientMap).universally` of Mathlib.

## Main results

* `AlgebraicGeometry.universally_specAlgebraMap`: if `Spec (B ⊗[R] S) ⟶ Spec B` has `P` for every
  commutative `R`-algebra `B`, then `Spec S ⟶ Spec R` has `P` universally.
* `AlgebraicGeometry.universally_isQuotientMap_specAlgebraMap`: a criterion for `Spec S ⟶ Spec R` to
  be universally submersive.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, §15.7.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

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
  -- By definition, `P.universally` asks for `P` on each morphism in a pullback square over the map.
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
