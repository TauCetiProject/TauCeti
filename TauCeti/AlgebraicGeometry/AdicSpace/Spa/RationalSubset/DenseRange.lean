/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.PowerDescent

/-!
# Rational subsets descend along dense maps of Huber rings

**A generalization of the rational half of Wedhorn, *Adic Spaces* (arXiv:1910.05934v1),
Proposition 7.48.** Wedhorn states that for an affinoid ring `A` the canonical map
`Spa Â → Spa A` is a homeomorphism which maps rational subsets to rational subsets. This file
proves the **preimage** direction for an arbitrary continuous
ring homomorphism `φ : A → B` with dense image between Huber rings: every rational subset of
`Spa(B, B⁺)` is the preimage under `spaComap φ` of a rational subset of `Spa(A, A⁺)`. Wedhorn's
image statement follows when `spaComap φ` is surjective, by injectivity of preimage.
Neither ring is assumed complete, and the plus rings `A⁺ ⊆ A` and `B⁺ ⊆ B` are arbitrary subrings
with `φ(A⁺) ⊆ B⁺`. Pullback is inducing even when `A` is a commutative ring with an arbitrary
topology. In that case the proof needs only an open set downstairs.

For a monoid homomorphism from `R` into a Huber ring `A` with dense range, every rational subset
of `Spa(A, A⁺)` has defining functions from `R`, with `u ^ n` among the numerators for any
`u` whose image is topologically nilpotent. No topology or addition on `R` is required.
This applies in particular to polynomial subrings of Tate algebras.

## Main results

* `TauCeti.ValuationSpectrum.exists_pow_mem_rationalSubset_image_eq_of_denseRange`: defining
  functions in a dense monoid, with a power of an element whose image is topologically nilpotent
  among the numerators.

* `TauCeti.ValuationSpectrum.exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange`: every
  member of the rational family of `Spa(B, B⁺)` is the preimage under `spaComap φ` of a member of
  the rational family of `Spa(A, A⁺)`.
* `TauCeti.ValuationSpectrum.mem_spaRationalFamily_of_preimage_of_denseRange`: if `spaComap φ`
  is also surjective, a subset with rational preimage is rational.
* `TauCeti.Huber.Pair.Hom.mem_spaRationalFamily_of_preimage_of_denseRange`: the same criterion
  for a morphism of Huber pairs with dense image and surjective pullback.
* `TauCeti.ValuationSpectrum.isInducing_spaComap_of_denseRange`: `spaComap φ` is inducing
  for any topology on the source ring.
* `TauCeti.Huber.Pair.Hom.exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange` and
  `TauCeti.Huber.Pair.Hom.isInducing_spaComap_of_denseRange`: the same two results for a morphism
  of Huber pairs whose underlying ring homomorphism has dense range.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Proposition 7.48, proved
  there by reference to R. Huber, *Continuous valuations*, Math. Z. 212 (1993), Proposition 3.9.
* [C. Birkbeck, *AINTLIB*](https://github.com/CBirkbeck/AINTLIB), branch `dev/adic-spaces`,
  commit `37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c`, Apache-2.0,
  `projects/AdicSpaces/Adic spaces/`.

## Provenance

**Adapted from AINTLIB, not ported** (C. Birkbeck; `github.com/CBirkbeck/AINTLIB`, Apache-2.0,
branch `dev/adic-spaces`, commit `37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c`,
`projects/AdicSpaces/Adic spaces/`). AINTLIB proves the corresponding descent only for the
canonical map from a complete Tate ring to a completed rational localisation of it, as part of its
Wedhorn 8.2(2) comparison. The correspondence is:

* `SpaRationalSubsetCorrespondence.lean`, `exists_downstairs_rationalDatum` — AINTLIB's form of
  `exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange`;
* `SpaParameterPerturbation.lean`, `exists_uniform_spanning_bound` and
  `indexedRationalSet_perturb_eq` — its padding and perturbation steps, which correspond to
  `TauCeti.Huber.exists_finset_subset_isOpen_span` in `RingTheory/Huber/OpenIdeal` and
  `exists_subset_rationalSubset_image_eq_of_denseRange` in `RationalSubset/Perturbation`;
* `SpaRationalOpenHomeomorph.lean`, `exists_A_level_open_presentation` and
  `spaPresheafValueEquivRationalOpen_isOpenMap` — its open-presentation and open-map steps.

For rational descent the rings are Huber and neither needs to be complete. The map is any
continuous ring homomorphism with dense range rather than the canonical map to a completed
rational localisation; the plus rings are arbitrary subrings where AINTLIB requires rings of
integral elements; numerator ideals are only open where AINTLIB asks for the unit ideal; the
descended numerators are enlarged by a finite set generating an open ideal of `A` where AINTLIB
pads by a power of a topologically nilpotent unit; and the perturbation step is TauCeti's
Huber-ring form of Proposition 7.34. No code is copied.
-/

public section

namespace TauCeti.ValuationSpectrum

open Topology TauCeti.Huber

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]

section DenseMonoid

variable {R : Type*} [Monoid R] {F : Type*} [FunLike F R A] [MonoidHomClass F R A]

open scoped Classical in
/-- For a dense monoid map to a Huber ring, any rational presentation with open numerator ideal
has an equivalent presentation using images of monoid elements. The numerators can include a
power of any prescribed element whose image is topologically nilpotent. -/
theorem exists_pow_mem_rationalSubset_image_eq_of_denseRange [IsHuberRing A]
    (φ : F) (hφ : DenseRange φ) {u : R}
    (hnu : IsTopologicallyNilpotent (φ u)) (Aplus : Subring A)
    (T : Finset A) (hT : IsOpen (Ideal.span (T : Set A) : Set A)) (s : A) :
    ∃ (n : ℕ) (G : Finset R) (p : R), u ^ n ∈ G ∧
      rationalSubset Aplus (G.image φ) (φ p) = rationalSubset Aplus T s := by
  classical
  obtain ⟨n, G, p, hG, heq⟩ :=
    exists_subset_rationalSubset_image_eq_of_denseRange hφ (fun n : ℕ ↦ {u ^ n}) (by
      intro V hV
      obtain ⟨n, hn⟩ := hnu.exists_pow_mem_of_mem_nhds hV
      exact ⟨n, by simpa using hn⟩) Aplus T hT s
  exact ⟨n, G, p, Finset.singleton_subset_iff.mp hG, heq⟩

end DenseMonoid

/-- **Rational subsets descend along a dense map (a generalization of the rational half of
Wedhorn Proposition 7.48).** If `φ : A → B` is a continuous homomorphism of Huber rings with dense
image, every member `R(T/s)` of the rational family of `Spa(B, B⁺)` is the preimage under
`spaComap φ` of a member `R(T'/s')` of the rational family of `Spa(A, A⁺)`; that is,
`R(T/s) = R(φ(T')/φ(s'))` with `T' · A` open.

As the rational family is a basis of `Spa(B, B⁺)`, this makes `spaComap φ` inducing
(`isInducing_spaComap_of_denseRange`). -/
theorem exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange [IsHuberRing A]
    [IsHuberRing B] {φ : A →+* B} (hφc : Continuous φ) (hφ : DenseRange φ) (Aplus : Subring A)
    (Bplus : Subring B) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) {U : Set (spa Bplus)}
    (hU : U ∈ spaRationalFamily Bplus) :
    ∃ W ∈ spaRationalFamily Aplus, spaComap φ hφc Aplus Bplus hplus ⁻¹' W = U := by
  refine exists_mem_spaRationalFamily_spaComap_preimage_eq_of_dense_powerRoots
    hφc ?_ Aplus Bplus hplus hU
  refine Dense.mono ?_ hφ
  exact fun x hx ↦ ⟨1, Nat.one_pos, by simpa using hx⟩

/-- For a continuous homomorphism of Huber rings with dense image and surjective pullback on
adic spectra, a subset with rational preimage is rational. -/
theorem mem_spaRationalFamily_of_preimage_of_denseRange [IsHuberRing A] [IsHuberRing B]
    {φ : A →+* B} (hφc : Continuous φ) (hφ : DenseRange φ) (Aplus : Subring A)
    (Bplus : Subring B) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus)
    (hsurj : Function.Surjective (spaComap φ hφc Aplus Bplus hplus)) {U : Set (spa Aplus)}
    (hU : spaComap φ hφc Aplus Bplus hplus ⁻¹' U ∈ spaRationalFamily Bplus) :
    U ∈ spaRationalFamily Aplus := by
  obtain ⟨W, hW, hWU⟩ :=
    exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange hφc hφ Aplus Bplus hplus hU
  rwa [← hsurj.preimage_injective hWU]

omit [IsTopologicalRing A] in
/-- **Pullback on adic spectra along a continuous ring map with dense image and Huber target
is inducing.** The source can have any topology, and `A⁺`, `B⁺` are arbitrary subrings with
`φ(A⁺) ⊆ B⁺`. For the completion `A → Â` this is the inducing part of Wedhorn Proposition 7.48.

Since `spa Bplus` is T0, `Topology.IsInducing.isEmbedding` upgrades this to an embedding. Unlike
`isEmbedding_spaComap`, this assumes no embedding of the full valuation spectra along `comap φ`. -/
theorem isInducing_spaComap_of_denseRange [IsHuberRing B] {φ : A →+* B}
    (hφc : Continuous φ) (hφ : DenseRange φ) (Aplus : Subring A) (Bplus : Subring B)
    (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) : IsInducing (spaComap φ hφc Aplus Bplus hplus) := by
  refine isInducing_spaComap_of_dense_powerRoots hφc ?_ Aplus Bplus hplus
  refine Dense.mono ?_ hφ
  exact fun x hx ↦ ⟨1, Nat.one_pos, by simpa using hx⟩

end TauCeti.ValuationSpectrum

namespace TauCeti.Huber.Pair.Hom

open Topology TauCeti.ValuationSpectrum

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] {S : Pair A} {T : Pair B}

/-- **Rational subsets descend along a morphism of Huber pairs with dense image.** Every member of
the rational family of `Spa(T)` is the preimage under `f.spaComap` of a member of the rational
family of `Spa(S)`. -/
theorem exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange (f : Hom S T)
    (hf : DenseRange f.toRingHom) {U : Set (spa T.plus)} (hU : U ∈ spaRationalFamily T.plus) :
    ∃ W ∈ spaRationalFamily S.plus, f.spaComap ⁻¹' W = U := by
  rw [spaComap_def]
  exact ValuationSpectrum.exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange
    f.continuous_toRingHom hf S.plus T.plus f.map_mem_plus hU

/-- For a morphism of Huber pairs with dense image and surjective pullback on adic spectra,
a subset with rational preimage is rational. -/
theorem mem_spaRationalFamily_of_preimage_of_denseRange (f : Hom S T)
    (hf : DenseRange f.toRingHom) (hsurj : Function.Surjective f.spaComap)
    {U : Set (spa S.plus)} (hU : f.spaComap ⁻¹' U ∈ spaRationalFamily T.plus) :
    U ∈ spaRationalFamily S.plus := by
  rw [spaComap_def] at hsurj hU
  exact ValuationSpectrum.mem_spaRationalFamily_of_preimage_of_denseRange f.continuous_toRingHom hf
    S.plus T.plus f.map_mem_plus hsurj hU

/-- **The map of adic spectra induced by a morphism of Huber pairs with dense image is inducing.**
For the completion morphism this is the inducing part of Wedhorn Proposition 7.48. -/
theorem isInducing_spaComap_of_denseRange (f : Hom S T) (hf : DenseRange f.toRingHom) :
    IsInducing f.spaComap := by
  rw [spaComap_def]
  exact ValuationSpectrum.isInducing_spaComap_of_denseRange f.continuous_toRingHom hf S.plus
    T.plus f.map_mem_plus

end TauCeti.Huber.Pair.Hom

end
