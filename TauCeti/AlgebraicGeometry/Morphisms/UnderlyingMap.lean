/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import TauCeti.Topology.LocalAtTarget

/-!
# Properties of the underlying maps of morphisms of schemes

A morphism `∐ᵢ Yᵢ ⟶ X` out of a nonempty coproduct of schemes is surjective when each component
`Yᵢ ⟶ X` is (`AlgebraicGeometry.surjective_sigmaDesc`). This follows from Mathlib's
`AlgebraicGeometry.Surjective.sigmaDesc_of_union_range_eq_univ`, stated as an instance; it applies,
for example, to the fold map `∐_{i : ι} U ⟶ U` for nonempty `ι`.

The inclusion of opens `V ≤ U` is dominant exactly when `V` is dense in `U`, that is, when `U` lies
in the closure of `V` (`AlgebraicGeometry.Opens.isDominant_homOfLE_iff`). This refines Mathlib's
`AlgebraicGeometry.Opens.isDominant_homOfLE`, which asks `V` to be dense in the whole scheme.

A morphism of schemes is *submersive* when the underlying map of topological spaces is a quotient
map. In the language of Mathlib this is the morphism property `topologically IsQuotientMap`. It is
local on the target (`AlgebraicGeometry.isZariskiLocalAtTarget_isQuotientMap`).

It is *universally submersive* when every base change of it is submersive. For a property that is
local on the target and a morphism `Spec S ⟶ Spec R` of affine schemes, it is enough to test the
base changes `Spec (B ⊗[R] S) ⟶ Spec B` for the commutative `R`-algebras `B`
(`AlgebraicGeometry.universally_specAlgebraMap`); for submersiveness this is
`AlgebraicGeometry.universally_isQuotientMap_specAlgebraMap`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, §15.7.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe v u

namespace AlgebraicGeometry

/-- A morphism `∐ᵢ Yᵢ ⟶ X` out of a nonempty coproduct is surjective if each of its components
`Yᵢ ⟶ X` is. -/
instance surjective_sigmaDesc {X : Scheme.{u}} {ι : Type v} [Small.{u} ι] [Nonempty ι]
    {Y : ι → Scheme.{u}} {f : ∀ i, Y i ⟶ X} [∀ i, Surjective (f i)] :
    Surjective (Sigma.desc f) :=
  Surjective.sigmaDesc_of_union_range_eq_univ <| by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨i, (f i).surjective x⟩

/-- The inclusion of opens `V ≤ U` is dominant exactly when `U` lies in the closure of `V`. -/
@[simp]
theorem Opens.isDominant_homOfLE_iff {X : Scheme.{u}} {U V : X.Opens} (hVU : V ≤ U) :
    IsDominant (X.homOfLE hVU) ↔ (U : Set X) ⊆ closure V := by
  -- `homOfLE` sends each point of `V` to the same point of `X`, now viewed in `U`
  have hval (x : V) : (X.homOfLE hVU x).val = x.val := Scheme.homOfLE_apply hVU x
  -- so the underlying map is the inclusion of `V` into `U` as subsets of `X`
  have e : ⇑(X.homOfLE hVU).base = Set.inclusion (SetLike.coe_subset_coe.mpr hVU) :=
    funext fun x ↦ Subtype.ext (hval x)
  rw [isDominant_iff, e]
  exact denseRange_inclusion_iff _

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
