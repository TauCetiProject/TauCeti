/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.MorphismSpectral
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.DenseRange
public import TauCeti.RingTheory.Huber.Pair.Henselization
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Completion.Homeomorph
import TauCeti.RingTheory.Huber.AdicHom.Basic
import TauCeti.RingTheory.Huber.Henselian.Completion

/-!
# The adic spectrum is unchanged by henselization

Let `(A, A⁺)` be a Huber pair, `P` a pair of definition of `A` and
`ι : (A, A⁺) → (A, A⁺)ʰ = (Aʰ, (A⁺)ʰ)` the henselization of the Huber pair
(`TauCeti.Huber.Pair.henselization`). Pullback along `ι` is a homeomorphism

```text
Spa (Aʰ, (A⁺)ʰ) ≃ₜ Spa (A, A⁺),
```

and it identifies the rational subsets of the two sides. This is the henselian counterpart of
Wedhorn's Proposition 7.48 for the completion
(`TauCeti.ValuationSpectrum.spaCompletionHomeomorph`); like the completion, the henselization is
invisible to the adic spectrum. It is the input for computing the adic spectrum of Huber's
henselization along a rational subset, `Spa G_A(U) ≃ₜ U`.

Pullback along `ι` is inducing because `ι` has dense range
(`TauCeti.Huber.PairOfDefinition.Henselization.isDenseInducing_algebraMap`). It is surjective
because the completion map of `(A, A⁺)` factors through `ι`: the completion `(Â, Â⁺)` is complete,
hence henselian, so the universal property of `(A, A⁺)ʰ` provides a morphism
`(A, A⁺)ʰ → (Â, Â⁺)` through which the completion map factors, and pullback along the completion
map is already surjective (Wedhorn, Proposition 7.48). Preimages of rational subsets are rational
because `ι` is adic; images of rational subsets are rational because `ι` has dense range.

## Main definitions

* `TauCeti.Huber.Pair.spaHenselizationHomeomorph S P`: the homeomorphism
  `Spa (Aʰ, (A⁺)ʰ) ≃ₜ Spa (A, A⁺)`, pullback along the canonical morphism.

## Main results

* `TauCeti.Huber.Pair.isEmbedding_spaComap_henselizationHom` and
  `TauCeti.Huber.Pair.spaComap_henselizationHom_surjective`: pullback along `ι` is an embedding
  and is surjective.
* `TauCeti.Huber.Pair.coe_spaHenselizationHomeomorph`: the homeomorphism is pullback along `ι`.
* `TauCeti.Huber.Pair.spaHenselizationHomeomorph_preimage_mem_spaRationalFamily_iff` and
  `TauCeti.Huber.Pair.spaHenselizationHomeomorph_image_mem_spaRationalFamily`: the homeomorphism
  matches rational subsets.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §3.1, Lemma 3.1.3.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Proposition 7.48.
-/

public section

namespace TauCeti.Huber.Pair

open Topology ValuationSpectrum UniformSpace

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  (S : Pair A) (P : PairOfDefinition A)

/-- The canonical morphism `(A, A⁺) → (A, A⁺)ʰ` has dense range. -/
private theorem denseRange_henselizationHom : DenseRange (S.henselizationHom P).toRingHom := by
  rw [Hom.toRingHom_henselizationHom]
  exact (PairOfDefinition.Henselization.isDenseInducing_algebraMap P).dense

/-- **Pullback along `(A, A⁺) → (A, A⁺)ʰ` is an embedding of adic spectra**, since the canonical
map `A → Aʰ` has dense range. -/
theorem isEmbedding_spaComap_henselizationHom :
    IsEmbedding (S.henselizationHom P).spaComap :=
  ((S.henselizationHom P).isInducing_spaComap_of_denseRange
    (S.denseRange_henselizationHom P)).isEmbedding

/-- **Pullback along `(A, A⁺) → (A, A⁺)ʰ` is surjective on adic spectra.** The completion map of
`(A, A⁺)` factors through the henselization, since its target is complete and hence henselian, and
pullback along the completion map is surjective. -/
theorem spaComap_henselizationHom_surjective :
    Function.Surjective (S.henselizationHom P).spaComap := by
  -- `A` carries the uniform structure of its additive group, so that it has a completion.
  let _ : UniformSpace A := IsTopologicalAddGroup.rightUniformSpace A
  have : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  intro v
  obtain ⟨u, rfl⟩ := (spaCompletionHomeomorph S.plus).surjective v
  -- `u`, viewed as a point of the completed pair, pulls back along the lift `(A, A⁺)ʰ → (Â, Â⁺)`.
  let u' : spa S.completion.plus := ⟨u.val, by rw [completion_plus]; exact u.property⟩
  refine ⟨(S.completionHom.henselizationLift P).spaComap u', Subtype.ext ?_⟩
  rw [← Function.comp_apply (f := (S.henselizationHom P).spaComap), ← Hom.spaComap_comp,
    Hom.henselizationLift_comp_henselizationHom, Hom.spaComap_val, spaCompletionHomeomorph_apply,
    spaComap_val, Hom.toRingHom_completionHom]

/-- **The adic spectrum is unchanged by henselization.** Pullback along the canonical morphism
`(A, A⁺) → (A, A⁺)ʰ` is a homeomorphism `Spa (Aʰ, (A⁺)ʰ) ≃ₜ Spa (A, A⁺)`. -/
noncomputable def spaHenselizationHomeomorph : spa (S.henselization P).plus ≃ₜ spa S.plus :=
  (S.isEmbedding_spaComap_henselizationHom P).toHomeomorphOfSurjective
    (S.spaComap_henselizationHom_surjective P)

/-- The homeomorphism `Spa (Aʰ, (A⁺)ʰ) ≃ₜ Spa (A, A⁺)` is pullback along the canonical morphism
`(A, A⁺) → (A, A⁺)ʰ`. -/
@[simp]
theorem coe_spaHenselizationHomeomorph :
    ⇑(S.spaHenselizationHomeomorph P) = (S.henselizationHom P).spaComap :=
  funext fun v ↦ IsEmbedding.toHomeomorphOfSurjective_apply _ _ v

/-! ### Rational subsets -/

/-- **Rational subsets pull back to rational subsets under henselization.** The preimage of a
rational subset of `Spa (A, A⁺)` in `Spa (Aʰ, (A⁺)ʰ)` is rational, since `A → Aʰ` is adic. -/
theorem spaHenselizationHomeomorph_preimage_mem_spaRationalFamily {U : Set (spa S.plus)}
    (hU : U ∈ spaRationalFamily S.plus) :
    S.spaHenselizationHomeomorph P ⁻¹' U ∈ spaRationalFamily (S.henselization P).plus := by
  rw [coe_spaHenselizationHomeomorph]
  refine (S.henselizationHom P).spaComap_preimage_mem_spaRationalFamily (fun _ hJ ↦ ?_) hU
  rw [Hom.toRingHom_henselizationHom]
  exact (PairOfDefinition.Henselization.isAdicHom_algebraMap P).isOpen_map hJ

/-- **Rational subsets push forward to rational subsets under henselization.** The image in
`Spa (A, A⁺)` of a rational subset of `Spa (Aʰ, (A⁺)ʰ)` is rational, since `A → Aʰ` has dense
range. -/
theorem spaHenselizationHomeomorph_image_mem_spaRationalFamily
    {V : Set (spa (S.henselization P).plus)}
    (hV : V ∈ spaRationalFamily (S.henselization P).plus) :
    S.spaHenselizationHomeomorph P '' V ∈ spaRationalFamily S.plus := by
  obtain ⟨W, hW, rfl⟩ :=
    (S.henselizationHom P).exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange
      (S.denseRange_henselizationHom P) hV
  rwa [← coe_spaHenselizationHomeomorph,
    Set.image_preimage_eq _ (S.spaHenselizationHomeomorph P).surjective]

/-- **The homeomorphism `Spa (Aʰ, (A⁺)ʰ) ≃ₜ Spa (A, A⁺)` matches rational subsets**: a subset of
`Spa (A, A⁺)` is rational exactly when its preimage in `Spa (Aʰ, (A⁺)ʰ)` is. -/
theorem spaHenselizationHomeomorph_preimage_mem_spaRationalFamily_iff {U : Set (spa S.plus)} :
    S.spaHenselizationHomeomorph P ⁻¹' U ∈ spaRationalFamily (S.henselization P).plus ↔
      U ∈ spaRationalFamily S.plus := by
  refine ⟨fun h ↦ ?_, S.spaHenselizationHomeomorph_preimage_mem_spaRationalFamily P⟩
  have hU := S.spaHenselizationHomeomorph_image_mem_spaRationalFamily P h
  rwa [Set.image_preimage_eq _ (S.spaHenselizationHomeomorph P).surjective] at hU

end TauCeti.Huber.Pair

end
