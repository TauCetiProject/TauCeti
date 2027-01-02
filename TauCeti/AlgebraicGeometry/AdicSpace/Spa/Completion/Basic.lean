/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Valued
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Comap
public import Mathlib.Topology.Algebra.UniformRing
import TauCeti.RingTheory.Valuation.Continuous.Valued
import TauCeti.Topology.Algebra.Ring.Basic

/-!
# Continuous valuations extend along dense inducing homomorphisms and to the completion

Let `A` be a commutative topological ring with a compatible uniform structure, and let `ι : A → Â`
be its Hausdorff completion. Every continuous point of `Spv A` is the pullback along `ι` of a
continuous point of `Spv Â`, and consequently pullback along `ι` maps `Spa (Â, Â⁺)` onto
`Spa (A, A⁺)`, where `Â⁺` is the closure of `ι(A⁺)`.

This is the surjectivity half of Wedhorn's Proposition 7.48, for an arbitrary subring `A⁺` of an
arbitrary commutative topological ring `A` with a compatible uniform structure: no Huber,
Hausdorff or completeness hypothesis is needed, and `A⁺` need not be a ring of integral elements.
For an affinoid ring, `closure (ι A⁺)` is Wedhorn's `Â⁺` (Lemma 7.47). Together with the
corresponding statement for rational subsets, this surjectivity feeds the identification of the
adic spectrum of a completed rational localisation with the rational subset it comes from; that
identification is a homeomorphism only once the map is also shown to be inducing and injective,
the latter through the T0 separation of the adic spectrum.

Both statements hold more generally for a dense inducing homomorphism `φ : A → B` into a commutative
topological ring `B`, where `B⁺` is any subring with `φ(A⁺) ⊆ B⁺ ⊆ closure (φ(A⁺))`.

## Main results

* `TauCeti.ValuationSpectrum.exists_isContinuous_comap_eq_of_isDenseInducing` : a continuous point
  of `Spv A` is the pullback of a continuous point of `Spv B` along a dense inducing ring
  homomorphism `A → B`.
* `TauCeti.ValuationSpectrum.spaComap_surjective_of_isDenseInducing` : pullback along such a
  homomorphism maps `Spa (B, B⁺)` onto `Spa (A, A⁺)` if `B⁺` contains the image of `A⁺` and lies
  in its closure.
* `TauCeti.ValuationSpectrum.exists_isContinuous_comap_coeRingHom_eq` : a continuous point of
  `Spv A` is the pullback of a continuous point of `Spv Â`.
* `TauCeti.ValuationSpectrum.spaComap_coeRingHom_surjective` : pullback along `A → Â` maps
  `Spa (Â, closure (ι A⁺))` onto `Spa (A, A⁺)`.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Lemma 7.47 and
  Proposition 7.48.
* R. Huber, *Continuous valuations*, Math. Z. 212 (1993), 445–477, Proposition 3.9, which Wedhorn
  cites for Proposition 7.48.

## Provenance

AINTLIB (`github.com/CBirkbeck/AINTLIB`, Apache-2.0), branch `dev/adic-spaces` at commit
`37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c`, file
`projects/AdicSpaces/Adic spaces/SpaRationalOpenComparison.lean`, was consulted: its `scResHom`,
`scResHom_val`, `scResHom_continuous`, `comap_coeRingHom_extensionHom_ofValuation_eq` and
`spa_completion_of_spa_localization` extend a point along the completion of a rational
localisation through the completed residue field. Nothing was copied. Here the ring is an
arbitrary commutative uniform topological ring rather than a rational localisation, continuity is
the attained-value predicate of `Valuation.IsContinuous`, and the plus ring of the completion is
the closure of the image of `A⁺`.
-/

public section

namespace TauCeti.ValuationSpectrum

open UniformSpace

section DenseInducing

variable {A B : Type*} [CommRing A] [TopologicalSpace A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] {φ : A →+* B}

/-- **Continuous valuations extend along dense inducing ring homomorphisms.** If the topology of
`A` is induced from `B` and the image of `A` is dense, every continuous point of `Spv A` is the
pullback of a continuous point of `Spv B`. -/
theorem exists_isContinuous_comap_eq_of_isDenseInducing (hφ : IsDenseInducing φ) {v : Spv A}
    (hv : v.IsContinuous) : ∃ w : Spv B, w.IsContinuous ∧ comap φ w = v := by
  -- `A → κ(v)^` is continuous, so it extends to `B`; the valuation of `κ(v)^` pulls back along
  -- the extension to a continuous point of `Spv B` lying over `v`
  have : IsTopologicalRing A := hφ.isInducing.isTopologicalRing
  let := IsTopologicalAddGroup.rightUniformSpace A
  let := IsTopologicalAddGroup.rightUniformSpace B
  have : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  have hu : IsUniformInducing φ := AddMonoidHom.isUniformInducing_of_isInducing hφ.isInducing
  have hc : UniformContinuous (residueFieldCompletionMap v) :=
    uniformContinuous_addMonoidHom_of_continuous (continuous_residueFieldCompletionMap hv)
  let F : B →+* (residueFieldValuation v).Completion :=
    IsDenseInducing.extendRingHom hu hφ.dense hc
  have hF : F.comp φ = residueFieldCompletionMap v :=
    RingHom.ext ((hu.isDenseInducing hφ.dense).extend_eq hc.continuous)
  refine ⟨ofValuation (Valued.v.comap F), ?_, ?_⟩
  · rw [isContinuous_ofValuation_iff]
    exact Valued.isContinuous_v.comap
      (uniformContinuous_uniformly_extend hu hφ.dense hc).continuous
  · rw [comap_ofValuation, ← Valuation.comap_comp, hF, valued_comap_residueFieldCompletionMap,
      ofValuation_valuation]

/-- **Pullback of adic spectra along a dense inducing ring homomorphism is surjective**, if the
subring `B⁺` of the target contains the image of the subring `A⁺` of the source and lies in the
closure of that image. -/
theorem spaComap_surjective_of_isDenseInducing (hφ : IsDenseInducing φ) (Aplus : Subring A)
    (Bplus : Subring B) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus)
    (hBplus : Bplus ≤ (Aplus.map φ).topologicalClosure) :
    Function.Surjective (spaComap φ hφ.continuous Aplus Bplus hplus) := by
  rintro ⟨v, hv⟩
  obtain ⟨w, hw, rfl⟩ :=
    exists_isContinuous_comap_eq_of_isDenseInducing hφ ((mem_spa_iff Aplus v).mp hv).1
  refine ⟨⟨w, spa_antitone hBplus ?_⟩, Subtype.ext (spaComap_val ..)⟩
  -- `spa` ignores the closure, and `w` lies over the image of `A⁺` as its pullback lies over `A⁺`
  rwa [spa_topologicalClosure, mem_spa_map_iff hφ.continuous Aplus hw]

end DenseInducing

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]

/-- **Continuous valuations extend to the completion.** Every continuous point of `Spv A` is the
pullback along `A → Â` of a continuous point of `Spv Â`, where `Â` is the Hausdorff completion
`UniformSpace.Completion A`. -/
theorem exists_isContinuous_comap_coeRingHom_eq {v : Spv A} (hv : v.IsContinuous) :
    ∃ w : Spv (Completion A), w.IsContinuous ∧
      comap (Completion.coeRingHom : A →+* Completion A) w = v :=
  exists_isContinuous_comap_eq_of_isDenseInducing Completion.isDenseInducing_coe hv

/-- **The surjectivity half of Wedhorn Proposition 7.48, for any subring `A⁺`.** Pullback along
`A → Â` maps `Spa (Â, Â⁺)` onto `Spa (A, A⁺)`, where `Â⁺` is the closure of the image of `A⁺`.
This is the adic-spectrum form of `exists_isContinuous_comap_coeRingHom_eq`. -/
theorem spaComap_coeRingHom_surjective (Aplus : Subring A) : Function.Surjective
    (spaComap (Completion.coeRingHom : A →+* Completion A) Completion.continuous_coeRingHom Aplus
      (Aplus.map Completion.coeRingHom).topologicalClosure
      fun a ha ↦ Subring.le_topologicalClosure _ ⟨a, ha, rfl⟩) :=
  spaComap_surjective_of_isDenseInducing Completion.isDenseInducing_coe Aplus _ _ le_rfl

end TauCeti.ValuationSpectrum
