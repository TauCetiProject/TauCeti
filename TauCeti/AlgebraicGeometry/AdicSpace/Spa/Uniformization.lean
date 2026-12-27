/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
public import TauCeti.RingTheory.Huber.TateGauge.Spectral.Uniformization

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Completion.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.DenseRange
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.SpectralTop
import TauCeti.RingTheory.Huber.OpenIdeal

/-!
# The adic spectrum is unchanged by uniformization

Let `(A, A⁺)` be a Tate Huber pair and `ι : (A, A⁺) → (A^u, A^{u+})` its uniformization
(`TauCeti.Huber.Pair.uniformization`). Pullback along `ι` is a homeomorphism

```text
Spa (A^u, A^{u+}) ≃ₜ Spa (A, A⁺)
```

under which the rational subsets of the two sides correspond. The ring `A` need not be complete.

The map is inducing because `ι` has dense range. It is surjective because `A^u` is the completion
of `A` for its spectral topology: `A` and `SpectralTop A` have the same continuous valuations, and
these extend to the completion.

## Main definitions

* `TauCeti.Huber.Pair.spaUniformizationHomeomorph`: the homeomorphism
  `Spa (A^u, A^{u+}) ≃ₜ Spa (A, A⁺)`.

## Main results

* `TauCeti.Huber.Pair.isHomeomorph_spaComap_uniformizationHom`: pullback along `ι` is a
  homeomorphism.
* `TauCeti.Huber.Pair.spaComap_uniformizationHom_preimage_mem_spaRationalFamily_iff`: a subset of
  `Spa (A, A⁺)` is rational exactly when its preimage in `Spa (A^u, A^{u+})` is.

The preimage of `R(T/s)` is `R(ι(T)/ι(s))` by
`TauCeti.Huber.Pair.Hom.spaComap_preimage_rationalSubset`, and every rational subset of
`Spa (A^u, A^{u+})` is the preimage of a rational subset of `Spa (A, A⁺)` by
`TauCeti.Huber.Pair.Hom.exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 2.8.13.
-/

public section

open Topology UniformSpace TauCeti.ValuationSpectrum

namespace TauCeti.Huber.Pair

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]

/-- Every point of `Spa (A, A⁺)` extends to a point of `Spa (A^u, A^{u+})`. -/
private theorem surjective_spaComap_uniformizationHom (S : Pair A) :
    Function.Surjective S.uniformizationHom.spaComap := by
  have hι : toUniformization A =
      Completion.coeRingHom.comp (toSpectralTop A : A →+* SpectralTop A) :=
    RingHom.ext toUniformization_apply
  intro v
  obtain ⟨w, rfl⟩ := (S.plus.isHomeomorph_spaComap_toSpectralTop).surjective v
  obtain ⟨u, huw⟩ := spaComap_coeRingHom_surjective _ w
  have hw : ValuationSpectrum.comap Completion.coeRingHom u.val = w.val :=
    (spaComap_val _ _ _ _ _ u).symm.trans (congrArg Subtype.val huw)
  have hu : u.val ∈ spa S.uniformization.plus := by
    rw [uniformization_plus, hι, ← Subring.map_map]
    exact u.property
  refine ⟨⟨u.val, hu⟩, Subtype.ext ?_⟩
  rw [Hom.spaComap_val, Hom.toRingHom_uniformizationHom, hι, comap_comp,
    Function.comp_apply, hw]
  exact (spaComap_val _ _ _ _ _ w).symm

/-- **Uniformization does not change the adic spectrum** (Kedlaya–Liu, Definition 2.8.13): for a
Tate Huber pair `(A, A⁺)`, the pullback `Spa (A^u, A^{u+}) → Spa (A, A⁺)` along the uniformization
map is a homeomorphism. -/
theorem isHomeomorph_spaComap_uniformizationHom (S : Pair A) :
    IsHomeomorph S.uniformizationHom.spaComap :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨(S.uniformizationHom.isInducing_spaComap_of_denseRange <| by
      rw [Hom.toRingHom_uniformizationHom]; exact denseRange_toUniformization).isEmbedding,
      surjective_spaComap_uniformizationHom S⟩

/-- The homeomorphism `Spa (A^u, A^{u+}) ≃ₜ Spa (A, A⁺)` given by pullback along the uniformization
map (Kedlaya–Liu, Definition 2.8.13). -/
noncomputable def spaUniformizationHomeomorph (S : Pair A) :
    spa S.uniformization.plus ≃ₜ spa S.plus :=
  S.isHomeomorph_spaComap_uniformizationHom.homeomorph

/-- The homeomorphism `spaUniformizationHomeomorph` is pullback along the uniformization map. -/
@[simp]
theorem coe_spaUniformizationHomeomorph (S : Pair A) :
    ⇑S.spaUniformizationHomeomorph = S.uniformizationHom.spaComap :=
  (rfl)

/-- **Uniformization matches rational subsets** (Kedlaya–Liu, Definition 2.8.13): a subset of
`Spa (A, A⁺)` is rational exactly when its preimage in `Spa (A^u, A^{u+})` is. -/
theorem spaComap_uniformizationHom_preimage_mem_spaRationalFamily_iff (S : Pair A)
    {U : Set (spa S.plus)} :
    S.uniformizationHom.spaComap ⁻¹' U ∈ spaRationalFamily S.uniformization.plus ↔
      U ∈ spaRationalFamily S.plus := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨W, hW, hWU⟩ :=
      S.uniformizationHom.exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange
        (by rw [Hom.toRingHom_uniformizationHom]; exact denseRange_toUniformization) h
    rwa [← S.isHomeomorph_spaComap_uniformizationHom.surjective.preimage_injective hWU]
  · rw [Hom.spaComap_def]
    refine spaComap_preimage_mem_spaRationalFamily _ _ _ _ _ (fun T hT ↦ ?_) h
    -- an open ideal of a Tate ring is the unit ideal, so its image generates the unit ideal
    rw [IsTateRing.eq_top_of_isOpen hT, Ideal.map_top]
    exact isOpen_univ

end TauCeti.Huber.Pair
