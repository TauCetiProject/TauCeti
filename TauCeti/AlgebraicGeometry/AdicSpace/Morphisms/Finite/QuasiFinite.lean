/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.FiniteFibre

/-!
# Finite morphisms of adic spaces are quasi-finite

A finite morphism of adic spaces is quasi-finite (`TauCeti.AdicSpace.IsFinite.quasiFinite`), with
no analyticity or noetherian hypothesis. In particular its fibres are finite.

The proof is local on the target. Over a neighbourhood supplied by the definition, the morphism is
the map of adic spectra of a finite morphism of Huber pairs
(`TauCeti.AdicSpace.IsFinite.exists_spaComap_chart`), whose fibres are finite and discrete
(`TauCeti.Huber.Pair.Hom.IsFinite.isDiscrete_preimage_spaComap_singleton`).

## Main results

* `TauCeti.AdicSpace.IsFinite.quasiFinite`: finite morphisms of adic spaces are quasi-finite.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), (1.4.4) and Definition 1.5.1.
-/

public section

open CategoryTheory TopologicalSpace Topology

namespace TauCeti

open Huber

universe u

namespace AdicSpace

open PreAdicSpace

variable {X Y : AdicSpace.{u}}

/-- The fibres of a finite morphism are discrete: over a neighbourhood supplied by the definition,
they are fibres of the map of adic spectra induced by a finite morphism of Huber pairs. -/
private theorem IsFinite.isDiscrete_preimage_singleton {f : X ⟶ Y} (hf : IsFinite f) (y : Y.obj) :
    IsDiscrete (f.hom.base ⁻¹' {y}) := by
  obtain ⟨V, hy, A, _, _, _, _, S, B, _, _, _, _, T, φ, e, e', hφ, -, hsq⟩ :=
    hf.exists_spaComap_chart y
  -- the fibre is the image of a fibre of `φ.spaComap`
  have hd := ((hφ.isDiscrete_preimage_spaComap_singleton (e'.symm ⟨y, hy⟩)).preimage
    e.continuous.continuousOn e.injective).image
      ((Opens.map f.hom.base).obj V).isOpenEmbedding.isInducing
  refine hd.mono fun x hx ↦ ?_
  have hxV : f.hom.base x ∈ V := (Set.mem_singleton_iff.mp hx).symm ▸ hy
  have hy' : e' (φ.spaComap (e ⟨x, hxV⟩)) = (⟨y, hy⟩ : V) :=
    Subtype.ext ((hsq _).trans (Set.mem_singleton_iff.mp hx))
  exact ⟨⟨x, hxV⟩, e'.injective (hy'.trans (e'.apply_symm_apply _).symm), rfl⟩

/-- **Finite morphisms of adic spaces are quasi-finite.** -/
theorem IsFinite.quasiFinite {f : X ⟶ Y} (hf : IsFinite f) : QuasiFinite f :=
  (quasiFinite_iff f).mpr ⟨(locallyQuasiFinite_iff f).mpr
    ⟨hf.locallyOfFiniteType.locallyOfWeaklyFiniteType, hf.isDiscrete_preimage_singleton⟩,
      hf.quasiCompact⟩

end AdicSpace

end TauCeti
