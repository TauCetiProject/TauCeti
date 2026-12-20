/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Scheme.Connected.Basic

/-!
# Prestable families and the structure sheaf

A prestable family `f : X ⟶ S` is proper, at worst nodal of relative dimension one and has
geometrically connected fibres (`TauCeti.AlgebraicGeometry.PrestableFamily`). Its fibres are
geometrically reduced, as every nodal curve is, so over a locally Noetherian base the structure
sheaf satisfies `f_* 𝒪_X = 𝒪_S`
(`Scheme.Hom.isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected`).

Conversely, a proper nodal relative curve `f` with `𝒪_{S'} = f'_* 𝒪_{X'}` for its base change
`f' : X' ⟶ S'` along every morphism `S' ⟶ S` from a locally Noetherian scheme is prestable. The
base change along a field-valued point `Spec K ⟶ S` has global functions `K`, a local ring, so it
is connected (`AlgebraicGeometry.Scheme.connectedSpace_of_isLocalRing_Γ`). Both directions together
characterize prestable families among proper nodal relative curves through the structure sheaf.

## Main results

* `TauCeti.AlgebraicGeometry.PrestableFamily.geometricallyReduced`: a prestable family has
  geometrically reduced fibres, so that
  `Scheme.Hom.isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected`
  applies to it.
* `TauCeti.AlgebraicGeometry.prestableFamily_iff_forall_isIso_app_pullback_snd`: a proper nodal
  relative curve is prestable exactly when `𝒪_{S'} ⟶ f'_* 𝒪_{X'}` is an isomorphism for its base
  change `f'` along every morphism from a locally Noetherian scheme.

## References

* [The Stacks Project, Section 109.20, Prestable curves](https://stacks.math.columbia.edu/tag/0E6S)
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}}

/-- A prestable family has geometrically reduced fibres, as every nodal relative curve does. With
`Scheme.Hom.isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected`
this gives `f_* 𝒪_X = 𝒪_S` for a prestable family over a locally Noetherian base. -/
instance PrestableFamily.geometricallyReduced (f : X ⟶ S) [PrestableFamily f] :
    GeometricallyReduced f := by
  exact PrestableFamily.atWorstNodalOfRelativeDimensionOne.geometricallyReduced

/-- **The structure-sheaf characterization of prestable families.** A proper morphism
`f : X ⟶ S` that is at worst nodal of relative dimension one is a prestable family exactly when,
for its base change `f' : X ×_S S' ⟶ S'` along every morphism `g : S' ⟶ S` from a locally
Noetherian scheme, `𝒪_{S'} ⟶ f'_* 𝒪_{X ×_S S'}` is an isomorphism. -/
theorem prestableFamily_iff_forall_isIso_app_pullback_snd (f : X ⟶ S) [IsProper f]
    (hf : AtWorstNodalOfRelativeDimensionOne f) :
    PrestableFamily f ↔ ∀ ⦃S' : Scheme.{u}⦄ [IsLocallyNoetherian S'] (g : S' ⟶ S)
      (V : S'.Opens), IsIso ((pullback.snd f g).app V) := by
  refine ⟨fun _ S' _ g V ↦
    (pullback.snd f g).isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected V,
    fun H ↦ ?_⟩
  refine { toGeometricallyConnected := ⟨?_⟩, atWorstNodalOfRelativeDimensionOne := hf }
  rw [geometrically_iff_of_isClosedUnderIsomorphisms]
  intro K _ y
  -- The global functions on the fibre over `y` are `K`, a local ring.
  have : IsIso (pullback.snd f y).appTop := H y ⊤
  let e : CommRingCat.of K ≅ Γ(pullback f y, ⊤) :=
    (Scheme.ΓSpecIso (.of K)).symm ≪≫ asIso (pullback.snd f y).appTop
  have : Nontrivial Γ(pullback f y, ⊤) := e.commRingCatIsoToRingEquiv.symm.surjective.nontrivial
  have : IsLocalRing Γ(pullback f y, ⊤) :=
    .of_surjective' e.commRingCatIsoToRingEquiv.toRingHom
      e.commRingCatIsoToRingEquiv.surjective
  exact Scheme.connectedSpace_of_isLocalRing_Γ _

end TauCeti.AlgebraicGeometry
