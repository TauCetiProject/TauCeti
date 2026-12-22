/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Prestable
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced

/-!
# Prestable families and the structure sheaf

A prestable family `f : X ⟶ S` is proper, at worst nodal of relative dimension one and has
geometrically connected fibres (`TauCeti.AlgebraicGeometry.PrestableFamily`). Its fibres are
geometrically reduced, as every nodal curve is
(`TauCeti.AlgebraicGeometry.PrestableFamily.geometricallyReduced`), so over a locally Noetherian
base the structure sheaf satisfies `f_* 𝒪_X = 𝒪_S`
(`Scheme.Hom.isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected`).

Conversely, a proper nodal relative curve `f` with `𝒪_{S'} = f'_* 𝒪_{X'}` for its base change
`f' : X' ⟶ S'` along every morphism `S' ⟶ S` from a locally Noetherian scheme is prestable. Both
directions are the case of nodal relative curves, which are flat with geometrically reduced fibres,
of the structure-sheaf characterization of geometric connectedness
(`AlgebraicGeometry.Scheme.Hom.geometricallyConnected_iff_forall_isIso_app_pullback_snd`). They
characterize prestable families among proper nodal relative curves through the structure sheaf.

## Main results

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

/-- **The structure-sheaf characterization of prestable families.** A proper morphism
`f : X ⟶ S` that is at worst nodal of relative dimension one is a prestable family exactly when,
for its base change `f' : X ×_S S' ⟶ S'` along every morphism `g : S' ⟶ S` from a locally
Noetherian scheme, `𝒪_{S'} ⟶ f'_* 𝒪_{X ×_S S'}` is an isomorphism. -/
theorem prestableFamily_iff_forall_isIso_app_pullback_snd (f : X ⟶ S) [IsProper f]
    (hf : AtWorstNodalOfRelativeDimensionOne f) :
    PrestableFamily f ↔ ∀ ⦃S' : Scheme.{u}⦄ [IsLocallyNoetherian S'] (g : S' ⟶ S)
      (V : S'.Opens), IsIso ((pullback.snd f g).app V) := by
  have := hf.syntomic
  have := hf.geometricallyReduced
  rw [← f.geometricallyConnected_iff_forall_isIso_app_pullback_snd]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ { atWorstNodalOfRelativeDimensionOne := hf }⟩

end TauCeti.AlgebraicGeometry
