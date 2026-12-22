/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.GroupTheory.SemidirectProduct.Graph

/-!
# Inversion in a semidirect graph preserves product measures

Let `U` be a subgroup of a group `G` normalised by the image of a homomorphism `ι : H →* G`, and let
`φ = U.semidirectGraphAction ι hU` be the action of `H` on `U` by conjugation. In the coordinates
`(u, h) ↦ ι h * u` of the semidirect graph `U.semidirectGraph ι hU`, inversion is
`(u, h) ↦ (φ h u⁻¹, h⁻¹)` (`Subgroup.semidirectGraphHomeomorph_inv`). If `ν` on `U` is invariant
under inversion and under every `φ h`, and `μ` on `H` is invariant under inversion, then this map
preserves `ν.prod μ`: the measure `ν.prod μ` on the semidirect graph is invariant under inversion.
The same holds in the coordinates `(u, h) ↦ u * ι h`, where inversion is
`(u, h) ↦ (φ h⁻¹ u⁻¹, h⁻¹)`.

## Main results

* `Subgroup.measurePreserving_semidirectGraphAction_inv_prod`: the map `(u, h) ↦ (φ h u⁻¹, h⁻¹)`
  preserves `ν.prod μ`.
* `Subgroup.measurePreserving_semidirectGraphAction_inv_inv_prod`: the map
  `(u, h) ↦ (φ h⁻¹ u⁻¹, h⁻¹)` preserves `ν.prod μ`.

## Provenance

Generalised from the inversion of the measure `du dh` on the fixer `U⁰ ι(U(κ))` of the Bessel frame
in the proof of `New.RealPlace.lintegral_lintegral_gramSection_le` in
`src/New/Spanning/Bessel/SobolevBound.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright
2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), to any semidirect graph.
-/

public section

open MeasureTheory

namespace Subgroup

variable {G H : Type*} [Group G] [Group H] [MeasurableSpace H] [MeasurableInv H] {U : Subgroup G}
  [MeasurableSpace U] [MeasurableInv U] {ι : H →* G}
  {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {ν : Measure U} {μ : Measure H}
  [SFinite ν] [SFinite μ] [ν.IsInvInvariant] [μ.IsInvInvariant]

/-- **Inversion in a semidirect graph preserves product measures.** Let `φ` be the action of `H` on
`U` by conjugation through `ι`, measurable as a function of both arguments. If `ν` on `U` is
invariant under inversion and under every `φ h`, and `μ` on `H` is invariant under inversion, then
`(u, h) ↦ (φ h u⁻¹, h⁻¹)`, the inversion of the semidirect graph in the coordinates
`(u, h) ↦ ι h * u`, preserves `ν.prod μ`. -/
theorem measurePreserving_semidirectGraphAction_inv_prod
    (hmeas : Measurable fun p : H × U ↦ U.semidirectGraphAction ι hU p.1 p.2)
    (hν : ∀ h, MeasurePreserving (U.semidirectGraphAction ι hU h) ν ν) :
    MeasurePreserving (fun q : U × H ↦ (U.semidirectGraphAction ι hU q.2 q.1⁻¹, q.2⁻¹))
      (ν.prod μ) (ν.prod μ) := by
  have hg : Measurable (Function.uncurry fun (h : H) (u : U) ↦
      U.semidirectGraphAction ι hU h u⁻¹) :=
    hmeas.comp (measurable_fst.prodMk (measurable_inv.comp measurable_snd))
  -- Over `h ↦ h⁻¹`, each fibre is moved by `u ↦ φ h u⁻¹`, which preserves `ν`.
  have hskew := (Measure.measurePreserving_inv μ).skew_product (μc := ν) (μd := ν) hg
    (.of_forall fun h ↦ ((hν h).comp (Measure.measurePreserving_inv ν)).map_eq)
  convert Measure.measurePreserving_swap.comp (hskew.comp Measure.measurePreserving_swap) using 1
  ext q <;> simp

/-- **Inversion in a semidirect graph preserves product measures**, in the coordinates
`(u, h) ↦ u * ι h`. Under the hypotheses of
`Subgroup.measurePreserving_semidirectGraphAction_inv_prod`, the map `(u, h) ↦ (φ h⁻¹ u⁻¹, h⁻¹)`,
which sends `u * ι h` to its inverse, preserves `ν.prod μ`. -/
theorem measurePreserving_semidirectGraphAction_inv_inv_prod
    (hmeas : Measurable fun p : H × U ↦ U.semidirectGraphAction ι hU p.1 p.2)
    (hν : ∀ h, MeasurePreserving (U.semidirectGraphAction ι hU h) ν ν) :
    MeasurePreserving (fun q : U × H ↦ (U.semidirectGraphAction ι hU q.2⁻¹ q.1⁻¹, q.2⁻¹))
      (ν.prod μ) (ν.prod μ) := by
  have hg : Measurable (Function.uncurry fun (h : H) (u : U) ↦
      U.semidirectGraphAction ι hU h⁻¹ u⁻¹) :=
    hmeas.comp ((measurable_inv.comp measurable_fst).prodMk (measurable_inv.comp measurable_snd))
  -- Over `h ↦ h⁻¹`, each fibre is moved by `u ↦ φ h⁻¹ u⁻¹`, which preserves `ν`.
  have hskew := (Measure.measurePreserving_inv μ).skew_product (μc := ν) (μd := ν) hg
    (.of_forall fun h ↦ ((hν h⁻¹).comp (Measure.measurePreserving_inv ν)).map_eq)
  exact Measure.measurePreserving_swap.comp (hskew.comp Measure.measurePreserving_swap)

end Subgroup
