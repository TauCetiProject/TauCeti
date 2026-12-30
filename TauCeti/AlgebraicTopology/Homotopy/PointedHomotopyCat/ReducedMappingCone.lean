/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat
public import TauCeti.Topology.Homotopy.ReducedMappingCone.PairQuotient
public import TauCeti.Topology.Homotopy.ReducedMappingCone.Puppe

/-!
# Reduced mapping cones in the pointed homotopy category

For a based map `f : X → Y` with target inclusion `i : Y → C_f` into its reduced mapping cone,
the reduced mapping cone `C_i` is isomorphic to the reduced suspension `ΣX` in the pointed homotopy
category (`TauCeti.PointedHomotopyCat.inclConeIso`). The isomorphism collapses the cone on `Y`.
It carries the inclusion `C_f → C_i` to the collapse `C_f → ΣX`, and the collapse `C_i → ΣY` to
`Σf` after the reversal of the suspension coordinate.

Reduced cohomology theories are functors on the pointed homotopy category, so this isomorphism
identifies the next term of the cofiber sequence `X → Y → C_f → C_i` with `ΣX`, and the map after
it with `Σf` up to the sign of the reversal. This is how the sequence continues to the Puppe
sequence `X → Y → C_f → ΣX → ΣY → ⋯`.

For the inclusion `A → X` of a subset with the homotopy extension property, the reduced mapping cone
is isomorphic to the pointed quotient `X/A` (`TauCeti.PointedHomotopyCat.coneIsoPairQuotient`), so
the cofiber sequence of `A → X` can be written with `X/A` in place of the cone.

## Main declarations

* `TauCeti.PointedHomotopyCat.inclConeIso`: the isomorphism `C_i ≅ ΣX`.
* `TauCeti.PointedHomotopyCat.quotient_map_incl_comp_inclConeIso_hom`: the inclusion `C_f → C_i`
  followed by the isomorphism is the collapse `C_f → ΣX`.
* `TauCeti.PointedHomotopyCat.inclConeIso_inv_comp_quotient_map_collapse`: the inverse followed
  by the collapse `C_i → ΣY` is the reversal followed by `Σf`.
* `TauCeti.PointedHomotopyCat.coneIsoPairQuotient`: the mapping cone of `A → X` is isomorphic to
  `X/A` if `A` has the homotopy extension property.

## References

* A. Hatcher, *Algebraic Topology*, §4.3, the cofiber sequence.
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti.PointedHomotopyCat

open BasedTopologicalSpace BasedTopologicalSpace.reducedMappingCone

variable {X Y : BasedTopologicalSpace.{u}} (f : Hom X Y)

/-- **The cofiber of the target inclusion is the suspension.** For the target inclusion
`i : Y → C_f`, collapsing the cone on `Y` is an isomorphism `C_i ≅ ΣX` in the pointed homotopy
category. -/
def inclConeIso :
    quotient.obj (reducedMappingCone (incl f)) ≅ quotient.obj (reducedSuspension.obj X) where
  hom := quotient.map (inclConeCollapse f)
  inv := quotient.map (suspensionToInclCone f)
  hom_inv_id := (quotient_map_comp_eq_id_iff _ _).2 <| by
    simpa only [Hom.toContinuousMap_comp] using
      homotopicRel_suspensionToInclCone_comp_inclConeCollapse f
  inv_hom_id := (quotient_map_comp_eq_id_iff _ _).2 <| by
    simpa only [Hom.toContinuousMap_comp] using
      homotopicRel_inclConeCollapse_comp_suspensionToInclCone f

@[simp]
theorem inclConeIso_hom : (inclConeIso f).hom = quotient.map (inclConeCollapse f) :=
  (rfl)

@[simp]
theorem inclConeIso_inv : (inclConeIso f).inv = quotient.map (suspensionToInclCone f) :=
  (rfl)

/-- The inclusion `C_f → C_i` followed by the isomorphism `C_i ≅ ΣX` is the collapse
`C_f → ΣX`. -/
@[reassoc]
theorem quotient_map_incl_comp_inclConeIso_hom :
    quotient.map (incl (incl f)) ≫ (inclConeIso f).hom = quotient.map (collapse f) := by
  rw [inclConeIso_hom, ← quotient.map_comp, comp_eq_hom_comp, inclConeCollapse_comp_incl]

/-- **The sign of the Puppe sequence.** The inverse `ΣX ≅ C_i` followed by the collapse
`C_i → ΣY` is the reversal of `ΣX` followed by `Σf`. -/
@[reassoc]
theorem inclConeIso_inv_comp_quotient_map_collapse :
    (inclConeIso f).inv ≫ quotient.map (collapse (incl f)) =
      quotient.map (reducedSuspensionReverse X ≫ reducedSuspension.map f) := by
  rw [inclConeIso_inv, ← quotient.map_comp, quotient_map_eq_iff]
  simpa only [comp_eq_hom_comp, Hom.toContinuousMap_comp, reducedSuspension_map_toContinuousMap,
    reducedSuspensionReverse_toContinuousMap] using
    homotopicRel_collapse_comp_suspensionToInclCone f

section PairQuotient

variable (X : BasedTopologicalSpace.{u}) {A : Set X.carrier} (hA : X.basepoint ∈ A)
  (h : HasHomotopyExtensionProperty A)

/-- **The cone of a cofibration is its quotient.** For a subset `A` of `X` with the homotopy
extension property, collapsing the cone is an isomorphism from the reduced mapping cone of `A → X`
to `X/A` in the pointed homotopy category. -/
def coneIsoPairQuotient :
    quotient.obj (reducedMappingCone (ofSubsetι X hA)) ≅ quotient.obj (pairQuotient X A) :=
  have : IsIso (quotient.map (toPairQuotient X hA)) :=
    have ⟨r, h₁, h₂⟩ := exists_homotopyInverse_toPairQuotient X hA h
    ⟨quotient.map r, (quotient_map_comp_eq_id_iff _ _).2 (by simpa using h₁),
      (quotient_map_comp_eq_id_iff _ _).2 (by simpa using h₂)⟩
  asIso (quotient.map (toPairQuotient X hA))

@[simp]
theorem coneIsoPairQuotient_hom :
    (coneIsoPairQuotient X hA h).hom = quotient.map (toPairQuotient X hA) :=
  (rfl)

end PairQuotient

end TauCeti.PointedHomotopyCat
