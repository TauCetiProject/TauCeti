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
# Cofiber comparisons in the pointed homotopy category

For a based map `f : X → Y` with target inclusion `i : Y → C_f` into its reduced mapping cone,
the reduced mapping cone `C_i` is isomorphic to the reduced suspension `ΣX` in the pointed homotopy
category (`TauCeti.PointedHomotopyCat.inclConeIso`). The isomorphism collapses the cone on `Y`.
It carries the inclusion `C_f → C_i` to the collapse `C_f → ΣX`, and the collapse `C_i → ΣY` to
`Σf` after the reversal of the suspension coordinate.

Reduced cohomology theories are functors on the pointed homotopy category, so this isomorphism
identifies the next term of the cofiber sequence `X → Y → C_f → C_i` with `ΣX`, and the map after
it with `Σf` up to the sign of the reversal. This is how the sequence continues to the Puppe
sequence `X → Y → C_f → ΣX → ΣY → ⋯`.

For a based subspace with the homotopy extension property, the cone of its inclusion is
isomorphic to the pair quotient (`TauCeti.PointedHomotopyCat.pairQuotientIso`). Transporting
the increasing cone collapse along this isomorphism gives the boundary from the quotient to
the reduced suspension of the subspace.

## Main declarations

* `TauCeti.PointedHomotopyCat.inclConeIso`: the isomorphism `C_i ≅ ΣX`.
* `TauCeti.PointedHomotopyCat.quotient_map_incl_comp_inclConeIso_hom`: the inclusion `C_f → C_i`
  followed by the isomorphism is the collapse `C_f → ΣX`.
* `TauCeti.PointedHomotopyCat.inclConeIso_inv_comp_quotient_map_collapse`: the inverse followed
  by the collapse `C_i → ΣY` is the reversal followed by `Σf`.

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
  hom_inv_id := quotient_map_comp_eq_id _ _ <| by
    simpa only [Hom.toContinuousMap_comp] using
      homotopicRel_suspensionToInclCone_comp_inclConeCollapse f
  inv_hom_id := quotient_map_comp_eq_id _ _ <| by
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

/-- For a based subspace with the homotopy extension property, collapsing the cone lines gives
an isomorphism from the reduced mapping cone of the inclusion to the pair quotient. -/
def pairQuotientIso : quotient.obj (reducedMappingCone (ofSubsetι X hA)) ≅
    quotient.obj (pairQuotient X A) :=
  let e := exists_toPairQuotient_homotopyInverse (X := X) (hA := hA) h
  { hom := quotient.map (toPairQuotient X hA)
    inv := quotient.map e.choose
    hom_inv_id := quotient_map_comp_eq_id _ _ e.choose_spec.1
    inv_hom_id := quotient_map_comp_eq_id _ _ e.choose_spec.2 }

/-- The forward morphism is the class of the canonical collapse map. -/
@[simp]
lemma pairQuotientIso_hom : (pairQuotientIso X hA h).hom =
    quotient.map (toPairQuotient X hA) :=
  (rfl)

/-- The boundary `X/A ⟶ ΣA` of a based cofibration, obtained by transporting the increasing
cone collapse `C(A ↪ X) ⟶ ΣA` to the pair quotient. -/
def pairQuotientBoundary : quotient.obj (pairQuotient X A) ⟶
    quotient.obj (BasedTopologicalSpace.reducedSuspension.obj (ofSubset X A hA)) :=
  (pairQuotientIso X hA h).inv ≫ quotient.map (collapse (ofSubsetι X hA))

/-- Precomposing the pair boundary with the comparison recovers the increasing cone collapse. -/
@[reassoc (attr := simp)]
lemma toPairQuotient_comp_pairQuotientBoundary :
    quotient.map (toPairQuotient X hA) ≫ pairQuotientBoundary X hA h =
      quotient.map (collapse (ofSubsetι X hA)) := by
  rw [pairQuotientBoundary, ← pairQuotientIso_hom X hA h, Iso.hom_inv_id_assoc]

/-- The comparison identifies the inclusion into the cone with the pair quotient projection. -/
@[reassoc (attr := simp)]
lemma quotient_map_incl_comp_toPairQuotient :
    quotient.map (incl (ofSubsetι X hA)) ≫ quotient.map (toPairQuotient X hA) =
      quotient.map (pairQuotientπ X hA) := by
  rw [← quotient.map_comp]
  congr 1
  rw [comp_eq_hom_comp]
  refine DFunLike.ext (F := Hom X (pairQuotient X A)) _ _ fun x ↦ ?_
  rw [Hom.comp_apply, toPairQuotient_incl]

/-- The quotient projection followed by the pair boundary is the class of the constant map. -/
@[reassoc]
lemma quotient_map_pairQuotientπ_comp_pairQuotientBoundary :
    quotient.map (pairQuotientπ X hA) ≫ pairQuotientBoundary X hA h =
      quotient.map ⟨.const _ (BasedTopologicalSpace.reducedSuspension.obj
        (ofSubset X A hA)).basepoint, rfl⟩ := by
  rw [← quotient_map_incl_comp_toPairQuotient X hA, Category.assoc,
    toPairQuotient_comp_pairQuotientBoundary, ← quotient.map_comp]
  congr 1
  rw [comp_eq_hom_comp]
  refine DFunLike.ext
    (F := Hom X (BasedTopologicalSpace.reducedSuspension.obj (ofSubset X A hA))) _ _ fun x ↦ ?_
  rw [Hom.comp_apply, collapse_incl]
  rfl

/-- The pair boundary is natural for based maps of cofibration pairs. -/
@[reassoc]
lemma pairQuotientBoundary_naturality {Y : BasedTopologicalSpace.{u}} {B : Set Y.carrier}
    (hB : Y.basepoint ∈ B) (h' : HasHomotopyExtensionProperty B)
    (s : Arrow.mk (ofSubsetι X hA) ⟶ Arrow.mk (ofSubsetι Y hB)) :
    quotient.map (pairQuotientMap (s.right : Hom X Y) s.mapsTo_ofSubsetι_right) ≫
      pairQuotientBoundary Y hB h' =
      pairQuotientBoundary X hA h ≫
        quotient.map (BasedTopologicalSpace.reducedSuspension.map s.left) := by
  have hq : quotient.map (map s) ≫ quotient.map (toPairQuotient Y hB) =
      quotient.map (toPairQuotient X hA) ≫
        quotient.map (pairQuotientMap (s.right : Hom X Y) s.mapsTo_ofSubsetι_right) := by
    rw [← quotient.map_comp, ← quotient.map_comp, comp_eq_hom_comp, comp_eq_hom_comp]
    rw [toPairQuotient_naturality X hA hB s]
  have hc : quotient.map (map s) ≫ quotient.map (collapse (ofSubsetι Y hB)) =
      quotient.map (collapse (ofSubsetι X hA)) ≫
        quotient.map (BasedTopologicalSpace.reducedSuspension.map s.left) := by
    rw [← quotient.map_comp, ← quotient.map_comp]
    congr 1
    simpa only [functor_map, collapseNatTrans_app, Functor.comp_map, Arrow.leftFunc_map,
      Arrow.mk_hom] using collapseNatTrans.naturality s
  apply (cancel_epi (pairQuotientIso X hA h).hom).1
  rw [pairQuotientIso_hom, ← Category.assoc, ← hq, Category.assoc,
    toPairQuotient_comp_pairQuotientBoundary, toPairQuotient_comp_pairQuotientBoundary_assoc, hc]

end PairQuotient

end TauCeti.PointedHomotopyCat
