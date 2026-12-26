/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
public import TauCeti.Topology.Algebra.Module.ExtendByZero
public import TauCeti.Data.Finsupp.MapDomain

/-!
# Linear coordinate formulas for relabeling polyhedra

The homeomorphism of polyhedra induced by an injective vertex relabeling has ambient
continuous linear formulas in both directions: extension by zero and coordinate
restriction. These formulas apply to arbitrary ambient vertex sets and weak realizations,
including precomplexes that leave vertices unused. No global comparison between the weak
and coordinate topologies is required.

Read in barycentric coordinates, the realization of a relabelling along an injective vertex map
is likewise extension by zero
(`TauCeti.PreAbstractSimplicialComplex.SimplicialMap.realizationMap_ofMapLE_coe_eq_extendByZero`).

Together with `TauCeti.isPLOn_extendByZero_iff`, the formulas transport PL coordinate
maps through changes of ambient vertex sets. In particular, relabeling does not lose the
PL regularity of identifications obtained from stellar moves.

Reference: Rourke–Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter 2.
-/

public section

open Set

namespace PreAbstractSimplicialComplex

open AbstractSimplicialComplex

variable {α β : Type*} [DecidableEq β]
  {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
  (P : PreAbstractSimplicialComplex α) (e : α ↪ β)
  (hK : P ≤ K.toPreAbstractSimplicialComplex)
  (hL : P.map e ≤ L.toPreAbstractSimplicialComplex)

/-- Relabeling of polyhedra extends the ambient coordinate vector by zero. -/
theorem relabelingHomeomorph_coe_eq_extendByZero
    (x : {x : Realization K // x.val.support ∈ P}) :
    ((P.relabelingHomeomorph e hK hL x).val.val : β → ℝ) =
      Function.ExtendByZero.continuousLinearMap ℝ ℝ e (x.val.val : α → ℝ) := by
  rw [relabelingHomeomorph_val, Function.ExtendByZero.continuousLinearMap_apply]
  exact Finsupp.coe_mapDomain_eq_extend e.injective _

/-- Inverse relabeling of polyhedra restricts the ambient coordinate vector along the
vertex embedding. -/
theorem relabelingHomeomorph_symm_coe_eq_compRightL
    (y : {y : Realization L // y.val.support ∈ P.map e}) :
    (((P.relabelingHomeomorph e hK hL).symm y).val.val : α → ℝ) =
      Pi.compRightL ℝ (fun _ : β ↦ ℝ) e (y.val.val : β → ℝ) := by
  ext i
  simp only [relabelingHomeomorph_symm_val, Finsupp.comapDomain_apply, Pi.compRightL_apply]

include hK hL in
/-- The coordinate range of a relabeled polyhedron is the extension by zero of the
original coordinate range. This includes precomplexes with unused ambient vertices. -/
theorem range_coe_map_eq_image_extendByZero :
    range (fun y : {y : Realization L // y.val.support ∈ P.map e} => (y.val.val : β → ℝ)) =
      (Function.ExtendByZero.continuousLinearMap ℝ ℝ e) ''
        range (fun x : {x : Realization K // x.val.support ∈ P} => (x.val.val : α → ℝ)) := by
  rw [← (P.relabelingHomeomorph e hK hL).surjective.range_comp
    (fun y => (y.val.val : β → ℝ))]
  simp only [Function.comp_def, relabelingHomeomorph_coe_eq_extendByZero]
  exact Set.range_comp' _ _

end PreAbstractSimplicialComplex

namespace TauCeti.PreAbstractSimplicialComplex.SimplicialMap

open _root_.PreAbstractSimplicialComplex _root_.AbstractSimplicialComplex

/-- Read in barycentric coordinates, the realization of relabelling a complex along an injective
vertex map `f` is extension by zero along `f`. -/
theorem realizationMap_ofMapLE_coe_eq_extendByZero {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {f : α ↪ β}
    (h : K.toPreAbstractSimplicialComplex.map f ≤ L.toPreAbstractSimplicialComplex)
    (x : Realization K) :
    (((SimplicialMap.ofMapLE f h).realizationMap x).val : β → ℝ) =
      Function.ExtendByZero.linearMap ℝ ℝ f (x.val : α → ℝ) := by
  rw [SimplicialMap.realizationMap_val, SimplicialMap.coe_ofMapLE]
  exact Finsupp.coe_mapDomain_eq_extend f.injective _

end TauCeti.PreAbstractSimplicialComplex.SimplicialMap
