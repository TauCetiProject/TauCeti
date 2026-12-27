/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Points
public import TauCeti.Topology.Algebra.Group.Semidirect.Product
public import TauCeti.Topology.Algebra.PointTopology.Basic

/-!
# Continuity of the point map for a semidirect product by a finite constant group

Give the finite factor the discrete topology. On each component, evaluation
of a coordinate function is evaluation of its restriction to that component.
-/

public section

open CategoryTheory TauCeti.PointTopology
open scoped SemidirectProduct

namespace TauCeti.ConstantGroup

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k}
  {Q : Type u} [Group Q] [Finite Q] (a : Q →* Aut H)
  (R : Type u) [CommRing R] [Algebra k R]

/-- With the finite factor discrete the map from pairs to points is continuous. -/
theorem continuous_semidirectPoint [TopologicalSpace R] [TopologicalSpace Q]
    [DiscreteTopology Q] : Continuous (semidirectPoint a R) := by
  rw [← SemidirectProduct.homeomorphProd.symm.comp_continuous_iff',
    continuous_prod_of_discrete_right]
  intro q
  refine continuous_withConv_iff.mpr fun f ↦ ?_
  simp only [Function.comp_apply, SemidirectProduct.homeomorphProd_symm_apply,
    ofConv_semidirectPoint_apply]
  exact continuous_eval_ofConv _

end TauCeti.ConstantGroup
