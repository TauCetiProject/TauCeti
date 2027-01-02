/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Points
public import TauCeti.Topology.Algebra.Group.Semidirect.Product
public import TauCeti.Topology.Algebra.Module.FGContinuous.Compacts
public import TauCeti.Topology.Algebra.PointTopology.Basic

/-!
# Continuity of the point map for a semidirect product by a finite constant group

For any topology on `R`, the map `semidirectPoint` from the pairs `H(R) ⋊ Q` to the
`R`-points of the semidirect product is continuous. The source carries the product
of the point topology on `H(R)` and the discrete topology on `Q`. The target carries
the point topology. Thus a continuous matrix representation on those points
gives a continuous matrix representation on pairs.

For a ring `R` without a topology, `fgContinuousOnCompacts_semidirectPoint_apply` is the
corresponding statement for families of pairs whose coordinates are, on compact subsets, continuous
with a finite coefficient model over a topological ring.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat TauCeti.PointTopology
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

variable {a R} in
/-- **Continuity of a family of pairs, tested on coordinates.** Let the `Q`-components of a family
of pairs be locally constant, and let the coordinates of its `H(R)`-components be FG-continuous on
compact subsets. Then the coordinates of the family of points of the semidirect product are
FG-continuous on compact subsets too. -/
theorem fgContinuousOnCompacts_semidirectPoint_apply {S X : Type*} [Semiring S] [TopologicalSpace S]
    [Module S R] [TopologicalSpace X] {x : X → WithConv (H →ₐ[k] R) ⋊[pointsAction a R] Q}
    (hright : IsLocallyConstant fun t ↦ (x t).right)
    (hleft : ∀ h, FGContinuousOnCompacts S fun t ↦ (x t).left.ofConv h)
    (f : (action a).coordinateHopfAlgebra) :
    FGContinuousOnCompacts S fun t ↦ (semidirectPoint a R (x t)).ofConv f := by
  simp only [ofConv_semidirectPoint_apply]
  exact hright.fgContinuousOnCompacts_apply
    (F := fun q t ↦ (x t).left.ofConv (semidirectProductAlgEquiv a f q)) fun _ ↦ hleft _

end TauCeti.ConstantGroup
