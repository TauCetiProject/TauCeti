/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.Postcomp
import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.RelativeLift

/-!
# Relative matching lifts for restriction of diagrams

Restriction from `B` to a subcomplex `A` defines a map of simplicial spaces of diagrams.
A relative matching problem prescribes the diagram on `A` and all its faces on `B`.
After gluing the faces to a boundary, these two restrictions determine the relative
lifting problem for the inclusion of the boundary and the map `A ⟶ B`.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Proposition 2.14.
-/

open CategoryTheory Opposite Simplicial MonoidalClosed

universe u

namespace SSet.diagramCore

/-- Restriction along a monomorphism has relative matching lifts for diagrams in `Q`. -/
public theorem hasRelativeMatchingLifts_pre {A B Q : SSet.{u}} [Q.Quasicategory]
    (j : A ⟶ B) [Mono j] :
    SimplicialObject.HasRelativeMatchingLifts (mapTarget ((pre j).app Q)) where
  zero i _ _ u w h := exists_lift_pre_zero (Q := Q) i j u w h
  lift {X Y} i _ _ n u b h e w hw hb := by
    obtain ⟨v, huv, hv⟩ := exists_boundary i u b h e
    change X ⟶ ((ihom Δ[n + 1]).obj ((ihom B).obj Q)).core at u
    change Y ⟶ ((ihom Δ[n + 1]).obj ((ihom A).obj Q)).core at w
    have hvw : v ≫ core.map ((ihom (∂Δ[n + 1] : SSet)).map ((pre j).app Q)) =
        w ≫ core.map ((pre ∂Δ[n + 1].ι).app ((ihom A).obj Q)) := by
      symm
      apply restriction_eq_iff.mpr
      intro k
      rw [Category.assoc, ← core.map_comp, NatTrans.naturality, core.map_comp,
        ← Category.assoc, hv]
      exact (hb k).symm
    obtain ⟨t, ht, htv, htw⟩ := exists_lift_pre i j ∂Δ[n + 1].ι u w v huv hw hvw
    exact ⟨t, ht, fun k ↦ (restriction_eq_iff.mp htv k).trans (hv k), htw⟩

end SSet.diagramCore
