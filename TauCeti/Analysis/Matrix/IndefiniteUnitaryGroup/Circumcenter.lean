/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.HyperbolicBall
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Circumcentres in the hyperbolic ball

A nonempty bounded set in the real or complex hyperbolic ball has a unique smallest enclosing
ball. For uniqueness it suffices to take the Euclidean midpoint of two candidate centres in
the bounded model. The distance formula puts that midpoint strictly closer than the common
radius to every point of the closure of the set.

Consequently any group of isometries with a bounded orbit fixes a point. This applies in
particular to finite groups and to cyclic groups with a periodic point.

## Main results

* `TauCeti.HyperbolicBall.existsUnique_circumcenter`
* `TauCeti.HyperbolicBall.exists_forall_smul_eq_of_isBounded_orbit`

The statements and the fixed point argument follow the Bruhat–Tits formalization in
`TauCeti/Topology/MetricSpace/CATZero/Circumcenter.lean` at revision
`38ecd6e11b535a4ee1ec5b05e4ee2c1908dacd99`. Here we establish uniqueness directly from
`TauCeti.cosh_ballDist_div_sq`, without assuming a CAT(0) structure on the ball.
-/

public section

open Bornology Metric MulAction Set

namespace TauCeti.HyperbolicBall

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q]

/-- A nonempty bounded subset of the hyperbolic ball has a unique circumcentre. -/
theorem existsUnique_circumcenter {S : Set (HyperbolicBall 𝕜 q)} (hne : S.Nonempty)
    (hS : IsBounded S) :
    ∃! c, IsMinOn (fun x : HyperbolicBall 𝕜 q ↦ ⨆ a : S, dist x a) univ c := by
  let R (x : HyperbolicBall 𝕜 q) := ⨆ a : S, dist x a
  have hle (x) {a} (ha : a ∈ S) : dist x a ≤ R x :=
    le_ciSup (hS.bddAbove_range_dist x) ⟨a, ha⟩
  have hcont : Continuous R := (hS.lipschitzWith_iSup_dist hne).continuous
  obtain ⟨a, ha⟩ := hne
  have hsub : {x | R x ≤ R a} ⊆ closedBall a (R a) :=
    fun x hx ↦ mem_closedBall.mpr ((hle x ha).trans hx)
  obtain ⟨c, hc⟩ := hcont.exists_forall_le_of_isBounded a (isBounded_closedBall.subset hsub)
  refine ⟨c, isMinOn_univ_iff.mpr hc, fun y hy ↦ ?_⟩
  by_contra hne'
  obtain ⟨m, hm⟩ := exists_dist_lt_of_ne hne'
  -- A farthest point exists in the closure, even when the set itself is not closed.
  obtain ⟨b, hb, hmax⟩ := hS.isCompact_closure.exists_isMaxOn
    ⟨a, subset_closure ha⟩ (f := dist m) (by fun_prop)
  have hb' (x) : dist x b ≤ R x :=
    closure_minimal (fun _ hz ↦ hle x hz) (isClosed_le (continuous_const.dist continuous_id)
      continuous_const) hb
  have : Nonempty S := ⟨⟨a, ha⟩⟩
  have hRm : R m ≤ dist m b := ciSup_le fun z ↦ hmax (subset_closure z.property)
  exact (hm b (R c) ((hb' y).trans (isMinOn_univ_iff.mp hy c)) (hb' c)).not_ge
    ((hc m).trans hRm)

/-- **Bounded orbit fixed point theorem for the hyperbolic ball.** A group acting by
isometries fixes a point if one of its orbits is bounded. -/
theorem exists_forall_smul_eq_of_isBounded_orbit {G : Type*} [Group G]
    [MulAction G (HyperbolicBall 𝕜 q)] [IsIsometricSMul G (HyperbolicBall 𝕜 q)]
    {x : HyperbolicBall 𝕜 q} (hx : IsBounded (orbit G x)) :
    ∃ c : HyperbolicBall 𝕜 q, ∀ g : G, g • c = c := by
  have hne : (orbit G x).Nonempty := ⟨x, mem_orbit_self _⟩
  have := hne.to_subtype
  obtain ⟨c, hc, huniq⟩ := existsUnique_circumcenter hne hx
  refine ⟨c, fun g ↦ huniq _ (isMinOn_univ_iff.mpr fun y ↦ ?_)⟩
  refine le_trans (ciSup_le fun a ↦ ?_) (isMinOn_univ_iff.mp hc y)
  rw [← dist_smul g⁻¹, inv_smul_smul]
  exact le_ciSup (hx.bddAbove_range_dist c) ⟨_, mapsTo_smul_orbit g⁻¹ x a.property⟩

end TauCeti.HyperbolicBall
