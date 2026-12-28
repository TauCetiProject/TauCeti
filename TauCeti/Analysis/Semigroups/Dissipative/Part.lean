/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Dissipative.Relation

/-!
# The part of a dissipative relation on the closure of its domain

Restricting both coordinates of the graph closure to the closure of the domain
gives the graph of a partial linear map. A range condition at one positive shift
makes this map m-dissipative. If the domain closure is complete, the map then has
dense domain there, as required for the Lumer–Phillips theorem.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*,
  Chapter 1, Theorem 4.3.
-/

public section

namespace TauCeti.Semigroups.IsDissipativeRel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : Submodule ℝ (X × X)}

local notation "L" => Submodule.topologicalClosure (Submodule.map (LinearMap.fst ℝ X X) A)
local notation "G" => Submodule.comap (LinearMap.prodMap (Submodule.subtype L)
  (Submodule.subtype L)) (Submodule.topologicalClosure A)

/-- The part of the graph closure on the domain closure is single-valued, so Mathlib's
partial linear map construction recovers exactly that part as its graph. -/
theorem part_toLinearPMap_graph_eq (hA : IsDissipativeRel A) :
    (G).toLinearPMap.graph = G := by
  -- Membership in the comap evaluates the two subtype inclusions on the pair.
  apply Submodule.toLinearPMap_graph_eq
  intro p hp hp0
  apply Subtype.ext
  exact hA.topologicalClosure.snd_eq_zero_of_fst_eq_zero
    (p := ((p.1 : X), (p.2 : X)))
    (closure_mono (Submodule.map_mono A.le_topologicalClosure) p.2.property)
    hp (congrArg Subtype.val hp0)

/-- If one positive shift of the graph closure covers the domain closure, the part
on that subspace is m-dissipative. -/
theorem isMDissipative_part (hA : IsDissipativeRel A) {r : ℝ} (hr : 0 < r)
    (hrange : ∀ z ∈ L, ∃ x y : X, (x, y) ∈ A.topologicalClosure ∧ r • x - y = z) :
    IsMDissipative (G).toLinearPMap := by
  have hd : IsDissipative (G).toLinearPMap := by
    rw [← isDissipativeRel_graph_iff, hA.part_toLinearPMap_graph_eq]
    apply isDissipativeRel_iff.mpr
    intro p hp t ht
    simpa only [← Submodule.norm_coe, Submodule.coe_sub, Submodule.coe_smul_of_tower] using
      (isDissipativeRel_iff.mp hA.topologicalClosure) ((p.1 : X), (p.2 : X)) hp t ht
  apply hd.isMDissipative hr
  intro z
  obtain ⟨x, y, hxy, he⟩ := hrange z z.property
  have hx : x ∈ L :=
    Submodule.topologicalClosure_map (ContinuousLinearMap.fst ℝ X X) A
      (Submodule.mem_map.mpr ⟨(x, y), hxy, rfl⟩)
  have hy : y ∈ L := by
    rw [← sub_sub_cancel (r • x) y, he]
    exact (L).sub_mem ((L).smul_mem r hx) z.property
  have hp : (⟨x, hx⟩, ⟨y, hy⟩) ∈ (G).toLinearPMap.graph := by
    rw [hA.part_toLinearPMap_graph_eq]
    exact hxy
  obtain ⟨u, hu, hv⟩ := (LinearPMap.mem_graph_iff _).mp hp
  refine ⟨u, ?_⟩
  dsimp only
  rw [hu, hv]
  exact Subtype.ext he

/-- Under the range condition the part has dense domain. Resolvent approximants to
a first coordinate `x` of a pair `(x, y) ∈ A` have error at most `‖y‖ / t` at shift `t`,
even if `y` lies outside the domain closure. -/
theorem dense_domain_part [CompleteSpace L] (hA : IsDissipativeRel A)
    (hm : IsMDissipative (G).toLinearPMap) :
    Dense ((G).toLinearPMap.domain : Set L) := by
  intro z
  rw [Topology.IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image]
  suffices (A.map (LinearMap.fst ℝ X X) : Set X) ⊆
      closure (Subtype.val '' ((G).toLinearPMap.domain : Set L)) from
    closure_minimal this isClosed_closure z.property
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  have hx : x ∈ L := Submodule.le_topologicalClosure _ ⟨(x, y), hxy, rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨t, ht⟩ := exists_gt (‖y‖ / ε)
  have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht
  obtain ⟨u, hu⟩ := hm.smul_sub_surjective ht0 (t • (⟨x, hx⟩ : L))
  let v : L := (G).toLinearPMap u
  -- Project the shift identity from the subspace to the ambient space.
  have he : t • (u.val : X) - (v : X) = t • x := congrArg Subtype.val hu
  have hp := (G).toLinearPMap.mem_graph u
  rw [hA.part_toLinearPMap_graph_eq] at hp
  have huv : ((u.val : X), (v : X)) ∈ A.topologicalClosure := hp
  have hb : t * ‖x - (u.val : X)‖ ≤ ‖y‖ := by
    have hid : t • (x - (u.val : X)) - (y - (v : X)) = -y := by
      rw [smul_sub, ← he]
      abel
    simpa only [Prod.fst_sub, Prod.snd_sub, hid, norm_neg] using
      isDissipativeRel_iff.mp hA.topologicalClosure _
        (A.topologicalClosure.sub_mem (A.le_topologicalClosure hxy) huv) t ht0
  refine ⟨u.val, ⟨u.val, u.property, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  exact lt_of_mul_lt_mul_left (hb.trans_lt ((div_lt_iff₀ hε).mp ht)) ht0.le

end TauCeti.Semigroups.IsDissipativeRel
