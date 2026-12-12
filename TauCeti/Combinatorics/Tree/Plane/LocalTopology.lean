/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.LocallyFinite
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz

/-!
# Truncation and the local topology

This module characterizes convergence of locally finite plane trees by their finite truncations,
proves that every truncation is locally constant, and exhibits the truncation cylinders as a
countable clopen topological basis. No topology instance is installed on finite plane trees.

## Main statements

* `TauCeti.LocallyFiniteTree.truncate_eq_of_val_eq_on_isVertex`: agreement of degrees on the
  reached vertices of depth below a cutoff determines the truncation at that cutoff.
* `TauCeti.LocallyFiniteTree.tendsto_nhds_iff_truncate`: convergence along an arbitrary filter is
  eventual agreement of the truncations at every fixed height. Specializing the filter to `atTop`
  gives the sequence formulation.
* `TauCeti.LocallyFiniteTree.isLocallyConstant_truncate`: truncation is locally constant. Hence
  `IsLocallyConstant.continuous` makes it continuous into `PlaneTree Unit` with any topology,
  including the discrete one, and `IsLocallyConstant.isClopen_fiber` makes every cylinder clopen.
* `TauCeti.LocallyFiniteTree.countable_range_setOf_truncate_eq` and
  `TauCeti.LocallyFiniteTree.isTopologicalBasis_range_setOf_truncate_eq`: the truncation cylinders
  form a countable topological basis.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probab. Surveys 9 (2012), Lemma 6.2, p. 19.
* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, §2.1, (8)–(9) and the following convergence paragraph, p. 5.
* I. Kortchemski, *random-trees-lean* v1.0.1, `BGW/LocallyFinite/Topology.lean`, for the reduction
  of convergence in the subtype topology to coordinatewise convergence.
-/

public section

namespace TauCeti.LocallyFiniteTree

open Filter Topology
open scoped Topology

/-- If `T` and `S` assign the same degree to every vertex of `S` of depth less than `h`, then
their truncations at height `h` agree. Thus only values at reached addresses of depth below the
cutoff matter; values at unreached addresses are irrelevant. -/
theorem truncate_eq_of_val_eq_on_isVertex {T S : LocallyFiniteTree} {h : ℕ}
    (heq : ∀ u, S.IsVertex u → u.length < h → T.val u = S.val u) :
    T.truncate h = S.truncate h := by
  rw [truncate_eq_truncate_iff]
  have hvertex : ∀ u : List ℕ, u.length < h → (T.IsVertex u ↔ S.IsVertex u) := by
    intro u
    induction u using List.reverseRecOn with
    | nil => intro _; simp
    | append_singleton v j ih =>
        intro hu
        have hv : v.length < h := by
          simp only [List.length_append, List.length_singleton] at hu
          omega
        rw [isVertex_append_singleton, isVertex_append_singleton, ih hv]
        by_cases hSv : S.IsVertex v
        · rw [heq v hSv hv]
        · simp [hSv]
  intro u hu
  by_cases hSu : S.IsVertex u
  · exact heq u hSu hu
  · rw [val_eq_zero_of_not_isVertex hSu,
      val_eq_zero_of_not_isVertex (fun hTu ↦ hSu ((hvertex u hu).1 hTu))]

private theorem eventually_truncate_eq_of_tendsto {ι : Type*} {l : Filter ι}
    {T : ι → LocallyFiniteTree} {S : LocallyFiniteTree} (hT : Tendsto T l (𝓝 S)) (h : ℕ) :
    ∀ᶠ i in l, (T i).truncate h = S.truncate h := by
  have hval (u : List ℕ) : ∀ᶠ i in l, (T i).val u = S.val u := by
    have hu := tendsto_pi_nhds.1 (tendsto_subtype_rng.1 hT) u
    simpa only [nhds_discrete, tendsto_pure] using hu
  filter_upwards [(S.truncate h).vertices.toFinset.eventually_all.2 fun u _ ↦ hval u] with i hi
  apply truncate_eq_of_val_eq_on_isVertex
  intro u hu hlen
  exact hi u (by simp [hu, Nat.le_of_lt hlen])

/-- Convergence for the local topology is eventual agreement of the truncations at every fixed
height. The arbitrary-filter form gives the sequence statement by specialization to `atTop`. -/
theorem tendsto_nhds_iff_truncate {ι : Type*} {l : Filter ι} {T : ι → LocallyFiniteTree}
    {S : LocallyFiniteTree} :
    Tendsto T l (𝓝 S) ↔ ∀ h : ℕ, ∀ᶠ i in l, (T i).truncate h = S.truncate h := by
  constructor
  · exact fun hT h ↦ eventually_truncate_eq_of_tendsto hT h
  · intro htr
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro u
    rw [nhds_discrete, tendsto_pure]
    filter_upwards [htr (u.length + 1)] with i hi
    exact truncate_eq_truncate_iff.1 hi u (Nat.lt_succ_self _)

/-- Truncation at a fixed height is locally constant for the local topology. For `h ≥ 2`, there
are infinitely many potential addresses of depth less than `h`, but agreement at the finitely many
reached vertices of depth less than `h` suffices. -/
theorem isLocallyConstant_truncate (h : ℕ) : IsLocallyConstant (truncate h) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro S
  exact tendsto_nhds_iff_truncate.1 tendsto_id h

/-- The family of all truncation cylinders is countable. -/
theorem countable_range_setOf_truncate_eq :
    (Set.range fun p : ℕ × PlaneTree Unit ↦
      {T : LocallyFiniteTree | T.truncate p.1 = p.2}).Countable := by
  let _ : Countable (PlaneTree Unit) :=
    Function.Injective.countable PlaneTree.degrees_injective
  exact Set.countable_range _

/-- The truncation cylinders form a topological basis for the local topology. -/
theorem isTopologicalBasis_range_setOf_truncate_eq :
    TopologicalSpace.IsTopologicalBasis (Set.range fun p : ℕ × PlaneTree Unit ↦
      {T : LocallyFiniteTree | T.truncate p.1 = p.2}) := by
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨⟨h, t⟩, rfl⟩
    exact (isLocallyConstant_truncate h).isOpen_fiber t
  · intro S U hSU hU
    by_contra! hno
    have hcyl (h : ℕ) : ∃ T : LocallyFiniteTree, T.truncate h = S.truncate h ∧ T ∉ U := by
      have hns : ¬{T : LocallyFiniteTree | T.truncate h = S.truncate h} ⊆ U :=
        hno _ ⟨⟨h, S.truncate h⟩, rfl⟩ rfl
      simpa only [Set.not_subset, Set.mem_ofPred_eq] using hns
    choose T htr hTU using hcyl
    have hlim : Tendsto T atTop (𝓝 S) := tendsto_nhds_iff_truncate.2 fun h ↦ by
      filter_upwards [eventually_ge_atTop h] with k hk
      exact truncate_eq_truncate_iff.2 fun u hu ↦
        truncate_eq_truncate_iff.1 (htr k) u (lt_of_lt_of_le hu hk)
    have hev : ∀ᶠ k in atTop, T k ∈ U := hlim (hU.mem_nhds hSU)
    obtain ⟨k, hk⟩ := hev.exists
    exact hTU k hk

end TauCeti.LocallyFiniteTree
