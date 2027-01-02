/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
import TauCeti.Combinatorics.SimpleGraph.Flow.Routing

/-!
# Facet fluxes balancing a load on a star

Let `x` be a point of a simplicial mesh and give every cell containing `x` a load. If these cells
are connected through common facets, the loads can be moved between neighbouring cells across the
facets containing `x`: there are outward fluxes through these facets which cancel on the two sides
of an interior facet and whose sum over the facets of each cell is the load of the cell. The loads
must have sum zero, except when `x` lies on a boundary facet, through which the total can leave.
Every flux is at most the sum of the absolute values of the loads. In dimension one at most one
facet of a cell contains `x`, so there the flux of a cell is bounded by the load of that cell alone.
This matters since in dimension one neighbouring cells need not have comparable sizes.

## Main results

* `TauCeti.SimplicialMesh.exists_facetFlux`: the balancing fluxes.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Lemma 52.9, p. 401 (flux equilibration on the stars of the mesh vertices).
-/

public section

open Affine Set

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] {M : SimplicialMesh d}

/-- In dimension one a point lies on at most one facet of a cell. -/
private theorem eq_of_mem_faceOpposite (hd : d < 2) {i : Fin M.numCells} {a a' : Fin (d + 1)}
    {x : EuclideanSpace ℝ (Fin d)} (h : x ∈ ((M.cell i).faceOpposite a).closedInterior)
    (h' : x ∈ ((M.cell i).faceOpposite a').closedInterior) : a = a' := by
  by_contra hne
  have hK := M.affineSpan_cell_eq_top i
  have hs := ((M.cell i).affineBasis hK).sum_coord_apply_eq_one x
  have hu : ∀ c : Fin (d + 1), c = a ∨ c = a' := fun c ↦ by
    have := NeZero.pos d
    omega
  rw [Finset.sum_eq_zero fun c _ ↦ ?_] at hs
  · exact zero_ne_one hs
  obtain rfl | rfl := hu c
  exacts [(M.cell i).coord_affineBasis_eq_zero_of_mem_closedInterior_faceOpposite hK h,
    (M.cell i).coord_affineBasis_eq_zero_of_mem_closedInterior_faceOpposite hK h']

/-- A cell containing `x` through which the total load leaves: on a boundary facet containing `x`
if there is one. -/
private theorem exists_sink {x : EuclideanSpace ℝ (Fin d)} {m : Fin M.numCells → ℝ}
    (h0 : (∀ i a, M.IsBoundaryFacet i a → x ∉ ((M.cell i).faceOpposite a).closedInterior) →
      ∑ i, m i = 0) (hx : ∃ i, x ∈ (M.cell i).closedInterior) :
    ∃ s, x ∈ (M.cell s).closedInterior ∧ ∃ c : Fin (d + 1) → ℝ,
      ∑ a, c a = ∑ j, m j ∧ (∀ a, c a = 0 ∨ M.IsBoundaryFacet s a ∧
        x ∈ ((M.cell s).faceOpposite a).closedInterior) ∧ ∀ a, |c a| ≤ ∑ j, |m j| := by
  classical
  by_cases hb : ∀ i a, M.IsBoundaryFacet i a → x ∉ ((M.cell i).faceOpposite a).closedInterior
  · obtain ⟨s, hs⟩ := hx
    exact ⟨s, hs, 0, by simp [h0 hb], by simp, by simp [Finset.sum_nonneg]⟩
  push Not at hb
  obtain ⟨s, a, ha, hxa⟩ := hb
  refine ⟨s, (M.cell s).closedInterior_faceOpposite_subset_closedInterior a hxa,
    Pi.single a (∑ j, m j), by simp, fun b ↦ ?_, fun b ↦ ?_⟩
  · obtain rfl | hba := eq_or_ne b a
    exacts [.inr ⟨ha, hxa⟩, .inl (by simp [hba])]
  · obtain rfl | hba := eq_or_ne b a
    · simpa using Finset.abs_sum_le_sum_abs m Finset.univ
    · simp [hba, Finset.sum_nonneg]

/-- The balancing fluxes, with a bound that is the same in every dimension. -/
private theorem exists_facetFlux_le_sum {x : EuclideanSpace ℝ (Fin d)}
    (hM : ∀ i j, x ∈ (M.cell i).closedInterior → x ∈ (M.cell j).closedInterior →
      Relation.ReflTransGen (fun a b ↦ M.SharesFacet a b ∧ x ∈ (M.cell a).closedInterior ∧
        x ∈ (M.cell b).closedInterior) i j)
    (m : Fin M.numCells → ℝ)
    (hm : ∀ i, x ∉ (M.cell i).closedInterior → m i = 0)
    (h0 : (∀ i a, M.IsBoundaryFacet i a → x ∉ ((M.cell i).faceOpposite a).closedInterior) →
      ∑ i, m i = 0) :
    ∃ t : Fin M.numCells → Fin (d + 1) → ℝ,
      (∀ i a j b, M.neighborFacet i a = some (j, b) → t j b = -t i a) ∧
      (∀ i a, x ∉ ((M.cell i).faceOpposite a).closedInterior → t i a = 0) ∧
      (∀ i, ∑ a, t i a = m i) ∧
      ∀ i a, |t i a| ≤ ∑ j, |m j| := by
  classical
  -- The cells containing `x`, joined when they share a facet.
  let G : SimpleGraph (Fin M.numCells) := SimpleGraph.fromRel fun a b ↦ M.SharesFacet a b ∧
    x ∈ (M.cell a).closedInterior ∧ x ∈ (M.cell b).closedInterior
  have hG {i j} : G.Adj i j ↔ M.SharesFacet i j ∧ x ∈ (M.cell i).closedInterior ∧
      x ∈ (M.cell j).closedInterior := by
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun h ↦ h.2.elim id fun h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩, fun h ↦ ⟨h.1.ne, .inl h⟩⟩
  by_cases hx : ∀ i, x ∉ (M.cell i).closedInterior
  · exact ⟨0, by simp, by simp, fun i ↦ by simp [hm i (hx i)], by simp [Finset.sum_nonneg]⟩
  push Not at hx
  -- Route everything to a cell with a boundary facet containing `x`, if there is one.
  obtain ⟨s, hs, c, hcsum, hcb, hcle⟩ := exists_sink h0 hx
  obtain ⟨f, hf, hadj, hsum, hle⟩ := G.exists_antisymm_sum_eq s m fun i hi ↦
    (SimpleGraph.reachable_iff_reflTransGen i s).2 <| Relation.ReflTransGen.mono
      (fun _ _ ↦ hG.2) i s (hM i s (not_not.1 (mt (hm i) hi)) hs)
  -- The flow from one cell to another passes through their common facet.
  have hfsum (i) : ∑ a, (M.neighbor i a).elim 0 (f i) = ∑ j, f i j :=
    M.sum_elim_neighbor fun j hj ↦ (hG.1 (not_not.1 (mt (hadj i j) hj))).1
  have hcn {a j} (h : M.neighbor s a = some j) : c a = 0 := by
    refine (hcb a).resolve_right fun hb ↦ ?_
    rw [M.neighbor_eq_none_iff.2 hb.1] at h
    exact Option.some_ne_none j h.symm
  refine ⟨fun i a ↦ (M.neighbor i a).elim 0 (f i) + if i = s then c a else 0,
    fun i a j b h ↦ ?_, fun i a ha ↦ ?_, fun i ↦ ?_, fun i a ↦ ?_⟩
  · have hi := M.neighbor_eq_some_of_neighborFacet_eq_some h
    have hj := M.neighbor_eq_some_of_neighborFacet_eq_some (M.neighborFacet_eq_some_symm h)
    have h₁ : (if i = s then c a else 0) = 0 := ite_eq_right_iff.2 fun h ↦ hcn (h ▸ hi)
    have h₂ : (if j = s then c b else 0) = 0 := ite_eq_right_iff.2 fun h ↦ hcn (h ▸ hj)
    simp [hi, hj, h₁, h₂, hf i j]
  · have h₁ : (if i = s then c a else 0) = 0 := ite_eq_right_iff.2 fun h ↦
      (hcb a).resolve_right fun hb ↦ ha (h ▸ hb.2)
    simp only [h₁, add_zero]
    cases hn : M.neighborFacet i a with
    | none => simp [neighbor_def, hn]
    | some p =>
      rw [M.neighbor_eq_some_of_neighborFacet_eq_some hn, Option.elim_some]
      refine hadj _ _ fun h ↦ ha ?_
      rw [← M.closedInterior_inter_eq_of_neighborFacet_eq_some hn]
      exact (hG.1 h).2
  · rw [Finset.sum_add_distrib, hfsum, hsum]
    by_cases his : i = s <;> simp [his, hcsum]
  · cases hn : M.neighbor i a with
    | none =>
      by_cases his : i = s
      · simpa [his, his ▸ hn] using hcle a
      · simp [his, hn, Finset.sum_nonneg]
    | some j =>
      have h₁ : (if i = s then c a else 0) = 0 := ite_eq_right_iff.2 fun h ↦ hcn (h ▸ hn)
      simpa [h₁, hn] using hle i j

/-- **Balancing a load on a connected star.** Let the cells containing a point `x` be connected
through common facets containing `x`, and let `m` be a load on these cells. No other star of the
mesh has to be connected. If `x` lies on no boundary facet, suppose that the total load is
zero. Then there are outward facet fluxes `t i a`, vanishing on the facets that do not contain `x`,
which cancel on the two sides of every interior facet and add up to `m i` on every cell. Each is
bounded by the sum of all `|m j|`, and in dimension one by `|m i|`. -/
theorem exists_facetFlux {x : EuclideanSpace ℝ (Fin d)}
    (hM : ∀ i j, x ∈ (M.cell i).closedInterior → x ∈ (M.cell j).closedInterior →
      Relation.ReflTransGen (fun a b ↦ M.SharesFacet a b ∧ x ∈ (M.cell a).closedInterior ∧
        x ∈ (M.cell b).closedInterior) i j)
    (m : Fin M.numCells → ℝ)
    (hm : ∀ i, x ∉ (M.cell i).closedInterior → m i = 0)
    (h0 : (∀ i a, M.IsBoundaryFacet i a → x ∉ ((M.cell i).faceOpposite a).closedInterior) →
      ∑ i, m i = 0) :
    ∃ t : Fin M.numCells → Fin (d + 1) → ℝ,
      (∀ i a j b, M.neighborFacet i a = some (j, b) → t j b = -t i a) ∧
      (∀ i a, x ∉ ((M.cell i).faceOpposite a).closedInterior → t i a = 0) ∧
      (∀ i, ∑ a, t i a = m i) ∧
      ∀ i a, |t i a| ≤ ∑ j with i = j ∨ 2 ≤ d, |m j| := by
  obtain ⟨t, hneg, hzero, hsum, hle⟩ := exists_facetFlux_le_sum hM m hm h0
  refine ⟨t, hneg, hzero, hsum, fun i a ↦ ?_⟩
  by_cases hd : 2 ≤ d
  · simpa [hd] using hle i a
  by_cases ha : x ∈ ((M.cell i).faceOpposite a).closedInterior
  · rw [← Finset.sum_eq_single_of_mem (f := t i) a (Finset.mem_univ a) fun c _ hc ↦
      hzero i c fun h ↦ hc (eq_of_mem_faceOpposite (not_le.mp hd) h ha), hsum]
    exact Finset.single_le_sum (f := fun j ↦ |m j|) (fun j _ ↦ abs_nonneg _) (by simp)
  · rw [hzero i a ha, abs_zero]
    positivity

end TauCeti.SimplicialMesh
