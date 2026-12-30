/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Lattices over the closed unit ball of a normed field

Let `K` be a normed field in which the elements of norm at most `1` form a subring `O`, such as a
finite extension of `ℚ_p` with its ring of integers. In a topological `K`-vector space `V`, a
finitely generated `O`-submodule is compact if `K` is proper. If `K` is complete and `V` is
Hausdorff and finite-dimensional, every `O`-submodule spanning `V` is open. So
over a finite extension of `ℚ_p` a full `O`-lattice in `V` is a compact open subgroup.

`TauCeti.NumberTheory.LocalField.Lattice` proves the same for a nonarchimedean local field whose
ring of integers is given by a valuative relation. Here the only data are the norm and the subring
`O`, characterised by the hypothesis `∀ x, x ∈ O ↔ ‖x‖ ≤ 1`.

## Main results

* `Submodule.FG.isCompact_of_forall_mem_iff_norm_le_one`: a finitely generated `O`-submodule is
  compact.
* `Submodule.isOpen_of_span_eq_top_of_forall_mem_iff_norm_le_one`: an `O`-submodule spanning `V` is
  open.
-/

public section

namespace Submodule

variable {K V : Type*} [AddCommGroup V] [TopologicalSpace V]

/-- **Finitely generated submodules are compact.** Let `K` be a proper normed commutative ring
in which the elements of norm at most `1` form a subring `O`. A finitely generated `O`-submodule of
a topological `K`-module is compact. -/
theorem FG.isCompact_of_forall_mem_iff_norm_le_one [NormedCommRing K] [ProperSpace K] [Module K V]
    [ContinuousSMul K V] [ContinuousAdd V] {O : Subring K} {L : Submodule O V} (hL : L.FG)
    (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1) : IsCompact (L : Set V) := by
  have hOb : (O : Set K) = Metric.closedBall 0 1 := by ext; simp [hO]
  have : CompactSpace O := isCompact_iff_compactSpace.1 (hOb ▸ isCompact_closedBall 0 1)
  exact isCompact_of_fg hL

/-- **Spanning submodules are open.** Let `K` be a complete normed field in which the
elements of norm at most `1` form a subring `O`. An `O`-submodule of a finite-dimensional Hausdorff
topological `K`-vector space `V` which spans `V` over `K` is open. -/
theorem isOpen_of_span_eq_top_of_forall_mem_iff_norm_le_one [NormedField K]
    [CompleteSpace K] [Module K V] [ContinuousSMul K V] [IsTopologicalAddGroup V] [T2Space V]
    [FiniteDimensional K V] {O : Subring K} {L : Submodule O V} (hL : span K (L : Set V) = ⊤)
    (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1) : IsOpen (L : Set V) := by
  by_cases h : ∃ x : K, 1 < ‖x‖
  case neg =>
    -- If all norms are at most `1`, then `O = K`, so `L` is already a `K`-subspace.
    have hOt (x : K) : x ∈ O := (hO x).2 (not_lt.1 fun hx ↦ h ⟨x, hx⟩)
    let L' : Submodule K V := { L with smul_mem' := fun c _ hx ↦ L.smul_mem ⟨c, hOt c⟩ hx }
    have hL' : L' = ⊤ := top_unique (hL ▸ span_le.2 subset_rfl)
    exact (congrArg SetLike.coe hL' : (L : Set V) = Set.univ) ▸ isOpen_univ
  let : NontriviallyNormedField K := { ‹NormedField K› with non_trivial := h }
  have hOb : (O : Set K) = Metric.closedBall 0 1 := by ext; simp [hO]
  have hOo : IsOpen (O : Set K) := O.toAddSubgroup.isOpen_of_mem_nhds
    (hOb ▸ Metric.closedBall_mem_nhds (0 : K) one_pos)
  have : IsModuleTopology K V := isModuleTopologyOfFiniteDimensional
  exact IsModuleTopology.isOpen_of_span_eq_top hOo hL

end Submodule
