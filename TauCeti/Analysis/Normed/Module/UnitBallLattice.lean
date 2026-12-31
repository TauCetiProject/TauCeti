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
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.Module.Quotient

/-!
# Lattices over the closed unit ball of a normed field

Let `K` be a normed field in which the elements of norm at most `1` form a subring `O`, such as a
finite extension of `ℚ_p` with its ring of integers. If `K` is proper, a finitely generated
submodule `L` of a topological `O`-module `V` is compact, so the projection `V → V / L` has compact
kernel. If `K` is complete and `V` is a finite-dimensional Hausdorff topological `K`-vector space,
every `O`-submodule `L` spanning `V` is open, so `V / L` is discrete. So over a finite extension of
`ℚ_p` a full `O`-lattice in such a `V` is a compact open subgroup.

`TauCeti.NumberTheory.LocalField.Lattice` proves the same for a nonarchimedean local field whose
ring of integers is given by a valuative relation. Here the only data are the norm and the subring
`O`, characterised by the hypothesis `∀ x, x ∈ O ↔ ‖x‖ ≤ 1`.

## Main results

* `Submodule.FG.isCompact_of_forall_mem_iff_norm_le_one`: a finitely generated `O`-submodule is
  compact.
* `Submodule.FG.isCompact_ker_mkQ_of_forall_mem_iff_norm_le_one`: the projection modulo a finitely
  generated `O`-submodule has compact kernel.
* `Submodule.isOpen_of_span_eq_top_of_forall_mem_iff_norm_le_one`: an `O`-submodule spanning a
  finite-dimensional Hausdorff `V` is open.
* `Submodule.discreteTopology_quotient_of_span_eq_top_of_forall_mem_iff_norm_le_one`: the quotient
  of a finite-dimensional Hausdorff `V` by a spanning `O`-submodule is discrete.
-/

public section

namespace Submodule

variable {K V : Type*} [TopologicalSpace V]

/-- **Finitely generated submodules are compact.** Let `K` be a proper normed commutative ring
in which the elements of norm at most `1` form a subring `O`. A finitely generated submodule of a
topological `O`-module is compact. The `O`-action need not extend to `K`. -/
theorem FG.isCompact_of_forall_mem_iff_norm_le_one [NormedCommRing K] [ProperSpace K]
    {O : Subring K} [AddCommMonoid V] [Module O V] [ContinuousSMul O V] [ContinuousAdd V]
    {L : Submodule O V} (hL : L.FG) (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1) : IsCompact (L : Set V) := by
  have hOb : (O : Set K) = Metric.closedBall 0 1 := by ext; simp [hO]
  have : CompactSpace O := isCompact_iff_compactSpace.1 (hOb ▸ isCompact_closedBall 0 1)
  exact isCompact_of_fg hL

/-- **The projection modulo a lattice has compact kernel.** Let `K` be a proper normed commutative
ring in which the elements of norm at most `1` form a subring `O`, and let `L` be a finitely
generated submodule of a topological `O`-module `V`. Then the kernel of `V → V / L` is compact. -/
theorem FG.isCompact_ker_mkQ_of_forall_mem_iff_norm_le_one [NormedCommRing K] [ProperSpace K]
    {O : Subring K} [AddCommGroup V] [Module O V] [ContinuousSMul O V] [ContinuousAdd V]
    {L : Submodule O V} (hL : L.FG) (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1) :
    IsCompact (L.mkQ.toAddMonoidHom.ker : Set V) := by
  rw [← LinearMap.ker_toAddSubgroup, L.ker_mkQ]
  exact hL.isCompact_of_forall_mem_iff_norm_le_one hO

/-- **Spanning submodules are open.** Let `K` be a complete normed field in which the
elements of norm at most `1` form a subring `O`. An `O`-submodule of a finite-dimensional Hausdorff
topological `K`-vector space `V` which spans `V` over `K` is open. -/
theorem isOpen_of_span_eq_top_of_forall_mem_iff_norm_le_one [NormedField K]
    [CompleteSpace K] [AddCommGroup V] [Module K V] [ContinuousSMul K V] [IsTopologicalAddGroup V]
    [T2Space V] [FiniteDimensional K V] {O : Subring K} [Module O V] [IsScalarTower O K V]
    {L : Submodule O V} (hL : span K (L : Set V) = ⊤) (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1) :
    IsOpen (L : Set V) := by
  by_cases h : ∃ x : K, 1 < ‖x‖
  case neg =>
    -- If all norms are at most `1`, then `O = K`, so `L` is its own `K`-span.
    have hOt (x : K) : x ∈ O := (hO x).2 (not_lt.1 fun hx ↦ h ⟨x, hx⟩)
    have hLu := coe_span_eq_span_of_surjective O K (fun x ↦ ⟨⟨x, hOt x⟩, rfl⟩) (L : Set V)
    rw [hL, span_eq, top_coe] at hLu
    exact hLu ▸ isOpen_univ
  let : NontriviallyNormedField K := { ‹NormedField K› with non_trivial := h }
  have hOb : (O : Set K) = Metric.closedBall 0 1 := by ext; simp [hO]
  have hOo : IsOpen (O : Set K) := O.toAddSubgroup.isOpen_of_mem_nhds
    (hOb ▸ Metric.closedBall_mem_nhds (0 : K) one_pos)
  have : IsModuleTopology K V := isModuleTopologyOfFiniteDimensional
  exact IsModuleTopology.isOpen_of_span_eq_top hOo hL

/-- **The quotient by a full lattice is discrete.** Let `K` be a complete normed field in which the
elements of norm at most `1` form a subring `O`, and let `L` be an `O`-submodule of a
finite-dimensional Hausdorff topological `K`-vector space `V` which spans `V` over `K`. Then `V / L`
is discrete. -/
theorem discreteTopology_quotient_of_span_eq_top_of_forall_mem_iff_norm_le_one [NormedField K]
    [CompleteSpace K] [AddCommGroup V] [Module K V] [ContinuousSMul K V] [IsTopologicalAddGroup V]
    [T2Space V] [FiniteDimensional K V] {O : Subring K} [Module O V] [IsScalarTower O K V]
    {L : Submodule O V} (hL : span K (L : Set V) = ⊤) (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1) :
    DiscreteTopology (V ⧸ L) :=
  Quotient.discreteTopology_of_isOpen L (isOpen_of_span_eq_top_of_forall_mem_iff_norm_le_one hL hO)

end Submodule
