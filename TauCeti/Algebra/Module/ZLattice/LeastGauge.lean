/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Convex.Gauge
import Mathlib.Order.Northcott
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup

/-!
# Vectors of least gauge in a lattice

Let `L` be a discrete `ℤ`-submodule of a real topological vector space, and let `K` be a relatively
compact set. Only finitely many vectors of `L` lie in the dilates `b • K` with `0 ≤ b ≤ r`. If `K`
is absorbent, these dilates contain every vector of gauge less than `r`, so `L` has only finitely
many vectors of bounded gauge. For every `K`, absorbent or not, each nonempty set of vectors of `L`
has a member of least gauge. The set `K` need not be convex, star-shaped or symmetric.

## Main results

* `ZLattice.finite_setOf_exists_mem_smul`: a discrete lattice has finitely many vectors in the
  dilates of a relatively compact set by factors in a bounded interval `[0, r]`.
* `ZLattice.finite_setOf_gauge_le`: a discrete lattice has finitely many vectors of bounded gauge
  with respect to a relatively compact absorbent set.
* `ZLattice.exists_mem_forall_gauge_le`: every nonempty set of vectors of a discrete lattice has a
  member of least gauge with respect to a relatively compact set.
* `ZLattice.exists_mem_notMem_forall_gauge_le`: the case of the vectors of a spanning lattice
  outside a proper subspace.
-/

public section

open Submodule
open scoped Pointwise

namespace ZLattice

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {K : Set E}

/-- Only finitely many vectors of a discrete lattice lie in the dilates `b • K` with `0 ≤ b ≤ r` of
a relatively compact set `K`. The set `K` need not be star-shaped, so these dilates need not lie in
`r • K`. -/
theorem finite_setOf_exists_mem_smul (L : Submodule ℤ E) [DiscreteTopology L]
    (hK : IsCompact (closure K)) (r : ℝ) :
    {x : E | x ∈ L ∧ ∃ b ∈ Set.Icc 0 r, x ∈ b • K}.Finite := by
  -- The set lies in the compact set `[0, r] • closure K`.
  refine ((L.toAddSubgroup.finite_preimage_coe_of_isCompact
    ((isCompact_Icc (a := 0) (b := r)).smul_set hK)).image Subtype.val).subset ?_
  rintro x ⟨hxL, b, hb, hxb⟩
  exact ⟨⟨x, hxL⟩, Set.smul_subset_smul_left subset_closure (Set.smul_set_subset_smul hb hxb), rfl⟩

/-- Only finitely many vectors of a discrete lattice have gauge at most `r` and lie in some positive
dilate of a relatively compact set `K`. Vectors in no positive dilate have gauge `sInf ∅ = 0`. -/
private theorem finite_setOf_mem_smul_and_gauge_le (L : Submodule ℤ E) [DiscreteTopology L]
    (hK : IsCompact (closure K)) (r : ℝ) :
    {x : E | x ∈ L ∧ {b : ℝ | 0 < b ∧ x ∈ b • K}.Nonempty ∧ gauge K x ≤ r}.Finite := by
  refine (finite_setOf_exists_mem_smul L hK (r + 1)).subset ?_
  rintro x ⟨hxL, hne, hx⟩
  obtain ⟨b, ⟨hb₀, hxb⟩, hb⟩ := exists_lt_of_csInf_lt hne (hx.trans_lt (lt_add_one r))
  exact ⟨hxL, b, ⟨hb₀.le, hb.le⟩, hxb⟩

/-- **Gauge sublevels of a lattice are finite.** For a discrete `ℤ`-submodule `L` of a real
topological vector space `E` and a relatively compact absorbent set `K`, only finitely many vectors
of `L` have gauge at most `r`. The set `K` need not be convex, star-shaped or symmetric. -/
theorem finite_setOf_gauge_le (L : Submodule ℤ E) [DiscreteTopology L] (hK : IsCompact (closure K))
    (hKa : Absorbent ℝ K) (r : ℝ) : {x : E | x ∈ L ∧ gauge K x ≤ r}.Finite :=
  (finite_setOf_mem_smul_and_gauge_le L hK r).subset fun _ hx ↦ ⟨hx.1, hKa.gauge_set_nonempty, hx.2⟩

/-- **Least gauges are attained.** Let `L` be a discrete `ℤ`-submodule of a real topological vector
space, and let `K` be a relatively compact set. Every nonempty set of vectors of `L` contains one of
least gauge with respect to `K`. The set `K` need not be absorbent: a vector in no positive dilate
of `K` has gauge `0`, and is then a vector of least gauge. -/
theorem exists_mem_forall_gauge_le (L : Submodule ℤ E) [DiscreteTopology L]
    (hK : IsCompact (closure K)) {S : Set E} (hSL : S ⊆ L) (hS : S.Nonempty) :
    ∃ w ∈ S, ∀ y ∈ S, gauge K w ≤ gauge K y := by
  by_cases! h₀ : ∃ w ∈ S, gauge K w = 0
  · obtain ⟨w, hw, hw₀⟩ := h₀
    exact ⟨w, hw, fun y _ ↦ hw₀.trans_le (gauge_nonneg y)⟩
  -- A vector of nonzero gauge lies in a positive dilate of `K`, so the gauge is Northcott on `S`.
  have : Northcott fun x : S ↦ gauge K (x : E) :=
    ⟨fun r ↦ ((finite_setOf_mem_smul_and_gauge_le L hK r).preimage
      Subtype.val_injective.injOn).subset fun x hx ↦ ⟨hSL x.property,
        Set.ne_empty_iff_nonempty.1 fun h ↦ h₀ x x.property <|
          gauge_def.trans <| (congrArg sInf h).trans Real.sInf_empty, hx⟩⟩
  have := hS.to_subtype
  obtain ⟨w, -, hw⟩ :=
    Northcott.exists_min_image (fun x : S ↦ gauge K (x : E)) Set.univ Set.univ_nonempty
  exact ⟨w, w.property, fun y hy ↦ hw ⟨y, hy⟩ trivial⟩

end TopologicalVectorSpace

/-- Let `L` be a discrete `ℤ`-submodule spanning a real normed space `E`, and let `K` be a
relatively compact set. Outside any proper subspace `V`, `L` has a vector of least gauge with
respect to `K` among the vectors of `L` outside `V`. -/
theorem exists_mem_notMem_forall_gauge_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hK : IsCompact (closure K)) {V : Submodule ℝ E} (hV : V ≠ ⊤) :
    ∃ w ∈ L, w ∉ V ∧ ∀ y ∈ L, y ∉ V → gauge K w ≤ gauge K y := by
  have hne : {y | y ∈ L ∧ y ∉ V}.Nonempty := by
    by_contra! h
    exact hV <| eq_top_iff.2 <| (IsZLattice.span_top (K := ℝ) (L := L)).symm.le.trans <|
      span_le.2 fun y hy ↦ by_contra fun hyV ↦ (h.subset ⟨hy, hyV⟩ : y ∈ (∅ : Set E))
  obtain ⟨w, ⟨hwL, hwV⟩, hw⟩ :=
    exists_mem_forall_gauge_le L hK (Set.sep_subset (L : Set E) (· ∉ V)) hne
  exact ⟨w, hwL, hwV, fun y hyL hyV ↦ hw y ⟨hyL, hyV⟩⟩

end ZLattice
