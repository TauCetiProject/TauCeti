/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Compactness of the positive-semidefinite matrices of trace one

Over an `RCLike` field the positive-semidefinite matrices of trace `1` on a finite index type
form a closed set with entries in the closed unit ball. Over the reals the entry sum therefore
attains its maximum under any additional closed constraints admitting a feasible matrix.
This applies to the Lovász theta function and Schrijver's variant.
-/

public section

namespace Matrix

open scoped ComplexOrder in
/-- The positive-semidefinite matrices of trace `1` form a compact set. -/
theorem isCompact_setOf_posSemidef_trace_eq_one {V 𝕜 : Type*} [Fintype V] [RCLike 𝕜] :
    IsCompact {B : Matrix V V 𝕜 | B.PosSemidef ∧ B.trace = 1} := by
  have hbox : IsCompact (Set.univ.pi fun _ : V ↦
      Set.univ.pi fun _ : V ↦ Metric.closedBall (0 : 𝕜) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  refine hbox.of_isClosed_subset ?_ fun B hB ↦ ?_
  · rw [Set.ofPred_and]
    exact isClosed_setOfPred_posSemidef.inter
      (isClosed_eq (continuous_id (X := Matrix V V 𝕜)).matrix_trace continuous_const)
  · refine Set.mem_univ_pi.2 fun i ↦ Set.mem_univ_pi.2 fun j ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    refine hB.1.norm_le_of_norm_apply_self_le (fun k ↦ ?_) i j
    calc
      ‖B k k‖ ≤ RCLike.re (B k k) :=
        RCLike.norm_le_re_iff_eq_norm.mpr (RCLike.norm_of_nonneg' hB.1.diag_nonneg).symm
      _ ≤ ∑ l, RCLike.re (B l l) :=
        Finset.single_le_sum (f := fun l ↦ RCLike.re (B l l))
          (fun l _ ↦ hB.1.re_apply_self_nonneg l) (Finset.mem_univ k)
      _ = RCLike.re (Matrix.trace B) := by
        simp only [Matrix.trace, Matrix.diag_apply, map_sum]
      _ = 1 := by rw [hB.2, RCLike.one_re]

/-- The entry sum attains its supremum on every nonempty closed slice of the
positive-semidefinite matrices of trace one. -/
theorem isGreatest_sum_sum_of_isClosed {V : Type*} [Fintype V]
    {C : Set (Matrix V V ℝ)} (hC : IsClosed C)
    (hne : ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧ B ∈ C) :
    IsGreatest {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧ B ∈ C ∧
      ∑ i, ∑ j, B i j = s}
      (sSup {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧ B ∈ C ∧
        ∑ i, ∑ j, B i j = s}) := by
  let S : Set (Matrix V V ℝ) := {B | B.PosSemidef ∧ B.trace = 1} ∩ C
  have hS : IsCompact S :=
    (isCompact_setOf_posSemidef_trace_eq_one (𝕜 := ℝ)).inter_right hC
  obtain ⟨B, hp, ht, hc⟩ := hne
  have hne' : S.Nonempty := ⟨B, ⟨hp, ht⟩, hc⟩
  have hf : Continuous fun A : Matrix V V ℝ ↦ ∑ i, ∑ j, A i j :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_id.matrix_elem i j
  have himage : {s : ℝ | ∃ A : Matrix V V ℝ, A.PosSemidef ∧ A.trace = 1 ∧ A ∈ C ∧
      ∑ i, ∑ j, A i j = s} = (fun A : Matrix V V ℝ ↦ ∑ i, ∑ j, A i j) '' S := by
    ext s
    simp [S, and_assoc]
  rw [himage]
  exact (hS.image hf).isGreatest_sSup (hne'.image _)

end Matrix
