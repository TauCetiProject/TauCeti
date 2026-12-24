/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Compactness of the positive-semidefinite matrices of trace one

The real positive-semidefinite matrices of trace `1` with rows and columns in a finite type form a
compact set: it is closed, and all entries of such a matrix lie in `[-1, 1]`. This is the
compactness behind the attainment of semidefinite programs normalized by the trace, such as those
of the Lovász theta function and of Schrijver's variant.
-/

public section

namespace Matrix

/-- The real positive-semidefinite matrices of trace `1` form a compact set. -/
theorem isCompact_setOf_posSemidef_trace_eq_one {V : Type*} [Fintype V] :
    IsCompact {B : Matrix V V ℝ | B.PosSemidef ∧ B.trace = 1} := by
  have hbox : IsCompact (Set.univ.pi fun _ : V ↦ Set.univ.pi fun _ : V ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset ?_ fun B hB ↦ ?_
  · rw [Set.ofPred_and]
    exact isClosed_setOfPred_posSemidef.inter
      (isClosed_eq (continuous_id (X := Matrix V V ℝ)).matrix_trace continuous_const)
  · -- A positive-semidefinite matrix of trace `1` has diagonal, hence all entries, in `[-1, 1]`.
    refine Set.mem_univ_pi.2 fun i ↦ Set.mem_univ_pi.2 fun j ↦
      abs_le.mp (hB.1.norm_le_of_norm_apply_self_le (fun k ↦ ?_) i j)
    rw [Real.norm_of_nonneg hB.1.diag_nonneg, ← hB.2]
    exact Finset.single_le_sum (f := fun l ↦ B l l) (fun l _ ↦ hB.1.diag_nonneg)
      (Finset.mem_univ k)

end Matrix
