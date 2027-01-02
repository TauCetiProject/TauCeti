/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.Closure
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Module.Rat
import Mathlib.Topology.Instances.Rat

/-!
# Rational and real cone hulls

In a real topological vector space, taking a cone hull over the nonnegative rationals or the
nonnegative reals gives the same topological closure.
-/

public section

open Set

namespace PointedCone

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℚ V]

/-- Every nonnegative real conical combination lies in the closure of the rational cone hull. -/
theorem subset_closure_hull_rat [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]
    (s : Set V) :
    (hull ℝ s : Set V) ⊆ closure (hull ℚ s : Set V) := by
  let : ContinuousConstSMul ℚ V := ⟨fun q => by
    simpa only [← Rat.cast_smul_eq_qsmul ℝ] using
      (continuous_const_smul (q : ℝ) : Continuous ((q : ℝ) • · : V → V))⟩
  let K := (hull ℚ s).closure
  have hK : IsClosed (K : Set V) := by
    simpa only [K, PointedCone.coe_closure] using (isClosed_closure (s := (hull ℚ s : Set V)))
  let L : PointedCone ℝ V :=
    { carrier := (K : Set V)
      zero_mem' := K.zero_mem
      add_mem' := fun hx hy => K.add_mem hx hy
      smul_mem' := fun r x hx => by
        -- The cone uses nonnegative scalars acting by their real values.
        rw [← show (r : ℝ) • x = r • x from rfl]
        rcases eq_or_lt_of_le r.val_nonneg with hr | hr
        · rw [← hr, zero_smul]
          exact K.zero_mem
        have hclose : (r : ℝ) ∈ closure (Ioi 0 ∩ range ((↑) : ℚ → ℝ)) :=
          Rat.isDenseEmbedding_coe_real.dense.open_subset_closure_inter isOpen_Ioi hr
        have hc : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
        refine closure_minimal (s := (fun t : ℝ => t • x) '' _) ?_ hK
          (mem_closure_image hc.continuousAt hclose)
        rintro _ ⟨_, ⟨hq, ⟨q, rfl⟩⟩, rfl⟩
        simpa only [Rat.cast_smul_eq_qsmul ℝ, SetLike.mem_coe] using
          K.smul_mem (Rat.cast_nonneg.1 (le_of_lt hq)) hx }
  have hL : hull ℝ s ≤ L := Submodule.span_le.2 fun _ hx =>
    subset_closure (subset_hull hx)
  exact hL

/-- Rational conical combinations are real conical combinations. -/
theorem hull_rat_subset_hull_real (s : Set V) :
    (hull ℚ s : Set V) ⊆ (hull ℝ s : Set V) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem _ hy => exact subset_hull hy
  | zero => exact (hull ℝ s).zero_mem
  | add _ _ _ _ hy hz => exact (hull ℝ s).add_mem hy hz
  | smul q y _ hy =>
    -- The cone uses nonnegative scalars acting by their rational values.
    rw [← show (q : ℚ) • y = q • y from rfl, ← Rat.cast_smul_eq_qsmul ℝ]
    exact (hull ℝ s).smul_mem (Rat.cast_nonneg.2 q.val_nonneg) hy

end PointedCone
