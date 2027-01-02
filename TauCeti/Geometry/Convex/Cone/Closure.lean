/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.Closure
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Topology.Instances.Rat

/-!
# Rational and real cone hulls

In a real topological vector space, taking a cone hull over the nonnegative rationals or the
nonnegative reals gives the same topological closure.
-/

public section

namespace Set

open PointedCone

variable {V : Type*} [AddCommMonoid V] [Module ℝ V] [Module ℚ V]

/-- Every nonnegative real conical combination lies in the closure of the rational cone hull. -/
theorem pointedConeHull_real_subset_closure_pointedConeHull_rat [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] (s : Set V) :
    (hull ℝ s : Set V) ⊆ closure (hull ℚ s : Set V) := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℝ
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
        rw [← Nonneg.coe_smul]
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
theorem pointedConeHull_rat_subset_pointedConeHull_real (s : Set V) :
    (hull ℚ s : Set V) ⊆ (hull ℝ s : Set V) := by
  let : Module NNRat V := inferInstanceAs (Module (Nonneg ℚ) V)
  let : IsScalarTower NNRat (Nonneg ℝ) V := ⟨fun q r x => by
    simpa only [← Nonneg.coe_smul (R := ℝ), Nonneg.coe_nnqsmul] using
      (smul_assoc q (r : ℝ) x)⟩
  exact Submodule.span_subset_span NNRat (Nonneg ℝ) s

end Set
