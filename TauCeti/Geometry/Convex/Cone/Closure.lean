/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.Closure
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Algebra.Rat
import TauCeti.Basic.NNReal.NNRat
import TauCeti.Topology.Instances.NNRat

/-!
# Rational and real cone hulls

In a real topological vector space, the real cone hull is contained in the closure of the
rational cone hull.
-/

public section

open scoped NNReal

namespace Set

open PointedCone

variable {V : Type*} [AddCommMonoid V] [Module ℝ V] [Module ℚ V]

/-- Every nonnegative real conical combination lies in the closure of the rational cone hull. -/
theorem pointedConeHull_real_subset_closure_pointedConeHull_rat [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] (s : Set V) :
    (hull ℝ s : Set V) ⊆ closure (hull ℚ s : Set V) := by
  let : Module NNRat V := inferInstanceAs (Module (Nonneg ℚ) V)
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
        have hc : Continuous (fun t : ℝ≥0 => (t : ℝ) • x) :=
          Nonneg.continuous_val.smul continuous_const
        have hm : MapsTo (fun t : ℝ≥0 => (t : ℝ) • x)
            (range ((↑) : ℚ≥0 → ℝ≥0)) (K : Set V) := by
          rintro _ ⟨q, rfl⟩
          change ((q : ℝ≥0) : ℝ) • x ∈ (K : Set V)
          rw [NNReal.coe_nnratCast, NNRat.cast_smul_eq_nnqsmul ℝ]
          exact K.smul_mem q.coe_nonneg hx
        rw [← Nonneg.coe_smul]
        exact hm.closure_left hc hK (NNRat.denseRange_cast_nnreal r) }
  have hL : hull ℝ s ≤ L := Submodule.span_le.2 fun _ hx =>
    subset_closure (subset_hull hx)
  exact hL

end Set
