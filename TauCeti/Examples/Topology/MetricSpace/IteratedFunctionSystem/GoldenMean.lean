/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Examples.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.OpenSetCondition

import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.DimensionUpperBound
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.HausdorffDimension

/-!
# The dimension of the golden-mean graph-directed system

The golden-mean system `TauCeti.Examples.goldenMean` satisfies the open set condition with the open
sets `(0, 1)` at the vertex `0` and `(0, 1/2)` at the vertex `1`: the two edges leaving `0` give the
disjoint images `(0, 1/2)` and `(1/2, 3/4)`, and the edge leaving `1` gives `(0, 1/2)`.

Let `φ` be the golden ratio and `s = log φ / log 2`, so that `(1/2) ^ s = φ⁻¹`. The weights `φ` at
the vertex `0` and `1` at the vertex `1` satisfy `φ⁻¹ * (φ + 1) = φ` and `φ⁻¹ * φ = 1`. So both sets
of the attractor have Hausdorff dimension `s ≈ 0.694` and positive and finite `s`-dimensional
Hausdorff measure.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal goldenRatio

namespace TauCeti.Examples

/-- The golden-mean system satisfies the open set condition, with the open sets `(0, 1)` and
`(0, 1/2)`. -/
theorem openSetCondition_goldenMean : goldenMean.OpenSetCondition := by
  refine GraphIFS.openSetCondition_iff.2 ⟨![Ioo 0 1, Ioo 0 (1 / 2)],
    Fin.forall_fin_two.2 ⟨isOpen_Ioo, isOpen_Ioo⟩,
    Fin.forall_fin_two.2 ⟨by simp, by simp⟩, fun e x hx ↦ ?_, fun e e' he hsrc ↦ ?_⟩
  · fin_cases e <;> simp at hx ⊢ <;> constructor <;> linarith
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    fin_cases e <;> fin_cases e' <;> simp at he hsrc hx hy hxy <;> linarith

/-- The golden ratio, as a nonnegative real number. -/
private noncomputable def phi : ℝ≥0 := ⟨φ, Real.goldenRatio_pos.le⟩

private theorem coe_phi : (phi : ℝ) = φ := rfl

private theorem phi_pos : 0 < phi :=
  NNReal.coe_pos.1 (by rw [coe_phi]; exact Real.goldenRatio_pos)

private theorem phi_sq : phi ^ 2 = phi + 1 :=
  NNReal.eq (by push_cast [coe_phi]; exact Real.goldenRatio_sq)

private theorem half_rpow_logb : (1 / 2 : ℝ≥0) ^ Real.logb 2 φ = phi⁻¹ := by
  refine NNReal.eq ?_
  rw [NNReal.coe_rpow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, one_div,
    Real.inv_rpow zero_le_two, Real.rpow_logb two_pos (by norm_num) Real.goldenRatio_pos,
    NNReal.coe_inv, coe_phi]

private theorem weight_pos : ∀ v, 0 < ![phi, 1] v :=
  Fin.forall_fin_two.2 ⟨phi_pos, one_pos⟩

private theorem sum_ratio_rpow_mul_weight (v : Fin 2) :
    ∑ e ∈ goldenMean.outEdges v, goldenMean.ratio e ^ Real.logb 2 φ *
      ![phi, 1] (goldenMean.tgt e) = ![phi, 1] v := by
  have hφ : phi ≠ 0 := phi_pos.ne'
  have h₀ : goldenMean.outEdges 0 = {0, 1} := by
    ext e
    fin_cases e <;> simp
  have h₁ : goldenMean.outEdges 1 = {2} := by
    ext e
    fin_cases e <;> simp
  revert v
  simp only [goldenMean_ratio, half_rpow_logb, goldenMean_tgt, Fin.forall_fin_two, h₀, h₁]
  constructor
  · rw [Finset.sum_pair (by decide)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← mul_add, ← phi_sq, sq, inv_mul_cancel_left₀ hφ]
  · simp [hφ]

/-- Both sets of the attractor of the golden-mean system have positive `s`-dimensional Hausdorff
measure for `s = log φ / log 2`, where `φ` is the golden ratio. -/
theorem hausdorffMeasure_pos_of_isAttractor_goldenMean {K : Fin 2 → Set ℝ}
    (hK : goldenMean.IsAttractor K) (v : Fin 2) : 0 < μH[Real.logb 2 φ] (K v) :=
  hK.hausdorffMeasure_pos_of_openSetCondition isSimilarity_goldenMean openSetCondition_goldenMean
    (fun v ↦ (sum_ratio_rpow_mul_weight v).ge) (weight_pos v).ne'

/-- Both sets of the attractor of the golden-mean system have finite `s`-dimensional Hausdorff
measure for `s = log φ / log 2`, where `φ` is the golden ratio. -/
theorem hausdorffMeasure_lt_top_of_isAttractor_goldenMean {K : Fin 2 → Set ℝ}
    (hK : goldenMean.IsAttractor K) (v : Fin 2) : μH[Real.logb 2 φ] (K v) < ∞ :=
  hK.hausdorffMeasure_lt_top weight_pos
    (fun v ↦ (sum_ratio_rpow_mul_weight v).le) v

/-- Both sets of the attractor of the golden-mean system have Hausdorff dimension `log φ / log 2`,
where `φ` is the golden ratio. -/
theorem dimH_eq_of_isAttractor_goldenMean {K : Fin 2 → Set ℝ} (hK : goldenMean.IsAttractor K)
    (v : Fin 2) : dimH (K v) = ENNReal.ofReal (Real.logb 2 φ) :=
  hK.dimH_eq_of_openSetCondition isSimilarity_goldenMean openSetCondition_goldenMean
    weight_pos sum_ratio_rpow_mul_weight v

end TauCeti.Examples
