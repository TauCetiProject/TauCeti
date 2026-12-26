/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# The Hölder estimate for `W^{1,p}` of the cylinder

For `2 < p < ∞` the continuous representatives of the elements of `W^{1,p}(ℝ × S¹, V)` are Hölder
continuous of exponent `1 - 2 / p`, with Hölder constant at most a constant times the `W^{1,p}`
norm (`TauCeti.CylinderSobolev.exists_dist_continuousValue_le`). This is the embedding
`W^{1,p}(ℝ × S¹) ⊂ C^{0,1-2/p}(ℝ × S¹)`, which refines the embedding
`TauCeti.CylinderSobolev.continuousValue` into the bounded continuous functions.

It says that evaluation at a point `z` depends continuously on `z` in the operator norm of
bounded linear maps `W^{1,p}(ℝ × S¹, V) → V`
(`TauCeti.CylinderSobolev.continuous_evalCLM_comp_continuousValue`), and not only pointwise on each
section. Linear conditions on the values of a section at moving points, such as the conditions
normalizing a family of Floer cylinders, are therefore norm-continuous families of conditions.

For points at distance at most one the estimate is Morrey's inequality on the ball about their
midpoint (`TauCeti.CylinderSobolev.exists_dist_le_mul_eLpNorm_jet`), extended from the test
sections to `W^{1,p}` by density. For points further apart it follows from the bound on the
supremum, and `HolderOnWith.of_dist_lt_of_dist_le` combines the two bounds. The Hölder bound for
the evaluations at each section is a Hölder bound for the evaluation maps in the operator norm
(`HolderOnWith.of_dist_clm_apply_le`), which makes them continuous.

## References

* L. C. Evans, *Partial Differential Equations*, §5.6.2, Theorem 4 (Morrey's inequality).
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.CylinderSobolev

open StripSobolev (jet stripMeasure continuous_jet eLpNorm_fderiv_le_two_mul_eLpNorm_jet
  jetClosure_induction norm_toJetClosure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The Hölder embedding of `W^{1,p}` of the cylinder.** For `2 < p < ∞` there is a constant `C`
such that the continuous representative of every `x ∈ W^{1,p}(ℝ × S¹, V)` is Hölder continuous of
exponent `1 - 2 / p` with constant `C ‖x‖`. -/
theorem exists_dist_continuousValue_le (hp : 2 < p) (hpt : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (x : W1p V p) (z w : ℝ × ℝ),
      dist (continuousValue p x z) (continuousValue p x w) ≤
        C * ‖x‖ * dist z w ^ (1 - 2 / p.toReal) := by
  lift p to ℝ≥0 using hpt
  have hp2 : 2 < p := by exact_mod_cast hp
  have hα : 0 ≤ 1 - 2 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact_mod_cast hp2.le
  obtain ⟨C, hC⟩ := exists_dist_le_mul_eLpNorm_jet (V := V) hp2
  set E := ‖continuousValue (V := V) (p : ℝ≥0∞)‖₊
  refine ⟨C + 2 * E, fun x z w ↦ ?_⟩
  -- Nearby points: Morrey's inequality for the test sections, extended by density.
  have hnear (z w : ℝ × ℝ) (hzw : dist z w < 1) :
      dist (continuousValue p x z) (continuousValue p x w) ≤
        (C * ‖x‖₊ : ℝ≥0) * dist z w ^ (1 - 2 / (p : ℝ)) := by
    rw [NNReal.coe_mul, coe_nnNorm]
    refine jetClosure_induction (isClosed_le ((continuous_eval_const_continuousValue z).dist
      (continuous_eval_const_continuousValue w)) (by fun_prop)) (fun ξ ↦ ?_) x
    obtain ⟨hξ, hper, -⟩ := mem_testSection_iff.1 ξ.property
    rw [coe_continuousValue_toW1p hp ENNReal.coe_ne_top, norm_toJetClosure]
    exact hC (hξ.of_le one_le_two) hper (memLp_jet ξ.property p) z w hzw.le
  -- Distant points: the bound on the supremum.
  have hsup (y : ℝ × ℝ) : ‖continuousValue p x y‖ ≤ E * ‖x‖ :=
    ((continuousValue p x).norm_coe_le_norm y).trans ((continuousValue p).le_opNorm x)
  have hfar (z w : ℝ × ℝ) :
      dist (continuousValue p x z) (continuousValue p x w) ≤ (2 * E * ‖x‖₊ : ℝ≥0) := by
    refine (dist_le_norm_add_norm _ _).trans ((add_le_add (hsup z) (hsup w)).trans_eq ?_)
    push_cast
    ring
  have h := (HolderOnWith.of_dist_lt_of_dist_le (s := univ) (r := (1 - 2 / (p : ℝ)).toNNReal)
    one_pos (fun z _ w _ ↦ by simpa only [Real.coe_toNNReal _ hα, NNReal.coe_one] using hnear z w)
    fun z _ w _ ↦ hfar z w).dist_le (mem_univ z) (mem_univ w)
  rw [ENNReal.coe_toReal]
  refine h.trans_eq ?_
  simp only [Real.coe_toNNReal _ hα, NNReal.one_rpow, mul_one, NNReal.coe_add, NNReal.coe_mul,
    coe_nnNorm]
  ring

/-- **Evaluation at a point is norm-continuous in the point.** For `2 < p < ∞`, the evaluations
`x ↦ x z` of the continuous representatives of the elements of `W^{1,p}(ℝ × S¹, V)`, as bounded
linear maps to `V`, depend continuously on `z` in the operator norm. -/
theorem continuous_evalCLM_comp_continuousValue (hp : 2 < p) (hpt : p ≠ ∞) :
    Continuous fun z : ℝ × ℝ ↦
      (BoundedContinuousFunction.evalCLM ℝ z : (ℝ × ℝ →ᵇ V) →L[ℝ] V).comp (continuousValue p) := by
  obtain ⟨C, hC⟩ := exists_dist_continuousValue_le (V := V) hp hpt
  have h2 : 2 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) hpt).2 hp
  have hα : 0 < 1 - 2 / p.toReal := sub_pos.2 ((div_lt_one (by linarith)).2 h2)
  refine (holderOnWith_univ.1 (HolderOnWith.of_dist_clm_apply_le (C := C)
    (α := (1 - 2 / p.toReal).toNNReal) fun z _ w _ x ↦ ?_)).continuous (Real.toNNReal_pos.2 hα)
  simpa only [ContinuousLinearMap.comp_apply, BoundedContinuousFunction.evalCLM_apply,
    Real.coe_toNNReal _ hα.le] using hC x z w

end TauCeti.CylinderSobolev
