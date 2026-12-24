/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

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
midpoint, whose `Lᵖ` norms are controlled by those on the strip `ℝ × [0, 1]` by periodicity. For
points further apart it follows from the bound on the supremum.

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

/-- **Morrey's inequality on the cylinder, for nearby points.** For `p > 2` there is a constant `C`
such that every `C¹` section `ξ` of period one in `t` with jet in `Lᵖ` of the strip satisfies
`‖ξ z - ξ w‖ ≤ C ‖jet ξ‖_{Lᵖ(ℝ × [0, 1])} ‖z - w‖^{1 - 2 / p}` for `‖z - w‖ ≤ 1`. -/
theorem exists_dist_le_mul_eLpNorm_jet {p : ℝ≥0} (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ 1 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      MemLp (jet ξ) p stripMeasure → ∀ z w, dist z w ≤ 1 →
        dist (ξ z) (ξ w) ≤
          C * (eLpNorm (jet ξ) p stripMeasure).toReal * dist z w ^ (1 - 2 / (p : ℝ)) := by
  have hn : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hp' : (finrank ℝ (ℝ × ℝ) : ℝ≥0) < p := by rw [hn]; exact_mod_cast hp
  have hp1 : 1 ≤ p := le_of_lt (lt_of_le_of_lt (by norm_num) hp)
  set A : ℝ := 2 ^ (finrank ℝ (ℝ × ℝ) + 1) /
      (finrank ℝ (ℝ × ℝ) * (volume : Measure (ℝ × ℝ)).real (ball 0 1)) *
    (finrank ℝ (ℝ × ℝ) * (volume : Measure (ℝ × ℝ)).real (ball 0 1) * (p - 1) /
      (p - finrank ℝ (ℝ × ℝ))) ^ (1 - 1 / (p : ℝ)) * 2 ^ (1 - finrank ℝ (ℝ × ℝ) / (p : ℝ))
    with hA
  refine ⟨A.toNNReal * 4, fun {ξ} hξ hper hj z w hzw ↦ ?_⟩
  set N := eLpNorm (jet ξ) p stripMeasure
  -- The derivative on the ball about the midpoint is controlled by the jet on the strip.
  have hN : eLpNorm (fderiv ℝ ξ) p (volume.restrict (ball (midpoint ℝ z w) ‖z - w‖)) ≤
      ((4 * N.toNNReal : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hj.eLpNorm_ne_top]
    calc eLpNorm (fderiv ℝ ξ) p (volume.restrict (ball (midpoint ℝ z w) ‖z - w‖))
        ≤ eLpNorm (fderiv ℝ ξ) p (volume.restrict (ball (midpoint ℝ z w) 1)) :=
          eLpNorm_mono_measure _
            (Measure.restrict_mono (ball_subset_ball (by rwa [← dist_eq_norm])) le_rfl)
      _ ≤ 2 * eLpNorm (jet ξ) p (volume.restrict (ball (midpoint ℝ z w) 1)) :=
          eLpNorm_fderiv_le_two_mul_eLpNorm_jet
            (hξ.continuous_fderiv one_ne_zero).aestronglyMeasurable p
      _ ≤ 2 * (2 * N) := by
          gcongr
          exact eLpNorm_restrict_ball_le_two_mul_of_periodic
            (continuous_jet hξ).stronglyMeasurable (jet_add_one_of_periodic hper) hp1 _
      _ = ((4 : ℝ≥0) : ℝ≥0∞) * N := by rw [← mul_assoc]; norm_num
  have h := dist_le_of_contDiffOn_ball_midpoint_of_finrank_lt (μ := volume) hξ.contDiffOn hp' hN
  rw [← hA] at h
  simp only [hn, Nat.cast_ofNat] at h
  refine h.trans ?_
  have hAle := Real.le_coe_toNNReal A
  push_cast
  rw [mul_assoc _ 4]
  gcongr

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
  rw [ENNReal.coe_toReal]
  rcases le_total (dist z w) 1 with hzw | hzw
  · -- Nearby points: Morrey's inequality for the test sections, extended by density.
    have hx : dist (continuousValue p x z) (continuousValue p x w) ≤
        C * ‖x‖ * dist z w ^ (1 - 2 / (p : ℝ)) := by
      refine jetClosure_induction (isClosed_le ((continuous_eval_const_continuousValue z).dist
        (continuous_eval_const_continuousValue w)) (by fun_prop)) (fun ξ ↦ ?_) x
      obtain ⟨hξ, hper, -⟩ := mem_testSection_iff.1 ξ.property
      rw [coe_continuousValue_toW1p hp ENNReal.coe_ne_top, norm_toJetClosure]
      exact hC (hξ.of_le one_le_two) hper (memLp_jet ξ.property p) z w hzw
    refine hx.trans ?_
    gcongr
    exact_mod_cast le_self_add
  · -- Distant points: the bound on the supremum.
    have hsup (y : ℝ × ℝ) : ‖continuousValue p x y‖ ≤ E * ‖x‖ :=
      ((continuousValue p x).norm_coe_le_norm y).trans ((continuousValue p).le_opNorm x)
    calc dist (continuousValue p x z) (continuousValue p x w)
        ≤ E * ‖x‖ + E * ‖x‖ := (dist_le_norm_add_norm _ _).trans (add_le_add (hsup z) (hsup w))
      _ = (2 * E : ℝ≥0) * ‖x‖ * 1 := by push_cast; ring
      _ ≤ (C + 2 * E : ℝ≥0) * ‖x‖ * dist z w ^ (1 - 2 / (p : ℝ)) := by
        gcongr
        · exact le_add_self
        · exact Real.one_le_rpow hzw hα

omit [CompleteSpace V] in
/-- A family `T z` of bounded linear maps with `‖T z x - T w x‖ ≤ C ‖x‖ dist z w ^ α`, `0 < α`, is
continuous in the operator norm. -/
private theorem continuous_clm_of_dist_le {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PseudoMetricSpace Z] {T : Z → X →L[ℝ] V} {C : ℝ≥0} {α : ℝ} (hα : 0 < α)
    (hT : ∀ x z w, dist (T z x) (T w x) ≤ C * ‖x‖ * dist z w ^ α) : Continuous T := by
  refine continuous_iff_continuousAt.2 fun w ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hlim : Filter.Tendsto (fun z ↦ C * dist z w ^ α) (nhds w) (nhds 0) := by
    have h : Filter.Tendsto (fun z ↦ dist z w) (nhds w) (nhds 0) :=
      tendsto_iff_dist_tendsto_zero.1 Filter.tendsto_id
    simpa [Real.zero_rpow hα.ne'] using (h.rpow_const (Or.inr hα.le)).const_mul (C : ℝ)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun z ↦ ?_) hlim
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [sub_apply, ← dist_eq_norm, mul_right_comm]
  exact hT x z w

/-- **Evaluation at a point is norm-continuous in the point.** For `2 < p < ∞`, the evaluations
`x ↦ x z` of the continuous representatives of the elements of `W^{1,p}(ℝ × S¹, V)`, as bounded
linear maps to `V`, depend continuously on `z` in the operator norm. -/
theorem continuous_evalCLM_comp_continuousValue (hp : 2 < p) (hpt : p ≠ ∞) :
    Continuous fun z : ℝ × ℝ ↦
      (BoundedContinuousFunction.evalCLM ℝ z : (ℝ × ℝ →ᵇ V) →L[ℝ] V).comp (continuousValue p) := by
  obtain ⟨C, hC⟩ := exists_dist_continuousValue_le (V := V) hp hpt
  have h2 : 2 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) hpt).2 hp
  exact continuous_clm_of_dist_le (sub_pos.2 ((div_lt_one (by linarith)).2 h2)) hC

end TauCeti.CylinderSobolev
