/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Oriented.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Module.Completion

/-!
# Continuity and differentiability of the indefinite Henstock integral

A primitive of `f` on `[a, b]` is never a defined function here: statements carry a function `F`
together with the hypothesis `∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)`, which
says that `F x` is the oriented Henstock integral of `f` on `[a, x]` and forces `F a = 0`.

## Main results

* `TauCeti.BoxIntegral.continuousOn_henstockPrimitive`: the indefinite Henstock integral is
  continuous on `[a, b]`.
* `TauCeti.BoxIntegral.hasDerivWithinAt_henstockPrimitive_of_continuousWithinAt` and
  `TauCeti.BoxIntegral.hasDerivAt_henstockPrimitive_of_continuousAt`: at a point where the
  integrand is continuous, the primitive is differentiable with derivative the value of the
  integrand.

## Implementation notes

Continuity rests on the single-interval case of the Saks–Henstock estimate: the gauge given by
the integrability of `f` on `[a, b]` controls, uniformly in the subinterval, the difference
between the Riemann term of one subinterval with a tag in it and the increment of the primitive.
This is Mathlib's `BoxIntegral.Integrable.dist_integralSum_sum_integral_le_of_memBaseSet` applied
to a prepartition with one box.

## References

* V. I. Bogachev, *Measure Theory*, Vol. 1, Springer, 2007, Theorem 5.7.10, p. 358.
-/

public section

open MeasureTheory Set Filter Topology Metric

open BoxIntegral

namespace TauCeti.BoxIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f F : ℝ → E} {a b : ℝ}

/-- The increments of a primitive are integrals on the corresponding intervals. -/
private theorem hasHenstockIntervalIntegral_sub_of_primitive
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) {u v : ℝ} (hu : u ∈ Icc a b)
    (hv : v ∈ Icc a b) : HasHenstockIntervalIntegral f u v (F v - F u) := by
  simpa only [neg_add_eq_sub] using (hF u hu).symm.trans (hF v hv)

/-- The case of `exists_pos_forall_norm_sub_sub_smul_le` with complete values, where Mathlib's
weak Saks–Henstock estimate applies to the box `(u, v]` tagged at `t`. -/
private theorem exists_pos_forall_norm_sub_sub_smul_le_of_completeSpace [CompleteSpace E]
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ → ℝ, (∀ t, 0 < δ t) ∧ ∀ u v t, a ≤ u → v ≤ b → t ∈ Icc u v → v - u ≤ δ t →
      ‖F v - F u - (v - u) • f t‖ ≤ ε := by
  by_cases hab : a < b
  swap
  · refine ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun u v t hau hvb ht _ ↦ ?_⟩
    obtain rfl : u = v := by linarith [ht.1.trans ht.2]
    simpa using hε.le
  have hI := ((hasHenstockIntervalIntegral_iff_of_lt hab).mp
    (hF b ⟨hab.le, le_rfl⟩)).integrable
  set r := hI.convergenceR ε 0
  refine ⟨fun t ↦ r (fun _ ↦ t), fun t ↦ mem_Ioi.1 (r _).prop, fun u v t hau hvb ht hδ ↦ ?_⟩
  rcases (ht.1.trans ht.2).eq_or_lt with rfl | huv
  · simpa using hε.le
  have hJ : intervalBox u v huv ≤ intervalBox a b hab :=
    (intervalBox_le_intervalBox_iff hab huv).2 ⟨hau, hvb⟩
  have htJ : (fun _ ↦ t : Fin 1 → ℝ) ∈ Box.Icc (intervalBox u v huv) :=
    mem_Icc_intervalBox.2 ht
  have htI := Box.le_iff_Icc.1 hJ htJ
  -- The box `(u, v]` tagged at `t` is a Henstock prepartition subordinate to the gauge `r`.
  have hπ : IntegrationParams.Henstock.MemBaseSet (intervalBox a b hab) 0 r
      (TaggedPrepartition.single _ _ hJ _ htI) := by
    refine ⟨(TaggedPrepartition.isSubordinate_single hJ htI).2 fun z hz ↦ ?_,
      fun _ ↦ (TaggedPrepartition.isHenstock_single_iff hJ htI).2 htJ,
      fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h Bool.false_ne_true⟩
    rw [mem_Icc_intervalBox] at hz
    refine mem_closedBall.2 ((dist_pi_le_iff (mem_Ioi.1 (r _).prop).le).2 fun i ↦ ?_)
    rw [Subsingleton.elim i 0, Real.dist_eq, abs_le]
    constructor <;> linarith [hz.1, hz.2, ht.1, ht.2]
  have hest := hI.dist_integralSum_sum_integral_le_of_memBaseSet hε hπ
  have hval : integral (intervalBox u v huv) IntegrationParams.Henstock (fun x ↦ f (x 0))
      BoxAdditiveMap.volume = F v - F u :=
    ((hasHenstockIntervalIntegral_iff_of_lt huv).mp (hasHenstockIntervalIntegral_sub_of_primitive
      hF ⟨hau, huv.le.trans hvb⟩ ⟨hau.trans huv.le, hvb⟩)).integral_eq
  rw [integralSum_single, TaggedPrepartition.single_toPrepartition, Prepartition.single_boxes,
    Finset.sum_singleton, hval, dist_eq_norm', BoxAdditiveMap.volume_apply] at hest
  simpa only [Fin.prod_univ_one, intervalBox_upper, intervalBox_lower] using hest

/-- The single-interval Saks–Henstock estimate for a primitive: there is a positive gauge `δ`
such that for every subinterval `[u, v]` of `[a, b]` with a tag `t ∈ [u, v]` and length at most
`δ t`, the increment of the primitive is within `ε` of the Riemann term `(v - u) • f t`. -/
private theorem exists_pos_forall_norm_sub_sub_smul_le
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ → ℝ, (∀ t, 0 < δ t) ∧ ∀ u v t, a ≤ u → v ≤ b → t ∈ Icc u v → v - u ≤ δ t →
      ‖F v - F u - (v - u) • f t‖ ≤ ε := by
  -- Pass to the completion, where integrability restricts to subboxes.
  let e := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := E)
  obtain ⟨δ, hδ, hest⟩ := exists_pos_forall_norm_sub_sub_smul_le_of_completeSpace
    (f := fun t ↦ e (f t)) (F := fun t ↦ e (F t))
    (fun x hx ↦ e.hasHenstockIntervalIntegral_comp_iff.2 (hF x hx)) hε
  refine ⟨δ, hδ, fun u v t hau hvb ht hδt ↦ ?_⟩
  simpa only [← map_sub, ← map_smul, e.norm_map] using hest u v t hau hvb ht hδt

/-- The increment of a primitive across `[c, x]` differs from `(x - c) • f c` by a quantity that
tends to zero as `x` tends to `c` within `[a, b]`. -/
private theorem tendsto_sub_sub_smul_of_primitive
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) {c : ℝ} (hc : c ∈ Icc a b) :
    Tendsto (fun x ↦ F x - F c - (x - c) • f c) (𝓝[Icc a b] c) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hest⟩ := exists_pos_forall_norm_sub_sub_smul_le hF (half_pos hε)
  refine ⟨δ c, hδ c, fun x hx hxc ↦ ?_⟩
  rw [Real.dist_eq] at hxc
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rcases le_total c x with hcx | hxc'
  · exact hest c x c hc.1 hx.2 ⟨le_rfl, hcx⟩ (by linarith [le_abs_self (x - c)])
  · rw [← norm_neg, show -(F x - F c - (x - c) • f c) = F c - F x - (c - x) • f c by module]
    exact hest x c c hx.1 hc.2 ⟨hxc', le_rfl⟩ (by linarith [neg_abs_le (x - c)])

/-- The indefinite Henstock integral is continuous on its interval: if `F x` is the oriented
Henstock integral of `f` on `[a, x]` for every `x ∈ [a, b]`, then `F` is continuous on
`[a, b]`. -/
theorem continuousOn_henstockPrimitive
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) :
    ContinuousOn F (Icc a b) := by
  intro c hc
  have hlin : Tendsto (fun x ↦ (x - c) • f c) (𝓝[Icc a b] c) (𝓝 0) := by
    have : Continuous fun x : ℝ ↦ (x - c) • f c := by fun_prop
    simpa using (this.continuousWithinAt (s := Icc a b) (x := c)).tendsto
  have h := ((tendsto_sub_sub_smul_of_primitive hF hc).add hlin).add_const (F c)
  simp only [sub_add_cancel, zero_add] at h
  exact h

/-- At a point at which the integrand is continuous within `[a, b]`, the indefinite Henstock
integral has derivative within `[a, b]` equal to the value of the integrand. This includes the
one-sided derivatives at the endpoints. -/
theorem hasDerivWithinAt_henstockPrimitive_of_continuousWithinAt
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) {x : ℝ}
    (hfx : ContinuousWithinAt f (Icc a b) x) : HasDerivWithinAt F (f x) (Icc a b) x := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  by_cases hx : x ∈ Icc a b
  swap
  · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [closure_Icc])]
    exact eventually_bot
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousWithinAt_iff.1 hfx ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)]
    with y hy hyx
  -- `F y - F x - (y - x) • f x` is the integral of `f - f x` on `[x, y]`.
  have hint := (hasHenstockIntervalIntegral_sub_of_primitive hF hx hy).sub
    (hasHenstockIntervalIntegral_const (f x) x y)
  rw [Real.norm_eq_abs]
  refine hint.norm_le_of_norm_le_const fun t ht ↦ ?_
  have htI : t ∈ uIcc x y := uIoc_subset_uIcc ht
  rw [← dist_eq_norm]
  refine (hfδ (uIcc_subset_Icc hx hy htI) ?_).le
  rw [Real.dist_eq]
  exact (abs_sub_left_of_mem_uIcc htI).trans_lt (by simpa [Real.dist_eq] using hyx)

/-- At an interior point of `[a, b]` at which the integrand is continuous, the indefinite
Henstock integral has derivative equal to the value of the integrand. -/
theorem hasDerivAt_henstockPrimitive_of_continuousAt
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) {x : ℝ} (hx : x ∈ Ioo a b)
    (hfx : ContinuousAt f x) : HasDerivAt F (f x) x :=
  (hasDerivWithinAt_henstockPrimitive_of_continuousWithinAt hF hfx.continuousWithinAt).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

end TauCeti.BoxIntegral
