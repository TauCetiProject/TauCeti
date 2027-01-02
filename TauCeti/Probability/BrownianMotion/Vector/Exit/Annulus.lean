/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.Probability.BrownianMotion.Vector.Exit.Harmonic
import TauCeti.Probability.BrownianMotion.Vector.Exit.Kernel
import TauCeti.Probability.BrownianMotion.Vector.Recurrence
import TauCeti.Probability.Process.HittingTime.Exit
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# The exit of Brownian motion from an annulus

Let `W` be a Brownian motion in a real inner product space `E` of finite dimension `d`, let `a` be a
point of `E`, and let `0 < r < R`. The path `x + W` started at a distance `ρ ∈ [r, R]` from `a`
almost surely leaves the annulus `{y | r < dist y a < R}` through one of its two boundary spheres.
The probability of leaving it through the inner sphere is

* `log (R / ρ) / log (R / r)` if `d = 2`, and
* `(ρ ^ (2 - d) - R ^ (2 - d)) / (r ^ (2 - d) - R ^ (2 - d))` if `d ≠ 2`.

If `d ≥ 3`, letting `R` tend to infinity shows that the path ever reaches the closed ball of radius
`r` about `a` with probability `(r / ρ) ^ (d - 2)`. In dimensions one and two this probability is
one, because Brownian motion is recurrent.

The probabilities come from the radial harmonic functions `log (dist y a)` and
`dist y a ^ (2 - d)`: the mean of such a function at the exit position is its value at the starting
point.

The annulus is written `ball a R \ closedBall a r`, and its exit time is
`Function.hittingAfter (fun t ↦ x + W t ω) (ball a R \ closedBall a r)ᶜ 0`.

## Main results

* `TauCeti.Probability.IsBrownian.ae_dist_stoppedValue_hittingAfter_compl_annulus`: the exit
  position is almost surely on one of the two boundary spheres.
* `TauCeti.Probability.IsBrownian.measureReal_dist_stoppedValue_annulus_eq_of_finrank_eq_two` and
  `TauCeti.Probability.IsBrownian.measureReal_dist_stoppedValue_annulus_eq_of_finrank_ne_two`: the
  probability of leaving the annulus through the inner sphere.
* `TauCeti.Probability.IsBrownian.measureReal_exists_dist_le`: the probability of ever reaching a
  ball, in every dimension.

## References

* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Theorem 3.18 and
  Corollary 3.19.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Topology

namespace TauCeti.Probability.IsBrownian

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {W : ℝ≥0 → Ω → E} {a x : E} {r R : ℝ}

/-- A Brownian motion started at a distance between `r` and `R` from `a` almost surely leaves the
annulus `{y | r < dist y a < R}` at a point whose distance to `a` is `r` or `R`. -/
theorem ae_dist_stoppedValue_hittingAfter_compl_annulus [Nontrivial E] (hW : IsBrownian W P)
    (hx : dist x a ∈ Icc r R) :
    ∀ᵐ ω ∂P, dist (stoppedValue (fun t ω ↦ x + W t ω) (fun ω ↦
        Function.hittingAfter (fun t ↦ x + W t ω) (ball a R \ closedBall a r)ᶜ 0) ω) a = r ∨
      dist (stoppedValue (fun t ω ↦ x + W t ω) (fun ω ↦
        Function.hittingAfter (fun t ↦ x + W t ω) (ball a R \ closedBall a r)ᶜ 0) ω) a = R := by
  have hD : IsOpen (ball a R \ closedBall a r) := isOpen_ball.sdiff isClosed_closedBall
  filter_upwards [hW.ae_continuous, hW.eval_zero_ae_eq_zero,
    hW.toIsPreBrownian.ae_hittingAfter_compl_ne_top (isBounded_ball.subset sdiff_subset) x]
    with ω hc h0 hfin
  have hXc : Continuous fun t ↦ x + W t ω := continuous_const.add hc
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hfin
  rw [stoppedValue_of_eq (τ := fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω)
    (ball a R \ closedBall a r)ᶜ 0) hs.symm]
  -- Up to the exit time the distance to `a` is between `r` and `R`, and then it is not in `(r, R)`.
  have hmem : dist (x + W s ω) a ∈ Icc r R := by
    by_cases hxD : x ∈ ball a R \ closedBall a r
    · refine closure_minimal (t := (dist · a) ⁻¹' Icc r R) (fun y hy ↦ ?_)
        (isClosed_Icc.preimage (by fun_prop))
        (hXc.mem_closure_of_le_hittingAfter_compl (X := fun t ω ↦ x + W t ω)
          (subset_closure (by simpa [h0] using hxD)) zero_le hs.le)
      exact ⟨(not_le.1 hy.2).le, (mem_ball.1 hy.1).le⟩
    · have hs0 : s = 0 := WithTop.coe_injective
        (hs.trans (Function.hittingAfter_eq_start (by simpa [h0] using hxD)))
      simpa [hs0, h0] using hx
  have hnot : x + W s ω ∈ (ball a R \ closedBall a r)ᶜ := by
    have h := hD.isClosed_compl.hittingAfter_mem_set_of_isRightContinuous_of_ne_top
      (X := fun t ω ↦ x + W t ω) hXc.isRightContinuous hfin
    simpa only [← hs, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using h
  refine hmem.1.eq_or_lt.imp Eq.symm fun h ↦ hmem.2.eq_or_lt.resolve_right fun h' ↦ hnot ?_
  exact ⟨mem_ball.2 h', fun hle ↦ h.not_ge (mem_closedBall.1 hle)⟩

/-- The event of leaving the annulus through the inner sphere is null-measurable. -/
private theorem nullMeasurableSet_dist_stoppedValue_eq (hW : IsBrownian W P) (a x : E) (r R : ℝ) :
    NullMeasurableSet {ω | dist (stoppedValue (fun t ω ↦ x + W t ω) (fun ω ↦
      Function.hittingAfter (fun t ↦ x + W t ω) (ball a R \ closedBall a r)ᶜ 0) ω) a = r} P := by
  have := hW.isProbabilityMeasure
  have hD : MeasurableSet (ball a R \ closedBall a r)ᶜ :=
    (measurableSet_ball.diff measurableSet_closedBall).compl
  exact (hD.aemeasurable_stoppedValue_hittingAfter
    (fun t ↦ (hW.aemeasurable t).aestronglyMeasurable.const_add x)
    (hW.ae_continuous.mono fun ω h ↦ continuous_const.add h) 0).nullMeasurable
      (isClosed_eq (f := (dist · a)) (by fun_prop) continuous_const).measurableSet

/-- If `y ↦ h (dist y a)` is harmonic away from `a`, then the probability `p` of leaving the annulus
through the inner sphere satisfies `p * h r + (1 - p) * h R = h (dist x a)`. -/
private theorem measureReal_mul_sub_eq (hW : IsBrownian W P) (hr : 0 < r)
    (hx : dist x a ∈ Icc r R) {h : ℝ → ℝ} (hh : HarmonicOnNhd (fun y ↦ h (dist y a)) {a}ᶜ) :
    P.real {ω | dist (stoppedValue (fun t ω ↦ x + W t ω) (fun ω ↦
      Function.hittingAfter (fun t ↦ x + W t ω) (ball a R \ closedBall a r)ᶜ 0) ω) a = r} *
        (h r - h R) = h (dist x a) - h R := by
  have := hW.isProbabilityMeasure
  have : Nontrivial E := ⟨x, a, dist_pos.1 (hr.trans_le hx.1)⟩
  have hsub : closure (ball a R \ closedBall a r) ⊆ {a}ᶜ := by
    have hcl : closure (ball a R \ closedBall a r) ⊆ {y | r ≤ dist y a} :=
      closure_minimal (fun y hy ↦ (not_le.1 (mem_closedBall.not.1 hy.2)).le)
        (isClosed_le (by fun_prop) (by fun_prop))
    refine hcl.trans fun y hy hya ↦ ?_
    rw [mem_ofPred_eq, mem_singleton_iff.1 hya, dist_self] at hy
    exact hr.not_ge hy
  have hmean := hW.integral_comp_stoppedValue_hittingAfter_compl_of_harmonicOnNhd
    (isOpen_ball.sdiff isClosed_closedBall) (isBounded_ball.subset sdiff_subset)
    (hh.contDiffOn.continuousOn.mono hsub) (hh.mono (subset_closure.trans hsub)) x
  have hA := hW.nullMeasurableSet_dist_stoppedValue_eq a x r R
  set A := {ω | dist (stoppedValue (fun t ω ↦ x + W t ω) (fun ω ↦
    Function.hittingAfter (fun t ↦ x + W t ω) (ball a R \ closedBall a r)ᶜ 0) ω) a = r}
  rw [integral_congr_ae (g := fun ω ↦ h R + A.indicator (fun _ ↦ h r - h R) ω) ?_,
    integral_add (integrable_const _) ((integrable_const _).indicator₀ hA), integral_indicator₀ hA,
    setIntegral_const, integral_const, probReal_univ, one_smul, smul_eq_mul] at hmean
  · linarith
  filter_upwards [hW.ae_dist_stoppedValue_hittingAfter_compl_annulus hx] with ω hω
  by_cases hωA : ω ∈ A
  · rw [indicator_of_mem hωA, add_sub_cancel]
    exact congrArg h hωA
  · rw [indicator_of_notMem hωA, add_zero]
    exact congrArg h (hω.resolve_left hωA)

omit [FiniteDimensional ℝ E] in
/-- **Exit probabilities of an annulus in the plane.** Let `0 < r < R`. A planar Brownian motion
started at a distance `ρ ∈ [r, R]` from `a` leaves the annulus `{y | r < dist y a < R}` through the
inner sphere with probability `log (R / ρ) / log (R / r)`. -/
theorem measureReal_dist_stoppedValue_annulus_eq_of_finrank_eq_two (hW : IsBrownian W P)
    (hE : Module.finrank ℝ E = 2) (hr : 0 < r) (hrR : r < R) (hx : dist x a ∈ Icc r R) :
    P.real {ω | dist (stoppedValue (fun t ω ↦ x + W t ω) (fun ω ↦
      Function.hittingAfter (fun t ↦ x + W t ω) (ball a R \ closedBall a r)ᶜ 0) ω) a = r} =
        Real.log (R / dist x a) / Real.log (R / r) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (hE ▸ two_pos)
  have h := hW.measureReal_mul_sub_eq hr hx (h := Real.log) (by
    simpa only [dist_eq_norm] using harmonicOnNhd_log_norm_sub_of_finrank_eq_two hE a)
  have hR := hr.trans hrR
  rw [eq_div_iff (Real.log_pos ((one_lt_div hr).2 hrR)).ne', Real.log_div hR.ne' hr.ne',
    Real.log_div hR.ne' (hr.trans_le hx.1).ne']
  linarith

/-- **Exit probabilities of an annulus in dimension `d ≠ 2`.** Let `0 < r < R`. A Brownian motion
started at a distance `ρ ∈ [r, R]` from `a` leaves the annulus `{y | r < dist y a < R}` through the
inner sphere with probability `(ρ ^ (2 - d) - R ^ (2 - d)) / (r ^ (2 - d) - R ^ (2 - d))`. -/
theorem measureReal_dist_stoppedValue_annulus_eq_of_finrank_ne_two (hW : IsBrownian W P)
    (hE : Module.finrank ℝ E ≠ 2) (hr : 0 < r) (hrR : r < R) (hx : dist x a ∈ Icc r R) :
    P.real {ω | dist (stoppedValue (fun t ω ↦ x + W t ω) (fun ω ↦
      Function.hittingAfter (fun t ↦ x + W t ω) (ball a R \ closedBall a r)ᶜ 0) ω) a = r} =
        (dist x a ^ (2 - Module.finrank ℝ E : ℝ) - R ^ (2 - Module.finrank ℝ E : ℝ)) /
          (r ^ (2 - Module.finrank ℝ E : ℝ) - R ^ (2 - Module.finrank ℝ E : ℝ)) := by
  have h := hW.measureReal_mul_sub_eq hr hx (h := (· ^ (2 - Module.finrank ℝ E : ℝ))) (by
    simpa only [dist_eq_norm] using harmonicOnNhd_norm_sub_rpow_two_sub_finrank a)
  have hs : (2 - Module.finrank ℝ E : ℝ) ≠ 0 := sub_ne_zero.2 (mod_cast hE.symm)
  exact (eq_div_iff (sub_ne_zero.2 fun he ↦ hrR.ne
    (Real.rpow_left_injOn hs hr.le (hr.trans hrR).le he))).2 h

/-- If the outer radius of the annulus tends to infinity, then the probability of leaving it through
the inner sphere tends to the probability of ever reaching the inner ball. -/
private theorem tendsto_measureReal_dist_stoppedValue_eq [Nontrivial E] (hW : IsBrownian W P)
    (hx : r ≤ dist x a) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hxR : ∀ n, dist x a ≤ R n) :
    Tendsto (fun n ↦ P.real {ω | dist (stoppedValue (fun t ω ↦ x + W t ω) (fun ω ↦
        Function.hittingAfter (fun t ↦ x + W t ω) (ball a (R n) \ closedBall a r)ᶜ 0) ω) a = r})
      atTop (𝓝 (P.real {ω | ∃ t, dist (x + W t ω) a ≤ r})) := by
  have := hW.isProbabilityMeasure
  set H := {ω | ∃ t, dist (x + W t ω) a ≤ r}
  let A : ℕ → Set Ω := fun n ↦ {ω | dist (stoppedValue (fun t ω ↦ x + W t ω) (fun ω ↦
    Function.hittingAfter (fun t ↦ x + W t ω) (ball a (R n) \ closedBall a r)ᶜ 0) ω) a = r}
  have hH : NullMeasurableSet H P := by
    have h := (isClosed_closedBall (x := a) (ε := r)).isOpen_compl.measurableSet
      |>.nullMeasurableSet_forall_mem (X := fun t ω ↦ x + W t ω)
        (fun t ↦ (hW.aemeasurable t).aestronglyMeasurable.const_add x)
        (hW.ae_continuous.mono fun ω h ↦ continuous_const.add h) MeasurableSet.univ
    convert h.compl using 1
    ext ω
    simp [H]
  have hAH (n : ℕ) : A n ⊆ H := fun ω hω ↦ ⟨_, (mem_ofPred_eq.le hω).le⟩
  -- A path that reaches the ball at the time `t` leaves through the inner sphere each annulus whose
  -- outer sphere it has not reached up to this time.
  have hev : ∀ᵐ ω ∂P.restrict H, ∀ᶠ n in atTop, ω ∈ A n := by
    rw [ae_restrict_iff'₀ hH]
    filter_upwards [hW.ae_continuous, ae_all_iff.2 fun n ↦
      hW.ae_dist_stoppedValue_hittingAfter_compl_annulus ⟨hx, hxR n⟩] with ω hc hω ⟨t, ht⟩
    have hXc : Continuous fun t ↦ dist (x + W t ω) a := by fun_prop
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := t)).bddAbove_image hXc.continuousOn
    filter_upwards [hR.eventually_gt_atTop B] with n hn
    refine (hω n).resolve_right fun h ↦ hn.not_ge (h.symm.trans_le (hB ⟨_, ⟨zero_le, ?_⟩, rfl⟩))
    exact WithTop.untopA_le (Function.hittingAfter_le_of_mem zero_le fun hm ↦ hm.2 ht)
  have h := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_of_ae_eventually_mem hev)
  rw [Measure.restrict_apply_univ] at h
  refine h.congr fun n ↦ ?_
  rw [Function.comp_apply, Measure.restrict_apply₀' hH, inter_eq_left.2 (hAH n), measureReal_def]

/-- **Hitting probabilities of balls.** In dimension `d`, a Brownian motion started at a distance
`ρ ≥ r > 0` from `a` ever reaches the closed ball of radius `r` about `a` with probability
`(r / ρ) ^ (d - 2)`. The subtraction is truncated: if `d ≤ 2`, the probability is one. -/
theorem measureReal_exists_dist_le (hW : IsBrownian W P) (hr : 0 < r) (hx : r ≤ dist x a) :
    P.real {ω | ∃ t, dist (x + W t ω) a ≤ r} = (r / dist x a) ^ (Module.finrank ℝ E - 2) := by
  have := hW.isProbabilityMeasure
  rcases le_or_gt (Module.finrank ℝ E) 2 with hE | hE
  · rw [Nat.sub_eq_zero_of_le hE, pow_zero, measureReal_def, ENNReal.toReal_eq_one_iff,
      ← measure_univ (μ := P)]
    refine measure_congr (eventuallyEqSet_univ.2 ?_)
    filter_upwards [hW.toIsPreBrownian.ae_forall_dense_image_Ici hE] with ω hω
    obtain ⟨_, ⟨t, -, rfl⟩, ht⟩ := (hω 0).exists_dist_lt (a - x) hr
    rw [dist_comm, ← dist_add_left x, add_sub_cancel] at ht
    exact ⟨t, ht.le⟩
  have : Nontrivial E := ⟨x, a, dist_pos.1 (hr.trans_le hx)⟩
  have hxR (n : ℕ) : dist x a < dist x a + (n + 1) := lt_add_of_pos_right _ (by positivity)
  have hR : Tendsto (fun n : ℕ ↦ dist x a + (n + 1)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hpow : Tendsto (fun n : ℕ ↦ (dist x a + (n + 1)) ^ (2 - Module.finrank ℝ E : ℝ)) atTop
      (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_neg_atTop (sub_pos.2 (Nat.cast_lt (α := ℝ).2 hE))).comp hR
  have hform := (tendsto_const_nhds (x := dist x a ^ (2 - Module.finrank ℝ E : ℝ))).sub hpow
    |>.div (tendsto_const_nhds.sub hpow)
      (by simpa using (Real.rpow_pos_of_pos hr (2 - Module.finrank ℝ E : ℝ)).ne')
  rw [tendsto_nhds_unique (hW.tendsto_measureReal_dist_stoppedValue_eq hx hR fun n ↦ (hxR n).le)
    (hform.congr fun n ↦ (hW.measureReal_dist_stoppedValue_annulus_eq_of_finrank_ne_two hE.ne' hr
      (hx.trans_lt (hxR n)) ⟨hx, (hxR n).le⟩).symm), sub_zero, sub_zero,
    ← Real.div_rpow dist_nonneg hr.le, ← inv_div, Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity), neg_sub, ← Real.rpow_natCast, Nat.cast_sub hE.le,
    Nat.cast_ofNat]

end TauCeti.Probability.IsBrownian
