/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import TauCeti.Dynamics.Ergodic.HomogeneousOrbit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Egorov
import TauCeti.Dynamics.Ergodic.Conservative
import TauCeti.Dynamics.Ergodic.Action.DenseOrbit
import TauCeti.MeasureTheory.Group.ErgodicExtreme
import TauCeti.Probability.Ergodic.PointwiseErgodic

/-!
# Time averages for ergodic one-parameter actions

For a bounded continuous observable, `ae_tendsto_timeAverage` gives convergence
to its mean under an ergodic probability for the flow. The time-one map can
fail to be ergodic. The convergence is uniform off a set of arbitrarily small
measure by `exists_tendstoUniformlyOn_timeAverage`. Almost every forward
tail is dense in the support by `TauCeti.ae_dense_forward_tails`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- The real time average along the action of `u` starting at `x`. -/
@[expose] noncomputable def timeAverage (u : ℝ → G) (f : X → ℝ) (T : ℝ) (x : X) : ℝ :=
  (∫ t in (0 : ℝ)..T, f (u t • x)) / T

theorem timeAverage_def (u : ℝ → G) (f : X → ℝ) (T : ℝ) (x : X) :
    timeAverage u f T x = (∫ t in (0 : ℝ)..T, f (u t • x)) / T := rfl

section Algebra

variable {u : ℝ → G} (hmul : ∀ s t, u (s + t) = u s * u t)

include hmul in
private theorem one_pow_eq_natCast (n : ℕ) : u 1 ^ n = u n := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero]
    exact mul_left_cancel (a := u 0) (by rw [← hmul, add_zero, mul_one])
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, hmul]

end Algebra

variable [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X]
  {u : ℝ → G} {f : X → ℝ} {M : ℝ}

/-- The integral of a continuous observable along a fixed time interval depends
continuously on the initial point. -/
theorem continuous_timeIntegral (hu : Continuous u) (hf : Continuous f) (a b : ℝ) :
    Continuous fun x : X ↦ ∫ t in a..b, f (u t • x) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t ↦ f (u t • x)) (by fun_prop) a b

/-- At an integer time, the average is a Birkhoff average for the time-one map.
The observable for this map is the integral over a unit interval. -/
theorem timeAverage_natCast (hu : Continuous u)
    (hmul : ∀ s t, u (s + t) = u s * u t) (hf : Continuous f) (n : ℕ) (x : X) :
    timeAverage u f n x = birkhoffAverage ℝ (u 1 • ·)
      (fun y ↦ ∫ t in (0 : ℝ)..1, f (u t • y)) n x := by
  have hc : Continuous fun t ↦ f (u t • x) := hf.comp (hu.smul continuous_const)
  let a := fun k : ℕ ↦ (k : ℝ)
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n)
    (fun k _ ↦ hc.intervalIntegrable _ _ (μ := volume))
  simp only [a, Nat.cast_succ, Nat.cast_zero] at h
  rw [timeAverage, ← h, div_eq_inv_mul]
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_iterate, one_pow_eq_natCast hmul]
  have he (t : ℝ) : u t • u k • x = u (t + k) • x := by rw [hmul, mul_smul]
  simp_rw [he]
  rw [intervalIntegral.integral_comp_add_right (fun t ↦ f (u t • x)) (k : ℝ), zero_add, add_comm]

omit [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X] in
/-- A uniform bound on the observable also bounds its averages. -/
theorem abs_timeAverage_le (hb : ∀ x, ‖f x‖ ≤ M) (u : ℝ → G)
    {T : ℝ} (hT : 0 < T) (x : X) : |timeAverage u f T x| ≤ M := by
  rw [timeAverage, abs_div, abs_of_pos hT, div_le_iff₀ hT]
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hT] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (f := fun t ↦ f (u t • x)) fun _ _ ↦ hb _)

/-- Shifting the starting point changes only the ends of the integration interval. -/
theorem dist_timeAverage_smul_le (hu : Continuous u)
    (hmul : ∀ s t, u (s + t) = u s * u t) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    {T : ℝ} (hT : 0 < T) (s : ℝ) (x : X) :
    dist (timeAverage u f T (u s • x)) (timeAverage u f T x) ≤ 2 * (M * |s|) / T := by
  let q := fun t ↦ f (u t • x)
  have hc : Continuous q := hf.comp (hu.smul continuous_const)
  have hi (a b : ℝ) := hc.intervalIntegrable a b (μ := volume)
  have he : (∫ t in s..T + s, q t) - (∫ t in (0 : ℝ)..T, q t) =
      (∫ t in T..T + s, q t) - ∫ t in (0 : ℝ)..s, q t := by
    linarith [intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s (T + s)),
      intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T (T + s))]
  have bound (a : ℝ) : |∫ t in a..a + s, q t| ≤ M * |s| := by
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + s)
        (f := q) fun _ _ ↦ hb _)
  rw [Real.dist_eq, timeAverage, timeAverage, ← sub_div, abs_div, abs_of_pos hT]
  have hq (t : ℝ) : f (u t • u s • x) = q (t + s) := by simp [q, hmul, mul_smul]
  simp_rw [hq]
  rw [intervalIntegral.integral_comp_add_right q s, zero_add, he, two_mul]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (bound T) (by simpa using bound 0))) hT.le

/-- Rounding the averaging time down to the nearest integer gives a uniform error
of at most `2 M / T`. -/
theorem dist_timeAverage_floor_le (hu : Continuous u) (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ M) {T : ℝ} (hT : 1 ≤ T) (x : X) :
    dist (timeAverage u f T x) (timeAverage u f ⌊T⌋₊ x) ≤ 2 * M / T := by
  let n := (⌊T⌋₊ : ℝ)
  let q := fun t ↦ f (u t • x)
  let b := timeAverage u f n x
  have hn : 0 < n := Nat.cast_pos.mpr (Nat.floor_pos.mpr hT)
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hM := (norm_nonneg _).trans (hb x)
  have hdiff : |T - n| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hT'.le))]
    exact (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one T)).le
  have hc : Continuous q := hf.comp (hu.smul continuous_const)
  have he : timeAverage u f T x - b = ((∫ t in n..T, q t) - (T - n) * b) / T := by
    have hb' : n * b = ∫ t in (0 : ℝ)..n, q t := mul_div_cancel₀ _ hn.ne'
    rw [sub_mul, hb', ← intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable 0 T) (hc.intervalIntegrable 0 n)]
    change (∫ t in (0 : ℝ)..T, q t) / T - b = _
    field_simp
    ring
  rw [Real.dist_eq, he, abs_div, abs_of_pos hT', two_mul]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ ?_)) hT'.le
  · rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ ↦ hb _)).trans
      (mul_le_of_le_one_right hM hdiff)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hdiff).trans (abs_timeAverage_le hb u hn x)

/-- It suffices to test convergence at the integer endpoints. -/
theorem tendsto_timeAverage_of_natCast (hu : Continuous u) (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ M) {x : X} {b : ℝ}
    (hx : Tendsto (fun n : ℕ ↦ timeAverage u f n x) atTop (𝓝 b)) :
    Tendsto (fun T ↦ timeAverage u f T x) atTop (𝓝 b) := by
  refine (hx.comp tendsto_nat_floor_atTop).congr_dist ?_
  refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_
    ((tendsto_const_nhds (x := 2 * M)).div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  rw [dist_comm]
  exact dist_timeAverage_floor_le hu hf hb hT x

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem integral_timeIntegral_one (hu : Continuous u) (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ M) (hi : ∀ t, MeasurePreserving (u t • ·) μ μ) :
    (∫ x, ∫ t in (0 : ℝ)..1, f (u t • x) ∂volume ∂μ) = ∫ x, f x ∂μ := by
  let F : X → ℝ → ℝ := fun x t ↦ f (u t • x)
  have hF : Continuous (Function.uncurry F) :=
    hf.comp ((hu.comp continuous_snd).smul continuous_fst)
  have hint : Integrable (Function.uncurry F) (μ.prod (volume.restrict (Ioc 0 1))) :=
    .of_bound hF.aestronglyMeasurable M (.of_forall fun _ ↦ hb _)
  have h (t : ℝ) : (∫ x, F x t ∂μ) = ∫ x, f x ∂μ :=
    (hi t).integral_comp (MeasurableEquiv.smul (u t)).measurableEmbedding f
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  rw [integral_integral_swap hint]
  simp [h]

/-- The discrete time averages of a unit-interval observable converge to the space
mean for a flow-ergodic probability. The time-one transformation may have more
invariant events than the full flow. -/
theorem ae_tendsto_timeAverage_natCast (hu : Continuous u)
    (hmul : ∀ s t, u (s + t) = u s * u t) [ErgodicSMul (Subgroup.oneParameterRange u hmul) X μ]
    (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ timeAverage u f n x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  let U := Subgroup.oneParameterRange u hmul
  have hi (t : ℝ) : MeasurePreserving (u t • ·) μ μ :=
    measurePreserving_smul (⟨u t, t, rfl⟩ : U) μ
  let T : X → X := (u 1 • ·)
  let F := fun x : X ↦ ∫ t in (0 : ℝ)..1, f (u t • x)
  let L := μ[F | MeasurableSpace.invariants T]
  have hF : Integrable F μ := by
    refine .of_bound (continuous_timeIntegral hu hf 0 1).aestronglyMeasurable M
      (.of_forall fun x ↦ ?_)
    simpa only [Real.norm_eq_abs, timeAverage, div_one] using abs_timeAverage_le hb u one_pos x
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ timeAverage u f n x) atTop (𝓝 (L x)) := by
    simp_rw [timeAverage_natCast hu hmul hf]
    exact (hi 1).ae_tendsto_birkhoffAverage_condExp hF
  have hL : Measurable L :=
    (stronglyMeasurable_condExp.mono (MeasurableSpace.invariants_le T)).measurable
  have hinv (g : U) : L ∘ (g • ·) =ᵐ[μ] L := by
    obtain ⟨s, hs⟩ := (Subgroup.mem_oneParameterRange u hmul).mp g.property
    change L ∘ (g.val • ·) =ᵐ[μ] L
    rw [← hs]
    filter_upwards [ht, (hi s).quasiMeasurePreserving.ae ht] with x hx hxs
    refine tendsto_nhds_unique (hxs.congr_dist ?_) hx
    refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_
      ((tendsto_const_nhds (x := 2 * (M * |s|))).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact dist_timeAverage_smul_le hu hmul hf hb (Nat.cast_pos.mpr hn) s x
  obtain ⟨b, h⟩ := ErgodicSMul.ae_eq_const_of_forall_ae_eq_comp_smul₀ U hL.nullMeasurable hinv
  have he : (∫ y, f y ∂μ) = b := by
    rw [← integral_timeIntegral_one hu hf hb hi]
    exact (integral_condExp (MeasurableSpace.invariants_le T) (μ := μ) (f := F)).symm.trans
      ((integral_congr_ae h).trans (by simp [Function.const]))
  rw [he]
  filter_upwards [ht, h] with x hx heq
  exact (show L x = b from heq) ▸ hx

/-- The real-time pointwise ergodic theorem for a bounded continuous observable
on an ergodic one-parameter action. -/
theorem ae_tendsto_timeAverage (hu : Continuous u)
    (hmul : ∀ s t, u (s + t) = u s * u t) [ErgodicSMul (Subgroup.oneParameterRange u hmul) X μ]
    (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M) :
    ∀ᵐ x ∂μ, Tendsto (fun T ↦ timeAverage u f T x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  filter_upwards [ae_tendsto_timeAverage_natCast (μ := μ) hu hmul hf hb] with x hx
  exact tendsto_timeAverage_of_natCast hu hf hb hx

/-- After removing a set of arbitrarily small measure, the real time averages
converge uniformly in the starting point. -/
theorem exists_tendstoUniformlyOn_timeAverage (hu : Continuous u)
    (hmul : ∀ s t, u (s + t) = u s * u t) [ErgodicSMul (Subgroup.oneParameterRange u hmul) X μ]
    (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M) {ε : ENNReal} (hε : 0 < ε) :
    ∃ Q : Set X, MeasurableSet Q ∧ μ Qᶜ ≤ ε ∧
      TendstoUniformlyOn (timeAverage u f) (fun _ ↦ ∫ y, f y ∂μ) atTop Q := by
  have hm (n : ℕ) : AEStronglyMeasurable (timeAverage u f n) μ :=
    ((continuous_timeIntegral hu hf 0 n).div_const _).aestronglyMeasurable
  obtain ⟨E, hE, hμE, h⟩ := tendstoUniformlyOn_of_ae_tendsto' hm
    (g := fun _ ↦ ∫ y, f y ∂μ) (ae_tendsto_timeAverage_natCast hu hmul hf hb) hε
  refine ⟨Eᶜ, hE.compl, by simpa, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro δ hδ
  have h₁ := tendsto_nat_floor_atTop (α := ℝ) |>.eventually
    (Metric.tendstoUniformlyOn_iff.mp h (δ / 2) (half_pos hδ))
  have h₂ := ((tendsto_const_nhds (x := 2 * M)).div_atTop tendsto_id).eventually
    (gt_mem_nhds (half_pos hδ))
  filter_upwards [h₁, h₂, eventually_ge_atTop (1 : ℝ)] with T hT hT' hT1
  intro x hx
  have hround := (dist_timeAverage_floor_le hu hf hb hT1 x).trans_lt hT'
  rw [dist_comm] at hround
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hT x hx) hround).trans_eq (add_halves δ))

end MulAction

namespace TauCeti

open _root_.MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G]
  [MulAction G X] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [ContinuousSMul G X] {u : ℝ → G}
  (hm : ∀ s t, u (s + t) = u s * u t)
  {η : Measure X} [IsProbabilityMeasure η]

/-- For an ergodic probability almost every forward tail is dense
in the support. Recurrence under the time-one map gives this property
even if the time-one map is not ergodic. -/
theorem ae_dense_forward_tails [ErgodicSMul (Subgroup.oneParameterRange u hm) X η] :
    ∀ᵐ y ∂η, ∀ T : ℝ, η.support ⊆ _root_.closure ((fun t ↦ u t • y) '' Ici T) := by
  let U := Subgroup.oneParameterRange u hm
  have hp : MeasurePreserving (u 1 • ·) η η :=
    measurePreserving_smul (⟨u 1, (Subgroup.mem_oneParameterRange u hm).mpr ⟨1, rfl⟩⟩ : U) η
  filter_upwards [MeasureTheory.ae_closure_orbit_eq_support U (μ := η),
    hp.conservative.ae_frequently_mem_inter MeasurableSet.univ] with y hd hr
  intro T
  rw [← hd, orbit_oneParameterRange]
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨s, rfl⟩
  apply mem_closure_iff_nhds.mpr
  intro V hv
  have hv' := (continuous_const_smul (u s)).continuousAt hv
  obtain ⟨n, hn, ht⟩ := ((hr (mem_univ _) _ hv').and_eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (T - s)))).exists
  rw [smul_iterate, MulAction.one_pow_eq_natCast hm] at hn
  exact ⟨_, hn.2, s + n, by rw [mem_Ici]; linarith, by simp [hm, mul_smul]⟩

end TauCeti
