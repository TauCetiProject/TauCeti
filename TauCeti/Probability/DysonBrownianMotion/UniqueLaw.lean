/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.Basic
public import TauCeti.Probability.DysonBrownianMotion.Basic
public import TauCeti.Probability.DysonBrownianMotion.Truncation
public import TauCeti.Probability.Process.Filtration.NullAugmentation
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.DysonBrownianMotion.Adapted
import TauCeti.Probability.Process.PathLaw.Continuous

/-!
# Adaptedness and uniqueness in law for the Dyson system

Every solution of the Dyson system is the limit of the solutions of the truncated equations with
the same start and the same driving path. This holds path by path, from every start at which a
solution exists, including starts with coincident coordinates. Since the truncated solutions are
measurable functions of the driving path up to the present time, so is the limit. Hence a solution
is adapted to the null-augmented filtration of its driving noise (it is a strong solution), and
its law is determined by the law of the driving noise. No stochastic integral is used, and
existence of solutions is not claimed.

The limit rests on an explicit bound: the Euclidean distance between a Dyson trajectory and its
truncation, at any time up to `t`, is at most `2 ∫₀ᵗ ∑ᵢ |Fᵢ(X) - Fᵢ^ε(X)|`, where `F` is the Dyson
drift and `F^ε` its truncation. This uses only that the truncated drift is dissipative. The
integrand vanishes as soon as `ε` is below the smallest gap of `X`, and it is dominated by the
inverse gaps of `X`, which are integrable.

## Main definitions

* `TauCeti.Probability.dysonSolutionMap`: the limit of the truncated solutions, as a function of
  the start and the continuous driving path.

## Main results

* `TauCeti.Probability.IsDysonPath.sqrt_sum_sub_truncatedDysonPath_sq_le`: the distance between a
  Dyson trajectory and its truncation is bounded by the integrated drift error.
* `TauCeti.Probability.IsDysonPath.intervalIntegrable_sum_abs_dysonDrift_sub` and
  `TauCeti.Probability.IsDysonPath.tendsto_integral_sum_abs_dysonDrift_sub`: the drift error is
  integrable, and its integral tends to zero with the cutoff.
* `TauCeti.Probability.IsDysonPath.tendstoLocallyUniformly_truncatedDysonPath` and
  `TauCeti.Probability.IsDysonPath.tendsto_truncatedDysonPath`: the truncated trajectories converge
  to the Dyson trajectory, locally uniformly in time and at each time.
* `TauCeti.Probability.IsDysonPath.eq_dysonSolutionMap`: a Dyson trajectory is the value of
  `dysonSolutionMap` at its driving path.
* `TauCeti.Probability.measurable_dysonSolutionMap`: the value of `dysonSolutionMap` at time `t` is
  measurable in the start and the driving path up to time `t`.
* `TauCeti.Probability.IsDysonSolution.measurable_nullAugment`: a solution is adapted to the
  null-augmented filtration of the driving noise.
* `TauCeti.Probability.IsDysonSolution.identDistrib`: if two driving noises have the same law,
  then so do the solutions, also when they live on different probability spaces.
* `TauCeti.Probability.IsDysonSolution.identDistrib_of_isBrownianVector`: uniqueness in law for
  the Dyson system driven by Brownian motion.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §4.3.1, Lemma 4.3.3 and Proposition 4.3.5.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace TauCeti.Probability

variable {n : ℕ} {x : Fin n → ℝ} {w : ℝ≥0 → Fin n → ℝ} {X : ℝ≥0 → Fin n → ℝ}

/-! ### Comparison with the truncated trajectories -/

/-- A coordinate distance is at most the Euclidean distance. -/
private theorem abs_sub_le_sqrt_sum_sq (u v : Fin n → ℝ) (i : Fin n) :
    |u i - v i| ≤ √(∑ j, (u j - v j) ^ 2) :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun j ↦ (u j - v j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- A pointwise sum of interval integrable functions is interval integrable. -/
private theorem intervalIntegrable_sum {f : Fin n → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun s ↦ ∑ i, f i s) volume a b := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ ↦ hf i

/-- The truncated drift is continuous along a continuous trajectory, hence interval integrable. -/
private theorem intervalIntegrable_truncatedDysonDrift_comp {ε : ℝ} (hε : 0 < ε)
    (hX : Continuous X) (i : Fin n) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ truncatedDysonDrift ε n (X s.toNNReal) i) volume a b :=
  ((continuous_apply i).comp ((continuous_truncatedDysonDrift hε n).comp
    (hX.comp continuous_real_toNNReal))).intervalIntegrable a b

namespace IsDysonPath

/-- The total drift error made by truncating at level `ε` along a Dyson trajectory is
interval integrable. -/
theorem intervalIntegrable_sum_abs_dysonDrift_sub (hX : IsDysonPath n x w X) {ε : ℝ}
    (hε : 0 < ε) (t : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ ↦ ∑ i,
      |dysonDrift n (X s.toNNReal) i - truncatedDysonDrift ε n (X s.toNNReal) i|) volume 0 t :=
  intervalIntegrable_sum fun i ↦ ((hX.intervalIntegrable_dysonDrift t i).sub
    (intervalIntegrable_truncatedDysonDrift_comp hε hX.continuous i 0 t)).abs

/-- The squared distance between a Dyson trajectory and its truncation is at most twice the
integral of the drift error paired with the distance. -/
private theorem sum_sub_truncatedDysonPath_sq_le_integral (hX : IsDysonPath n x w X) {ε : ℝ}
    (hε : 0 < ε) (t : ℝ≥0) :
    ∑ i, (X t i - truncatedDysonPath hε n x w hX.continuous_driving t i) ^ 2 ≤
      2 * ∫ s in (0 : ℝ)..t, ∑ i,
        |dysonDrift n (X s.toNNReal) i - truncatedDysonDrift ε n (X s.toNNReal) i| *
          |X s.toNNReal i - truncatedDysonPath hε n x w hX.continuous_driving s.toNNReal i| := by
  set Z := truncatedDysonPath hε n x w hX.continuous_driving with hZ
  have hZc : Continuous Z := continuous_truncatedDysonPath hε n x w hX.continuous_driving
  have hdiff (i : Fin n) : ContinuousOn (fun s : ℝ ↦ X s.toNNReal i - Z s.toNNReal i)
      (uIcc 0 (t : ℝ)) :=
    (((continuous_apply i).comp (hX.continuous.comp continuous_real_toNNReal)).sub
      ((continuous_apply i).comp (hZc.comp continuous_real_toNNReal))).continuousOn
  have h0 (i : Fin n) : X 0 i - Z 0 i = 0 := by
    rw [hZ, hX.eval_zero, truncatedDysonPath_eval_zero, sub_self]
  have hid := TauCeti.intervalIntegral.sum_sub_sq_eq_of_eq_add_integral
    (Finset.univ : Finset (Fin n)) (x := x) (y := x) (w := fun s i ↦ w s.toNNReal i)
    (X := fun s ↦ X s.toNNReal) (Y := fun s ↦ Z s.toNNReal) (t₀ := 0) (t₁ := 0) (t₂ := t)
    (F := fun s ↦ dysonDrift n (X s.toNNReal))
    (G := fun s ↦ truncatedDysonDrift ε n (Z s.toNNReal))
    (fun i _ ↦ .refl) (fun i _ ↦ hX.intervalIntegrable_dysonDrift t i)
    (fun i _ ↦ .refl) (fun i _ ↦ intervalIntegrable_truncatedDysonDrift_comp hε hZc i 0 t)
    (fun s hs i _ ↦ by
      rw [uIcc_of_le t.coe_nonneg] at hs
      simpa only [Real.coe_toNNReal s hs.1] using hX.eq_integral s.toNNReal i)
    (fun s hs i _ ↦ by
      rw [uIcc_of_le t.coe_nonneg] at hs
      simpa only [Real.coe_toNNReal s hs.1] using
        truncatedDysonPath_eq_integral hε n x w hX.continuous_driving s.toNNReal i)
  simp only [Real.toNNReal_coe, Real.toNNReal_zero, h0, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, sub_zero] at hid
  rw [hid]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on t.coe_nonneg
    (intervalIntegrable_sum fun i ↦ ((hX.intervalIntegrable_dysonDrift t i).sub
      (intervalIntegrable_truncatedDysonDrift_comp hε hZc i 0 t)).mul_continuousOn (hdiff i))
    (intervalIntegrable_sum fun i ↦ ((hX.intervalIntegrable_dysonDrift t i).sub
      (intervalIntegrable_truncatedDysonDrift_comp hε hX.continuous i 0 t)).abs.mul_continuousOn
        (hdiff i).abs) fun s _ ↦ ?_) zero_le_two
  have hmono := sum_truncatedDysonDrift_sub_mul_sub_nonpos hε n (X s.toNNReal) (Z s.toNNReal)
  calc
    _ = ∑ i, (dysonDrift n (X s.toNNReal) i - truncatedDysonDrift ε n (X s.toNNReal) i) *
          (X s.toNNReal i - Z s.toNNReal i) +
        ∑ i, (truncatedDysonDrift ε n (X s.toNNReal) i - truncatedDysonDrift ε n (Z s.toNNReal) i) *
          (X s.toNNReal i - Z s.toNNReal i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i, (dysonDrift n (X s.toNNReal) i - truncatedDysonDrift ε n (X s.toNNReal) i) *
          (X s.toNNReal i - Z s.toNNReal i) := add_le_of_nonpos_right hmono
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)

/-- **Truncation error for Dyson trajectories.** Up to time `t`, the Euclidean distance between a
Dyson trajectory and the truncated trajectory with the same start and driving path is at most twice
the time integral of the drift error along the Dyson trajectory. -/
theorem sqrt_sum_sub_truncatedDysonPath_sq_le (hX : IsDysonPath n x w X) {ε : ℝ} (hε : 0 < ε)
    {s t : ℝ≥0} (hst : s ≤ t) :
    √(∑ i, (X s i - truncatedDysonPath hε n x w hX.continuous_driving s i) ^ 2) ≤
      2 * ∫ r in (0 : ℝ)..t, ∑ i,
        |dysonDrift n (X r.toNNReal) i - truncatedDysonDrift ε n (X r.toNNReal) i| := by
  set Z := truncatedDysonPath hε n x w hX.continuous_driving
  have hZc : Continuous Z := continuous_truncatedDysonPath hε n x w hX.continuous_driving
  set S : ℝ≥0 → ℝ := fun r ↦ √(∑ i, (X r i - Z r i) ^ 2)
  have hSc : Continuous S := Real.continuous_sqrt.comp <| continuous_finsetSum _ fun i _ ↦
    (((continuous_apply i).comp hX.continuous).sub ((continuous_apply i).comp hZc)).pow 2
  have hS0 (r : ℝ≥0) : 0 ≤ S r := Real.sqrt_nonneg _
  set e : ℝ → ℝ := fun r ↦ ∑ i,
    |dysonDrift n (X r.toNNReal) i - truncatedDysonDrift ε n (X r.toNNReal) i| with he
  have herr (r : ℝ≥0) : IntervalIntegrable e volume 0 r :=
    hX.intervalIntegrable_sum_abs_dysonDrift_sub hε r
  have herr0 (r : ℝ) : 0 ≤ e r := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  -- Let `u` be a time in `[0, t]` at which the distance `S` is largest.
  obtain ⟨u, hu, humax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le : 0 ≤ t))
    hSc.continuousOn
  refine (humax ⟨zero_le, hst⟩).trans ?_
  have hIu : ∫ r in (0 : ℝ)..u, e r ≤ ∫ r in (0 : ℝ)..t, e r :=
    intervalIntegral.integral_mono_interval le_rfl u.coe_nonneg (NNReal.coe_le_coe.2 hu.2)
      (.of_forall herr0) (herr t)
  have hsq : S u ^ 2 ≤ 2 * (∫ r in (0 : ℝ)..t, e r) * S u := by
    calc
      S u ^ 2 = ∑ i, (X u i - Z u i) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ 2 * ∫ r in (0 : ℝ)..u, ∑ i,
          |dysonDrift n (X r.toNNReal) i - truncatedDysonDrift ε n (X r.toNNReal) i| *
            |X r.toNNReal i - Z r.toNNReal i| :=
        hX.sum_sub_truncatedDysonPath_sq_le_integral hε u
      _ ≤ 2 * ∫ r in (0 : ℝ)..u, e r * S u := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on u.coe_nonneg ?_
          ((herr u).mul_const _) fun r hr ↦ ?_) zero_le_two
        · exact intervalIntegrable_sum fun i ↦ ((hX.intervalIntegrable_dysonDrift u i).sub
            (intervalIntegrable_truncatedDysonDrift_comp hε hX.continuous i 0 u)).abs
              |>.mul_continuousOn (((continuous_apply i).comp
                (hX.continuous.comp continuous_real_toNNReal)).sub ((continuous_apply i).comp
                  (hZc.comp continuous_real_toNNReal))).abs.continuousOn
        · rw [he, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact (abs_sub_le_sqrt_sum_sq _ _ i).trans
            (humax ⟨zero_le, (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hu.2⟩)
      _ ≤ 2 * (∫ r in (0 : ℝ)..t, e r) * S u := by
        rw [intervalIntegral.integral_mul_const, ← mul_assoc]
        gcongr
  rcases (hS0 u).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg zero_le_two
      (intervalIntegral.integral_nonneg t.coe_nonneg fun r _ ↦ herr0 r)
  · rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq h

/-- The total drift error made by truncating along a Dyson trajectory tends to zero with the
cutoff. -/
theorem tendsto_integral_sum_abs_dysonDrift_sub (hX : IsDysonPath n x w X) (t : ℝ≥0) :
    Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..t, ∑ i,
      |dysonDrift n (X s.toNNReal) i - truncatedDysonDrift ε n (X s.toNNReal) i|)
      (𝓝[>] 0) (𝓝 0) := by
  have hchamber {s : ℝ} (hs : s ∈ uIoc 0 (t : ℝ)) : StrictAnti (X s.toNNReal) := by
    rw [uIoc_of_le t.coe_nonneg] at hs
    exact hX.strictAnti _ (Real.toNNReal_pos.2 hs.1)
  refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ ↦ ∑ i, (|dysonDrift n (X s.toNNReal) i| +
      (n : ℝ)⁻¹ * ∑ j, |(X s.toNNReal i - X s.toNNReal j)⁻¹|))
    (μ := volume) (a := 0) (b := t) (l := 𝓝[>] (0 : ℝ)) (f := fun _ ↦ 0)
    (F := fun ε s ↦ ∑ i,
      |dysonDrift n (X s.toNNReal) i - truncatedDysonDrift ε n (X s.toNNReal) i|)
    ?_ ?_ ?_ ?_).mono_right (by rw [intervalIntegral.integral_zero])
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa only [uIoc_of_le t.coe_nonneg] using
      (hX.intervalIntegrable_sum_abs_dysonDrift_sub hε t).aestronglyMeasurable
  · refine .of_forall fun ε ↦ .of_forall fun s hs ↦ ?_
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    exact Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans
      (add_le_add_right (abs_truncatedDysonDrift_le (hchamber hs) i) _)
  · exact intervalIntegrable_sum fun i ↦ (hX.intervalIntegrable_dysonDrift t i).abs.add
      ((intervalIntegrable_sum fun j ↦ (hX.intervalIntegrable_sub_inv t i j).abs).const_mul _)
  · refine .of_forall fun s hs ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_truncatedDysonDrift_eq_dysonDrift (hchamber hs)).filter_mono
      nhdsWithin_le_nhds] with ε hε
    simp [hε]

/-- **Dyson trajectories are limits of truncated trajectories.** If the cutoffs tend to zero, then
the truncated trajectories with the start and driving path of a Dyson trajectory converge to it,
locally uniformly in time. Coincident starting coordinates are allowed. -/
theorem tendstoLocallyUniformly_truncatedDysonPath (hX : IsDysonPath n x w X) {ι : Type*}
    {l : Filter ι} {ε : ι → ℝ} (hε : ∀ k, 0 < ε k) (hl : Tendsto ε l (𝓝 0)) :
    TendstoLocallyUniformly
      (fun k ↦ truncatedDysonPath (hε k) n x w hX.continuous_driving) X l := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro δ hδ t
  refine ⟨Iic (t + 1), Iic_mem_nhds (lt_add_one t), ?_⟩
  have hlim := ((hX.tendsto_integral_sum_abs_dysonDrift_sub (t + 1)).comp
    (tendsto_nhdsWithin_iff.2 ⟨hl, .of_forall hε⟩)).const_mul 2
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_lt_const hδ] with k hk s hs
  refine (dist_pi_lt_iff hδ).2 fun i ↦ lt_of_le_of_lt ?_ hk
  rw [Real.dist_eq]
  exact (abs_sub_le_sqrt_sum_sq _ _ i).trans
    (hX.sqrt_sum_sub_truncatedDysonPath_sq_le (hε k) hs)

/-- At each time, the truncated trajectories converge to the Dyson trajectory with the same start
and driving path. -/
theorem tendsto_truncatedDysonPath (hX : IsDysonPath n x w X) {ι : Type*}
    {l : Filter ι} {ε : ι → ℝ} (hε : ∀ k, 0 < ε k) (hl : Tendsto ε l (𝓝 0)) (t : ℝ≥0) :
    Tendsto (fun k ↦ truncatedDysonPath (hε k) n x w hX.continuous_driving t) l (𝓝 (X t)) :=
  (tendstoLocallyUniformlyOn_univ.2
    (hX.tendstoLocallyUniformly_truncatedDysonPath hε hl)).tendsto_at (mem_univ t)

end IsDysonPath

/-! ### The solution map -/

/-- The candidate solution of the `n`-particle Dyson system with start `x` and continuous driving
path `w`: at each time, the limit of the truncated trajectories with cutoffs `1 / (k + 1)`. It is
the Dyson trajectory whenever there is one (`IsDysonPath.eq_dysonSolutionMap`); where the limit does
not exist, the value is arbitrary. -/
def dysonSolutionMap (n : ℕ) (x : Fin n → ℝ) (w : C(ℝ≥0, Fin n → ℝ)) (t : ℝ≥0) : Fin n → ℝ :=
  limUnder atTop fun k : ℕ ↦
    truncatedDysonPath (Nat.one_div_pos_of_nat (α := ℝ) (n := k)) n x w w.continuous t

/-- A Dyson trajectory is the value of `dysonSolutionMap` at its start and driving path. -/
theorem IsDysonPath.eq_dysonSolutionMap {w : C(ℝ≥0, Fin n → ℝ)} (hX : IsDysonPath n x w X) :
    X = dysonSolutionMap n x w :=
  funext fun t ↦ (hX.tendsto_truncatedDysonPath (fun _ ↦ Nat.one_div_pos_of_nat)
    tendsto_one_div_add_atTop_nhds_zero_nat t).limUnder_eq.symm

/-- The value of `dysonSolutionMap` at time `t` is a measurable function of the start and of the
values of the driving path up to time `t`. The measurable structure on `Ω` is arbitrary, so it may
be the one of a filtration at time `t`. -/
theorem measurable_dysonSolutionMap {Ω : Type*} [MeasurableSpace Ω] {x : Ω → Fin n → ℝ}
    {w : Ω → C(ℝ≥0, Fin n → ℝ)} {t : ℝ≥0} (hx : Measurable x)
    (hw : ∀ s ≤ t, Measurable fun ω ↦ w ω s) :
    Measurable fun ω ↦ dysonSolutionMap n (x ω) (w ω) t :=
  (StronglyMeasurable.limUnder fun _ ↦ (measurable_truncatedDysonPath Nat.one_div_pos_of_nat n
    (w := fun s ω ↦ w ω s) (fun ω ↦ (w ω).continuous) t hx hw).stronglyMeasurable).measurable

/-! ### Adaptedness and uniqueness in law -/

namespace IsDysonSolution

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {β : ℝ}
  {P : Measure Ω} {P' : Measure Ω'} {B : Fin n → ℝ≥0 → Ω → ℝ} {B' : Fin n → ℝ≥0 → Ω' → ℝ}
  {X : ℝ≥0 → Ω → Fin n → ℝ} {X' : ℝ≥0 → Ω' → Fin n → ℝ}

/-- **Solutions of the Dyson system are strong solutions.** If the driving noise is adapted to the
null-augmented filtration of `ℱ`, then so is every solution. Adaptedness of the noise to `ℱ`
itself is sufficient by `MeasureTheory.Filtration.le_nullAugment`. -/
theorem measurable_nullAugment {ℱ : Filtration ℝ≥0 mΩ} (hX : IsDysonSolution β n x P B X)
    (hB : ∀ i t, Measurable[ℱ.nullAugment P t] (B i t)) (t : ℝ≥0) :
    Measurable[ℱ.nullAugment P t] (X t) := by
  classical
  -- Replace the noise by zero on the null set where it is not continuous.
  let W : Ω → C(ℝ≥0, Fin n → ℝ) := fun ω ↦
    if h : Continuous fun t i ↦ √(2 / (β * n)) * B i t ω then ⟨_, h⟩ else 0
  have hW : ∀ᵐ ω ∂P, ∀ s, W ω s = fun i ↦ √(2 / (β * n)) * B i s ω := by
    filter_upwards [hX.ae_isDysonPath] with ω hω s
    rw [show W ω = ⟨_, hω.continuous_driving⟩ from dite_eq_left hω.continuous_driving,
      ContinuousMap.coe_mk]
  have hWm (s : ℝ≥0) (hs : s ≤ t) : Measurable[ℱ.nullAugment P t] fun ω ↦ W ω s := by
    have hBs : Measurable[ℱ.nullAugment P t] fun ω i ↦ √(2 / (β * n)) * B i s ω :=
      @Measurable.of_eval _ _ _ (ℱ.nullAugment P t) _ _ fun i ↦
        ((hB i s).mono ((ℱ.nullAugment P).mono hs) le_rfl).const_mul _
    rw [Filtration.nullAugment_apply] at hBs ⊢
    exact EventuallyMeasurable.congr hBs (hW.mono fun ω hω ↦ hω s)
  have hsol := @measurable_dysonSolutionMap n Ω (ℱ.nullAugment P t) (fun _ ↦ x) W t
    measurable_const hWm
  rw [Filtration.nullAugment_apply] at hsol ⊢
  refine EventuallyMeasurable.congr hsol ?_
  filter_upwards [hX.ae_isDysonPath, hW] with ω hω hWω
  have : IsDysonPath n x (W ω) (X · ω) := (funext hWω : (W ω : ℝ≥0 → Fin n → ℝ) = _) ▸ hω
  exact congrFun this.eq_dysonSolutionMap t

/-- **The law of the noise determines the law of the solution.** If the driving noises of two Dyson
systems have the same law, as processes, then the solutions have the same law, as processes. The
two systems may live on different measure spaces. -/
theorem identDistrib (hX : IsDysonSolution β n x P B X)
    (hX' : IsDysonSolution β n x P' B' X')
    (hB : IdentDistrib (fun ω i t ↦ B i t ω) (fun ω i t ↦ B' i t ω) P P') :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X' t ω) P P' := by
  -- The scaled noise, as a function of the noise.
  let c : (Fin n → ℝ≥0 → ℝ) → ℝ≥0 → Fin n → ℝ := fun b t i ↦ √(2 / (β * n)) * b i t
  have hc : Measurable c := .of_eval fun t ↦ .of_eval fun i ↦ by
    have hit : Measurable fun b : Fin n → ℝ≥0 → ℝ ↦ b i t :=
      (measurable_pi_apply t).comp (measurable_pi_apply i)
    exact hit.const_mul _
  have hcB := hB.comp hc
  obtain ⟨F, hFm, hF⟩ := exists_measurable_continuousMap_ae_eq
    (X := fun t ω ↦ c (fun i t ↦ B i t ω) t)
    (fun t ↦ (measurable_pi_apply t).comp_aemeasurable hcB.aemeasurable_fst)
    (hX.ae_isDysonPath.mono fun _ h ↦ h.continuous_driving)
  obtain ⟨F', hFm', hF'⟩ := exists_measurable_continuousMap_ae_eq
    (X := fun t ω ↦ c (fun i t ↦ B' i t ω) t)
    (fun t ↦ (measurable_pi_apply t).comp_aemeasurable hcB.aemeasurable_snd)
    (hX'.ae_isDysonPath.mono fun _ h ↦ h.continuous_driving)
  have hlaw : IdentDistrib F F' P P' := by
    refine ⟨hFm.aemeasurable, hFm'.aemeasurable, ContinuousMap.measure_ext_of_map_coeFun ?_⟩
    have hcoeF : DFunLike.coe ∘ F =ᵐ[P] c ∘ fun ω i t ↦ B i t ω := hF.mono fun ω hω ↦ funext hω
    have hcoeF' : DFunLike.coe ∘ F' =ᵐ[P'] c ∘ fun ω i t ↦ B' i t ω :=
      hF'.mono fun ω hω ↦ funext hω
    rw [Measure.map_map ContinuousMap.measurable_coeFun hFm,
      Measure.map_map ContinuousMap.measurable_coeFun hFm', Measure.map_congr hcoeF,
      Measure.map_congr hcoeF', hcB.map_eq]
  have hmap : Measurable fun w : C(ℝ≥0, Fin n → ℝ) ↦ dysonSolutionMap n x w :=
    .of_eval fun t ↦ measurable_dysonSolutionMap measurable_const fun s _ ↦
      ContinuousMap.measurable_iff_eval.1 measurable_id s
  have hsol := hlaw.comp hmap
  refine ((IdentDistrib.of_ae_eq hsol.aemeasurable_fst ?_).symm.trans hsol).trans
    (IdentDistrib.of_ae_eq hsol.aemeasurable_snd ?_)
  · filter_upwards [hX.ae_isDysonPath, hF] with ω hω hFω
    have : IsDysonPath n x (F ω) (X · ω) := (funext hFω : (F ω : ℝ≥0 → Fin n → ℝ) = _) ▸ hω
    exact this.eq_dysonSolutionMap.symm
  · filter_upwards [hX'.ae_isDysonPath, hF'] with ω hω hFω
    have : IsDysonPath n x (F' ω) (X' · ω) := (funext hFω : (F' ω : ℝ≥0 → Fin n → ℝ) = _) ▸ hω
    exact this.eq_dysonSolutionMap.symm

/-- **Uniqueness in law for the Dyson system.** Two solutions with the same parameter and start,
each driven by an `n`-dimensional Brownian motion, have the same law as processes, also when they
live on different probability spaces. -/
theorem identDistrib_of_isBrownianVector (hX : IsDysonSolution β n x P B X)
    (hX' : IsDysonSolution β n x P' B' X') (hB : IsBrownianVector B P)
    (hB' : IsBrownianVector B' P') :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X' t ω) P P' :=
  hX.identDistrib hX' (hB.hasLaw_pi_brownianProjectiveLimit.identDistrib
    hB'.hasLaw_pi_brownianProjectiveLimit)

end IsDysonSolution

end TauCeti.Probability
