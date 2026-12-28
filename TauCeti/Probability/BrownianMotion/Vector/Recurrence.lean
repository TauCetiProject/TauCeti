/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct
import Mathlib.Analysis.PSeries
import TauCeti.Probability.BrownianMotion.Vector.Law
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Brownian motion in dimensions one and two is recurrent

A Brownian motion in a real inner-product space of dimension at most two almost surely returns to
every nonempty open set at arbitrarily large times: every point of the space is a cluster point of
the path as time tends to infinity. This already holds for the values at integer times, and no
continuity of the paths is needed. In dimension at least three the path tends to infinity instead.

## Main results

* `TauCeti.Probability.IsPreBrownian.ae_forall_mapClusterPt_natCast`: in dimension at most two,
  almost surely every point is a cluster point of the values at integer times.
* `TauCeti.Probability.IsPreBrownian.ae_forall_mapClusterPt`: the same for the whole path.
* `TauCeti.Probability.IsPreBrownian.ae_forall_dense_image_Ici`: almost surely the part of the path
  after any given time is dense.
* `TauCeti.Probability.IsPreBrownianVector.ae_forall_mapClusterPt`: the vector of values of at most
  two independent real Brownian motions almost surely has every point as a cluster point.

## References

* P. Mörters and Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Theorem 3.20.
* K. L. Chung and W. H. J. Fuchs, *On the distribution of values of sums of random variables*,
  Memoirs of the American Mathematical Society 6 (1951), for the recurrence of random walks by the
  divergence of a series.
-/

public section

open Filter MeasureTheory Module ProbabilityTheory Real Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {W : ℝ≥0 → Ω → E}

/-- In dimension at most two, the expected number of integer times at which a pre-Brownian motion is
in the closed ball of radius `r > 0` around the origin is infinite. -/
private theorem tsum_measure_norm_le_eq_top (hW : IsPreBrownian W P) (hd : finrank ℝ E ≤ 2)
    {r : ℝ} (hr : 0 < r) : ∑' n : ℕ, P {ω | ‖W n ω‖ ≤ r} = ∞ := by
  have hm : MeasurableSet {x : E | ‖x‖ ≤ r} := measurableSet_le measurable_norm measurable_const
  -- on the ball, the density of `W n` is at least a constant times `1 / n`
  have key (n : ℕ) : ENNReal.ofReal ((2 * π)⁻¹ * exp (-r ^ 2 / 2) * (n : ℝ)⁻¹) *
      volume {x : E | ‖x‖ ≤ r} ≤ P {ω | ‖W n ω‖ ≤ r} := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpi : 1 ≤ 2 * π * n := by nlinarith [two_le_pi]
    have hd' : (finrank ℝ E : ℝ) ≤ 2 := by exact_mod_cast hd
    rw [(hW.hasLaw_eval n).measure_eq (p := fun x ↦ ‖x‖ ≤ r) hm,
      map_smul_stdGaussian_eq_withDensity_norm E (by positivity), withDensity_apply _ hm,
      ← setLIntegral_const]
    refine setLIntegral_mono (by fun_prop) fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    rw [NNReal.coe_natCast, sq_sqrt n.cast_nonneg]
    calc (2 * π)⁻¹ * exp (-r ^ 2 / 2) * (n : ℝ)⁻¹
        = (2 * π * n) ^ (-1 : ℝ) * exp (-r ^ 2 / 2) := by rw [rpow_neg_one, mul_inv]; ring
      _ ≤ (2 * π * n) ^ (-(finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / (2 * n)) := by
        gcongr ?_ * exp ?_
        · exact rpow_le_rpow_of_exponent_le hpi (by linarith)
        · have h1 : ‖x‖ ^ 2 ≤ r ^ 2 := by gcongr; exact hx
          rw [div_le_div_iff₀ two_pos (by positivity)]
          nlinarith [sq_nonneg ‖x‖]
  refine top_le_iff.1 (le_trans ?_ (tsum_le_tsum key))
  rw [ENNReal.tsum_mul_right, not_ne_iff.1 ((ENNReal.tsum_ofReal_ne_top_iff
    fun n : ℕ ↦ by positivity).not.2 ?_), ENNReal.top_mul]
  · exact ((Metric.measure_closedBall_pos volume (0 : E) hr).trans_eq (by congr 1; ext; simp)).ne'
  · rw [summable_mul_left_iff (by positivity)]
    exact not_summable_natCast_inv

/-- For a pre-Brownian motion, the movement after an integer time `n`, observed at integer times, is
independent of the value at time `n` and has the law of the motion observed at integer times. -/
private theorem measure_inter_shift (hW : IsPreBrownian W P) (n : ℕ) {A : Set E}
    (hA : MeasurableSet A) {S : Set (ℕ → E)} (hS : MeasurableSet S) :
    P {ω | W n ω ∈ A ∧ (fun m : ℕ ↦ W (n + m) ω - W n ω) ∈ S} =
      P {ω | W n ω ∈ A} * P {ω | (fun m : ℕ ↦ W m ω) ∈ S} := by
  have hφ : Measurable fun (f : ℝ≥0 → E) (m : ℕ) ↦ f m := by fun_prop
  have hψ : Measurable fun g : Iic (n : ℝ≥0) → E ↦ g ⟨n, mem_Iic.2 le_rfl⟩ := measurable_pi_apply _
  have hind := ((hW.indepFun_shift n).comp hφ hψ).symm
  refine (hind.measure_inter_preimage_eq_mul _ _ hA hS).trans (congrArg _ ?_)
  have hm : AEMeasurable (fun ω (m : ℕ) ↦ W m ω) P :=
    aemeasurable_pi_iff.2 fun m ↦ hW.aemeasurable m
  have hm' : AEMeasurable (fun ω (m : ℕ) ↦ W (n + m) ω - W n ω) P :=
    aemeasurable_pi_iff.2 fun m ↦ (hW.shift n).aemeasurable m
  have h : IdentDistrib (fun ω (m : ℕ) ↦ W m ω) (fun ω (m : ℕ) ↦ W (n + m) ω - W n ω) P P :=
    ⟨hm, hm', hW.map_eq_map (hW.shift n) (fun m : ℕ ↦ (m : ℝ≥0)) hm hm'⟩
  exact (h.measure_mem_eq hS).symm

/-- In dimension at most two, a pre-Brownian motion almost surely is in the closed ball of radius
`r > 0` around the origin at some integer time `m ≥ 1`. -/
private theorem measure_forall_lt_norm_eq_zero (hW : IsPreBrownian W P) (hd : finrank ℝ E ≤ 2)
    {r : ℝ} (hr : 0 < r) : P {ω | ∀ m : ℕ, 1 ≤ m → r < ‖W m ω‖} = 0 := by
  have := hW.isProbabilityMeasure
  let S : Set (ℕ → E) := {x | ∀ m, 1 ≤ m → r < ‖x m‖}
  have hS : MeasurableSet S := by
    simp only [S, ofPred_forall]
    exact .iInter fun m ↦ .iInter fun _ ↦ measurableSet_lt measurable_const (by fun_prop)
  -- on `A n` the time `n` is the last visit to the ball
  let A (n : ℕ) : Set Ω :=
    {ω | W n ω ∈ {x | ‖x‖ ≤ r / 2} ∧ (fun m : ℕ ↦ W (n + m) ω - W n ω) ∈ S}
  have hball : MeasurableSet {x : E | ‖x‖ ≤ r / 2} :=
    measurableSet_le measurable_norm measurable_const
  have hA (n : ℕ) : P (A n) = P {ω | ‖W n ω‖ ≤ r / 2} * P {ω | ∀ m : ℕ, 1 ≤ m → r < ‖W m ω‖} :=
    measure_inter_shift hW n hball hS
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    refine (pairwise_disjoint_on A).2 fun n k hnk ↦ ?_
    refine disjoint_left.2 fun ω hn hk ↦ ?_
    have h := hn.2 (k - n) (by lia)
    have hcast : (n : ℝ≥0) + (k - n : ℕ) = k := by exact_mod_cast Nat.add_sub_cancel' hnk.le
    simp only [hcast] at h
    have h1 : ‖W n ω‖ ≤ r / 2 := hn.1
    have h2 : ‖W k ω‖ ≤ r / 2 := hk.1
    linarith [norm_sub_le (W k ω) (W n ω)]
  have hAm (n : ℕ) : NullMeasurableSet (A n) P := by
    have hm : AEMeasurable (fun ω (m : ℕ) ↦ W (n + m) ω - W n ω) P :=
      aemeasurable_pi_iff.2 fun m ↦ (hW.shift n).aemeasurable m
    exact ((hW.aemeasurable n).nullMeasurableSet_preimage hball).inter
      (hm.nullMeasurableSet_preimage hS)
  -- the events `A n` are disjoint and their probabilities have a divergent factor
  have hsum : ∑' n, P (A n) ≤ 1 :=
    (tsum_measure_le_measure_univ hAm (hdisj.mono fun _ _ h ↦ h.aedisjoint)).trans_eq measure_univ
  simp_rw [hA, ENNReal.tsum_mul_right, tsum_measure_norm_le_eq_top hW hd (half_pos hr)] at hsum
  by_contra h0
  rw [ENNReal.top_mul h0] at hsum
  exact absurd hsum (by simp)

/-- In dimension at most two, a pre-Brownian motion almost surely is in the closed ball of radius
`r > 0` around the origin at some integer time `m ≥ N`, for a given `N`. -/
private theorem measure_forall_ge_lt_norm_eq_zero (hW : IsPreBrownian W P)
    (hd : finrank ℝ E ≤ 2) {r : ℝ} (hr : 0 < r) (N : ℕ) :
    P {ω | ∀ m : ℕ, N ≤ m → r < ‖W m ω‖} = 0 := by
  -- scaling by `N + 1` maps the integer times `m ≥ 1` to integer times `(N + 1) * m ≥ N`
  have hs : 0 < √(((N + 1 : ℕ) : ℝ≥0) : ℝ) := by positivity
  refine measure_mono_null ?_ (measure_forall_lt_norm_eq_zero
    (hW.smul (Nat.cast_ne_zero.2 N.succ_ne_zero)) hd
    (r := (√(((N + 1 : ℕ) : ℝ≥0) : ℝ))⁻¹ * r) (by positivity))
  intro ω hω m hm
  have := hω ((N + 1) * m) (N.le_succ.trans (Nat.le_mul_of_pos_right _ hm))
  rw [Nat.cast_mul] at this
  rw [norm_smul, norm_inv, norm_of_nonneg hs.le]
  gcongr

/-- In dimension at most two, a pre-Brownian motion almost surely is in the closed ball of radius
`r > 0` around a given point at some integer time `m ≥ N`, for a given `N`. -/
private theorem measure_forall_ge_lt_norm_sub_eq_zero (hW : IsPreBrownian W P)
    (hd : finrank ℝ E ≤ 2) (a : E) {r : ℝ} (hr : 0 < r) (N : ℕ) :
    P {ω | ∀ m : ℕ, N ≤ m → r < ‖W m ω - a‖} = 0 := by
  have hS : MeasurableSet {x : ℕ → E | ∀ m, N ≤ m → r < ‖x m - a‖} := by
    simp only [ofPred_forall]
    exact .iInter fun m ↦ .iInter fun _ ↦ measurableSet_lt measurable_const (by fun_prop)
  -- the motion is near `-a` at time `1` with positive probability
  have hpos : P {ω | W (1 : ℕ) ω ∈ Metric.ball (-a) (r / 2)} ≠ 0 := by
    rw [Nat.cast_one,
      hW.hasLaw_eval_one.measure_eq (p := (· ∈ Metric.ball (-a) (r / 2))) measurableSet_ball]
    exact (Metric.measure_ball_pos (stdGaussian E) (-a) (half_pos hr)).ne'
  have hzero := measure_forall_ge_lt_norm_eq_zero hW hd (half_pos hr) (N + 1)
  have h := measure_inter_shift hW 1 (measurableSet_ball (x := -a) (ε := r / 2)) hS
  rw [measure_mono_null ?_ hzero] at h
  · exact (mul_eq_zero.1 h.symm).resolve_left hpos
  rintro ω ⟨h1, h2⟩ m hm
  have h3 := h2 (m - 1) (by lia)
  have hcast : ((1 : ℕ) : ℝ≥0) + (m - 1 : ℕ) = m := by exact_mod_cast Nat.add_sub_cancel' (by lia)
  simp only [hcast] at h3
  rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at h1
  have h4 := norm_sub_le (W m ω) (W (1 : ℕ) ω + a)
  rw [← sub_sub] at h4
  have h5 : r < ‖W m ω‖ + r / 2 := (h3.trans_le h4).trans (by gcongr)
  linarith

/-- **Recurrence of Brownian motion in dimensions one and two.** For a pre-Brownian motion in a real
inner-product space of dimension at most two, almost surely every point of the space is a cluster
point of the values at integer times. -/
theorem IsPreBrownian.ae_forall_mapClusterPt_natCast (hW : IsPreBrownian W P)
    (hd : finrank ℝ E ≤ 2) : ∀ᵐ ω ∂P, ∀ a, MapClusterPt a atTop fun n : ℕ ↦ W n ω := by
  have h : ∀ᵐ ω ∂P, ∀ k j N : ℕ, ∃ m : ℕ, N ≤ m ∧ ‖W m ω - denseSeq E k‖ ≤ 1 / (j + 1 : ℝ) := by
    simp only [ae_all_iff]
    intro k j N
    have := measure_forall_ge_lt_norm_sub_eq_zero hW hd (denseSeq E k)
      (r := 1 / (j + 1 : ℝ)) (by positivity) N
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with ω hω
    simpa using hω
  filter_upwards [h] with ω hω a
  refine (denseRange_denseSeq E).induction_on
    (p := fun a ↦ MapClusterPt a atTop fun n : ℕ ↦ W n ω) a isClosed_setOfPred_clusterPt fun k ↦ ?_
  refine Metric.nhds_basis_closedBall_inv_nat_succ.mapClusterPt_iff_frequently.2 fun j _ ↦
    frequently_atTop.2 fun N ↦ ?_
  obtain ⟨m, hm, hle⟩ := hω k j N
  exact ⟨m, hm, mem_closedBall_iff_norm.2 hle⟩

/-- For a pre-Brownian motion in a real inner-product space of dimension at most two, almost surely
every point of the space is a cluster point of the path as time tends to infinity. -/
theorem IsPreBrownian.ae_forall_mapClusterPt (hW : IsPreBrownian W P) (hd : finrank ℝ E ≤ 2) :
    ∀ᵐ ω ∂P, ∀ a, MapClusterPt a atTop (W · ω) := by
  filter_upwards [hW.ae_forall_mapClusterPt_natCast hd] with ω hω a
  exact (hω a).of_comp tendsto_natCast_atTop_atTop

/-- For a pre-Brownian motion in a real inner-product space of dimension at most two, almost surely
the set of values after any given time is dense. -/
theorem IsPreBrownian.ae_forall_dense_image_Ici (hW : IsPreBrownian W P) (hd : finrank ℝ E ≤ 2) :
    ∀ᵐ ω ∂P, ∀ t, Dense ((W · ω) '' Ici t) := by
  filter_upwards [hW.ae_forall_mapClusterPt hd] with ω hω t a
  exact mapClusterPt_atTop_iff_forall_mem_closure.1 (hω a) t

/-- Let `B` be a family of at most two independent real pre-Brownian motions. Almost surely every
point of `ι → ℝ` is a cluster point of the vector `(B i t)ᵢ` as `t → ∞`. -/
theorem IsPreBrownianVector.ae_forall_mapClusterPt {ι : Type*} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianVector B P) (hι : ENat.card ι ≤ 2) :
    ∀ᵐ ω ∂P, ∀ a : ι → ℝ, MapClusterPt a atTop fun t i ↦ B i t ω := by
  have : Finite ι := ENat.card_lt_top.1 (hι.trans_lt (ENat.natCast_lt_top 2))
  have := Fintype.ofFinite ι
  have hd : finrank ℝ (EuclideanSpace ℝ ι) ≤ 2 := by
    rw [finrank_euclideanSpace]
    exact_mod_cast ENat.card_eq_coe_fintype_card (α := ι) ▸ hι
  filter_upwards [(hB.isPreBrownian_sum_smul (EuclideanSpace.basisFun ι ℝ)).ae_forall_mapClusterPt
    hd] with ω hω a
  convert (hω (WithLp.toLp 2 a)).continuousAt_comp
    (PiLp.continuous_ofLp 2 fun _ : ι ↦ ℝ).continuousAt using 1
  ext t i
  classical
  simp [Finset.sum_apply, Pi.single_apply]

end TauCeti.Probability
