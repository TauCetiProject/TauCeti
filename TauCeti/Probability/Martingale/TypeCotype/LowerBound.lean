/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.TypeCotype.OnCover
import TauCeti.Probability.Distributions.Geometric.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lower bounds for martingale type and cotype constants

For `p > 1` on any nonzero Banach space, bounding the terminal value by the ℓᵗ norm of the
jumps costs at least `p - 1`, and the reverse estimate costs at least `1 / (p - 1)`, for
every `t > 1`. The tests include the initial value. At `t = 2` these bounds give the
sharpness of the Hilbert square-function estimates for `2 ≤ p` and `1 < p ≤ 2`, respectively.

We use the geometric stopping idea of `TauCeti.unitInterval.exists_binary_doob_counterexample`,
working directly with the geometric law. While still alive, the path grows by a factor
`r > 1` with probability `r ^ (-p)`. Otherwise it loses the fraction
`d = (r - 1) / (r ^ p - 1)` of its value and stops. Each possible exit time contributes
equally to the terminal p-th moment. In units of the last pre-exit value, the sum of
the t-th powers of upward jumps tends to `(r - 1) ^ t / (r ^ t - 1)`, and the exit adds `d ^ t`.
We first let the horizon tend to infinity, using Cesàro convergence of the normalized
moments. As `r` decreases to one, only this last contribution survives and `d` tends to `1 / p`.

## Reference

* D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*,
  Astérisque 157–158 (1988), Theorem 3.1, pp. 87–88.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace TauCeti

namespace GeometricStopping

variable {p r d t : ℝ} {q : unitInterval}

/-- At time `n` the exit time `k` is known if it is strictly below `n`. -/
private def exitFiltration : Filtration ℕ (inferInstance : MeasurableSpace ℕ) where
  seq n := MeasurableSpace.comap (min n) inferInstance
  mono' i j hij := MeasurableSpace.comap_le_comap_of_eq_comp (min i) .of_discrete
    (by ext k; simp [← min_assoc, min_eq_left hij])
  le' _ := Measurable.comap_le .of_discrete

private def path (r d : ℝ) (n k : ℕ) : ℝ :=
  if k < n then r ^ k * (1 - d) else r ^ n

private theorem path_memLp (hr : 1 < r) (hd : d ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (s : ℝ≥0∞) :
    MemLp (path r d n) s (geometricMeasure q) := by
  refine memLp_of_bounded (a := 0) (b := r ^ n) (.of_forall fun k ↦ ?_) .of_discrete s
  have := zero_lt_one.trans hr
  unfold path
  split_ifs with hk
  · exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hd.2),
      (mul_le_of_le_one_right (by positivity) (sub_le_self 1 hd.1)).trans
        (pow_le_pow_right₀ hr.le hk.le)⟩
  · exact ⟨by positivity, le_rfl⟩

private theorem path_step (r d : ℝ) (n k : ℕ) :
    path r d (n + 1) k - path r d n k =
      Set.indicator {n} (fun _ ↦ -(r ^ n * d)) k +
        Set.indicator {j | n + 1 ≤ j} (fun _ ↦ r ^ n * (r - 1)) k := by
  simp only [path, Set.indicator, Set.mem_singleton_iff, Set.mem_ofPred_eq, pow_succ]
  rcases lt_trichotomy k n with h | rfl | h
  · simp [h, h.ne, h.trans (Nat.lt_succ_self _), not_le.mpr (by omega : k < n + 1)]
  · simp
    ring
  · simp [not_lt.mpr h.le, h.ne', Nat.succ_le_of_lt h, not_lt.mpr (Nat.succ_le_of_lt h)]
    ring

private theorem martingale_path (hr : 1 < r) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ≠ 0) (hmean : (q : ℝ) * d = (1 - q) * (r - 1)) :
    Martingale (path r d) exitFiltration (geometricMeasure q) := by
  refine martingale_of_setIntegral_eq_succ (fun n ↦ ?_)
    (fun n ↦ (path_memLp hr hd n 1).integrable le_rfl) ?_
  · have h : path r d n = path r d n ∘ min n := by
      ext k
      rcases lt_or_ge k n with hk | hk
      · simp [min_eq_right hk.le]
      · simp [min_eq_left hk, path, not_lt.mpr hk]
    rw [h]
    exact (Measurable.of_discrete.comp (comap_measurable (min n))).stronglyMeasurable
  intro n s hs
  obtain ⟨t, _, rfl⟩ := hs
  symm
  rw [← sub_eq_zero, ← integral_sub
    ((path_memLp hr hd (n + 1) 1).integrable le_rfl).integrableOn
    ((path_memLp hr hd n 1).integrable le_rfl).integrableOn]
  simp_rw [path_step]
  rw [integral_add ((integrable_const _).indicator (.of_discrete : MeasurableSet {n})).integrableOn
    ((integrable_const _).indicator (.of_discrete : MeasurableSet {j | n + 1 ≤ j})).integrableOn,
    setIntegral_indicator .of_discrete, setIntegral_indicator .of_discrete,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  by_cases hn : n ∈ t
  · rw [Set.inter_eq_right.mpr (by simp [hn]),
      Set.inter_eq_right.mpr (fun k hk ↦ by
        rw [Set.mem_preimage, min_eq_left (Nat.le_of_succ_le hk)]
        exact hn), geometricMeasure_real_singleton hq, Probability.geometricMeasure_real_Ici hq,
      pow_succ]
    linear_combination -((1 - (q : ℝ)) ^ n * r ^ n) * hmean
  · have hdis : Disjoint (min n ⁻¹' t) {j | n ≤ j} := by
      refine Set.disjoint_left.mpr fun k hk hnk ↦ hn ?_
      rw [Set.mem_ofPred_eq] at hnk
      rw [Set.mem_preimage, min_eq_left hnk] at hk
      exact hk
    rw [(hdis.mono_right (Set.singleton_subset_iff.mpr (le_refl n))).inter_eq,
      (hdis.mono_right (fun k hk ↦ Nat.le_of_succ_le hk)).inter_eq]
    simp

/-! ### The critical geometric weights -/

/-- The survival probability cancels the growth of the p-th power. -/
private theorem cancel_weight (hp : 0 < p) (hr : 0 < r)
    (hcrit : (1 - (q : ℝ)) * r ^ p = 1) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (r ^ k * x) ^ p * ENNReal.ofReal ((1 - (q : ℝ)) ^ k) =
      ENNReal.ofReal (x ^ p) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) hx,
    ← Real.rpow_pow_comm hr.le, mul_comm, ← mul_assoc, ← mul_pow, hcrit, one_pow, one_mul]

/-- At each exit the normalized moment contributes the same weight `q`. There is
also a single term for all paths still growing at the horizon. -/
private theorem moment {E : Type*} [ENorm E] (hp : 0 < p) (hr : 0 < r)
    (hq : q ≠ 0) (hcrit : (1 - (q : ℝ)) * r ^ p = 1)
    (n : ℕ) (f : ℕ → E) {u : ℕ → ℝ} {v : ℝ} (hu : ∀ k, 0 ≤ u k) (hv : 0 ≤ v)
    (he : ∀ k < n, ‖f k‖ₑ = ENNReal.ofReal (r ^ k * u k))
    (hl : ∀ k ≥ n, ‖f k‖ₑ = ENNReal.ofReal (r ^ n * v)) :
    ∫⁻ k, ‖f k‖ₑ ^ p ∂geometricMeasure q =
      ENNReal.ofReal ((∑ k ∈ range n, (q : ℝ) * u k ^ p) + v ^ p) := by
  have hq₀ := q.property.1
  have hq₁ := sub_nonneg.mpr q.property.2
  rw [← lintegral_add_compl _ (s := (range n : Set ℕ)) .of_discrete, lintegral_finset,
    ENNReal.ofReal_add (sum_nonneg fun k _ ↦ by have := hu k; positivity) (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by have := hu k; positivity)]
  congr 1
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [he k (mem_range.mp hk), geometricMeasure_singleton hq, ENNReal.ofReal_mul
      (pow_nonneg hq₁ _), ← mul_assoc, cancel_weight hp hr hcrit k (hu k),
      ENNReal.ofReal_mul hq₀, mul_comm]
  · have hs : (range n : Set ℕ)ᶜ = {k | n ≤ k} := by ext; simp
    rw [hs, setLIntegral_congr_fun (g := fun _ ↦ ENNReal.ofReal (r ^ n * v) ^ p)
      .of_discrete (fun k hk ↦ by rw [hl k hk]), setLIntegral_const,
      ← ofReal_measureReal, Probability.geometricMeasure_real_Ici hq,
      cancel_weight hp hr hcrit n hv]

/-- Divide p-th moments by the time horizon and pass to the limit by Cesàro averaging.
A convergent normalized value on the surviving tail makes a vanishing contribution. -/
private theorem tendsto_moment {E : Type*} [ENorm E] [TopologicalSpace E]
    (hp : 0 < p) (hr : 0 < r) (hq : q ≠ 0) (hcrit : (1 - (q : ℝ)) * r ^ p = 1)
    (f : ℕ → ℕ → E) {u v : ℕ → ℝ} {a b : ℝ}
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (he : ∀ n k, k < n → ‖f n k‖ₑ = ENNReal.ofReal (r ^ k * u k))
    (hl : ∀ n k, n ≤ k → ‖f n k‖ₑ = ENNReal.ofReal (r ^ n * v n))
    (htu : Tendsto u atTop (𝓝 a)) (htv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (n : ℝ)⁻¹ *
      eLpNorm (f n) (.ofReal p) (geometricMeasure q) ^ p)
      atTop (𝓝 (ENNReal.ofReal ((q : ℝ) * a ^ p))) := by
  have ht := ((htu.rpow_const (.inr hp.le)).const_mul (q : ℝ)).cesaro.add
    ((htv.rpow_const (.inr hp.le)).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at ht
  refine (ENNReal.tendsto_ofReal ht).congr fun n ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top .of_discrete, ENNReal.toReal_ofReal hp.le, one_div,
    ENNReal.rpow_inv_rpow hp.ne', moment hp hr hq hcrit n _ hu (hv n) (he n) (hl n),
    ← ENNReal.ofReal_mul (by positivity), mul_add, div_eq_inv_mul]

/-! ### The jump norm at and before exit -/

/-- Sum of the t-th powers of the jumps on a surviving path, including the initial
value, normalized by the t-th power of the current value. -/
private def energy (t r : ℝ) (n : ℕ) : ℝ :=
  (r ^ t)⁻¹ ^ n + (1 - (r ^ t)⁻¹ ^ n) * ((r - 1) ^ t / (r ^ t - 1))

private theorem energy_nonneg (ht : 0 < t) (hr : 1 < r) (n : ℕ) : 0 ≤ energy t r n := by
  have := zero_lt_one.trans hr
  have h := Real.one_lt_rpow hr ht
  have := sub_pos.mpr hr
  have := sub_pos.mpr h
  have := sub_nonneg.mpr (pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ h).le (n := n))
  unfold energy
  positivity

private theorem energy_eq (ht : 0 < t) (hr : 1 < r) (n : ℕ) :
    (r ^ n) ^ t * energy t r n =
      1 + ∑ j ∈ range n, ‖r ^ (j + 1) - r ^ j‖ ^ t := by
  have hr₀ := zero_lt_one.trans hr
  have h := Real.one_lt_rpow hr ht
  have hsum : ∑ j ∈ range n, ‖r ^ (j + 1) - r ^ j‖ ^ t =
      (∑ j ∈ range n, (r ^ t) ^ j) * (r - 1) ^ t := by
    rw [sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ, ← mul_sub_one, Real.norm_of_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr hr.le)), Real.mul_rpow (by positivity) (sub_nonneg.mpr hr.le),
      Real.rpow_pow_comm hr₀.le]
  rw [hsum, geom_sum_eq h.ne', energy, inv_pow, ← Real.rpow_pow_comm hr₀.le]
  have := sub_pos.mpr h
  field_simp

private theorem sum_rpow_path (ht : 0 < t) (hr : 1 < r) (hd : 0 ≤ d) (n k : ℕ) :
    1 + ∑ j ∈ range n, ‖path r d (j + 1) k - path r d j k‖ ^ t =
      if k < n then (r ^ k) ^ t * (energy t r k + d ^ t) else (r ^ n) ^ t * energy t r n := by
  have halive (m : ℕ) (hm : m ≤ k) :
      1 + ∑ j ∈ range m, ‖path r d (j + 1) k - path r d j k‖ ^ t =
        (r ^ m) ^ t * energy t r m := by
    rw [energy_eq ht hr]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk := (mem_range.mp hj).trans_le hm
    simp [path, not_lt.mpr hjk.le, not_lt.mpr (Nat.succ_le_of_lt hjk)]
  split_ifs with hk
  · rw [← sum_subset (range_mono (Nat.succ_le_of_lt hk)) (by
      intro j _ hj
      have hkj : k < j := by simp at hj; omega
      simp [path, hkj, hkj.trans (Nat.lt_succ_self _), Real.zero_rpow ht.ne']),
      sum_range_succ, ← add_assoc, halive k le_rfl, path_step]
    have := zero_lt_one.trans hr
    simp [norm_neg, Real.norm_of_nonneg (show 0 ≤ r ^ k * d by positivity),
      Real.mul_rpow (show 0 ≤ r ^ k by positivity) hd, mul_add]
  · exact halive n (le_of_not_gt hk)

private theorem jumpNorm_path (ht : 0 < t) (hr : 1 < r) (hd : 0 ≤ d) (n k : ℕ) :
    jumpNorm (path r d) n t k =
      if k < n then ENNReal.ofReal (r ^ k * (energy t r k + d ^ t) ^ t⁻¹)
      else ENNReal.ofReal (r ^ n * (energy t r n) ^ t⁻¹) := by
  have := zero_lt_one.trans hr
  have := energy_nonneg ht hr k
  have := energy_nonneg ht hr n
  have hzero : path r d 0 k = 1 := by simp [path]
  rw [jumpNorm_def, one_div, hzero, ← ofReal_norm, norm_one,
    ENNReal.ofReal_rpow_of_nonneg zero_le_one ht.le, Real.one_rpow]
  simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ht.le]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
    ← ENNReal.ofReal_add zero_le_one (sum_nonneg fun _ _ ↦ by positivity), sum_rpow_path ht hr hd]
  split_ifs <;> rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv (by positivity) ht.ne']

private theorem tendsto_energy (ht : 0 < t) (hr : 1 < r) :
    Tendsto (energy t r) atTop (𝓝 ((r - 1) ^ t / (r ^ t - 1))) := by
  have h := Real.one_lt_rpow hr ht
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (zero_lt_one.trans h).le) (inv_lt_one_of_one_lt₀ h)
  unfold energy
  simpa only [sub_zero, one_mul, zero_add] using
    hz.add ((hz.const_sub 1).mul_const ((r - 1) ^ t / (r ^ t - 1)))

/-! ### The two limiting inequalities -/

/-- The choice of loss that centers the increments when the survival probability
is the reciprocal of the p-th power of the growth factor. -/
private def loss (p r : ℝ) : ℝ := (r - 1) / (r ^ p - 1)

private theorem parameters (hp : 1 < p) (hr : 1 < r) :
    loss p r ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : unitInterval, q ≠ 0 ∧
      (1 - (q : ℝ)) * r ^ p = 1 ∧ (q : ℝ) * loss p r = (1 - q) * (r - 1) := by
  have hpow : r < r ^ p := Real.self_lt_rpow_of_one_lt hr hp
  have h := hr.trans hpow
  have h₀ := zero_lt_one.trans h
  have hq := sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr h.le),
    (div_le_one (sub_pos.mpr h)).mpr (by linarith)⟩,
    ⟨1 - (r ^ p)⁻¹, hq.le, sub_le_self _ (by positivity)⟩, ?_, ?_, ?_⟩
  · exact unitInterval.coe_ne_zero.mp hq.ne'
  · simp [h₀.ne']
  · simp only [sub_sub_cancel, loss]
    have := sub_pos.mpr h
    field_simp

private theorem tendsto_loss (hp : 1 < p) :
    Tendsto (loss p) (𝓝[>] 1) (𝓝 p⁻¹) := by
  have h := (hasDerivAt_iff_tendsto_slope.mp
    (Real.hasDerivAt_rpow_const (x := 1) (.inr hp.le))).mono_left (nhdsGT_le_nhdsNE 1)
  simp only [slope_fun_def_field, Real.one_rpow, mul_one] at h
  unfold loss
  simpa only [inv_div] using h.inv₀ (zero_lt_one.trans hp).ne'

private theorem tendsto_exit_jumpNorm (hp : 1 < p) (ht : 1 < t) :
    Tendsto (fun r ↦ ((r - 1) ^ t / (r ^ t - 1) + loss p r ^ t) ^ t⁻¹)
      (𝓝[>] 1) (𝓝 p⁻¹) := by
  have ht₀ := zero_lt_one.trans ht
  -- Factor the upward contribution as a vanishing power times the loss at exponent t.
  have h : Tendsto (fun r : ℝ ↦ (r - 1) ^ t / (r ^ t - 1)) (𝓝[>] 1) (𝓝 0) := by
    have hr : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
    have hu := ((hr.sub_const 1).rpow_const (.inr (sub_nonneg.mpr ht.le))).mul (tendsto_loss ht)
    rw [sub_self, Real.zero_rpow (sub_pos.mpr ht).ne', zero_mul] at hu
    refine hu.congr' (eventually_mem_nhdsWithin.mono fun r hr ↦ ?_)
    dsimp [loss]
    rw [← mul_div_assoc, ← Real.rpow_add_one (sub_pos.mpr hr).ne', sub_add_cancel]
  simpa only [zero_add, Real.rpow_rpow_inv (inv_nonneg.mpr (zero_lt_one.trans hp).le) ht₀.ne']
    using (h.add ((tendsto_loss hp).rpow_const (.inr ht₀.le))).rpow_const
      (.inr (inv_nonneg.mpr ht₀.le))

/-- A uniform comparison passes to the limits of the normalized moments.
The common exit probability cancels before taking p-th roots. -/
private theorem le_of_moments {a b : ℝ} {C : ℝ≥0} {x y : ℕ → ℝ≥0∞}
    (hp : 0 < p) (hq : q ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (n : ℝ)⁻¹ * x n ^ p)
      atTop (𝓝 (ENNReal.ofReal ((q : ℝ) * a ^ p))))
    (hy : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (n : ℝ)⁻¹ * y n ^ p)
      atTop (𝓝 (ENNReal.ofReal ((q : ℝ) * b ^ p))))
    (h : ∀ n, x n ≤ C * y n) : a ≤ C * b := by
  have hq₀ : 0 < (q : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hq)
  have hlim := le_of_tendsto_of_tendsto' hx (ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞) ^ p)
    hy (.inr (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top))) fun n ↦ by
      rw [mul_left_comm, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (h n) hp.le)
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg C.coe_nonneg hp.le,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
    mul_left_comm, ← Real.mul_rpow C.coe_nonneg hb, mul_le_mul_iff_right₀ hq₀,
    Real.rpow_le_rpow_iff ha (by positivity) hp] at hlim
  exact hlim

/-- The exit values in the two inequalities after letting the horizon tend to infinity. -/
private theorem exit_bounds (hp : 1 < p) (ht : 1 < t) (hr : 1 < r) {C : ℝ≥0} :
    (MartingaleTypeBound ℝ t p C →
      1 - loss p r ≤ C * ((r - 1) ^ t / (r ^ t - 1) + loss p r ^ t) ^ t⁻¹) ∧
    (MartingaleCotypeBound ℝ t p C →
      ((r - 1) ^ t / (r ^ t - 1) + loss p r ^ t) ^ t⁻¹ ≤ C * (1 - loss p r)) := by
  obtain ⟨hd, q, hq, hcrit, hmean⟩ := parameters hp hr
  have hp₀ := zero_lt_one.trans hp
  have hr₀ := zero_lt_one.trans hr
  have hd₁ := sub_nonneg.mpr hd.2
  have hf := (martingale_path hr hd hq hmean).martingaleOnCover
  have hf_lim := tendsto_moment hp₀ hr₀ hq hcrit (path r (loss p r))
    (u := fun _ ↦ 1 - loss p r) (v := fun _ ↦ 1)
    (fun _ ↦ hd₁) (fun _ ↦ zero_le_one)
    (fun n k hk ↦ by
      rw [path, ite_eq_left hk, Real.eNorm_eq_ofReal (by positivity)])
    (fun n k hk ↦ by
      rw [path, ite_eq_right (not_lt.mpr hk), Real.eNorm_eq_ofReal (by positivity), mul_one])
    tendsto_const_nhds tendsto_const_nhds
  have ht₀ := zero_lt_one.trans ht
  have he := energy_nonneg ht₀ hr
  have hd₀ := hd.1
  have hu := tendsto_energy ht₀ hr
  have hs := tendsto_moment hp₀ hr₀ hq hcrit (fun n ↦ jumpNorm (path r (loss p r)) n t)
    (u := fun k ↦ (energy t r k + loss p r ^ t) ^ t⁻¹) (v := fun n ↦ (energy t r n) ^ t⁻¹)
    (fun k ↦ by have := he k; positivity) (fun n ↦ by have := he n; positivity)
    (fun n k hk ↦ by rw [eNorm_eq_self, jumpNorm_path ht₀ hr hd₀, ite_eq_left hk])
    (fun n k hk ↦ by rw [eNorm_eq_self, jumpNorm_path ht₀ hr hd₀, ite_eq_right (not_lt.mpr hk)])
    ((hu.add_const _).rpow_const (.inr (by positivity))) (hu.rpow_const (.inr (by positivity)))
  have := sub_pos.mpr hr
  have := sub_pos.mpr (Real.one_lt_rpow hr ht₀)
  constructor
  · intro h
    exact le_of_moments hp₀ hq hd₁ (by positivity) hf_lim hs fun n ↦
      h.eLpNorm_le_of_martingaleOnCover ht.le hp.le hf (fun j _ ↦ path_memLp hr hd j _)
  · intro h
    exact le_of_moments hp₀ hq (by positivity) hd₁ hs hf_lim fun n ↦
      h.eLpNorm_jumpNorm_le_of_martingaleOnCover ht.le hp.le hf (fun j _ ↦ path_memLp hr hd j _)

end GeometricStopping

open GeometricStopping

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]
  {p : ℝ} {C : ℝ≥0}

/-- On any nonzero Banach space a martingale type bound with inner exponent `t > 1`
requires a constant at least `p - 1`. -/
theorem MartingaleTypeBound.sub_one_le {t : ℝ} (h : MartingaleTypeBound X t p C) (ht : 1 < t) :
    p - 1 ≤ (C : ℝ) := by
  by_cases hp : 1 < p
  · obtain ⟨x, hx⟩ := exists_norm_eq X (zero_le_one : (0 : ℝ) ≤ 1)
    have hℝ := h.of_linearIsometry (LinearIsometry.toSpanSingleton ℝ X hx)
    have hlim := le_of_tendsto_of_tendsto ((tendsto_loss hp).const_sub 1)
      ((tendsto_exit_jumpNorm hp ht).const_mul (C : ℝ))
      (eventually_mem_nhdsWithin.mono fun r hr ↦ (exit_bounds hp ht hr).1 hℝ)
    have hp₀ := zero_lt_one.trans hp
    field_simp at hlim
    linarith
  · exact (sub_nonpos.mpr (le_of_not_gt hp)).trans C.coe_nonneg

/-- On any nonzero Banach space a martingale cotype bound with inner exponent `q > 1`
requires a constant at least `p' - 1`, where `p'` is the conjugate exponent. -/
theorem MartingaleCotypeBound.conjExponent_sub_one_le {q : ℝ} (h : MartingaleCotypeBound X q p C)
    (hq : 1 < q) :
    Real.conjExponent p - 1 ≤ (C : ℝ) := by
  rw [Real.conjExponent]
  rcases lt_trichotomy p 1 with hp | rfl | hp
  · exact (sub_nonpos.mpr ((div_le_one_of_neg (sub_neg.mpr hp)).mpr (by linarith))).trans
      C.coe_nonneg
  · simp
    linarith [C.coe_nonneg]
  obtain ⟨x, hx⟩ := exists_norm_eq X (zero_le_one : (0 : ℝ) ≤ 1)
  have hℝ := h.of_linearIsometry (LinearIsometry.toSpanSingleton ℝ X hx)
  have hlim := le_of_tendsto_of_tendsto (tendsto_exit_jumpNorm hp hq)
    (((tendsto_loss hp).const_sub 1).const_mul (C : ℝ))
    (eventually_mem_nhdsWithin.mono fun r hr ↦ (exit_bounds hp hq hr).2 hℝ)
  have hp₀ := zero_lt_one.trans hp
  have := sub_pos.mpr hp
  field_simp at hlim ⊢
  linarith

end TauCeti
