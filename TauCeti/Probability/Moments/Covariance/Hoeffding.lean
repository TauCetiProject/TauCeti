/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Algebra.Order.Group.MinMax.Interval
import TauCeti.MeasureTheory.Function.LpSeminorm.Clipping
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.Topology.Algebra.Order.Group

/-!
# Hoeffding's covariance identity

The integral of the joint distribution function minus the product of the marginal
distribution functions measures covariance. In particular, pointwise bounds on joint
distribution functions give bounds on covariance for fixed margins.

We use the signed layer-cake representation anchored at zero. The absolute integral of
each layer is the absolute value of the observation, so Fubini for the product of layers
needs only an integrable product, even when neither variable has a second moment.

The integrability hypotheses are also necessary. The covariance of the variables truncated to
`[a, b]` and `[c, d]` is the integral of the same integrand over `[a, b) × [c, d)`, for any two
almost everywhere measurable variables. So an integrable integrand bounds all truncated
covariances. For integrable variables this makes the product integrable. If the product is
integrable and one variable is not almost everywhere zero, it makes the other variable integrable.

## Main statements

* `TauCeti.hoeffding_covariance`: the integrand is integrable and its integral is the covariance;
* `AEMeasurable.covariance_max_min_eq_setIntegral`: the identity for truncated variables, without
  integrability hypotheses;
* `MeasureTheory.Integrable.integrable_measureReal_le_and_le_sub_mul_iff`: for integrable
  variables, the integrand is integrable exactly when the product of the variables is;
* `AEMeasurable.integrable_of_integrable_measureReal_le_and_le_sub_mul`: if the integrand and
  `X * Y` are integrable and `Y` is not almost everywhere zero, then `X` is integrable;
* `AEMeasurable.integrable_measureReal_le_and_le_sub_mul_iff_of_not_ae_eq_zero`: if `Y` and `X * Y`
  are integrable and `Y` is not almost everywhere zero, the integrand is integrable exactly when
  `X` is.

## References

* P. Embrechts, A. McNeil and D. Straumann, *Correlation and dependency in risk management:
  properties and pitfalls* (1998), equation (17), attributed to Hoeffding (1940).
* For a related formalization under second moment assumptions, see R. Coelho,
  formal-mathfin, MathFin/Probability/Dependence/HoeffdingCovariance.lean.
-/

public section

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

private def layer (a t : ℝ) : ℝ :=
  (Iio a).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t

variable [IsProbabilityMeasure P]

omit [MeasurableSpace Ω] in
private lemma layer_eq_const_sub (X : Ω → ℝ) (t : ℝ) :
    (fun ω ↦ layer (X ω) t) =
      fun ω ↦ (Ici 0).indicator (1 : ℝ → ℝ) t - {ω | X ω ≤ t}.indicator 1 ω := by
  ext ω
  simp only [layer, indicator_apply, mem_Iio, mem_Ici, mem_ofPred, Pi.one_apply]
  split_ifs <;> grind

private lemma covariance_layer (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (s t : ℝ) :
    (∫ ω, layer (X ω) s * layer (Y ω) t ∂P) -
      (∫ ω, layer (X ω) s ∂P) * (∫ ω, layer (Y ω) t ∂P) =
    P.real {ω | X ω ≤ s ∧ Y ω ≤ t} - P.real {ω | X ω ≤ s} * P.real {ω | Y ω ≤ t} := by
  have hs := nullMeasurableSet_le hX (aemeasurable_const (b := s))
  have ht := nullMeasurableSet_le hY (aemeasurable_const (b := t))
  have h : Integrable (1 : Ω → ℝ) P := integrable_const 1
  have hl (Z : Ω → ℝ) (hZ : AEMeasurable Z P) (u : ℝ) :
      MemLp (fun ω ↦ layer (Z ω) u) 2 P := by
    refine MemLp.of_bound (hZ.indicator_Iio_sub_indicator_Iio_zero
      aemeasurable_const).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    simp only [layer, indicator_apply, Pi.one_apply]
    split_ifs <;> norm_num
  refine (covariance_eq_sub (hl X hX s) (hl Y hY t)).symm.trans ?_
  rw [layer_eq_const_sub, layer_eq_const_sub,
    covariance_const_sub_left (h.indicator₀ hs), covariance_const_sub_right (h.indicator₀ ht),
    neg_neg]
  exact covariance_indicator_one hs ht

/-- **Hoeffding's covariance identity**. For integrable variables with integrable product,
the joint CDF minus the product of the marginal CDFs is Lebesgue integrable on the plane
and its integral is the covariance. -/
theorem hoeffding_covariance (hX : Integrable X P) (hY : Integrable Y P)
    (hXY : Integrable (X * Y) P) :
    Integrable (fun p : ℝ × ℝ ↦ P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} -
      P.real {ω | X ω ≤ p.1} * P.real {ω | Y ω ≤ p.2}) ∧
    cov[X, Y; P] = ∫ p : ℝ × ℝ, (P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} -
      P.real {ω | X ω ≤ p.1} * P.real {ω | Y ω ≤ p.2}) := by
  have hx := hX.integrable_integral_indicator_Iio_sub_indicator_Iio_zero
  have hy := hY.integrable_integral_indicator_Iio_sub_indicator_Iio_zero
  have hxy :=
    hX.aemeasurable.integrable_integral_indicator_Iio_sub_indicator_Iio_zero_mul
      hY.aemeasurable hXY
  have ex := hX.integral_integral_indicator_Iio_sub_indicator_Iio_zero
  have ey := hY.integral_integral_indicator_Iio_sub_indicator_Iio_zero
  have exy :=
    hX.aemeasurable.integral_integral_indicator_Iio_sub_indicator_Iio_zero_mul
      hY.aemeasurable hXY
  simp_rw [← covariance_layer hX.aemeasurable hY.aemeasurable]
  unfold layer
  refine ⟨hxy.sub (hx.mul_prod hy), ?_⟩
  rw [integral_sub hxy (hx.mul_prod hy), exy, Measure.volume_eq_prod,
    integral_prod_mul
      (fun s ↦ ∫ ω, ((Iio (X ω)).indicator (1 : ℝ → ℝ) s - (Iio 0).indicator 1 s) ∂P)
      (fun t ↦ ∫ ω, ((Iio (Y ω)).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t) ∂P),
    ex, ey, covariance_eq_integral_mul_add hX hY hXY, probReal_univ]
  ring

/-! ### Truncated variables, and necessity of the integrability hypotheses -/

omit [IsProbabilityMeasure P] in
/-- **Hoeffding's covariance identity for truncated variables.** The covariance of `X` truncated to
`[a, b]` and `Y` truncated to `[c, d]` is the integral of the joint CDF minus the product of the
marginal CDFs of `X` and `Y` over the rectangle `[a, b) × [c, d)`. Neither `X` nor `Y` needs to be
integrable. -/
theorem _root_.AEMeasurable.covariance_max_min_eq_setIntegral [IsZeroOrProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (a b c d : ℝ) :
    cov[fun ω ↦ max a (min b (X ω)), fun ω ↦ max c (min d (Y ω)); P] =
      ∫ p in Ico a b ×ˢ Ico c d, (P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} -
        P.real {ω | X ω ≤ p.1} * P.real {ω | Y ω ≤ p.2}) := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · simp
  have mX := hX.aestronglyMeasurable.memLp_max_min_of_isFiniteMeasure a b 2
  have mY := hY.aestronglyMeasurable.memLp_max_min_of_isFiniteMeasure c d 2
  rw [(hoeffding_covariance (mX.integrable one_le_two) (mY.integrable one_le_two)
    (mX.integrable_mul mY)).2, ← integral_indicator (measurableSet_Ico.prod measurableSet_Ico)]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  -- Outside the rectangle one of the two truncated events is empty or the whole space.
  have key (x z a b : ℝ) : max a (min b z) ≤ x ↔ a ≤ x ∧ (b ≤ x ∨ z ≤ x) := by
    rw [max_le_iff, min_le_iff]
  simp only [key, indicator_apply, mem_prod, mem_Ico]
  by_cases h₁ : a ≤ p.1 <;> by_cases h₂ : b ≤ p.1 <;> by_cases h₃ : c ≤ p.2 <;>
    by_cases h₄ : d ≤ p.2 <;> simp [h₁, h₂, h₃, h₄, not_lt.2, not_le.1]

omit [IsProbabilityMeasure P] in
/-- The integrand of Hoeffding's identity tends to `m - m ^ 2` at infinity, where `m` is the total
mass of `P`. So if it is integrable, then `m` is `0` or `1`. -/
private theorem isZeroOrProbabilityMeasure_of_integrable [IsFiniteMeasure P]
    (h : Integrable (fun p : ℝ × ℝ ↦ P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} -
      P.real {ω | X ω ≤ p.1} * P.real {ω | Y ω ≤ p.2})) : IsZeroOrProbabilityMeasure P := by
  have hlim {s : ℝ × ℝ → Set Ω} (hs : Monotone s) (hU : ∀ ω, ∃ p, ω ∈ s p) :
      Filter.Tendsto (fun p ↦ P.real (s p)) Filter.atTop (nhds (P.real univ)) := by
    rw [← iUnion_eq_univ_iff.2 hU]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hs)
  have hXY := hlim (s := fun p ↦ {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2})
    (fun _ _ hpq _ hω ↦ ⟨hω.1.trans hpq.1, hω.2.trans hpq.2⟩)
    fun ω ↦ ⟨(X ω, Y ω), le_rfl, le_rfl⟩
  have hX := hlim (s := fun p ↦ {ω | X ω ≤ p.1}) (fun _ _ hpq _ hω ↦ le_trans hω hpq.1)
    fun ω ↦ ⟨(X ω, 0), le_refl (X ω)⟩
  have hY := hlim (s := fun p ↦ {ω | Y ω ≤ p.2}) (fun _ _ hpq _ hω ↦ le_trans hω hpq.2)
    fun ω ↦ ⟨(0, Y ω), le_refl (Y ω)⟩
  have h0 := (h.integrableAtFilter Filter.atTop).eq_zero_of_tendsto (fun s hs ↦ ?_)
    (hXY.sub (hX.mul hY))
  · rw [← mul_one_sub, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)), measureReal_def,
      ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _),
      ENNReal.toReal_eq_one_iff] at h0
    exact ⟨h0⟩
  · obtain ⟨p, hp⟩ := Filter.mem_atTop_sets.1 hs
    refine measure_mono_top (fun q hq ↦ hp q hq : Ici p ⊆ s) ?_
    rw [Ici_prod_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ici, Real.volume_Ici,
      ENNReal.top_mul_top]

omit [IsProbabilityMeasure P] in
/-- If the integrand of Hoeffding's identity is integrable, its absolute integral bounds the
covariances of all truncations of `X` and `Y`. -/
private theorem abs_covariance_max_min_le [IsFiniteMeasure P] (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P)
    (h : Integrable (fun p : ℝ × ℝ ↦ P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} -
      P.real {ω | X ω ≤ p.1} * P.real {ω | Y ω ≤ p.2})) (a b c d : ℝ) :
    |(∫ ω, max a (min b (X ω)) * max c (min d (Y ω)) ∂P) -
        (∫ ω, max a (min b (X ω)) ∂P) * ∫ ω, max c (min d (Y ω)) ∂P| ≤
      ∫ p : ℝ × ℝ, |P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} -
        P.real {ω | X ω ≤ p.1} * P.real {ω | Y ω ≤ p.2}| := by
  have := isZeroOrProbabilityMeasure_of_integrable h
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · simp
  have hcov := hX.covariance_max_min_eq_setIntegral hY a b c d
  rw [covariance_eq_sub (hX.aestronglyMeasurable.memLp_max_min_of_isFiniteMeasure a b 2)
    (hY.aestronglyMeasurable.memLp_max_min_of_isFiniteMeasure c d 2)] at hcov
  simp only [Pi.mul_apply] at hcov
  rw [hcov]
  exact (abs_integral_le_integral_abs).trans
    (setIntegral_le_integral h.abs (ae_of_all _ fun _ ↦ abs_nonneg _))

/-- The absolute value of `z` truncated to `[-n, n]` tends to `|z|`. -/
private theorem tendsto_abs_max_neg_min (z : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ |max (-(n : ℝ)) (min n z)|) Filter.atTop (nhds |z|) :=
  ((tendsto_max_neg_min_atTop z).comp tendsto_natCast_atTop_atTop).abs

omit [IsProbabilityMeasure P] in
/-- **The integrable product is necessary in Hoeffding's covariance identity.** For integrable
variables `X` and `Y`, the joint CDF minus the product of the marginal CDFs is Lebesgue integrable
on the plane exactly when the product `X * Y` is integrable. -/
theorem _root_.MeasureTheory.Integrable.integrable_measureReal_le_and_le_sub_mul_iff
    [IsZeroOrProbabilityMeasure P] (hX : Integrable X P) (hY : Integrable Y P) :
    Integrable (fun p : ℝ × ℝ ↦ P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} -
      P.real {ω | X ω ≤ p.1} * P.real {ω | Y ω ≤ p.2}) ↔ Integrable (X * Y) P := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · simp
  refine ⟨fun h ↦ ?_, fun h ↦ (hoeffding_covariance hX hY h).1⟩
  -- The means of the products of truncations are bounded.
  obtain ⟨D, hD⟩ : ∃ D, ∀ {a b c d : ℝ}, a ≤ 0 → 0 ≤ b → c ≤ 0 → 0 ≤ d →
      |∫ ω, max a (min b (X ω)) * max c (min d (Y ω)) ∂P| ≤ D := by
    have hmean {Z : Ω → ℝ} (hZ : Integrable Z P) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
        |∫ ω, max a (min b (Z ω)) ∂P| ≤ ∫ ω, |Z ω| ∂P :=
      norm_integral_le_of_norm_le (f := fun ω ↦ max a (min b (Z ω))) hZ.abs
        (ae_of_all _ fun ω ↦ abs_max_min_le_abs_of_nonpos_of_nonneg ha hb (Z ω))
    refine ⟨_, fun {a b c d} ha hb hc hd ↦ (sub_le_iff_le_add.1
      ((abs_sub_abs_le_abs_sub _ _).trans
        (abs_covariance_max_min_le hX.aemeasurable hY.aemeasurable h a b c d))).trans
      (add_le_add le_rfl ((abs_mul _ _).le.trans (mul_le_mul (hmean hX ha hb) (hmean hY hc hd)
        (abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _))))⟩
  have hint (a b c d : ℝ) :
      Integrable (fun ω ↦ max a (min b (X ω)) * max c (min d (Y ω))) P :=
    (hX.1.memLp_max_min_of_isFiniteMeasure a b 2).integrable_mul
      (hY.1.memLp_max_min_of_isFiniteMeasure c d 2)
  have hsplit (n : ℕ) :
      (fun ω ↦ |max (-(n : ℝ)) (min n (X ω))| * |max (-(n : ℝ)) (min n (Y ω))|) = fun ω ↦
      max 0 (min (n : ℝ) (X ω)) * max 0 (min (n : ℝ) (Y ω)) -
        max 0 (min (n : ℝ) (X ω)) * max (-(n : ℝ)) (min 0 (Y ω)) -
        max (-(n : ℝ)) (min 0 (X ω)) * max 0 (min (n : ℝ) (Y ω)) +
        max (-(n : ℝ)) (min 0 (X ω)) * max (-(n : ℝ)) (min 0 (Y ω)) := by
    ext ω
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    simp only [abs_max_min_eq_sub_of_nonpos_of_nonneg (neg_nonpos.2 hn) hn]
    ring
  have habs : Integrable (fun ω ↦ |X ω| * |Y ω|) P := by
    refine integrable_of_tendsto_of_integral_le (l := Filter.atTop) (D := D - -D - -D + D)
      (F := fun (n : ℕ) ω ↦ |max (-(n : ℝ)) (min n (X ω))| * |max (-(n : ℝ)) (min n (Y ω))|)
      (.of_forall fun n ↦ ?_)
      (.of_forall fun n ↦ ae_of_all _ fun ω ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (ae_of_all _ fun ω ↦ (tendsto_abs_max_neg_min _).mul (tendsto_abs_max_neg_min _))
      (Filter.Frequently.of_forall fun n ↦ ?_)
    · rw [hsplit]
      exact (((hint ..).sub (hint ..)).sub (hint ..)).add (hint ..)
    · have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      have hn' := neg_nonpos.2 hn
      rw [hsplit, integral_add (((hint ..).sub' (hint ..)).sub' (hint ..)) (hint ..),
        integral_sub ((hint ..).sub' (hint ..)) (hint ..), integral_sub (hint ..) (hint ..)]
      exact add_le_add (sub_le_sub (sub_le_sub (abs_le.1 (hD le_rfl hn le_rfl hn)).2
        (abs_le.1 (hD le_rfl hn hn' le_rfl)).1) (abs_le.1 (hD hn' le_rfl le_rfl hn)).1)
        (abs_le.1 (hD hn' le_rfl hn' le_rfl)).2
  refine (integrable_norm_iff (hX.1.mul hY.1)).1 (habs.congr (ae_of_all _ fun ω ↦ ?_))
  simp

omit [IsProbabilityMeasure P] in
/-- If `Y` is not almost everywhere zero, some truncation of `Y` to an interval containing `0` has
nonzero mean. -/
private theorem exists_integral_max_min_ne_zero [IsFiniteMeasure P] (hY : AEMeasurable Y P)
    (hY0 : ¬ Y =ᵐ[P] 0) :
    ∃ c d : ℝ, c ≤ 0 ∧ 0 ≤ d ∧ ∫ ω, max c (min d (Y ω)) ∂P ≠ 0 := by
  by_contra! h
  refine hY0 ?_
  have hint (c d : ℝ) : Integrable (fun ω ↦ max c (min d (Y ω))) P :=
    (hY.aestronglyMeasurable.memLp_max_min_of_isFiniteMeasure c d 1).integrable le_rfl
  have hpos := (integral_eq_zero_iff_of_nonneg (fun _ ↦ le_max_left _ _) (hint 0 1)).1
    (h 0 1 le_rfl zero_le_one)
  have hneg := (integral_eq_zero_iff_of_nonneg
    (fun _ ↦ neg_nonneg.2 (max_le (by norm_num) (min_le_left _ _))) (hint (-1) 0).neg).1
    (by simpa [integral_neg] using h (-1) 0 (by norm_num) le_rfl)
  filter_upwards [hpos, hneg] with ω h₁ h₂
  simp only [Pi.zero_apply] at h₁ h₂ ⊢
  grind

omit [IsProbabilityMeasure P] in
/-- **Integrability of each variable is necessary in Hoeffding's covariance identity.** If `Y` is
not almost everywhere zero, and both the product `X * Y` and the joint CDF minus the product of the
marginal CDFs are integrable, then `X` is integrable. Integrability of `Y` is not assumed, and `P`
can be any finite measure. -/
theorem _root_.AEMeasurable.integrable_of_integrable_measureReal_le_and_le_sub_mul
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : Integrable (X * Y) P) (hY0 : ¬ Y =ᵐ[P] 0)
    (h : Integrable (fun p : ℝ × ℝ ↦ P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} -
      P.real {ω | X ω ≤ p.1} * P.real {ω | Y ω ≤ p.2})) : Integrable X P := by
  have := isZeroOrProbabilityMeasure_of_integrable h
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · simp
  have hT (a b : ℝ) : Integrable (fun ω ↦ max a (min b (X ω))) P :=
    (hX.aestronglyMeasurable.memLp_max_min_of_isFiniteMeasure a b 1).integrable le_rfl
  obtain ⟨c, d, hc, hd, hm⟩ := exists_integral_max_min_ne_zero hY hY0
  -- The means of the truncations of `X` are bounded, by the identity for truncated variables.
  obtain ⟨D, hD⟩ : ∃ D, ∀ {a b : ℝ}, a ≤ 0 → 0 ≤ b → |∫ ω, max a (min b (X ω)) ∂P| ≤ D := by
    obtain ⟨K, hK⟩ : ∃ K, ∀ a b : ℝ,
        |(∫ ω, max a (min b (X ω)) * max c (min d (Y ω)) ∂P) -
          (∫ ω, max a (min b (X ω)) ∂P) * ∫ ω, max c (min d (Y ω)) ∂P| ≤ K :=
      ⟨_, fun a b ↦ abs_covariance_max_min_le hX hY h a b c d⟩
    refine ⟨(K + ∫ ω, |X * Y| ω ∂P) / |∫ ω, max c (min d (Y ω)) ∂P|, fun {a b} ha hb ↦
      (le_div_iff₀ (abs_pos.2 hm)).2 ?_⟩
    rw [← abs_mul]
    refine (sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm _ _).trans_le
      (hK a b)))).trans (add_le_add le_rfl ?_)
    refine norm_integral_le_of_norm_le
      (f := fun ω ↦ max a (min b (X ω)) * max c (min d (Y ω))) hXY.abs (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Pi.abs_apply, Pi.mul_apply, abs_mul]
    exact mul_le_mul (abs_max_min_le_abs_of_nonpos_of_nonneg ha hb _)
      (abs_max_min_le_abs_of_nonpos_of_nonneg hc hd _) (abs_nonneg _) (abs_nonneg _)
  refine (integrable_norm_iff hX.aestronglyMeasurable).1 ?_
  refine integrable_of_tendsto_of_integral_le (l := Filter.atTop) (D := D - -D)
    (F := fun (n : ℕ) ω ↦ |max (-(n : ℝ)) (min n (X ω))|) (.of_forall fun n ↦ (hT ..).abs)
    (.of_forall fun n ↦ ae_of_all _ fun ω ↦ abs_nonneg _)
    (ae_of_all _ fun ω ↦ tendsto_abs_max_neg_min _) (Filter.Frequently.of_forall fun n ↦ ?_)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [abs_max_min_eq_sub_of_nonpos_of_nonneg (neg_nonpos.2 hn) hn]
  rw [integral_sub (hT ..) (hT ..)]
  exact sub_le_sub (abs_le.1 (hD le_rfl hn)).2 (abs_le.1 (hD (neg_nonpos.2 hn) le_rfl)).1

omit [IsProbabilityMeasure P] in
/-- If `Y` and the product `X * Y` are integrable and `Y` is not almost everywhere zero, then the
joint CDF minus the product of the marginal CDFs is Lebesgue integrable on the plane exactly when
`X` is integrable. -/
theorem _root_.AEMeasurable.integrable_measureReal_le_and_le_sub_mul_iff_of_not_ae_eq_zero
    [IsZeroOrProbabilityMeasure P] (hX : AEMeasurable X P) (hY : Integrable Y P)
    (hXY : Integrable (X * Y) P) (hY0 : ¬ Y =ᵐ[P] 0) :
    Integrable (fun p : ℝ × ℝ ↦ P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} -
      P.real {ω | X ω ≤ p.1} * P.real {ω | Y ω ≤ p.2}) ↔ Integrable X P :=
  ⟨hX.integrable_of_integrable_measureReal_le_and_le_sub_mul hY.aemeasurable hXY hY0,
    fun h ↦ (h.integrable_measureReal_le_and_le_sub_mul_iff hY).2 hXY⟩

end TauCeti
