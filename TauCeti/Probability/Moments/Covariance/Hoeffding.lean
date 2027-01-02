/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Probability.Moments.Covariance.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Integral.LayerCake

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
covariances. For integrable variables this makes the product integrable, and if the product and one
variable of nonzero mean are integrable it makes the other variable integrable.

## Main statements

* `TauCeti.hoeffding_covariance`: the integrand is integrable and its integral is the covariance;
* `AEMeasurable.covariance_max_min_eq_setIntegral`: the identity for truncated variables, without
  integrability hypotheses;
* `MeasureTheory.Integrable.integrable_measureReal_le_and_le_sub_mul_iff`: for integrable
  variables, the integrand is integrable exactly when the product of the variables is;
* `AEMeasurable.integrable_measureReal_le_and_le_sub_mul_iff_of_integral_ne_zero`: if `Y` has
  nonzero mean and `X * Y` is integrable, the integrand is integrable exactly when `X` is.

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
private theorem memLp_max_min [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (a b : ℝ) :
    MemLp (fun ω ↦ max a (min (Z ω) b)) 2 P := by
  refine MemLp.of_bound (by fun_prop) (max |a| |b|) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · exact ((neg_le_neg (le_max_left _ _)).trans (neg_abs_le a)).trans (le_max_left _ _)
  · exact max_le_max (le_abs_self a) ((min_le_right _ _).trans (le_abs_self b))

omit [IsProbabilityMeasure P] in
/-- **Hoeffding's covariance identity for truncated variables.** The covariance of `X` truncated to
`[a, b]` and `Y` truncated to `[c, d]` is the integral of the joint CDF minus the product of the
marginal CDFs of `X` and `Y` over the rectangle `[a, b) × [c, d)`. Neither `X` nor `Y` needs to be
integrable. -/
theorem _root_.AEMeasurable.covariance_max_min_eq_setIntegral [IsZeroOrProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (a b c d : ℝ) :
    cov[fun ω ↦ max a (min (X ω) b), fun ω ↦ max c (min (Y ω) d); P] =
      ∫ p in Ico a b ×ˢ Ico c d, (P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} -
        P.real {ω | X ω ≤ p.1} * P.real {ω | Y ω ≤ p.2}) := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · simp
  have mX := memLp_max_min hX a b
  have mY := memLp_max_min hY c d
  rw [(hoeffding_covariance (mX.integrable one_le_two) (mY.integrable one_le_two)
    (mX.integrable_mul mY)).2, ← integral_indicator (measurableSet_Ico.prod measurableSet_Ico)]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  -- Outside the rectangle one of the two truncated events is empty or the whole space.
  have key (x z a b : ℝ) : max a (min z b) ≤ x ↔ a ≤ x ∧ (z ≤ x ∨ b ≤ x) := by
    rw [max_le_iff, min_le_iff]
  simp only [key, indicator_apply, mem_prod, mem_Ico]
  by_cases h₁ : a ≤ p.1 <;> by_cases h₂ : b ≤ p.1 <;> by_cases h₃ : c ≤ p.2 <;>
    by_cases h₄ : d ≤ p.2 <;> simp [h₁, h₂, h₃, h₄, not_lt.2, not_le.1]

/-- If the integrand of Hoeffding's identity is integrable, its absolute integral bounds the
covariances of all truncations of `X` and `Y`. -/
private theorem abs_covariance_max_min_le (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (h : Integrable (fun p : ℝ × ℝ ↦ P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} -
      P.real {ω | X ω ≤ p.1} * P.real {ω | Y ω ≤ p.2})) (a b c d : ℝ) :
    |(∫ ω, max a (min (X ω) b) * max c (min (Y ω) d) ∂P) -
        (∫ ω, max a (min (X ω) b) ∂P) * ∫ ω, max c (min (Y ω) d) ∂P| ≤
      ∫ p : ℝ × ℝ, |P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} -
        P.real {ω | X ω ≤ p.1} * P.real {ω | Y ω ≤ p.2}| := by
  have hcov := hX.covariance_max_min_eq_setIntegral hY a b c d
  rw [covariance_eq_sub (memLp_max_min hX a b) (memLp_max_min hY c d)] at hcov
  simp only [Pi.mul_apply] at hcov
  rw [hcov]
  exact (abs_integral_le_integral_abs).trans
    (setIntegral_le_integral h.abs (ae_of_all _ fun _ ↦ abs_nonneg _))

/-- Truncating to an interval containing `0` does not increase the absolute value. -/
private theorem abs_max_min_le (z : ℝ) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    |max a (min z b)| ≤ |z| := by
  grind

/-- The absolute value of `z` truncated to `[-n, n]`, split by sign. -/
private def truncAbs (n : ℕ) (z : ℝ) : ℝ := max 0 (min z n) - max (-(n : ℝ)) (min z 0)

private theorem truncAbs_nonneg (n : ℕ) (z : ℝ) : 0 ≤ truncAbs n z :=
  sub_nonneg.2 ((max_le (neg_nonpos.2 n.cast_nonneg) (min_le_right _ _)).trans (le_max_left _ _))

private theorem tendsto_truncAbs (z : ℝ) :
    Filter.Tendsto (truncAbs · z) Filter.atTop (nhds |z|) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop ⌈|z|⌉₊] with n hn
  have := (Nat.le_ceil |z|).trans (Nat.cast_le.2 hn)
  grind [truncAbs]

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
      |∫ ω, max a (min (X ω) b) * max c (min (Y ω) d) ∂P| ≤ D := by
    have hmean {Z : Ω → ℝ} (hZ : Integrable Z P) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
        |∫ ω, max a (min (Z ω) b) ∂P| ≤ ∫ ω, |Z ω| ∂P :=
      norm_integral_le_of_norm_le (f := fun ω ↦ max a (min (Z ω) b)) hZ.abs
        (ae_of_all _ fun ω ↦ abs_max_min_le (Z ω) ha hb)
    refine ⟨_, fun {a b c d} ha hb hc hd ↦ (sub_le_iff_le_add.1
      ((abs_sub_abs_le_abs_sub _ _).trans
        (abs_covariance_max_min_le hX.aemeasurable hY.aemeasurable h a b c d))).trans
      (add_le_add le_rfl ((abs_mul _ _).le.trans (mul_le_mul (hmean hX ha hb) (hmean hY hc hd)
        (abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _))))⟩
  have hint (a b c d : ℝ) :
      Integrable (fun ω ↦ max a (min (X ω) b) * max c (min (Y ω) d)) P :=
    (memLp_max_min hX.aemeasurable a b).integrable_mul (memLp_max_min hY.aemeasurable c d)
  have hsplit (n : ℕ) : (fun ω ↦ truncAbs n (X ω) * truncAbs n (Y ω)) = fun ω ↦
      max 0 (min (X ω) n) * max 0 (min (Y ω) n) -
        max 0 (min (X ω) n) * max (-(n : ℝ)) (min (Y ω) 0) -
        max (-(n : ℝ)) (min (X ω) 0) * max 0 (min (Y ω) n) +
        max (-(n : ℝ)) (min (X ω) 0) * max (-(n : ℝ)) (min (Y ω) 0) := by
    ext ω
    simp only [truncAbs]
    ring
  have habs : Integrable (fun ω ↦ |X ω| * |Y ω|) P := by
    refine integrable_of_tendsto_of_integral_le (l := Filter.atTop) (D := D - -D - -D + D)
      (F := fun n ω ↦ truncAbs n (X ω) * truncAbs n (Y ω)) (.of_forall fun n ↦ ?_)
      (.of_forall fun n ↦ ae_of_all _ fun ω ↦
        mul_nonneg (truncAbs_nonneg n _) (truncAbs_nonneg n _))
      (ae_of_all _ fun ω ↦ (tendsto_truncAbs _).mul (tendsto_truncAbs _))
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
/-- **Integrability of each variable is necessary in Hoeffding's covariance identity.** If `Y` has
nonzero mean, so that it is integrable, and the product `X * Y` is integrable, then the joint CDF
minus the product of the marginal CDFs is Lebesgue integrable on the plane exactly when `X` is
integrable. -/
theorem _root_.AEMeasurable.integrable_measureReal_le_and_le_sub_mul_iff_of_integral_ne_zero
    [IsZeroOrProbabilityMeasure P] (hX : AEMeasurable X P) (hXY : Integrable (X * Y) P)
    (hY0 : ∫ ω, Y ω ∂P ≠ 0) :
    Integrable (fun p : ℝ × ℝ ↦ P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} -
      P.real {ω | X ω ≤ p.1} * P.real {ω | Y ω ≤ p.2}) ↔ Integrable X P := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · simp
  have hY : Integrable Y P := .of_integral_ne_zero hY0
  refine ⟨fun h ↦ ?_, fun h ↦ (hoeffding_covariance h hY hXY).1⟩
  have hT {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (a b : ℝ) :
      Integrable (fun ω ↦ max a (min (Z ω) b)) P := (memLp_max_min hZ a b).integrable one_le_two
  -- Some truncation of `Y` has nonzero mean.
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∫ ω, max (-(m : ℝ)) (min (Y ω) m) ∂P ≠ 0 := by
    refine (Filter.Tendsto.eventually_ne (tendsto_integral_of_dominated_convergence
      (fun ω ↦ |Y ω|) (fun m ↦ (hT hY.aemeasurable _ _).1) hY.abs (fun m ↦ ae_of_all _ fun ω ↦
        abs_max_min_le _ (neg_nonpos.2 m.cast_nonneg) m.cast_nonneg)
      (ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' ?_)) hY0).exists
    filter_upwards [Filter.eventually_ge_atTop ⌈|Y ω|⌉₊] with n hn
    have := (Nat.le_ceil |Y ω|).trans (Nat.cast_le.2 hn)
    grind
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  -- So the means of the truncations of `X` are bounded, by the identity for truncated variables.
  obtain ⟨D, hD⟩ : ∃ D, ∀ {a b : ℝ}, a ≤ 0 → 0 ≤ b → |∫ ω, max a (min (X ω) b) ∂P| ≤ D := by
    obtain ⟨K, hK⟩ : ∃ K, ∀ a b : ℝ,
        |(∫ ω, max a (min (X ω) b) * max (-(m : ℝ)) (min (Y ω) m) ∂P) -
          (∫ ω, max a (min (X ω) b) ∂P) * ∫ ω, max (-(m : ℝ)) (min (Y ω) m) ∂P| ≤ K :=
      ⟨_, fun a b ↦ abs_covariance_max_min_le hX hY.aemeasurable h a b (-m) m⟩
    refine ⟨(K + ∫ ω, |X * Y| ω ∂P) / |∫ ω, max (-(m : ℝ)) (min (Y ω) m) ∂P|, fun {a b} ha hb ↦
      (le_div_iff₀ (abs_pos.2 hm)).2 ?_⟩
    rw [← abs_mul]
    refine (sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm _ _).trans_le
      (hK a b)))).trans (add_le_add le_rfl ?_)
    refine norm_integral_le_of_norm_le
      (f := fun ω ↦ max a (min (X ω) b) * max (-(m : ℝ)) (min (Y ω) m)) hXY.abs
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Pi.abs_apply, Pi.mul_apply, abs_mul]
    exact mul_le_mul (abs_max_min_le _ ha hb) (abs_max_min_le _ (neg_nonpos.2 hm0) hm0)
      (abs_nonneg _) (abs_nonneg _)
  have habs : Integrable (fun ω ↦ |X ω|) P := by
    refine integrable_of_tendsto_of_integral_le (l := Filter.atTop) (D := D - -D)
      (F := fun n ω ↦ truncAbs n (X ω)) (.of_forall fun n ↦ (hT hX ..).sub (hT hX ..))
      (.of_forall fun n ↦ ae_of_all _ fun ω ↦ truncAbs_nonneg n _)
      (ae_of_all _ fun ω ↦ tendsto_truncAbs _) (Filter.Frequently.of_forall fun n ↦ ?_)
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    refine (integral_sub (hT hX ..) (hT hX ..)).trans_le ?_
    exact sub_le_sub (abs_le.1 (hD le_rfl hn)).2 (abs_le.1 (hD (neg_nonpos.2 hn) le_rfl)).1
  exact (integrable_norm_iff hX.aestronglyMeasurable).1 habs

end TauCeti
