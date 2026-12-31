/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
public import TauCeti.Probability.BrownianMotion.LocalTime.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Measure.ContinuousDensity
import TauCeti.Probability.BrownianMotion.Integral.Ito.Formula
import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.Martingale.Local.BurkholderDavisGundy
import TauCeti.Probability.Process.ContinuousAE
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.Kolmogorov.Parameter

/-!
# Existence of Brownian local time

A real Brownian motion `B` relative to a filtration, with almost surely continuous paths, has a
local time `L` that is jointly continuous in the time and the level
(`TauCeti.Probability.IsFilteredPreBrownianReal.exists_isBrownianLocalTime`), and every local time
of `B` satisfies Tanaka's formula for the positive part
(`TauCeti.Probability.IsBrownianLocalTime.ae_posPart_sub_eq`),

`(B t - a)⁺ = (B 0 - a)⁺ + ∫₀ᵗ 1_{B > a} dB + L t a / 2`.

Tanaka's formula for `|B - a|` and for the negative part are derived from it in
`TauCeti.Probability.BrownianMotion.LocalTime.Tanaka`.

## Proof

The formula itself is used to define the local time, so the point is to choose the stochastic
integrals `Y a` of the indicators of the half-lines `(a, ∞)` jointly continuous in the level `a` and
the time.

* The bracket of `Y a - Y b` on `[0, T]` is the time that `B` spends between the two levels. Itô's
  formula for a second primitive of a bump function bounds its second moment by a multiple of
  `(b - a) ^ 2`. The Burkholder–Davis–Gundy inequality bounds the fourth moment of the uniform
  distance on `[0, T]` by the same quantity, and Kolmogorov's continuity criterion with values in
  the continuous functions on `[0, T]` provides the jointly continuous versions.
* For a continuous `f` with compact support, Itô's formula writes `∫₀ᵗ f (B s) ds` through the
  stochastic integral of a primitive of `f`, which is an average of the indicators of half-lines. A
  stochastic Fubini theorem, proved by rounding the levels to finitely many values, exchanges this
  average with the stochastic integral, so the occupation measure has the density `L t` against `f`.
* Taking for `f` the thickened indicators of the intervals with rational endpoints identifies the
  occupation measure for all times simultaneously, on one event of probability one.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter VI, §1.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition, Springer,
  1991, §3.6.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ}

/-! ### Integrands and densities along the path -/

/-- A bounded Borel function of a predictable process is a Brownian integrand. -/
private theorem brownianIntegrable_comp [IsFiniteMeasure P] (hp : IsStronglyPredictable ℱ W)
    {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    BrownianIntegrable ℱ P fun s ω ↦ g (W s ω) := by
  have hm : IsStronglyPredictable ℱ fun s ω ↦ g (W s ω) :=
    (hg.comp hp.measurable).stronglyMeasurable
  refine ⟨hm, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  exact .of_bound (hm.mono ℱ.predictable_le_prod).aestronglyMeasurable C
    (ae_of_all _ fun z ↦ hC _)

/-- **Itô integrals of bounded Borel functions of a Brownian motion.** The integrand `g (B)` need
only be predictable up to a null set, so the integral is taken of a predictable process `H` that
agrees with `g (B)` almost everywhere on every finite horizon. -/
theorem IsFilteredPreBrownianReal.exists_isItoIntegral_comp {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (B · ω)) {g : ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ∃ H I, IsItoIntegral ℱ P B H I ∧ ∀ T, Function.uncurry H =ᵐ[(timeMeasure T).prod P]
      Function.uncurry fun s ω ↦ g (B s ω) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨W, hp, -, hW, hWB⟩ := hB.exists_isStronglyPredictable_isBrownianReal_indist hc
  obtain ⟨I, hI, -⟩ := (brownianIntegrable_comp (P := P) hp hg hC).exists_isItoIntegral hW
  exact ⟨_, I, hI.congr_integrator hWB.ae_eq_eval, fun T ↦
    (ProbabilityTheory.Indistinguishable.uncurry_ae_eq_prod hWB (timeMeasure T)).mono fun _ hz ↦
      congrArg g hz⟩

/-- The second moment of an Itô integral whose integrand is bounded by `C`. -/
private theorem lintegral_eNorm_sq_le_of_bound (hW : IsFilteredPreBrownianReal ℱ W P)
    {H I : ℝ≥0 → Ω → ℝ} (hI : IsItoIntegral ℱ P W H I) {C : ℝ} (hC : ∀ s ω, |H s ω| ≤ C)
    (t : ℝ≥0) : ∫⁻ ω, ‖I t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (C ^ 2 * t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  calc ∫⁻ ω, ‖I t ω‖ₑ ^ 2 ∂P ≤ ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P :=
        hI.lintegral_eNorm_sq_le hW t
    _ ≤ ∫⁻ _, ENNReal.ofReal (C ^ 2) ∂(timeMeasure t).prod P := by
        refine lintegral_mono fun p ↦ ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hC _ _) 2)
    _ = ENNReal.ofReal (C ^ 2 * t) := by
        rw [lintegral_const, ← univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ,
          mul_one, ENNReal.ofReal_mul (sq_nonneg C), ENNReal.ofReal_coe_nnreal]

/-- **Itô's formula for a second primitive.** The time integral of `f (W)` is expressed by the
stochastic integral of a primitive of `f`. -/
private theorem ae_integral_comp_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ)
    {I : ℝ≥0 → Ω → ℝ} (hI : IsItoIntegral ℱ P W (fun s ω ↦ ∫ y in c..W s ω, f y) I) :
    ∀ᵐ ω ∂P, ∀ t, ∫ s, f (W s ω) ∂timeMeasure t =
      2 * ((∫ x in (0 : ℝ)..W t ω, ∫ y in c..x, f y) - I t ω) := by
  let G : ℝ → ℝ := fun x ↦ ∫ y in c..x, f y
  let F : ℝ → ℝ := fun x ↦ ∫ z in (0 : ℝ)..x, G z
  have hG : Continuous G := intervalIntegral.continuous_primitive hf.intervalIntegrable c
  have hG' : deriv G = f := funext fun x ↦ hf.deriv_integral f c x
  have hF' : deriv F = G := funext fun x ↦ hG.deriv_integral G 0 x
  have hF : ContDiff ℝ 2 F := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from (one_add_one_eq_two).symm, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hG.integral_hasStrictDerivAt 0 x).hasDerivAt.differentiableAt, by simp, ?_⟩
    rw [hF', contDiff_one_iff_deriv, hG']
    exact ⟨fun x ↦ (hf.integral_hasStrictDerivAt c x).hasDerivAt.differentiableAt, hf⟩
  have hF2 : iteratedDeriv 2 F = f := by rw [iteratedDeriv_succ, iteratedDeriv_one, hF', hG']
  have hito := IsItoIntegral.ito_formula hW hc hF (I := I) (by simpa only [hF'] using hI)
  filter_upwards [hito] with ω hω t
  have h := hω t
  rw [hF2, show F 0 = 0 from intervalIntegral.integral_same] at h
  linarith

/-- For a continuous `f` vanishing outside `[c, d]`, the primitive of `f` from `c` averages the
indicators of the half-lines above the levels `a` with weight `f a`. -/
private theorem intervalIntegral_eq_setIntegral_indicator {f : ℝ → ℝ} {c d : ℝ}
    (hz : ∀ x ∉ Icc c d, f x = 0) (x : ℝ) :
    ∫ y in c..x, f y = ∫ a in Icc c d, f a * (Ioi a).indicator 1 x := by
  have hind : (fun a ↦ f a * (Ioi a).indicator 1 x) = (Iio x).indicator f := by
    ext a
    by_cases ha : a < x <;> simp [ha]
  rw [hind, setIntegral_indicator measurableSet_Iio]
  rcases le_or_gt c x with hx | hx
  · rw [intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo,
      ← integral_Ico_eq_integral_Ioo]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico
      (fun a ha ↦ ⟨ha.1.1, ha.2⟩) fun a ha ↦ hz a fun h ↦ ha.2 ⟨h, ha.1.2⟩
  · rw [show Icc c d ∩ Iio x = ∅ from eq_empty_of_forall_notMem fun a ha ↦
      (ha.1.1.trans_lt ha.2).not_gt hx, setIntegral_empty, intervalIntegral.integral_of_ge hx.le,
      integral_Ioc_eq_integral_Ioo, setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
    exact fun a ha ↦ hz a fun h ↦ ha.2.not_ge h.1

/-- The elementary bound `(2 (F - y)) ^ 2 ≤ 8 K ^ 2 w ^ 2 + 8 y ^ 2` for `|F| ≤ K |w|`, in extended
nonnegative reals. -/
private theorem ofReal_two_mul_sub_sq_le {F K w : ℝ} (hF : |F| ≤ K * |w|) (y : ℝ) :
    ENNReal.ofReal (2 * (F - y)) ^ 2 ≤ ENNReal.ofReal (8 * K ^ 2) * ‖w‖ₑ ^ 2 + 8 * ‖y‖ₑ ^ 2 := by
  have hreal : (2 * (F - y)) ^ 2 ≤ 8 * K ^ 2 * ‖w‖ ^ 2 + 8 * ‖y‖ ^ 2 := by
    have h1 : F ^ 2 ≤ (K * |w|) ^ 2 := sq_le_sq' (abs_le.1 hF).1 (abs_le.1 hF).2
    simp only [Real.norm_eq_abs, sq_abs, mul_pow] at h1 ⊢
    nlinarith [sq_nonneg (F + y)]
  calc ENNReal.ofReal (2 * (F - y)) ^ 2 ≤ ENNReal.ofReal |2 * (F - y)| ^ 2 := by
        gcongr
        exact le_abs_self _
    _ = ENNReal.ofReal ((2 * (F - y)) ^ 2) := by rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ ≤ ENNReal.ofReal (8 * K ^ 2 * ‖w‖ ^ 2 + 8 * ‖y‖ ^ 2) := ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := 8 * K ^ 2) (by positivity),
          ENNReal.ofReal_mul (p := 8) (q := ‖y‖ ^ 2) (by positivity),
          ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
          ofReal_norm, ENNReal.ofReal_ofNat]

/-- The second moment of the time integral of a function with bounded primitive. -/
private theorem lintegral_sq_integral_comp_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hp : IsStronglyPredictable ℱ W) (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) {f : ℝ → ℝ}
    (hf : Continuous f) (c : ℝ) {K : ℝ} (hK : ∀ x, |∫ y in c..x, f y| ≤ K) (T : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (∫ s, f (W s ω) ∂timeMeasure T) ^ 2 ∂P ≤
      ENNReal.ofReal (16 * K ^ 2 * T) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hG : Continuous fun x ↦ ∫ y in c..x, f y :=
    intervalIntegral.continuous_primitive hf.intervalIntegrable c
  obtain ⟨I, hI, -⟩ := (brownianIntegrable_comp (P := P) hp hG.measurable hK).exists_isItoIntegral
    hW
  have hWI := lintegral_eNorm_sq_le_of_bound hW (IsItoIntegral.one hc hW.eval_zero_ae_eq_zero)
    (C := 1) (fun _ _ ↦ by simp) T
  have hII := lintegral_eNorm_sq_le_of_bound hW hI (fun _ _ ↦ hK _) T
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (∫ s, f (W s ω) ∂timeMeasure T) ^ 2 ≤
      ENNReal.ofReal (8 * K ^ 2) * ‖W T ω‖ₑ ^ 2 + 8 * ‖I T ω‖ₑ ^ 2 := by
    filter_upwards [ae_integral_comp_eq hW hc hf c hI] with ω hω
    rw [hω T]
    refine ofReal_two_mul_sub_sq_le ?_ _
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := W T ω)
      (fun x _ ↦ (Real.norm_eq_abs _).trans_le (hK x))
  calc ∫⁻ ω, ENNReal.ofReal (∫ s, f (W s ω) ∂timeMeasure T) ^ 2 ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (8 * K ^ 2) * ‖W T ω‖ₑ ^ 2 + 8 * ‖I T ω‖ₑ ^ 2) ∂P :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal (8 * K ^ 2) * ∫⁻ ω, ‖W T ω‖ₑ ^ 2 ∂P + 8 * ∫⁻ ω, ‖I T ω‖ₑ ^ 2 ∂P := by
        rw [lintegral_add_left' (((hW.adapted.measurable (i := T)).eNorm.pow_const 2).const_mul
          _).aemeasurable, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ (by simp)]
    _ ≤ ENNReal.ofReal (8 * K ^ 2) * ENNReal.ofReal (1 ^ 2 * T) +
          8 * ENNReal.ofReal (K ^ 2 * T) := by gcongr
    _ = ENNReal.ofReal (16 * K ^ 2 * T) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 8,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        ring

/-! ### Joint continuity in the level and the time -/

/-- The primitive of a function with values in `[0, 1]` vanishing outside `[c, d]` is bounded by
the length of this interval. -/
private theorem abs_intervalIntegral_le {f : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) (hz : ∀ x ∉ Icc c d, f x = 0) (x : ℝ) :
    |∫ y in c..x, f y| ≤ d - c := by
  rw [intervalIntegral_eq_setIntegral_indicator hz]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc c d) (C := 1)
    (f := fun a ↦ f a * (Ioi a).indicator 1 x) (by simp) fun a _ ↦ by
      by_cases ha : a < x <;> simp [ha, abs_of_nonneg (h0 a), h1 a]
  rwa [one_mul, Real.volume_real_Icc_of_le hcd, Real.norm_eq_abs] at h

/-- The thickened indicator of `[p, q]` with thickness `δ` vanishes outside `[p - δ, q + δ]`. -/
private theorem thickenedIndicator_Icc_eq_zero {p q δ : ℝ} (hδ : 0 < δ) {x : ℝ}
    (hx : x ∉ Icc (p - δ) (q + δ)) : thickenedIndicator hδ (Icc p q) x = 0 := by
  refine thickenedIndicator_zero hδ _ fun h ↦ hx ?_
  obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 h
  rw [Real.dist_eq, abs_lt] at hxz
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- The fourth power of the root, in extended nonnegative reals. -/
private theorem ofReal_sqrt_rpow_four {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal √x ^ (4 : ℝ) = ENNReal.ofReal x ^ 2 := by
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow hx, show 4 = 2 * 2 from rfl,
    pow_mul, Real.sq_sqrt hx]

/-- The squared difference of the indicators of the half-lines above `a ≤ b` is dominated by every
nonnegative function that is one on `[a, b]`. -/
private theorem indicator_Ioi_sub_sq_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x ∈ Icc a b, f x = 1) (x : ℝ) :
    ((Ioi a).indicator 1 x - (Ioi b).indicator 1 x) ^ 2 ≤ f x := by
  by_cases ha : a < x
  · by_cases hb : b < x
    · simpa [ha, hb] using h0 x
    · simp [ha, hb, h1 x ⟨ha.le, not_lt.1 hb⟩]
  · simpa [ha, ((not_lt.1 ha).trans hab).not_gt] using h0 x

/-- **The moment bound in the level.** The integrals of the indicators of the half-lines above two
levels `a < b` have a uniform distance on `[0, T]` whose fourth moment is of order `(b - a) ^ 2`. -/
private theorem lintegral_iSup_edist_rpow_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hp : IsStronglyPredictable ℱ W) (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) {a b : ℝ} (hab : a < b)
    {J₁ J₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoIntegral ℱ P W (fun s ω ↦ (Ioi a).indicator 1 (W s ω)) J₁)
    (h₂ : IsItoIntegral ℱ P W (fun s ω ↦ (Ioi b).indicator 1 (W s ω)) J₂) (T : ℝ≥0) :
    ∫⁻ ω, (⨆ t ≤ T, edist (J₁ t ω) (J₂ t ω)) ^ (4 : ℝ) ∂P ≤
      2 ^ (15 : ℝ) * ENNReal.ofReal (144 * T * (b - a) ^ 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hδ : 0 < b - a := sub_pos.2 hab
  let f : ℝ → ℝ := fun x ↦ thickenedIndicator hδ (Icc a b) x
  have hf : Continuous f := NNReal.continuous_coe.comp (thickenedIndicator hδ (Icc a b)).continuous
  have hf0 (x : ℝ) : 0 ≤ f x := NNReal.coe_nonneg _
  have hf1 (x : ℝ) : f x ≤ 1 := by exact_mod_cast thickenedIndicator_le_one hδ (Icc a b) x
  have hK (x : ℝ) : |∫ y in (a - (b - a))..x, f y| ≤ 3 * (b - a) := by
    refine (abs_intervalIntegral_le (d := b + (b - a)) (by linarith) hf0 hf1 (fun y hy ↦ ?_)
      x).trans (by linarith)
    simp only [f, thickenedIndicator_Icc_eq_zero hδ hy, NNReal.coe_zero]
  -- The difference of the integrals, in a predictable version, and its bracket.
  let H : ℝ≥0 → Ω → ℝ :=
    (fun s ω ↦ (Ioi a).indicator 1 (W s ω)) - fun s ω ↦ (Ioi b).indicator 1 (W s ω)
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ s, H s ω ^ 2 ∂timeMeasure t
  obtain ⟨V, hVp, hV, hVD⟩ := (h₁.sub h₂).exists_isStronglyPredictable_indist hW.adapted
  have hVprog := hVp.isStronglyProgressive
  have hBDG := Locally.lintegral_iSup_eNorm_rpow_le (A := A) (p := 4)
    (hV.locally_martingale hW hVprog) hV.ae_continuous
    (by simpa only [Real.norm_eq_abs, sq_abs] using hV.locally_martingale_sq_sub hW hVprog)
    (by filter_upwards [hV.locallyBrownianIntegrable.ae_monotone_integral_sq_timeMeasure,
          hV.locallyBrownianIntegrable.ae_continuous_integral_sq_timeMeasure] with ω h h'
        exact ⟨h, h'⟩)
    hV.eval_zero_ae_eq_zero (by simp [A]) (by norm_num) T
  have hbracket : ∀ᵐ ω ∂P, ENNReal.ofReal √(A T ω) ^ (4 : ℝ) ≤
      ENNReal.ofReal (∫ s, f (W s ω) ∂timeMeasure T) ^ 2 := by
    filter_upwards [hc] with ω hω
    rw [ofReal_sqrt_rpow_four (integral_nonneg fun _ ↦ sq_nonneg _)]
    refine pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal ?_) 2
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (memLp_one_iff_integrable.1 ((hf.comp hω).memLp_timeMeasure 1 T))
      (ae_of_all _ fun s ↦ ?_)
    exact indicator_Ioi_sub_sq_le hab.le hf0
      (fun x hx ↦ by simp only [f, thickenedIndicator_one hδ _ hx, NNReal.coe_one]) (W s ω)
  calc ∫⁻ ω, (⨆ t ≤ T, edist (J₁ t ω) (J₂ t ω)) ^ (4 : ℝ) ∂P
      = ∫⁻ ω, (⨆ t ≤ T, ‖V t ω‖ₑ) ^ (4 : ℝ) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hVD] with ω hω
        simp only [hω, Pi.sub_apply, eDist_eq_eNorm_sub]
    _ ≤ 2 ^ (((4 : ℝ) + 1) * (4 + 2) / 2) * ∫⁻ ω, ENNReal.ofReal √(A T ω) ^ (4 : ℝ) ∂P := hBDG
    _ ≤ 2 ^ (15 : ℝ) * ENNReal.ofReal (16 * (3 * (b - a)) ^ 2 * T) := by
        rw [show ((4 : ℝ) + 1) * (4 + 2) / 2 = 15 by norm_num]
        gcongr
        exact (lintegral_mono_ae hbracket).trans (lintegral_sq_integral_comp_le hW hp hc hf _ hK T)
    _ = 2 ^ (15 : ℝ) * ENNReal.ofReal (144 * T * (b - a) ^ 2) := by
        congr 2
        ring

/-- **The stochastic integrals of the half-line indicators are jointly continuous.** There are
versions `Y a` of the integrals of the indicators of `(a, ∞)` along the path that are almost surely
continuous in the level `a` and the time together. -/
private theorem exists_continuous_isItoIntegral_indicator (hW : IsFilteredPreBrownianReal ℱ W P)
    (hp : IsStronglyPredictable ℱ W) (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) :
    ∃ Y : ℝ → ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, Continuous fun x : ℝ × ℝ≥0 ↦ Y x.1 x.2 ω) ∧
      ∀ a, IsItoIntegral ℱ P W (fun s ω ↦ (Ioi a).indicator 1 (W s ω)) (Y a) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hind (a : ℝ) : BrownianIntegrable ℱ P fun s ω ↦ (Ioi a).indicator 1 (W s ω) :=
    brownianIntegrable_comp hp (measurable_one.indicator measurableSet_Ioi) (C := 1) fun x ↦ by
      by_cases h : a < x <;> simp [h]
  choose J hJ using fun a ↦ ((hind a).exists_isItoIntegral hW).imp fun _ h ↦ h.1
  have hle (N : ℕ) (a b : ℝ) : ∫⁻ ω, (⨆ t ≤ (N : ℝ≥0), edist (J a t ω) (J b t ω)) ^ (4 : ℝ) ∂P ≤
      (2 ^ (15 : ℝ) * (144 * N) : ℝ≥0) * edist a b ^ (2 : ℝ) := by
    have hconst (r : ℝ) : 2 ^ (15 : ℝ) * ENNReal.ofReal (144 * (N : ℝ≥0) * r ^ 2) =
        (2 ^ (15 : ℝ) * (144 * N) : ℝ≥0) * ‖r‖ₑ ^ (2 : ℝ) := by
      rw [ENNReal.ofReal_mul (by positivity), ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
        ← Real.norm_eq_abs, ofReal_norm, ENNReal.rpow_two, ← mul_assoc]
      congr 1
      rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by norm_num), ENNReal.coe_ofNat]
      congr 1
      rw [show (144 * ((N : ℝ≥0) : ℝ)) = ((144 * N : ℝ≥0) : ℝ) by push_cast; ring,
        ENNReal.ofReal_coe_nnreal]
    rcases lt_trichotomy a b with hab | rfl | hab
    · refine (lintegral_iSup_edist_rpow_le hW hp hc hab (hJ a) (hJ b) N).trans_eq ?_
      rw [hconst, edist_comm a b, eDist_eq_eNorm_sub]
    · simp
    · simp only [edist_comm (J a _ _)]
      refine (lintegral_iSup_edist_rpow_le hW hp hc hab (hJ b) (hJ a) N).trans_eq ?_
      rw [hconst, eDist_eq_eNorm_sub]
  obtain ⟨Y, -, hY, hYJ⟩ := exists_continuous_uncurry_modification
    (fun a t ↦ ((hJ a).aestronglyMeasurable hW.adapted t).aemeasurable)
    (fun a ↦ (hJ a).ae_continuous) one_lt_two fun N a _ b _ ↦ hle N a b
  exact ⟨Y, hY, fun a ↦ (hJ a).congr (hYJ a).symm⟩

/-! ### The stochastic Fubini theorem -/

/-- A finite linear combination of Itô integrals is the integral of the linear combination. -/
private theorem isItoIntegral_sum_mul {κ : Type*} (s : Finset κ) (w : κ → ℝ)
    {H J : κ → ℝ≥0 → Ω → ℝ} (hJ : ∀ v, IsItoIntegral ℱ P W (H v) (J v)) :
    IsItoIntegral ℱ P W (fun t ω ↦ ∑ v ∈ s, w v * H v t ω)
      fun t ω ↦ ∑ v ∈ s, w v * J v t ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact IsItoIntegral.zero
  | insert v s hv ih => simp only [Finset.sum_insert hv]; exact ((hJ v).smul (w v)).add ih

/-- The integral of a function of the values of a simple function, with weight `f`, is a finite
sum. -/
private theorem integral_mul_comp_simpleFunc {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ)
    (φ : SimpleFunc ℝ ℝ) (g : ℝ → ℝ) :
    ∫ a, f a * g (φ a) ∂μ = ∑ v ∈ φ.range, (∫ a in φ ⁻¹' {v}, f a ∂μ) * g v := by
  have h (a : ℝ) : f a * g (φ a) = ∑ v ∈ φ.range, (φ ⁻¹' {v}).indicator f a * g v := by
    rw [Finset.sum_eq_single_of_mem _ (φ.mem_range_self a) fun v _ hv ↦ ?_]
    · simp
    · simp [hv.symm]
  simp only [h]
  rw [integral_finsetSum _ fun v _ ↦ (hf.indicator (φ.measurableSet_fiber v)).mul_const _]
  simp only [integral_mul_const, integral_indicator (φ.measurableSet_fiber _)]

/-- Dominated convergence for a uniformly bounded sequence with an integrable weight. -/
private theorem tendsto_integral_mul_of_bound {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ)
    {g : ℕ → ℝ → ℝ} {g' : ℝ → ℝ} {C : ℝ} (hg : ∀ n, Measurable (g n)) (hC : ∀ n a, ‖g n a‖ ≤ C)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n ↦ g n a) atTop (𝓝 (g' a))) :
    Tendsto (fun n ↦ ∫ a, f a * g n a ∂μ) atTop (𝓝 (∫ a, f a * g' a ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun a ↦ ‖f a‖ * C)
    (fun n ↦ hf.aestronglyMeasurable.mul (hg n).aestronglyMeasurable) (hf.norm.mul_const C)
    (fun n ↦ ae_of_all _ fun a ↦ by rw [norm_mul]; gcongr; exact hC n a)
    (hlim.mono fun _ ha ↦ ha.const_mul _)

/-- **Dominated convergence for Itô integrals** of uniformly bounded integrands that converge
pointwise. -/
private theorem tendstoInMeasure_isItoIntegral_of_bound (hW : IsFilteredPreBrownianReal ℱ W P)
    {G S : ℕ → ℝ≥0 → Ω → ℝ} {H I : ℝ≥0 → Ω → ℝ} (hS : ∀ n, IsItoIntegral ℱ P W (G n) (S n))
    (hI : IsItoIntegral ℱ P W H I) {C : ℝ} (hC : ∀ n s ω, ‖G n s ω‖ ≤ C)
    (hlim : ∀ s ω, Tendsto (fun n ↦ G n s ω) atTop (𝓝 (H s ω))) (t : ℝ≥0) :
    TendstoInMeasure P (fun n ↦ S n t) atTop (I t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hC' (s : ℝ≥0) (ω : Ω) : ‖H s ω‖ ≤ C := le_of_tendsto' (hlim s ω).norm fun n ↦ hC n s ω
  have hsq : Tendsto (fun n ↦ eLpNorm (S n t - I t) 2 P ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (h := fun n ↦ ∫⁻ z, ‖(G n - H) z.1 z.2‖ₑ ^ 2 ∂(timeMeasure t).prod P)
      tendsto_const_nhds ?_ (fun _ ↦ zero_le) fun n ↦ ?_
    · rw [← lintegral_zero (μ := (timeMeasure t).prod P)]
      refine tendsto_lintegral_of_dominated_convergence' (fun _ ↦ ENNReal.ofReal (C + C) ^ 2)
        (fun n ↦ ?_) (fun n ↦ ae_of_all _ fun z ↦ ?_) ?_ (ae_of_all _ fun z ↦ ?_)
      · exact ((((hS n).sub hI).isStronglyPredictable.mono
          ℱ.predictable_le_prod).measurable.eNorm.pow_const 2).aemeasurable
      · refine pow_le_pow_left₀ zero_le ?_ 2
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal
          ((norm_sub_le _ _).trans (add_le_add (hC _ _ _) (hC' _ _)))
      · rw [lintegral_const]
        finiteness
      · simpa only [Pi.sub_apply, sub_self, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow] using
          ENNReal.Tendsto.pow (n := 2) ((hlim z.1 z.2).sub_const (H z.1 z.2)).eNorm
    · rw [eLpNorm_two_sq_eq_lintegral (((hS n).aestronglyMeasurable hW.adapted t).sub
        (hI.aestronglyMeasurable hW.adapted t))]
      exact ((hS n).sub hI).lintegral_eNorm_sq_le hW t
  refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero ?_
  have h := ((ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).tendsto 0).comp hsq
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h
  refine h.congr fun k ↦ ?_
  rw [Function.comp_apply, ← ENNReal.rpow_two, ENNReal.rpow_rpow_inv two_ne_zero]

/-- **Stochastic Fubini theorem for the half-line indicators.** The stochastic integral of a
weighted average of the indicators of `(a, ∞)`, `a ∈ [c, d]`, is the weighted average of their
integrals, for versions of these that are jointly continuous in the level and the time. -/
private theorem ae_eq_setIntegral_of_isItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    {Y : ℝ → ℝ≥0 → Ω → ℝ} (hYc : ∀ᵐ ω ∂P, Continuous fun x : ℝ × ℝ≥0 ↦ Y x.1 x.2 ω)
    (hY : ∀ a, IsItoIntegral ℱ P W (fun s ω ↦ (Ioi a).indicator 1 (W s ω)) (Y a))
    {f : ℝ → ℝ} (hf : Continuous f) {c d : ℝ} (hcd : c ≤ d) {I : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral ℱ P W
      (fun s ω ↦ ∫ a in Icc c d, f a * (Ioi a).indicator 1 (W s ω)) I) (t : ℝ≥0) :
    I t =ᵐ[P] fun ω ↦ ∫ a in Icc c d, f a * Y a t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  set μ := volume.restrict (Icc c d)
  have hfμ : Integrable f μ := hf.integrableOn_Icc
  -- Round the levels to finitely many values in `[c, d]`.
  let φ (n : ℕ) : SimpleFunc ℝ ℝ :=
    SimpleFunc.approxOn id measurable_id (Icc c d) c (left_mem_Icc.2 hcd) n
  have hφmem (n : ℕ) (a : ℝ) : φ n a ∈ Icc c d := SimpleFunc.approxOn_mem _ _ n a
  have hφ : ∀ᵐ a ∂μ, Tendsto (fun n ↦ φ n a) atTop (𝓝 a) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
    exact SimpleFunc.tendsto_approxOn measurable_id _ (subset_closure ha)
  let S (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := ∫ a, f a * Y (φ n a) t ω ∂μ
  have hS (n : ℕ) : IsItoIntegral ℱ P W
      (fun s ω ↦ ∫ a, f a * (Ioi (φ n a)).indicator 1 (W s ω) ∂μ) (S n) := by
    simpa only [S, fun s ω ↦ integral_mul_comp_simpleFunc hfμ (φ n)
        fun v ↦ (Ioi v).indicator 1 (W s ω),
      fun t ω ↦ integral_mul_comp_simpleFunc hfμ (φ n) fun v ↦ Y v t ω]
      using isItoIntegral_sum_mul (φ n).range _ hY
  -- The rounded integrals converge to the average of the continuous versions.
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ S n t ω) atTop (𝓝 (∫ a, f a * Y a t ω ∂μ)) := by
    filter_upwards [hYc] with ω hω
    have hYt : Continuous (Y · t ω) := hω.comp (Continuous.prodMk_left t)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn
      hYt.continuousOn
    refine tendsto_integral_mul_of_bound hfμ (g := fun n a ↦ Y (φ n a) t ω)
      (fun n ↦ hYt.measurable.comp (φ n).measurable) (fun n a ↦ hC _ (hφmem n a)) ?_
    filter_upwards [hφ] with a ha using (hYt.tendsto a).comp ha
  -- By dominated convergence for Itô integrals, they also converge to the integral of the average.
  have hG (x : ℝ) : Tendsto (fun n ↦ ∫ a, f a * (Ioi (φ n a)).indicator 1 x ∂μ) atTop
      (𝓝 (∫ a, f a * (Ioi a).indicator 1 x ∂μ)) := by
    have hind (a : ℝ) : (Ioi a).indicator (1 : ℝ → ℝ) x = (Iio x).indicator 1 a := by
      by_cases h : a < x <;> simp [h]
    simp only [hind]
    refine tendsto_integral_mul_of_bound hfμ (g := fun n a ↦ (Iio x).indicator 1 (φ n a)) (C := 1)
      (fun n ↦ (measurable_one.indicator measurableSet_Iio).comp (φ n).measurable)
      (fun n a ↦ by by_cases h : φ n a < x <;> simp [h]) ?_
    filter_upwards [hφ, ae_restrict_of_ae (Measure.ae_ne volume x)] with a ha hax
    refine Tendsto.comp (ContinuousAt.tendsto ?_) ha
    exact continuous_one.continuousOn.continuousAt_indicator (by simpa using hax)
  have hbound (x : ℝ) (n : ℕ) :
      ‖∫ a, f a * (Ioi (φ n a)).indicator 1 x ∂μ‖ ≤ ∫ a, ‖f a‖ ∂μ := by
    refine norm_integral_le_of_norm_le hfμ.norm (ae_of_all _ fun a ↦ ?_)
    by_cases h : φ n a < x <;> simp [h]
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_isItoIntegral_of_bound hW hS hI (fun n _ _ ↦ hbound _ n) (fun _ _ ↦ hG _) t)
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hS n).aestronglyMeasurable hW.adapted t) hlim)

/-! ### The occupation formula -/

/-- The integral of the indicator of the half-line above `a` is an increment of the positive
part. -/
private theorem intervalIntegral_indicator_Ioi (a w : ℝ) :
    ∫ x in (0 : ℝ)..w, (Ioi a).indicator 1 x = (w - a)⁺ - (0 - a)⁺ := by
  refine integral_eq_of_hasDerivAt_off_countable (fun x ↦ (x - a)⁺) _ (countable_singleton a)
    (by fun_prop) (fun x hx ↦ ?_)
    ((intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      (measurable_one.indicator measurableSet_Ioi).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by by_cases h : a < x <;> simp [h]))
  rcases lt_or_gt_of_ne (show x ≠ a from hx.2) with h | h
  · rw [indicator_of_notMem (by simpa using h.le)]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy using posPart_eq_zero.2 (sub_nonpos.2 hy.le)
  · rw [indicator_of_mem (by simpa using h)]
    refine ((hasDerivAt_id x).sub_const a).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy using posPart_eq_self.2 (sub_nonneg.2 hy.le)

/-- For a continuous `f` vanishing outside `[c, d]`, the second primitive of `f` averages the
increments of the positive parts `(x - a)⁺` with weight `f a`. -/
private theorem intervalIntegral_intervalIntegral_eq {f : ℝ → ℝ} (hf : Continuous f) {c d : ℝ}
    (hz : ∀ x ∉ Icc c d, f x = 0) (w : ℝ) :
    ∫ x in (0 : ℝ)..w, ∫ y in c..x, f y = ∫ a in Icc c d, f a * ((w - a)⁺ - (0 - a)⁺) := by
  simp only [intervalIntegral_eq_setIntegral_indicator hz]
  have hfi : Integrable f (volume.restrict (Icc c d)) := hf.integrableOn_Icc
  rw [intervalIntegral_integral_swap]
  · simp only [intervalIntegral.integral_const_mul, intervalIntegral_indicator_Ioi]
  · have hm : Measurable fun z : ℝ × ℝ ↦ (Ioi z.2).indicator (1 : ℝ → ℝ) z.1 :=
      measurable_const.indicator (s := {z : ℝ × ℝ | z.2 < z.1})
        (measurableSet_lt measurable_snd measurable_fst)
    have : IsFiniteMeasure (volume.restrict (uIoc 0 w)) := ⟨by simp [uIoc]⟩
    refine (hfi.comp_snd _).mono
      ((hf.measurable.comp measurable_snd).mul hm).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    by_cases h : z.2 < z.1 <;> simp [Function.uncurry, h]

/-- **The occupation formula for a continuous function** vanishing outside `[c, d]`. The density
`2 ((W t - a)⁺ - (0 - a)⁺ - Y a t)` is the one given by Itô's formula for a second primitive. -/
private theorem ae_integral_comp_eq_setIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hp : IsStronglyPredictable ℱ W) (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) {Y : ℝ → ℝ≥0 → Ω → ℝ}
    (hYc : ∀ᵐ ω ∂P, Continuous fun x : ℝ × ℝ≥0 ↦ Y x.1 x.2 ω)
    (hY : ∀ a, IsItoIntegral ℱ P W (fun s ω ↦ (Ioi a).indicator 1 (W s ω)) (Y a))
    {f : ℝ → ℝ} (hf : Continuous f) {c d : ℝ} (hcd : c ≤ d) (hz : ∀ x ∉ Icc c d, f x = 0)
    {K : ℝ} (hK : ∀ x, |∫ y in c..x, f y| ≤ K) :
    ∀ᵐ ω ∂P, ∀ t, ∫ s, f (W s ω) ∂timeMeasure t =
      ∫ a in Icc c d, f a * (2 * ((W t ω - a)⁺ - (0 - a)⁺ - Y a t ω)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨I, hI, -, -⟩ := (brownianIntegrable_comp (P := P) hp
    (intervalIntegral.continuous_primitive hf.intervalIntegrable c).measurable
    hK).exists_isItoIntegral hW
  have hIY : I ≡ᵐ[P] fun t ω ↦ ∫ a in Icc c d, f a * Y a t ω := by
    refine indist_of_forall_ae_eq hI.ae_continuous ?_ (ae_eq_setIntegral_of_isItoIntegral hW hYc hY
      hf hcd (by simpa only [intervalIntegral_eq_setIntegral_indicator hz] using hI))
    filter_upwards [hYc] with ω hω
    exact continuous_parametric_integral_of_continuous
      ((hf.comp continuous_snd).mul (hω.comp continuous_swap)) isCompact_Icc
  filter_upwards [ae_integral_comp_eq hW hc hf c hI, hIY, hYc] with ω hω hωI hωY t
  have hYt : Continuous (Y · t ω) := hωY.comp (Continuous.prodMk_left t)
  rw [hω t, hωI t, intervalIntegral_intervalIntegral_eq hf hz, ← integral_sub, ← integral_const_mul]
  · exact integral_congr_ae (ae_of_all _ fun a ↦ by ring)
  · exact Continuous.integrableOn_Icc (by fun_prop)
  · exact Continuous.integrableOn_Icc (by fun_prop)

/-- If the occupation formula holds for the thickened indicators of an interval, then the measure of
the interval is the integral of the density. -/
private theorem measureReal_Icc_eq_of_thickenedIndicator {μ : Measure ℝ} [IsFiniteMeasure μ]
    {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) {p q : ℝ} {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∫ x, (thickenedIndicator (hδ n) (Icc p q) x : ℝ) ∂μ =
      ∫ a in Icc (p - 1) (q + 1), thickenedIndicator (hδ n) (Icc p q) a * ℓ a) :
    μ.real (Icc p q) = ∫ x in Icc p q, ℓ x := by
  have hlim (x : ℝ) : Tendsto (fun n ↦ (thickenedIndicator (hδ n) (Icc p q) x : ℝ)) atTop
      (𝓝 ((Icc p q).indicator 1 x)) := by
    have h := (tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure hδ hδ0 (Icc p q))) x
    rw [isClosed_Icc.closure_eq] at h
    have hx : NNReal.toReal ((Icc p q).indicator (fun _ ↦ 1) x) = (Icc p q).indicator 1 x := by
      by_cases hx : x ∈ Icc p q <;> simp [hx]
    rw [← hx]
    exact (NNReal.continuous_coe.tendsto _).comp h
  have hm (n : ℕ) : Measurable fun x ↦ (thickenedIndicator (hδ n) (Icc p q) x : ℝ) :=
    (NNReal.continuous_coe.comp (thickenedIndicator (hδ n) (Icc p q)).continuous).measurable
  have h1 (n : ℕ) (x : ℝ) : ‖(thickenedIndicator (hδ n) (Icc p q) x : ℝ)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast thickenedIndicator_le_one (hδ n) (Icc p q) x
  have hleft : Tendsto (fun n ↦ ∫ x, (thickenedIndicator (hδ n) (Icc p q) x : ℝ) ∂μ) atTop
      (𝓝 (μ.real (Icc p q))) := by
    simpa [integral_indicator_one measurableSet_Icc] using
      tendsto_integral_mul_of_bound (integrable_const (1 : ℝ)) hm h1 (ae_of_all μ hlim)
  have hright : Tendsto (fun n ↦ ∫ a in Icc (p - 1) (q + 1),
      (thickenedIndicator (hδ n) (Icc p q) a : ℝ) * ℓ a) atTop (𝓝 (∫ x in Icc p q, ℓ x)) := by
    have hi : Integrable ℓ (volume.restrict (Icc (p - 1) (q + 1))) := hℓ.integrableOn_Icc
    have h := tendsto_integral_mul_of_bound hi hm h1 (ae_of_all _ hlim)
    have heq : (fun a ↦ ℓ a * (Icc p q).indicator 1 a) = (Icc p q).indicator ℓ := by
      ext a
      by_cases ha : a ∈ Icc p q <;> simp [ha]
    rw [heq, setIntegral_indicator measurableSet_Icc, inter_eq_right.2
      (Icc_subset_Icc (by linarith) (by linarith))] at h
    simpa only [mul_comm] using h
  exact tendsto_nhds_unique hleft (by simpa only [h] using hright)

/-- The density of the occupation measures is jointly continuous. -/
private theorem ae_continuous_density {Y : ℝ → ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hYc : ∀ᵐ ω ∂P, Continuous fun x : ℝ × ℝ≥0 ↦ Y x.1 x.2 ω) :
    ∀ᵐ ω ∂P, Continuous fun x : ℝ≥0 × ℝ ↦
      2 * ((W x.1 ω - x.2)⁺ - (0 - x.2)⁺ - Y x.2 x.1 ω) := by
  filter_upwards [hc, hYc] with ω hω hωY
  exact continuous_const.mul (((continuous_posPart.comp ((hω.comp continuous_fst).sub
    continuous_snd)).sub (continuous_posPart.comp (continuous_const.sub continuous_snd))).sub
    (hωY.comp continuous_swap))

/-- **The occupation measures have continuous densities.** Outside one null set, the occupation
measure of the path on `(0, t]` has the density `2 ((W t - a)⁺ - (0 - a)⁺ - Y a t)`, for all times
`t`, and this density is nonnegative. -/
private theorem ae_map_timeMeasure_eq_withDensity (hW : IsFilteredPreBrownianReal ℱ W P)
    (hp : IsStronglyPredictable ℱ W) (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) {Y : ℝ → ℝ≥0 → Ω → ℝ}
    (hYc : ∀ᵐ ω ∂P, Continuous fun x : ℝ × ℝ≥0 ↦ Y x.1 x.2 ω)
    (hY : ∀ a, IsItoIntegral ℱ P W (fun s ω ↦ (Ioi a).indicator 1 (W s ω)) (Y a)) :
    ∀ᵐ ω ∂P, ∀ t, (∀ a, 0 ≤ 2 * ((W t ω - a)⁺ - (0 - a)⁺ - Y a t ω)) ∧
      (timeMeasure t).map (W · ω) = volume.withDensity fun a ↦
        ENNReal.ofReal (2 * ((W t ω - a)⁺ - (0 - a)⁺ - Y a t ω)) := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := Nat.one_div_pos_of_nat
  have hδ1 (n : ℕ) : δ n ≤ 1 := by
    simpa [δ] using Nat.one_div_le_one_div (α := ℝ) (Nat.zero_le n)
  have hocc : ∀ᵐ ω ∂P, ∀ p q : ℚ, p ≤ q → ∀ n t,
      ∫ s, (thickenedIndicator (hδ n) (Icc (p : ℝ) q) (W s ω) : ℝ) ∂timeMeasure t =
        ∫ a in Icc (p - 1 : ℝ) (q + 1), thickenedIndicator (hδ n) (Icc (p : ℝ) q) a *
          (2 * ((W t ω - a)⁺ - (0 - a)⁺ - Y a t ω)) := by
    refine ae_all_iff.2 fun p ↦ ae_all_iff.2 fun q ↦ ae_all_iff.2 fun hpq ↦ ae_all_iff.2 fun n ↦ ?_
    have hpq' : (p : ℝ) ≤ q := Rat.cast_le.2 hpq
    have hz (x : ℝ) (hx : x ∉ Icc (p - 1 : ℝ) (q + 1)) :
        (thickenedIndicator (hδ n) (Icc (p : ℝ) q) x : ℝ) = 0 := by
      rw [thickenedIndicator_Icc_eq_zero (hδ n) fun h ↦ hx
        ⟨by linarith [h.1, hδ1 n], by linarith [h.2, hδ1 n]⟩, NNReal.coe_zero]
    have hcd : (p - 1 : ℝ) ≤ q + 1 := by linarith
    exact ae_integral_comp_eq_setIntegral hW hp hc hYc hY
      (NNReal.continuous_coe.comp (thickenedIndicator (hδ n) _).continuous) hcd hz
      (abs_intervalIntegral_le hcd (fun _ ↦ NNReal.coe_nonneg _)
        (fun x ↦ by exact_mod_cast thickenedIndicator_le_one (hδ n) (Icc (p : ℝ) q) x) hz)
  filter_upwards [hc, ae_continuous_density hc hYc, hocc] with ω hω hωL hωo t
  have hℓ := hωL.comp (Continuous.prodMk_right t)
  refine eq_withDensity_ofReal_of_forall_measureReal_Icc_rat hℓ fun p q hpq ↦
    measureReal_Icc_eq_of_thickenedIndicator hℓ hδ
      tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦ ?_
  exact (integral_map hω.aemeasurable (NNReal.continuous_coe.comp
    (thickenedIndicator (hδ n) _).continuous).aestronglyMeasurable).trans (hωo p q hpq n t)

/-- **Existence of the local time** of a predictable Brownian motion. The local time is given by
Tanaka's formula, from jointly continuous versions `Y a` of the stochastic integrals of the
indicators of the half-lines `(a, ∞)`. -/
private theorem isBrownianLocalTime_of_continuous (hW : IsFilteredPreBrownianReal ℱ W P)
    (hp : IsStronglyPredictable ℱ W) (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) {Y : ℝ → ℝ≥0 → Ω → ℝ}
    (hYc : ∀ᵐ ω ∂P, Continuous fun x : ℝ × ℝ≥0 ↦ Y x.1 x.2 ω)
    (hY : ∀ a, IsItoIntegral ℱ P W (fun s ω ↦ (Ioi a).indicator 1 (W s ω)) (Y a)) :
    IsBrownianLocalTime P W fun t a ω ↦ 2 * ((W t ω - a)⁺ - (0 - a)⁺ - Y a t ω) := by
  have hLc := ae_continuous_density hc hYc
  have hdens := ae_map_timeMeasure_eq_withDensity hW hp hc hYc hY
  refine ⟨hLc, ?_, ?_, ?_⟩
  · filter_upwards [hc, hLc, hdens] with ω hωc hωL hω a s t hst
    refine le_of_withDensity_ofReal_le (μ := volume) (hωL.comp (Continuous.prodMk_right s))
      (hωL.comp (Continuous.prodMk_right t)) (hω t).1 ?_ a
    simp only [Function.comp_apply, ← (hω _).2]
    exact Measure.map_mono (timeMeasure_mono hst) hωc.measurable
  · filter_upwards [hLc, hdens] with ω hωL hω a
    refine ((hω 0).1 a).antisymm' ?_
    refine le_of_withDensity_ofReal_le (μ := volume) (hωL.comp (Continuous.prodMk_right 0))
      (continuous_const (y := (0 : ℝ))) (fun _ ↦ le_rfl) ?_ a
    simp only [Function.comp_apply, ← (hω _).2]
    simp
  · filter_upwards [hc, hLc, hdens] with ω hω hωL hωd t f hf
    have hm : Measurable fun a ↦ ENNReal.ofReal (2 * ((W t ω - a)⁺ - (0 - a)⁺ - Y a t ω)) :=
      (hωL.comp (Continuous.prodMk_right t)).measurable.ennreal_ofReal
    rw [← lintegral_map hf hω.measurable, (hωd t).2, lintegral_withDensity_eq_lintegral_mul _ hm hf]
    simp only [Pi.mul_apply, mul_comm]

/-! ### The local time -/

variable {B : ℝ≥0 → Ω → ℝ} {L : ℝ≥0 → ℝ → Ω → ℝ} {H I : ℝ≥0 → Ω → ℝ} {a : ℝ}

/-- The local time together with the positive-part formula for one choice of the stochastic
integrals. -/
private theorem exists_isBrownianLocalTime_posPart (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    ∃ L, IsBrownianLocalTime P B L ∧ ∀ a, ∃ H I, IsItoIntegral ℱ P B H I ∧
      (∀ T, Function.uncurry H =ᵐ[(timeMeasure T).prod P]
        Function.uncurry fun s ω ↦ (Ioi a).indicator 1 (B s ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, (B t ω - a)⁺ = (B 0 ω - a)⁺ + I t ω + L t a ω / 2 := by
  obtain ⟨W, hp, hWB, hW, hWeq⟩ := hB.exists_isStronglyPredictable_isBrownianReal_indist hc
  obtain ⟨Y, hYc, hY⟩ := exists_continuous_isItoIntegral_indicator hW hp hWB.cont
  refine ⟨_, (isBrownianLocalTime_of_continuous hW hp hWB.cont hYc hY).congr hWeq
    (ae_of_all _ fun _ _ _ ↦ rfl), fun a ↦ ⟨_, Y a,
    (hY a).congr_integrator hWeq.ae_eq_eval, fun T ↦ ?_, ?_⟩⟩
  · exact (ProbabilityTheory.Indistinguishable.uncurry_ae_eq_prod hWeq (timeMeasure T)).mono
      fun _ hz ↦ congrArg ((Ioi a).indicator 1) hz
  · filter_upwards [hWeq, hB.eval_zero_ae_eq_zero] with ω hω h0 t
    rw [hω t, h0]
    ring

/-- **Existence of Brownian local time.** A Brownian motion relative to a filtration, with almost
surely continuous paths, has a jointly continuous local time. -/
theorem IsFilteredPreBrownianReal.exists_isBrownianLocalTime
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    ∃ L, IsBrownianLocalTime P B L :=
  (exists_isBrownianLocalTime_posPart hB hc).imp fun _ h ↦ h.1

namespace IsBrownianLocalTime

/-- **Tanaka's formula for the positive part.** For every local time `L` of a Brownian motion `B`
and every level `a`, `(B t - a)⁺ = (B 0 - a)⁺ + ∫₀ᵗ 1_{B > a} dB + L t a / 2`. -/
theorem ae_posPart_sub_eq (hL : IsBrownianLocalTime P B L) (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (B · ω)) (hI : IsItoIntegral ℱ P B H I)
    (hH : ∀ T, Function.uncurry H =ᵐ[(timeMeasure T).prod P]
      Function.uncurry fun s ω ↦ (Ioi a).indicator 1 (B s ω)) :
    ∀ᵐ ω ∂P, ∀ t, (B t ω - a)⁺ = (B 0 ω - a)⁺ + I t ω + L t a ω / 2 := by
  obtain ⟨L', hL', h⟩ := exists_isBrownianLocalTime_posPart hB hc
  obtain ⟨H', I', hI', hH', h⟩ := h a
  filter_upwards [hL.ae_eq hL', hI.indist_of_ae_eq hB (fun T ↦ (hH T).trans (hH' T).symm) hI', h]
    with ω hω hωI hωB t
  rw [hω, hωI, hωB]

end IsBrownianLocalTime

end TauCeti.Probability
