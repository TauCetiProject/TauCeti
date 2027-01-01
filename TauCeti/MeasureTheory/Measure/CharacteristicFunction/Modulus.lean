/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.MeasureTheory.Measure.Dirac
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.Normed.Ring.InfiniteProd.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import TauCeti.MeasureTheory.Function.L1Space.Truncation
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ConvergenceOfTypes
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Map
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Wiener

/-!
# The modulus of a characteristic function through the symmetrized law

For a probability measure `μ` on `ℝ`, let `ρ` be the symmetrized law: the law of `x - y` under
`μ ⊗ μ`. The squared modulus of the characteristic function of `μ` is the characteristic function
of `ρ`, which is real: `‖charFun μ t‖ ^ 2 = ∫ w, cos (t * w) ∂ρ`
(`TauCeti.norm_charFun_sq_eq_integral_cos_mul`). The same holds on every real inner product
space, with `cos ⟪w, t⟫` in place of `cos (t * w)`
(`TauCeti.norm_charFun_sq_eq_integral_cos_inner`).

With the elementary inequality `x ≤ exp (-(1 - x ^ 2) / 2)` for `x ≥ 0`, this bounds a product
of moduli `∏ k ∈ s, ‖charFun μ (c k)‖` by
`exp (-(1 / 2) * ∫ w, ∑ k ∈ s, (1 - cos (c k * w)) ∂ρ)`. Restricting the integral to a set `A` and
applying Jensen's inequality to the average over `A` gives the bound
`Finset.prod_norm_charFun_le_setAverage_exp` by the `ρ`-average over `A` of
`exp (-(ρ A / 2) * ∑ k ∈ s, (1 - cos (c k * w)))`. Take for `A` the set where `|w| ≥ 1`, which
has `ρ`-mass at least `b` when every open ball of radius `1` has `μ`-mass at most `1 - b`
(`TauCeti.le_measureReal_map_sub_prod_setOf_le_abs`). The integral of such a product over an
interval of frequencies is then bounded through the integrals of
`exp (-(ρ A / 2) * ∑ k ∈ s, (1 - cos (c k * w)))` at fixed `w` with `|w| ≥ 1`, which can be
estimated through the arithmetic structure of the `c k`. This is the conditioning argument by
which Rudelson and Vershynin bound the small-ball probabilities of weighted sums of independent
identically distributed variables.

For a probability measure, `1 - ‖charFun μ u‖ ^ 2 = ∫ w, (1 - cos (u * w)) ∂ρ`
(`TauCeti.one_sub_norm_charFun_sq_eq_integral`). If `μ` has an infinite second moment, so has
`ρ` (`TauCeti.lintegral_ofReal_sq_map_sub_prod_eq_top`), and since `1 - cos s ≥ 2 s² / π²` for
`|s| ≤ π`, truncating `ρ` to `|w| ≤ R` gives `(1 - ‖charFun μ t‖ ^ 2) / t ^ 2 → ∞` as `t → 0`
(`TauCeti.tendsto_one_sub_norm_charFun_sq_div_sq_atTop`), so that for every `M` the bound
`M t² ≤ 1 - ‖charFun μ t‖²` holds near `0` (`TauCeti.exists_mul_sq_le_one_sub_norm_charFun_sq`).
This bounds the powers of the characteristic function near `0` in local limit theorems for
summands with an infinite second moment. If `μ` is only assumed not to be a point mass, the bound
`c t² ≤ 1 - ‖charFun μ t‖²` holds near `0` for some `c > 0`
(`TauCeti.exists_pos_mul_sq_le_one_sub_norm_charFun_sq`), so that `‖charFun μ t‖ < 1` for all small
`t ≠ 0`. The **doubling inequality**
`1 - ‖charFun μ (2 * t)‖ ^ 2 ≤ 4 * (1 - ‖charFun μ t‖ ^ 2)` holds for every probability measure
`μ` on `ℝ`
(`MeasureTheory.Measure.one_sub_norm_charFun_two_mul_sq_le`). It is the doubling inequality
`1 - Re φ(2 t) ≤ 4 (1 - Re φ(t))` for the real part of the characteristic function `φ` of a
probability measure on a real inner product space
(`MeasureTheory.Measure.one_sub_re_charFun_two_smul_le`), applied to the symmetrized law. Iterated,
the latter gives `‖1 - φ(2 ^ n t)‖ ^ 2 ≤ 2 * 4 ^ n * ‖1 - φ(t)‖`
(`MeasureTheory.Measure.norm_one_sub_charFun_two_pow_smul_sq_le`), so probability measures whose
characteristic functions converge to `1` near the origin have characteristic functions converging
to `1` everywhere.
A translation does not change the modulus of the characteristic function
(`MeasureTheory.Measure.norm_charFun_map_add_const`, and
`MeasureTheory.Measure.norm_charFun_map_sub_const` for a random variable `X - m`), since it only
multiplies it by a phase (`AEMeasurable.charFun_map_sub_const`), and on `ℝ` the modulus is an even
function (`MeasureTheory.Measure.norm_charFun_abs`).

The characteristic function of `μ` near `0` controls the bounded second moment of the symmetrized
law. Write `ρ` for the pushforward of `μ.prod μ` by subtraction. For finite `μ`, the bounded
second moment `TauCeti.boundedDiffMoment μ = ∫ y, ∫ x, min 1 ((x - y) ^ 2) ∂μ ∂μ`
equals `∫ w, min 1 (w ^ 2) ∂ρ`
(`TauCeti.boundedDiffMoment_eq_integral_map_sub_prod`). For a probability measure `μ` on `ℝ` and
`0 < r ≤ 1`,
`boundedDiffMoment μ ≤ 14 r⁻² ∫ u in 0..1, (1 - ‖charFun μ (r * u)‖ ^ 2) ∂u`
(`TauCeti.boundedDiffMoment_le_integral_one_sub_norm_charFun_sq`).

The sinc identity (`TauCeti.integral_one_sub_sinc_map_sub_prod`) supplies the averaged deficit, and
`TauCeti.sum_boundedDiffMoment_le_of_prod_charFun` extends the estimate to a finite family
whose product of characteristic functions is bounded away from zero on a short interval.

## References

* M. Rudelson and R. Vershynin, *Smallest singular value of a random rectangular matrix*,
  Comm. Pure Appl. Math. 62 (2009), §3.1, proof of Theorem 3.3, where the argument is credited
  to O. Friedland and S. Sodin; see also their *Bounds on the concentration function in terms of
  Diophantine approximation*, C. R. Math. Acad. Sci. Paris 345 (2007), 513–518.
* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Lemma I.1, p. 10
  (the doubling inequality).
-/

public section

open MeasureTheory Complex Filter
open scoped ComplexConjugate RealInnerProductSpace Topology Real

namespace TauCeti

/-- The squared modulus of the characteristic function of a finite measure `μ` on a real inner
product space is the integral of `cos ⟪w, t⟫` against the law of `x - y` under `μ ⊗ μ`. -/
theorem norm_charFun_sq_eq_integral_cos_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub₂ E]
    {μ : Measure E} [IsFiniteMeasure μ] (t : E) :
    ‖charFun μ t‖ ^ 2 = ∫ w, Real.cos ⟪w, t⟫ ∂((μ.prod μ).map fun p ↦ p.1 - p.2) := by
  rw [integral_cos_inner_eq_re_charFun, Measure.charFun_map_sub_prod_self, ← ofReal_pow, ofReal_re]

/-- A translation does not change the modulus of the characteristic function. -/
@[simp]
theorem _root_.MeasureTheory.Measure.norm_charFun_map_add_const {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (c t : E) : ‖charFun (μ.map (· + c)) t‖ = ‖charFun μ t‖ := by
  rw [charFun_map_add_const, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Centring does not change the modulus of the characteristic function. -/
@[simp]
theorem _root_.MeasureTheory.Measure.norm_charFun_map_sub_const {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] (P : Measure Ω) (X : Ω → E) (m t : E) :
    ‖charFun (P.map fun ω ↦ X ω - m) t‖ = ‖charFun (P.map X) t‖ := by
  by_cases hX : AEMeasurable X P
  swap
  · have hXm : ¬AEMeasurable (fun ω ↦ X ω - m) P := fun h ↦ hX (by simpa using h.add_const m)
    obtain rfl | hP := eq_or_ne P 0
    · simp
    rw [Measure.map_of_not_aemeasurable_of_ne_zero hX hP,
      Measure.map_of_not_aemeasurable_of_ne_zero hXm hP]
  simp [hX.charFun_map_sub_const, Complex.norm_exp]

/-- The modulus of the characteristic function of a measure on `ℝ` is an even function. -/
@[simp]
theorem _root_.MeasureTheory.Measure.norm_charFun_abs (μ : Measure ℝ) (t : ℝ) :
    ‖charFun μ |t|‖ = ‖charFun μ t‖ := by
  rcases abs_choice t with ht | ht <;> simp [ht, charFun_neg]

variable {μ : Measure ℝ}

/-- The squared modulus of the characteristic function of a finite measure `μ` on `ℝ` is the
integral of `cos (t * w)` against the law of `x - y` under `μ ⊗ μ`. -/
theorem norm_charFun_sq_eq_integral_cos_mul [IsFiniteMeasure μ] (t : ℝ) :
    ‖charFun μ t‖ ^ 2 = ∫ w, Real.cos (t * w) ∂((μ.prod μ).map fun p ↦ p.1 - p.2) := by
  simpa [mul_comm] using norm_charFun_sq_eq_integral_cos_inner (μ := μ) t

/-- `w ↦ 1 - cos (u * w)` is integrable for every finite measure on `ℝ`. -/
theorem integrable_one_sub_cos_mul {ν : Measure ℝ} [IsFiniteMeasure ν] (u : ℝ) :
    Integrable (fun w ↦ 1 - Real.cos (u * w)) ν :=
  (integrable_const 1).sub (integrable_cos_mul u)

/-- For a probability measure `μ` on `ℝ`, `1 - ‖charFun μ u‖ ^ 2` is the integral of
`1 - cos (u * w)` against the law of `x - y` under `μ ⊗ μ`. -/
theorem one_sub_norm_charFun_sq_eq_integral [IsProbabilityMeasure μ] (u : ℝ) :
    1 - ‖charFun μ u‖ ^ 2 = ∫ w, (1 - Real.cos (u * w)) ∂((μ.prod μ).map fun p ↦ p.1 - p.2) := by
  rw [integral_sub (integrable_const 1) (integrable_cos_mul u), integral_const, probReal_univ,
    smul_eq_mul, mul_one, norm_charFun_sq_eq_integral_cos_mul]

/-- If a finite measure `μ` on `ℝ` has an infinite second moment, then so has the law of `x - y`
under `μ ⊗ μ`: `∫⁻ w, w ^ 2 = ∞` against it. -/
theorem lintegral_ofReal_sq_map_sub_prod_eq_top [IsFiniteMeasure μ] (hμ : ¬MemLp id 2 μ) :
    ∫⁻ w, ENNReal.ofReal (w ^ 2) ∂((μ.prod μ).map fun p ↦ p.1 - p.2) = ⊤ := by
  have : NeZero μ := ⟨by rintro rfl; exact hμ memLp_measure_zero⟩
  rw [lintegral_map (by fun_prop) measurable_sub, lintegral_prod _ (by fun_prop)]
  by_contra h
  -- For some `x`, `∫⁻ y, (x - y) ^ 2 ∂μ` is finite, and `y ^ 2 ≤ 2 (x - y) ^ 2 + 2 x ^ 2`.
  obtain ⟨x, hx⟩ := (ae_lt_top' (Measurable.lintegral_prod_right'
    (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.1 - p.2) ^ 2)) (by fun_prop)).aemeasurable h).exists
  refine hμ ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 ⟨by fun_prop, ?_⟩)
  refine (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ sq_nonneg _)).2 ?_
  calc ∫⁻ y, ENNReal.ofReal (id y ^ 2) ∂μ
      ≤ ∫⁻ y, (2 * ENNReal.ofReal ((x - y) ^ 2) + ENNReal.ofReal (2 * x ^ 2)) ∂μ := by
        refine lintegral_mono fun y ↦ ?_
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by simp only [id]; nlinarith [sq_nonneg (2 * x - y)])
    _ = 2 * ∫⁻ y, ENNReal.ofReal ((x - y) ^ 2) ∂μ + ENNReal.ofReal (2 * x ^ 2) * μ Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop),
          lintegral_const]
    _ < ⊤ := ENNReal.add_lt_top.2
        ⟨ENNReal.mul_lt_top (by simp) hx,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

/-- For `|t| R ≤ π`, `1 - ‖charFun μ t‖ ^ 2` is at least `(2 / π²) t²` times the second moment of
the law of `x - y` under `μ ⊗ μ` truncated to `|w| ≤ R`, since `1 - cos s ≥ 2 s² / π²` for
`|s| ≤ π`. -/
private theorem ofReal_mul_lintegral_indicator_le_one_sub_norm_charFun_sq
    [IsProbabilityMeasure μ] {t R : ℝ} (htR : |t| * R ≤ π) :
    ENNReal.ofReal (2 / π ^ 2 * t ^ 2) * ∫⁻ w, {w : ℝ | |w| ≤ R}.indicator
      (fun w ↦ ENNReal.ofReal (w ^ 2)) w ∂((μ.prod μ).map fun p ↦ p.1 - p.2) ≤
      ENNReal.ofReal (1 - ‖charFun μ t‖ ^ 2) := by
  rw [one_sub_norm_charFun_sq_eq_integral, ofReal_integral_eq_lintegral_ofReal
      (integrable_one_sub_cos_mul t) (ae_of_all _ fun w ↦ sub_nonneg.2 (Real.cos_le_one _)),
    ← lintegral_const_mul _ ((by fun_prop : Measurable fun w : ℝ ↦ ENNReal.ofReal (w ^ 2)
      ).indicator (measurableSet_le (by fun_prop) (by fun_prop)))]
  refine lintegral_mono fun w ↦ ?_
  by_cases hw : |w| ≤ R
  · rw [Set.indicator_of_mem (s := {w : ℝ | |w| ≤ R}) hw, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htw : |t * w| ≤ π := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hw (abs_nonneg t)).trans htR
    nlinarith [Real.cos_le_one_sub_mul_cos_sq htw]
  · simp [Set.indicator_of_notMem (s := {w : ℝ | |w| ≤ R}) hw]

/-- If the second moment of the law `ρ` of `x - y` under `μ ⊗ μ` exceeds `max 0 ((π² / 2) M)`, then
`M t² ≤ 1 - ‖charFun μ t‖²` for all small `t`. -/
private theorem exists_mul_sq_le_one_sub_norm_charFun_sq_of_lt_lintegral [IsProbabilityMeasure μ]
    {M : ℝ} (hM : ENNReal.ofReal (π ^ 2 / 2 * M) <
      ∫⁻ w, ENNReal.ofReal (w ^ 2) ∂((μ.prod μ).map fun p ↦ p.1 - p.2)) :
    ∃ δ > 0, ∀ t, |t| < δ → M * t ^ 2 ≤ 1 - ‖charFun μ t‖ ^ 2 := by
  -- The second moments of `ρ` truncated to `|w| ≤ n` increase to its second moment.
  have hU : ⋃ n : ℕ, {w : ℝ | |w| ≤ n} = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun w ↦ exists_nat_ge |w|
  have hmono : Monotone fun n : ℕ ↦ {w : ℝ | |w| ≤ n} :=
    fun m n hmn w (hw : |w| ≤ m) ↦ hw.trans (by exact_mod_cast hmn)
  rw [← setLIntegral_univ, ← hU, setLIntegral_iUnion_of_directed _ hmono.directed_le] at hM
  obtain ⟨R, hR⟩ := lt_iSup_iff.1 hM
  rw [← lintegral_indicator (measurableSet_le (by fun_prop) (by fun_prop))] at hR
  -- For `|t| R ≤ π`, `M t² ≤ (2 / π²) t² ∫⁻_{|w| ≤ R} w² ∂ρ ≤ 1 - ‖charFun μ t‖ ^ 2`.
  have hR₁ : (0 : ℝ) < R + 1 := by positivity
  refine ⟨π / (R + 1), div_pos Real.pi_pos hR₁, fun t ht ↦ ?_⟩
  rw [lt_div_iff₀ hR₁] at ht
  rw [← ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _)
      (norm_charFun_le_one t)))]
  calc ENNReal.ofReal (M * t ^ 2)
      = ENNReal.ofReal (2 / π ^ 2 * t ^ 2) * ENNReal.ofReal (π ^ 2 / 2 * M) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
    _ ≤ _ := mul_le_mul_right hR.le _
    _ ≤ _ := ofReal_mul_lintegral_indicator_le_one_sub_norm_charFun_sq
        (by nlinarith [abs_nonneg t])

/-- For a probability measure `μ` on `ℝ` with an infinite second moment and every `M`, there is
`δ > 0` with `M t² ≤ 1 - ‖charFun μ t‖²` for `|t| < δ`. -/
theorem exists_mul_sq_le_one_sub_norm_charFun_sq [IsProbabilityMeasure μ] (hμ : ¬MemLp id 2 μ)
    (M : ℝ) : ∃ δ > 0, ∀ t, |t| < δ → M * t ^ 2 ≤ 1 - ‖charFun μ t‖ ^ 2 :=
  exists_mul_sq_le_one_sub_norm_charFun_sq_of_lt_lintegral
    (lintegral_ofReal_sq_map_sub_prod_eq_top hμ ▸ ENNReal.ofReal_lt_top)

/-- For a probability measure `μ` on `ℝ` with an infinite second moment,
`(1 - ‖charFun μ t‖ ^ 2) / t ^ 2 → ∞` as `t → 0`, `t ≠ 0`. -/
theorem tendsto_one_sub_norm_charFun_sq_div_sq_atTop [IsProbabilityMeasure μ]
    (hμ : ¬MemLp id 2 μ) :
    Tendsto (fun t ↦ (1 - ‖charFun μ t‖ ^ 2) / t ^ 2) (𝓝[≠] 0) atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  obtain ⟨δ, hδ, h⟩ := exists_mul_sq_le_one_sub_norm_charFun_sq hμ M
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ), self_mem_nhdsWithin]
    with t ht ht₀
  exact (le_div_iff₀ (sq_pos_of_ne_zero ht₀)).2 (h t (by simpa using ht))

/-- For a probability measure `μ` on `ℝ` that is not a point mass, there are `c > 0` and `δ > 0`
with `c t² ≤ 1 - ‖charFun μ t‖²` for `|t| < δ`. In particular `‖charFun μ t‖ < 1` for
`0 < |t| < δ`. -/
theorem exists_pos_mul_sq_le_one_sub_norm_charFun_sq [IsProbabilityMeasure μ]
    (hμ : ¬ IsDegenerate μ) :
    ∃ c > 0, ∃ δ > 0, ∀ t, |t| < δ → c * t ^ 2 ≤ 1 - ‖charFun μ t‖ ^ 2 := by
  set ρ := (μ.prod μ).map fun p : ℝ × ℝ ↦ p.1 - p.2 with hρ
  have hpos : 0 < ∫⁻ w, ENNReal.ofReal (w ^ 2) ∂ρ := by
    refine pos_iff_ne_zero.2 fun h0 ↦ hμ (isDegenerate_of_forall_norm_charFun_eq_one μ fun t ↦ ?_)
    -- If the second moment of `ρ` vanishes, then `ρ` is the point mass at `0`, so
    -- `‖charFun μ t‖ ^ 2 = 1`.
    have : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    have hρ0 : ρ = Measure.dirac 0 :=
      (lintegral_ofReal_sub_sq_eq_zero_iff (c := 0)).1 (by simpa using h0)
    have h1 : ‖charFun μ t‖ ^ 2 = 1 := by
      rw [norm_charFun_sq_eq_integral_cos_mul, ← hρ, hρ0]
      simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  obtain ⟨c, hc, hcρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hpos
  refine ⟨2 / π ^ 2 * c, mul_pos (by positivity) (by exact_mod_cast hc),
    exists_mul_sq_le_one_sub_norm_charFun_sq_of_lt_lintegral ?_⟩
  have hcancel : π ^ 2 / 2 * (2 / π ^ 2 * c) = c := by field_simp
  rwa [hcancel, ENNReal.ofReal_coe_nnreal]

/-- For `c ≥ 0`, `exp (-(c * ∑ k ∈ s, (1 - cos (x k))))` is at most `1`, as each `1 - cos (x k)` is
nonnegative. This bounds the integrand of the conditioning bound
`Finset.prod_norm_charFun_le_setAverage_exp`. -/
theorem _root_.Finset.exp_neg_mul_sum_one_sub_cos_le_one {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) : Real.exp (-(c * ∑ k ∈ s, (1 - Real.cos (x k)))) ≤ 1 :=
  Real.exp_le_one_iff.2 <| neg_nonpos.2 <|
    mul_nonneg hc <| Finset.sum_nonneg fun _ _ ↦ sub_nonneg.2 (Real.cos_le_one _)

/-- If every open ball of radius `r` has `μ`-mass at most `1 - b`, then the law of `x - y` under
`μ ⊗ μ` gives mass at least `b` to the set where `r ≤ |w|`. -/
theorem le_measureReal_map_sub_prod_setOf_le_abs [IsProbabilityMeasure μ] {b r : ℝ}
    (hb : ∀ v, μ.real (Metric.ball v r) ≤ 1 - b) :
    b ≤ ((μ.prod μ).map fun p ↦ p.1 - p.2).real {w | r ≤ |w|} := by
  set ρ := (μ.prod μ).map fun p : ℝ × ℝ ↦ p.1 - p.2
  have hA : MeasurableSet {w : ℝ | r ≤ |w|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  -- The slice of `{w | |w| < r}` over `x` is the open ball of radius `r` about `x`.
  have hAc : ρ.real {w : ℝ | r ≤ |w|}ᶜ ≤ 1 - b := by
    have hb1 : 0 ≤ 1 - b := measureReal_nonneg.trans (hb 0)
    refine ENNReal.toReal_le_of_le_ofReal hb1 ?_
    rw [Measure.map_apply measurable_sub hA.compl, Measure.prod_apply (measurable_sub hA.compl)]
    refine (lintegral_mono fun x ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    refine (measure_mono fun y hy ↦ ?_).trans
      ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb1).2 (hb x))
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
    exact hy
  rw [probReal_compl_eq_one_sub hA] at hAc
  linarith

/-- **The conditioning bound.** Let `ρ` be the law of `x - y` under `μ ⊗ μ` for a probability
measure `μ` on `ℝ`. For real points `c k`, `k ∈ s`, and a set `A` of positive `ρ`-measure, the
product of the moduli of the characteristic function of `μ` at the points `c k` is at most the
`ρ`-average over `A` of `exp (-(ρ A / 2) * ∑ k ∈ s, (1 - cos (c k * w)))`. -/
theorem _root_.Finset.prod_norm_charFun_le_setAverage_exp {ι : Type*} [IsProbabilityMeasure μ]
    (s : Finset ι) (c : ι → ℝ) {A : Set ℝ} (hρA : (μ.prod μ).map (fun p ↦ p.1 - p.2) A ≠ 0) :
    ∏ k ∈ s, ‖charFun μ (c k)‖ ≤ ⨍ w in A, Real.exp (-(((μ.prod μ).map fun p ↦ p.1 - p.2).real A
      / 2 * ∑ k ∈ s, (1 - Real.cos (c k * w)))) ∂((μ.prod μ).map fun p ↦ p.1 - p.2) := by
  set ρ := (μ.prod μ).map fun p : ℝ × ℝ ↦ p.1 - p.2
  have hcos₁ : ∀ u : ℝ, Integrable (fun w ↦ 1 - Real.cos (u * w)) ρ := integrable_one_sub_cos_mul
  -- Each factor `x = ‖charFun μ u‖` satisfies `x ≤ exp (-(1 - x ^ 2) / 2)`, as
  -- `x ^ 2 ≤ exp (x ^ 2 - 1)`.
  have hfactor : ∀ u : ℝ,
      ‖charFun μ u‖ ≤ Real.exp (-(∫ w, (1 - Real.cos (u * w)) ∂ρ) / 2) := by
    intro u
    rw [← one_sub_norm_charFun_sq_eq_integral]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_nonneg _) two_ne_zero).1 ?_
    have h2 : ((2 : ℕ) : ℝ) * (-(1 - ‖charFun μ u‖ ^ 2) / 2) = ‖charFun μ u‖ ^ 2 - 1 := by
      push_cast
      ring
    rw [← Real.exp_natCast_mul, h2]
    linarith [Real.add_one_le_exp (‖charFun μ u‖ ^ 2 - 1)]
  have hsum : Integrable (fun w ↦ ∑ k ∈ s, (1 - Real.cos (c k * w))) ρ :=
    integrable_finsetSum _ fun k _ ↦ hcos₁ (c k)
  have hnonneg : ∀ w, 0 ≤ ∑ k ∈ s, (1 - Real.cos (c k * w)) := fun w ↦
    Finset.sum_nonneg fun k _ ↦ sub_nonneg.2 (Real.cos_le_one _)
  have hρA' : ρ A ≠ ⊤ := measure_ne_top ρ A
  calc ∏ k ∈ s, ‖charFun μ (c k)‖ ≤
        ∏ k ∈ s, Real.exp (-(∫ w, (1 - Real.cos (c k * w)) ∂ρ) / 2) :=
        Finset.prod_le_prod₀ (fun k _ ↦ norm_nonneg _) fun k _ ↦ hfactor (c k)
    _ = Real.exp (-(∫ w, ∑ k ∈ s, (1 - Real.cos (c k * w)) ∂ρ) / 2) := by
        rw [← Real.exp_sum, integral_finsetSum _ fun k _ ↦ hcos₁ (c k), ← Finset.sum_div,
          Finset.sum_neg_distrib]
    _ ≤ Real.exp (-(∫ w in A, ∑ k ∈ s, (1 - Real.cos (c k * w)) ∂ρ) / 2) := by
        refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg ?_) zero_le_two)
        exact setIntegral_le_integral hsum (ae_of_all _ hnonneg)
    _ = Real.exp (⨍ w in A, -(ρ.real A / 2 * ∑ k ∈ s, (1 - Real.cos (c k * w))) ∂ρ) := by
        rw [setAverage_eq, integral_neg, integral_const_mul, smul_eq_mul]
        congr 1
        have : ρ.real A ≠ 0 := (measureReal_ne_zero_iff hρA').2 hρA
        field_simp
    _ ≤ ⨍ w in A, Real.exp (-(ρ.real A / 2 * ∑ k ∈ s, (1 - Real.cos (c k * w)))) ∂ρ :=
        convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn isClosed_univ hρA hρA'
          (ae_of_all _ fun _ ↦ Set.mem_univ _) (hsum.const_mul _).neg.integrableOn
          (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦
            (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
              (s.exp_neg_mul_sum_one_sub_cos_le_one _ (by positivity)))).integrableOn

/-! ### Bounded second moment of the symmetrized law -/

/-- The iterated integral of the squared difference truncated at `1` against `μ` twice.
For a probability law, this is the bounded second moment of the difference of two independent
samples. -/
noncomputable def boundedDiffMoment (μ : Measure ℝ) : ℝ :=
  ∫ y, ∫ x, min 1 ((x - y) ^ 2) ∂μ ∂μ

/-- Unfolding `boundedDiffMoment`. -/
theorem boundedDiffMoment_def (μ : Measure ℝ) :
    boundedDiffMoment μ = ∫ y, ∫ x, min 1 ((x - y) ^ 2) ∂μ ∂μ := (rfl)

/-- `boundedDiffMoment μ` is nonnegative. -/
theorem boundedDiffMoment_nonneg (μ : Measure ℝ) : 0 ≤ boundedDiffMoment μ := by
  rw [boundedDiffMoment_def]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ le_min zero_le_one (sq_nonneg _)

/-- For a probability measure, the integral of the sinc deficit against its symmetrized law
is the average of the squared-modulus deficit of its characteristic function. -/
theorem integral_one_sub_sinc_map_sub_prod {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {r : ℝ} :
    ∫ w, (1 - Real.sinc (r * w)) ∂((μ.prod μ).map fun p : ℝ × ℝ ↦ p.1 - p.2) =
      ∫ u in (0 : ℝ)..1, (1 - ‖charFun μ (r * u)‖ ^ 2) := by
  wlog hnonneg : 0 ≤ r generalizing r
  · have hneg : 0 ≤ -r := neg_nonneg.mpr (le_of_not_ge hnonneg)
    simpa only [neg_mul, Real.sinc_neg, charFun_neg, Complex.norm_conj] using this (r := -r) hneg
  rcases eq_or_lt_of_le hnonneg with hzero | hr
  · subst r
    simp
  let ρ : Measure ℝ := (μ.prod μ).map fun p ↦ p.1 - p.2
  have : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure
    ((μ.prod μ).map fun p : ℝ × ℝ ↦ p.1 - p.2))
  have hc : Continuous (fun w : ℝ ↦ Real.sinc (r * w)) :=
    Real.continuous_sinc.comp (continuous_const.mul continuous_id)
  have hsinc : Integrable (fun w : ℝ ↦ Real.sinc (r * w)) ρ :=
    Integrable.of_bound hc.aestronglyMeasurable 1 (.of_forall fun w ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_sinc_le_one (r * w))
  let f : ℝ → ℝ := fun t ↦ ‖charFun μ t‖ ^ 2
  have hf : Continuous f := (continuous_charFun_of_opensMeasurableSpace (μ := μ)).norm.pow 2
  have heven : Function.Even f := fun t ↦ by simp [f, charFun_neg]
  have hchar (t : ℝ) : charFun ρ t = (↑(f t) : ℂ) := by
    -- Unfold the local abbreviation for the squared modulus.
    change charFun ρ t = (↑(‖charFun μ t‖ ^ 2) : ℂ)
    rw [Complex.ofReal_pow]
    exact μ.charFun_map_sub_prod_self t
  have hwhole : (∫ t in -r..r, f t) = 2 * r * ∫ w, Real.sinc (r * w) ∂ρ := by
    have h := integral_charFun_Icc (μ := ρ) hr
    simp_rw [hchar] at h
    rw [intervalIntegral.integral_ofReal] at h
    exact_mod_cast h
  have hhalf : (∫ t in (0 : ℝ)..r, f t) = r * ∫ w, Real.sinc (r * w) ∂ρ := by
    rw [intervalIntegral.integral_eq_two_smul_of_even (.of_forall heven) r,
      two_smul] at hwhole
    linarith
  have hscale : r * (∫ u in (0 : ℝ)..1, f (r * u)) = ∫ t in (0 : ℝ)..r, f t := by
    rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left, mul_zero, mul_one]
  have heq : (∫ w, Real.sinc (r * w) ∂ρ) = ∫ u in (0 : ℝ)..1, f (r * u) :=
    mul_left_cancel₀ hr.ne' (hhalf.symm.trans hscale.symm)
  -- Fold the symmetrized measure and the squared modulus into their local abbreviations.
  change (∫ w, (1 - Real.sinc (r * w)) ∂ρ) = ∫ u in (0 : ℝ)..1, (1 - f (r * u))
  have hf01 : IntervalIntegrable (fun u : ℝ ↦ f (r * u)) volume 0 1 :=
    (hf.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [integral_sub (integrable_const _) hsinc,
    intervalIntegral.integral_sub intervalIntegrable_const hf01,
    integral_const, probReal_univ, intervalIntegral.integral_const, heq]
  simp

/-- For a finite measure `μ`, `boundedDiffMoment μ` is the integral of `min 1 (w ^ 2)` against
the symmetrized measure. -/
theorem boundedDiffMoment_eq_integral_map_sub_prod {μ : Measure ℝ} [IsFiniteMeasure μ] :
    boundedDiffMoment μ =
      ∫ w, min 1 (w ^ 2) ∂((μ.prod μ).map fun p : ℝ × ℝ ↦ p.1 - p.2) := by
  rw [boundedDiffMoment, integral_map (by fun_prop) (by fun_prop),
    integral_prod_symm _ integrable_prod_min_one_sq_sub]

/-- For a probability measure `μ` on `ℝ` and `0 < r ≤ 1`, the bounded second moment of the
symmetrized law of `μ` (the difference of two independent samples) is controlled by the
characteristic function of `μ` on `[0, r]`. -/
theorem boundedDiffMoment_le_integral_one_sub_norm_charFun_sq {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) :
    boundedDiffMoment μ ≤
      (14 * r⁻¹ ^ 2) * ∫ u in (0 : ℝ)..1, (1 - ‖charFun μ (r * u)‖ ^ 2) := by
  let ρ : Measure ℝ := (μ.prod μ).map fun p ↦ p.1 - p.2
  have : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure
    ((μ.prod μ).map fun p : ℝ × ℝ ↦ p.1 - p.2))
  have : Continuous Real.sinc := Real.continuous_sinc
  have hswap : ∫ w, (1 - Real.sinc (r * w)) ∂ρ =
      ∫ u in (0 : ℝ)..1, (1 - ‖charFun μ (r * u)‖ ^ 2) :=
    integral_one_sub_sinc_map_sub_prod (μ := μ) (r := r)
  have hscale (w : ℝ) : min 1 (w ^ 2) ≤ r⁻¹ ^ 2 * min 1 ((r * w) ^ 2) := by
    have hr2 : 0 < r ^ 2 := by positivity
    rcases le_total 1 ((r * w) ^ 2) with h | h
    · rw [min_eq_left h, mul_one, inv_pow, ← one_div, le_div_iff₀ hr2]
      have : r ^ 2 ≤ 1 := by nlinarith
      nlinarith [min_le_left (1 : ℝ) (w ^ 2), le_min zero_le_one (sq_nonneg w)]
    · rw [min_eq_right h, mul_pow, inv_pow]
      field_simp
      exact min_le_right _ _
  have hi1 : Integrable (fun w : ℝ ↦ min 1 (w ^ 2)) ρ := by
    simpa using integrable_min_one_sq_sub (μ := ρ) 0
  have hi2 : Integrable (fun w : ℝ ↦ 1 - Real.sinc (r * w)) ρ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 2 <| .of_forall fun w ↦ by
      rw [Real.norm_eq_abs]
      linarith [abs_sub (1 : ℝ) (Real.sinc (r * w)), Real.abs_sinc_le_one (r * w),
        show |(1 : ℝ)| = 1 by norm_num]
  have hpt (w : ℝ) : min 1 (w ^ 2) ≤ (14 * r⁻¹ ^ 2) * (1 - Real.sinc (r * w)) := by
    refine (hscale w).trans ?_
    have := mul_le_mul_of_nonneg_left (Real.min_one_sq_le_mul_one_sub_sinc (r * w))
      (sq_nonneg r⁻¹)
    linarith
  rw [boundedDiffMoment_eq_integral_map_sub_prod, ← hswap, ← integral_const_mul]
  exact integral_mono hi1 (hi2.const_mul _) hpt

/-- For a finite family of probability measures and `0 < r ≤ 1`, a lower bound of one half on
the norm of the product of the characteristic functions on `[0, r]` bounds the sum of the
bounded second moments of the symmetrized laws. -/
theorem sum_boundedDiffMoment_le_of_prod_charFun {ι : Type*} [Fintype ι]
    (ρ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ρ i)] {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1)
    (h : ∀ u ∈ Set.Icc (0 : ℝ) r, 1 / 2 ≤ ‖∏ i, charFun (ρ i) u‖) :
    ∑ i, boundedDiffMoment (ρ i) ≤ 28 * r⁻¹ ^ 2 := by
  have hpt (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      ∑ j, (1 - ‖charFun (ρ j) (r * u)‖ ^ 2) ≤ 2 :=
    Finset.univ.sum_one_sub_norm_sq_le_two (z := fun j ↦ charFun (ρ j) (r * u))
      (h _ ⟨mul_nonneg hr.le hu.1, mul_le_of_le_one_right hr.le hu.2⟩)
  have hci (j : ι) :
      Continuous fun u : ℝ ↦ 1 - ‖charFun (ρ j) (r * u)‖ ^ 2 := by
    have := continuous_charFun_of_opensMeasurableSpace (μ := ρ j)
    fun_prop
  calc ∑ j, boundedDiffMoment (ρ j)
      ≤ ∑ j, (14 * r⁻¹ ^ 2) *
          ∫ u in (0 : ℝ)..1, (1 - ‖charFun (ρ j) (r * u)‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ boundedDiffMoment_le_integral_one_sub_norm_charFun_sq hr hr1
    _ = (14 * r⁻¹ ^ 2) *
          ∫ u in (0 : ℝ)..1, ∑ j, (1 - ‖charFun (ρ j) (r * u)‖ ^ 2) := by
        rw [← Finset.mul_sum, intervalIntegral.integral_finsetSum
          fun j _ ↦ (hci j).intervalIntegrable _ _]
    _ ≤ (14 * r⁻¹ ^ 2) * ∫ _ in (0 : ℝ)..1, (2 : ℝ) := by
        gcongr
        exact intervalIntegral.integral_mono_on zero_le_one
          ((continuous_finsetSum _ fun j _ ↦ hci j).intervalIntegrable _ _)
          intervalIntegrable_const hpt
    _ = 28 * r⁻¹ ^ 2 := by
        rw [intervalIntegral.integral_const]
        norm_num
        ring

section Doubling

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- **The doubling inequality** for the real part: `1 - Re φ(2 t) ≤ 4 (1 - Re φ(t))` for the
characteristic function `φ` of a probability measure on a real inner product space. -/
theorem _root_.MeasureTheory.Measure.one_sub_re_charFun_two_smul_le (μ : Measure E)
    [IsProbabilityMeasure μ] (t : E) :
    1 - (charFun μ ((2 : ℝ) • t)).re ≤ 4 * (1 - (charFun μ t).re) := by
  have h (u : E) : 1 - (charFun μ u).re = ∫ x, (1 - Real.cos ⟪x, u⟫) ∂μ := by
    simpa using measureReal_univ_sub_re_charFun_eq_integral_one_sub_cos_inner (μ := μ) u
  rw [h, h, ← integral_const_mul]
  refine integral_mono ((integrable_const _).sub (integrable_cos_inner _))
    (((integrable_const _).sub (integrable_cos_inner t)).const_mul 4) fun x ↦ ?_
  -- `1 - cos (2 u) = 2 (1 - cos u) (1 + cos u) ≤ 4 (1 - cos u)`
  simp only [inner_smul_right, Real.cos_two_mul]
  nlinarith [sq_nonneg (Real.cos ⟪x, t⟫ - 1)]

/-- **Propagation from small frequencies.** For the characteristic function `φ` of a probability
measure on a real inner product space, `‖1 - φ(2 ^ n t)‖ ^ 2 ≤ 2 * 4 ^ n * ‖1 - φ(t)‖`. -/
theorem _root_.MeasureTheory.Measure.norm_one_sub_charFun_two_pow_smul_sq_le (μ : Measure E)
    [IsProbabilityMeasure μ] (n : ℕ) (t : E) :
    ‖1 - charFun μ ((2 ^ n : ℝ) • t)‖ ^ 2 ≤ 2 * 4 ^ n * ‖1 - charFun μ t‖ := by
  have hdouble : 1 - (charFun μ ((2 ^ n : ℝ) • t)).re ≤ 4 ^ n * (1 - (charFun μ t).re) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, pow_succ', mul_assoc]
      exact (μ.one_sub_re_charFun_two_smul_le _).trans (by gcongr)
  calc ‖1 - charFun μ ((2 ^ n : ℝ) • t)‖ ^ 2
      ≤ 2 * (1 - (charFun μ ((2 ^ n : ℝ) • t)).re) :=
        RCLike.norm_one_sub_sq_le (norm_charFun_le_one _)
    _ ≤ 2 * (4 ^ n * (1 - (charFun μ t).re)) := by gcongr
    _ ≤ 2 * 4 ^ n * ‖1 - charFun μ t‖ := by
        rw [mul_assoc, norm_sub_rev]
        gcongr
        exact RCLike.one_sub_re_le_norm_sub_one (charFun μ t)

end Doubling

/-- **The doubling inequality** for the squared modulus. For a probability measure `μ` on `ℝ`,
`1 - ‖charFun μ (2 * t)‖ ^ 2 ≤ 4 * (1 - ‖charFun μ t‖ ^ 2)`. -/
theorem _root_.MeasureTheory.Measure.one_sub_norm_charFun_two_mul_sq_le (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (t : ℝ) :
    1 - ‖charFun μ (2 * t)‖ ^ 2 ≤ 4 * (1 - ‖charFun μ t‖ ^ 2) := by
  -- apply the doubling inequality for the real part to the symmetrized law
  simpa only [charFun_map_sub_prod, mul_conj, ofReal_re, normSq_eq_norm_sq, smul_eq_mul] using
    ((μ.prod μ).map fun p ↦ p.1 - p.2).one_sub_re_charFun_two_smul_le t

end TauCeti
