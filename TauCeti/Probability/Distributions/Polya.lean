/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.NumberTheory.LSeries.HigherPole.SquaredSinc
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Group.Measure

/-!
# The Pólya law

For `L > 0` the Pólya density is

`h_L(x) = (1 - cos (L x)) / (π L x²)`,

a probability density on `ℝ` whose characteristic function is the triangle `(1 - |t| / L)⁺`,
supported in `[-L, L]`. Its mass outside `[-a, a]` is at most `4 / (π L a)`. These two facts make
`h_L` the smoothing kernel of Esseen's smoothing inequality: the characteristic function of a law
convolved with `h_L` is its own times the triangle, so it vanishes outside `[-L, L]`, while the
convolution moves little mass when `L` is large.

The density is the squared-sinc kernel `TauCeti.HigherPoleTauberian.squaredSinc (L / 2)`, which
is `(L / (2π)) sinc (L x / 2)²`. That form is continuous, with the value `L / (2π)` at the
origin, and agrees with `(1 - cos (L x)) / (π L x²)` away from it; the Pólya law
`TauCeti.Probability.polyaMeasure` is defined with it. Its characteristic function comes from
`TauCeti.HigherPoleTauberian.integral_exp_mul_I_mul_squaredSinc`, the Fourier inversion of the
triangle formula for the kernel.

The Pólya law here is unrelated to the Pólya urn and to the Pólya–Eggenberger laws.

## Main declarations

* `TauCeti.Probability.polyaMeasure`: the Pólya law of parameter `L`.
* `TauCeti.Probability.polyaMeasure_of_nonpos`: it is the zero measure for `L ≤ 0`.
* `TauCeti.Probability.measureReal_polyaMeasure`: the mass of a set is the integral of the density.
* `TauCeti.Probability.isProbabilityMeasure_polyaMeasure`: it is a probability measure for `L > 0`.
* `TauCeti.Probability.charFun_polyaMeasure`: its characteristic function is `(1 - |t| / L)⁺`.
* `TauCeti.Probability.charFun_polyaMeasure_of_le_abs`,
  `TauCeti.Probability.integrable_charFun_polyaMeasure`: for every `L` it vanishes outside
  `(-L, L)` and is integrable.
* `TauCeti.Probability.isNegInvariant_polyaMeasure`: it is invariant under `x ↦ -x`.
* `MeasureTheory.Measure.integrable_charFun_conv_polyaMeasure`: convolving a measure with it
  gives an integrable characteristic function.
* `MeasureTheory.Measure.integral_norm_charFun_conv_polyaMeasure_sub_le`: the `L¹` distance from
  that characteristic function to a measurable `ψ` is at most the distance from `ψ` to the
  characteristic function of the measure cut off to `(-L, L]`, plus `∫ min 1 (|t| / L) ‖ψ t‖`.
* `TauCeti.Probability.tendsto_integral_min_one_abs_div_mul_atTop`: such integrals tend to `0` as
  `L → ∞`.
* `Filter.Tendsto.integral_norm_charFun_conv_polyaMeasure_sub`: smoothing by Pólya laws of
  parameters `L i → ∞` keeps the `L¹` convergence of the characteristic functions cut off to
  `(-L i, L i]`.
* `TauCeti.Probability.measureReal_polyaMeasure_tail_le`,
  `TauCeti.Probability.measureReal_polyaMeasure_compl_Icc_le`: its mass on `{x | a ≤ |x|}`, hence
  also outside `[-a, a]`, is at most `4 / (π L a)`.
* `TauCeti.Probability.polya_density_charFun_tail`: the three facts for the density
  `(1 - cos (L x)) / (π L x²)` itself.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press (2019),
  Example 3.3.15, p. 113, for `L = 1`, and the proof of Lemma 3.4.18, p. 137, for the tail bound.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open TauCeti.HigherPoleTauberian
open scoped Topology

namespace TauCeti.Probability

variable {L : ℝ}

/-- The **Pólya law** of parameter `L`: the measure on `ℝ` with density
`squaredSinc (L / 2) x = (L / (2π)) sinc (L x / 2)²`, which is `(1 - cos (L x)) / (π L x²)` for
`x ≠ 0`. For `L > 0` it is a probability measure with characteristic function `(1 - |t| / L)⁺`. -/
def polyaMeasure (L : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (squaredSinc (L / 2) x)

theorem polyaMeasure_def (L : ℝ) :
    polyaMeasure L = volume.withDensity fun x ↦ ENNReal.ofReal (squaredSinc (L / 2) x) := (rfl)

/-- For a parameter `L ≤ 0` the density is nonpositive, and `polyaMeasure L` is the zero measure. -/
@[simp]
theorem polyaMeasure_of_nonpos (hL : L ≤ 0) : polyaMeasure L = 0 := by
  have h (x : ℝ) : squaredSinc (L / 2) x ≤ 0 := by
    have := squaredSinc_nonneg (ell := -(L / 2)) (by linarith) x
    rwa [squaredSinc_neg_left, neg_nonneg] at this
  simp [polyaMeasure_def, ENNReal.ofReal_of_nonpos (h _)]

/-- Integration against the Pólya law of a parameter `L ≥ 0` is integration against its density. -/
theorem integral_polyaMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hL : 0 ≤ L) (g : ℝ → E) :
    ∫ x, g x ∂polyaMeasure L = ∫ x, squaredSinc (L / 2) x • g x :=
  TauCeti.MeasureTheory.integral_withDensity_ofReal (continuous_squaredSinc _).aemeasurable
    (ae_of_all _ (squaredSinc_nonneg (by positivity))) g

/-- The mass of a set under the Pólya law of a parameter `L ≥ 0` is the integral of its density
over the set. -/
theorem measureReal_polyaMeasure (hL : 0 ≤ L) {s : Set ℝ} (hs : NullMeasurableSet s) :
    (polyaMeasure L).real s = ∫ x in s, squaredSinc (L / 2) x :=
  TauCeti.MeasureTheory.measureReal_withDensity_ofReal
    (ae_of_all _ (squaredSinc_nonneg (by positivity))) hs (continuous_squaredSinc _).aemeasurable

/-- The Pólya law of a parameter `L > 0` is a probability measure. -/
theorem isProbabilityMeasure_polyaMeasure (hL : 0 < L) : IsProbabilityMeasure (polyaMeasure L) :=
  TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal
    (ae_of_all _ (squaredSinc_nonneg (by positivity))) (squaredSinc_mass (by positivity))

/-- The Pólya law of every parameter `L` is a finite measure. -/
instance isFiniteMeasure_polyaMeasure (L : ℝ) : IsFiniteMeasure (polyaMeasure L) := by
  rcases le_or_gt L 0 with hL | hL
  · rw [polyaMeasure_of_nonpos hL]
    infer_instance
  · have := isProbabilityMeasure_polyaMeasure hL
    infer_instance

/-- **The characteristic function of the Pólya law** of a parameter `L > 0` is the triangle
`(1 - |t| / L)⁺`. -/
theorem charFun_polyaMeasure (hL : 0 < L) (t : ℝ) :
    charFun (polyaMeasure L) t = ((max 0 (1 - |t| / L) : ℝ) : ℂ) := by
  have h := integral_exp_mul_I_mul_squaredSinc (ell := L / 2) (by positivity) t
  rw [show 2 * (L / 2) = L by ring] at h
  rw [charFun_apply_real, integral_polyaMeasure_eq hL.le, ← h]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Complex.real_smul]
  ring

/-- The characteristic function of the Pólya law of parameter `L` vanishes outside `(-L, L)`. -/
theorem charFun_polyaMeasure_of_le_abs {t : ℝ} (ht : L ≤ |t|) : charFun (polyaMeasure L) t = 0 := by
  rcases le_or_gt L 0 with hL | hL
  · simp [polyaMeasure_of_nonpos hL]
  · rw [charFun_polyaMeasure hL, max_eq_left (by rwa [sub_nonpos, one_le_div hL]),
      Complex.ofReal_zero]

/-- The characteristic function of the Pólya law of every parameter `L` is integrable. -/
theorem integrable_charFun_polyaMeasure (L : ℝ) : Integrable (charFun (polyaMeasure L)) := by
  rcases le_or_gt L 0 with hL | hL
  · refine (integrable_zero ℝ ℂ volume).congr (.of_forall fun t ↦ ?_)
    simp [polyaMeasure_of_nonpos hL]
  have hc : Continuous (charFun (polyaMeasure L)) := by
    rw [funext (charFun_polyaMeasure hL)]
    fun_prop
  exact hc.integrable_of_hasCompactSupport (.intro (isCompact_Icc (a := -L) (b := L))
    fun t ht ↦ charFun_polyaMeasure_of_le_abs (not_le.1 fun h ↦ ht (abs_le.1 h)).le)

/-- Convolving any measure with a Pólya law gives an integrable characteristic function. If the
measure is infinite, this function is zero. -/
theorem _root_.MeasureTheory.Measure.integrable_charFun_conv_polyaMeasure (μ : Measure ℝ) (L : ℝ) :
    Integrable (charFun (μ ∗ polyaMeasure L)) := by
  rw [funext fun t ↦ Measure.charFun_conv μ (polyaMeasure L) t]
  exact (integrable_charFun_polyaMeasure L).bdd_mul (c := μ.real univ)
    TauCeti.continuous_charFun_of_opensMeasurableSpace.aestronglyMeasurable
    (.of_forall norm_charFun_le)

/-- The distance in `L¹` between a function `ψ` and the characteristic function of a measure `μ`
smoothed by the Pólya law of parameter `L ≥ 0` is at most the distance between `ψ` and the
characteristic function of `μ` cut off to `(-L, L]`, plus the part of `ψ` removed by the triangle
`(1 - |t| / L)⁺`. The function `ψ` is almost everywhere strongly measurable; if it is not
integrable, the left side is `0` by convention and the bound is trivial. -/
theorem _root_.MeasureTheory.Measure.integral_norm_charFun_conv_polyaMeasure_sub_le (μ : Measure ℝ)
    {ψ : ℝ → ℂ} (hψ : AEStronglyMeasurable ψ) (hL : 0 ≤ L) :
    ∫ t, ‖charFun (μ ∗ polyaMeasure L) t - ψ t‖ ≤
      (∫ t, ‖(Ioc (-L) L).indicator (charFun μ) t - ψ t‖) +
        ∫ t, min 1 (|t| / L) * ‖ψ t‖ := by
  have hsmooth := μ.integrable_charFun_conv_polyaMeasure L
  by_cases hψ' : Integrable ψ
  swap
  · rw [integral_undef fun h ↦ hψ' ?_]
    · positivity
    · simpa using hsmooth.sub ((integrable_norm_iff (hsmooth.1.sub hψ)).1 h)
  rcases hL.eq_or_lt with rfl | hL
  · simp
  have hcutoff : Integrable fun t ↦ ‖(Ioc (-L) L).indicator (charFun μ) t - ψ t‖ :=
    ((TauCeti.continuous_charFun_of_opensMeasurableSpace.integrableOn_Ioc.integrable_indicator
      measurableSet_Ioc).sub hψ').norm
  have hint : Integrable fun t ↦ min 1 (|t| / L) * ‖ψ t‖ :=
    hψ'.norm.bdd_mul (c := 1) (by fun_prop) (.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact min_le_left _ _)
  rw [← integral_add hcutoff hint]
  refine integral_mono (hsmooth.sub hψ').norm (hcutoff.add hint) fun t ↦ ?_
  -- With `w = (1 - |t| / L)⁺`, the smoothed function is `w` times the one cut off at `L`.
  have hcut : charFun (μ ∗ polyaMeasure L) t =
      (max 0 (1 - |t| / L) : ℝ) * (Ioc (-L) L).indicator (charFun μ) t := by
    rw [Measure.charFun_conv, ← charFun_polyaMeasure hL, mul_comm]
    by_cases ht : t ∈ Ioc (-L) L
    · rw [indicator_of_mem ht]
    · have hLt : L ≤ |t| := by
        by_contra! h
        exact ht (Ioo_subset_Ioc_self (abs_lt.1 h))
      rw [charFun_polyaMeasure_of_le_abs hLt, zero_mul, zero_mul]
  have hmin : min 1 (|t| / L) = 1 - max 0 (1 - |t| / L) := by
    rw [← min_sub_sub_left, sub_zero, sub_sub_cancel]
  have hw : 0 ≤ min 1 (|t| / L) := by positivity
  rw [hmin] at hw ⊢
  set w := max 0 (1 - |t| / L)
  set z := (Ioc (-L) L).indicator (charFun μ) t
  have hw₀ : 0 ≤ w := le_max_left _ _
  have hsplit : (w : ℂ) * z - ψ t = w * (z - ψ t) - ((1 - w : ℝ) : ℂ) * ψ t := by
    push_cast
    ring
  simp only [hcut, hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hw,
    Real.norm_of_nonneg hw₀]
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_nonneg.1 hw)

/-- The integral of `min 1 (|t| / L) * f t` tends to `0` as `L → ∞`. For `f = ‖ψ ·‖` this is the
part of `ψ` removed by the triangle `(1 - |t| / L)⁺`, the characteristic function of the Pólya law
of parameter `L`. No integrability is needed: if `min 1 |t| * f t` is not integrable, then by
convention the integrals are `0` for all `L ≥ 1`. -/
theorem tendsto_integral_min_one_abs_div_mul_atTop (f : ℝ → ℝ) (μ : Measure ℝ) :
    Tendsto (fun L ↦ ∫ t, min 1 (|t| / L) * f t ∂μ) atTop (𝓝 0) := by
  by_cases hf : Integrable (fun t ↦ min 1 |t| * f t) μ
  · -- For `L ≥ 1` the integrand is dominated by the one at `L = 1`.
    have heq {L : ℝ} (hL : 1 ≤ L) (t : ℝ) :
        min 1 (|t| / L) * f t = min 1 (|t| / L) / min 1 |t| * (min 1 |t| * f t) := by
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · have : min 1 |t| ≠ 0 := (lt_min one_pos (abs_pos.2 ht)).ne'
        field_simp
    have key := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
      (F := fun (L : ℝ) t ↦ min 1 (|t| / L) * f t) (f := fun _ ↦ (0 : ℝ))
      (fun t ↦ ‖min 1 |t| * f t‖) ?_ ?_ hf.norm (.of_forall fun t ↦ ?_)
    · simpa using key
    · filter_upwards [eventually_ge_atTop 1] with L hL
      simp_rw [heq hL]
      exact (by fun_prop : Measurable fun t : ℝ ↦
        min 1 (|t| / L) / min 1 |t|).aestronglyMeasurable.mul hf.1
    · filter_upwards [eventually_ge_atTop 1] with L hL
      refine .of_forall fun t ↦ ?_
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact min_le_min_left _ (div_le_self (abs_nonneg t) hL)
    · have h : Tendsto (fun L : ℝ ↦ |t| / L) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).min h).mul_const (f t)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    refine (integral_undef fun h ↦ hf ?_).symm
    have hL₀ : 0 < L := one_pos.trans_le hL
    -- The quotient `min 1 |t| / min 1 (|t| / L)` is at most `L`.
    refine (h.bdd_mul (f := fun t ↦ min 1 |t| / min 1 (|t| / L)) (c := L)
      (by fun_prop : Measurable fun t : ℝ ↦
        min 1 |t| / min 1 (|t| / L)).aestronglyMeasurable (.of_forall fun t ↦ ?_)).congr
      (.of_forall fun t ↦ ?_)
    · rw [Real.norm_of_nonneg (by positivity)]
      refine div_le_of_le_mul₀ (by positivity) hL₀.le ?_
      rw [mul_min_of_nonneg _ _ hL₀.le, mul_one, mul_div_cancel₀ _ hL₀.ne']
      exact min_le_min_right _ hL
    · rcases eq_or_ne t 0 with rfl | ht
      · simp
      · have : min 1 (|t| / L) ≠ 0 := (lt_min one_pos (by positivity)).ne'
        field_simp

/-- **Smoothing with Pólya laws keeps `L¹` convergence.** Let `L i → ∞`. If the characteristic
functions of the measures `μ i`, cut off to `(-L i, L i]`, converge in `L¹` to an almost everywhere
strongly measurable function `ψ`, so do those of the measures `μ i` smoothed by the Pólya law of
parameter `L i`. If `ψ` is not integrable, all the integrals are `0` by convention. -/
theorem _root_.Filter.Tendsto.integral_norm_charFun_conv_polyaMeasure_sub {ι : Type*}
    {l : Filter ι} {μ : ι → Measure ℝ} {L : ι → ℝ} {ψ : ℝ → ℂ}
    (hlim : Tendsto (fun i ↦ ∫ t, ‖(Ioc (-L i) (L i)).indicator (charFun (μ i)) t - ψ t‖) l (𝓝 0))
    (hψ : AEStronglyMeasurable ψ) (hL : Tendsto L l atTop) :
    Tendsto (fun i ↦ ∫ t, ‖charFun (μ i ∗ polyaMeasure (L i)) t - ψ t‖) l (𝓝 0) := by
  have hsum := hlim.add ((tendsto_integral_min_one_abs_div_mul_atTop (‖ψ ·‖) volume).comp hL)
  rw [add_zero] at hsum
  refine squeeze_zero' (.of_forall fun i ↦ by positivity) ?_ hsum
  filter_upwards [hL.eventually_ge_atTop 0] with i hi
  exact (μ i).integral_norm_charFun_conv_polyaMeasure_sub_le hψ hi

/-- The Pólya law of every parameter `L` is invariant under `x ↦ -x`, since its density is even. -/
instance isNegInvariant_polyaMeasure (L : ℝ) : (polyaMeasure L).IsNegInvariant :=
  Measure.isNegInvariant_withDensity fun x ↦ by rw [squaredSinc_neg_right]

/-- **Tail bound for the Pólya law.** For `L ≥ 0` and `a > 0`, the Pólya law gives the set
`{x | a ≤ |x|}` mass at most `4 / (π L a)`. -/
theorem measureReal_polyaMeasure_tail_le (hL : 0 ≤ L) {a : ℝ} (ha : 0 < a) :
    (polyaMeasure L).real {x | a ≤ |x|} ≤ 4 / (π * L * a) := by
  rw [measureReal_polyaMeasure hL
    (measurableSet_le measurable_const continuous_abs.measurable).nullMeasurableSet]
  calc ∫ x in {x | a ≤ |x|}, squaredSinc (L / 2) x
      ≤ 2 / (π * (L / 2) * a) := integral_squaredSinc_tail_le (by positivity) ha
    _ = 4 / (π * L * a) := by ring

/-- The mass of the Pólya law of parameter `L ≥ 0` outside `[-a, a]` is at most `4 / (π L a)`. -/
theorem measureReal_polyaMeasure_compl_Icc_le (hL : 0 ≤ L) {a : ℝ} (ha : 0 < a) :
    (polyaMeasure L).real (Icc (-a) a)ᶜ ≤ 4 / (π * L * a) := by
  refine (measureReal_mono fun x hx ↦ ?_).trans (measureReal_polyaMeasure_tail_le hL ha)
  exact (not_le.1 fun h ↦ hx (abs_le.1 h)).le

/-- **The Pólya density.** For `L > 0`, `h(x) = (1 - cos (L x)) / (π L x²)` is a probability
density on `ℝ` with characteristic function `(1 - |t| / L)⁺`, and its mass outside `[-a, a]` is at
most `4 / (π L a)` for every `a > 0`. Lean's `x / 0 = 0` sets `h(0) = 0`, which changes the density
only on a null set. -/
theorem polya_density_charFun_tail (L : ℝ) (hL : 0 < L) :
    let h : ℝ → ℝ := fun x ↦ (1 - Real.cos (L * x)) / (Real.pi * L * x ^ 2)
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (h x)) ∧
      (∀ t : ℝ, charFun (volume.withDensity fun x ↦ ENNReal.ofReal (h x)) t =
        ((max 0 (1 - |t| / L) : ℝ) : ℂ)) ∧
      ∀ a > 0, ∫ x in {x : ℝ | a < |x|}, h x ≤ 4 / (Real.pi * L * a) := by
  intro h
  -- The density `squaredSinc (L / 2)` agrees with `h` away from the origin.
  have hae : (fun x ↦ squaredSinc (L / 2) x) =ᵐ[volume] h := by
    filter_upwards [Measure.ae_ne volume 0] with x hx
    rw [squaredSinc_eq_one_sub_cos_div _ hx, show 2 * (L / 2) = L by ring,
      show 2 * π * (L / 2) = π * L by ring]
  have hμ : volume.withDensity (fun x ↦ ENNReal.ofReal (h x)) = polyaMeasure L :=
    withDensity_congr_ae (hae.fun_comp ENNReal.ofReal).symm
  refine ⟨hμ ▸ isProbabilityMeasure_polyaMeasure hL, fun t ↦ hμ ▸ charFun_polyaMeasure hL t,
    fun a ha ↦ ?_⟩
  have hs : NullMeasurableSet {x : ℝ | a < |x|} :=
    (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet
  have := isProbabilityMeasure_polyaMeasure hL
  calc ∫ x in {x : ℝ | a < |x|}, h x
      = ∫ x in {x : ℝ | a < |x|}, squaredSinc (L / 2) x :=
        setIntegral_congr_ae₀ hs (hae.mono fun x hx _ ↦ hx.symm)
    _ = (polyaMeasure L).real {x | a < |x|} := (measureReal_polyaMeasure hL.le hs).symm
    _ ≤ (polyaMeasure L).real {x | a ≤ |x|} := measureReal_mono fun x (hx : a < |x|) ↦ hx.le
    _ ≤ 4 / (π * L * a) := measureReal_polyaMeasure_tail_le hL.le ha

end TauCeti.Probability
