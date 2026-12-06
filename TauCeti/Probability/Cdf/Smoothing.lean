/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import TauCeti.Probability.Distributions.Polya
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Smoothing with the Pólya law

Let `Δ : ℝ → ℝ` be bounded, and suppose that `x ↦ Δ x + m x` is monotone for some `m ≥ 0`, that
is, `Δ` decreases at rate at most `m`. Smoothing `Δ` by the Pólya law `h_L` of a parameter `L > 0`
gives `Δ_L t = ∫ Δ (t - y) h_L(y) dy`. If `|Δ_L t| ≤ c` for every `t`, then for every `x`

`|Δ x| ≤ 2 c + 24 m / (π L)`

(`TauCeti.Probability.abs_le_of_abs_integral_polyaMeasure_le`). So smoothing at bandwidth `1 / L`
loses at most a factor `2` and an additive error `24 m / (π L)` in the supremum norm.

The standard case is `Δ = F - G` for a distribution function `F`, which is monotone, and an
`m`-Lipschitz function `G`. Here `G x = ∫_{-∞}^{x} g` for an integrable signed density `g` with
`|g| ≤ m`, and `F = cdf P` for a probability measure `P`
(`TauCeti.Probability.abs_cdf_sub_integral_Iic_le_of_abs_integral_polyaMeasure_le`). This is
the real-variable half of Esseen's smoothing inequality. The other half bounds the smoothed
difference by Fourier inversion: the characteristic function of `h_L` vanishes outside `[-L, L]`,
so `Δ_L` is controlled by the characteristic functions of `P` and `g` on `[-L, L]` alone.

The proof follows Durrett. Take `x₀` with `Δ x₀` close to `η = sup |Δ|`, replacing `Δ` by
`x ↦ -Δ (-x)` if `Δ x₀` is close to `-η`. For `δ = η / (2 m)` the rate bound keeps
`Δ (x₀ + δ - y)` above `η / 2 + m y` when `|y| < δ`, and `Δ ≥ -η` everywhere. The Pólya law is
symmetric, so the linear term integrates to `0`, and the tail bound
`TauCeti.Probability.measureReal_polyaMeasure_tail_le` controls the mass of `|y| ≥ δ`.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press (2019),
  Lemma 3.4.18, p. 137.
* C.-G. Esseen, *Fourier analysis of distribution functions. A mathematical study of the
  Laplace–Gaussian law*, Acta Math. 77 (1945), 1–125.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace TauCeti.Probability

variable {Δ : ℝ → ℝ} {m L c : ℝ}

/-- The Pólya law has mean `0` on every symmetric interval `{y | |y| < δ}`. -/
private theorem setIntegral_polyaMeasure_abs_lt (hL : 0 < L) (δ : ℝ) :
    ∫ y in {y : ℝ | |y| < δ}, y ∂polyaMeasure L = 0 := by
  have := isNegInvariant_polyaMeasure hL
  have hS : MeasurableSet {y : ℝ | |y| < δ} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  rw [← integral_indicator hS]
  refine MeasureTheory.integral_eq_zero_of_odd (ae_of_all _ fun y ↦ ?_)
  by_cases hy : |y| < δ
  · rw [indicator_of_mem (by simpa using hy : -y ∈ {y : ℝ | |y| < δ}), indicator_of_mem hy]
  · rw [indicator_of_notMem (by simpa using hy : -y ∉ {y : ℝ | |y| < δ}), indicator_of_notMem hy,
      neg_zero]

/-- The one-sided step of the smoothing lemma: if `Δ x₀ ≥ η' > 0`, the smoothed function at
`x₀ + η' / (2 m)` is at least `η' / 2 - (η' / 2 + η) * 8 m / (π L η')`, where `η` bounds `|Δ|`. -/
private theorem le_integral_polyaMeasure_of_le (hm : 0 < m) (hL : 0 < L)
    (hmono : Monotone fun x ↦ Δ x + m * x) {η : ℝ} (hη : ∀ x, |Δ x| ≤ η) {η' x₀ : ℝ}
    (hη' : 0 < η') (hx₀ : η' ≤ Δ x₀) :
    η' / 2 - (η' / 2 + η) * (8 * m / (π * L * η')) ≤
      ∫ y, Δ (x₀ + η' / (2 * m) - y) ∂polyaMeasure L := by
  have := isProbabilityMeasure_polyaMeasure hL
  set P := polyaMeasure L
  set δ := η' / (2 * m) with hδ
  have hδpos : 0 < δ := by positivity
  have hmδ : m * δ = η' / 2 := by rw [hδ]; field_simp
  set S : Set ℝ := {y | |y| < δ}
  have hS : MeasurableSet S := measurableSet_lt continuous_abs.measurable measurable_const
  have hSc : Sᶜ = {y | δ ≤ |y|} := by ext; simp [S]
  have hidOn : IntegrableOn (fun y : ℝ ↦ y) S P :=
    (Continuous.integrableOn_Icc continuous_id (a := -δ) (b := δ)).mono_set
      fun y hy ↦ ⟨(abs_lt.1 hy).1.le, (abs_lt.1 hy).2.le⟩
  -- `Δ` is the monotone function `x ↦ Δ x + m x` minus a linear one, so it is measurable.
  have hΔm : Measurable fun x ↦ (Δ x + m * x) - m * x :=
    hmono.measurable.sub (measurable_id.const_mul m)
  simp only [add_sub_cancel_right] at hΔm
  have hΔ_int : Integrable (fun y ↦ Δ (x₀ + δ - y)) P :=
    .of_bound (hΔm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable η
      (ae_of_all _ fun y ↦ hη _)
  -- On `S` the rate bound gives `Δ (x₀ + δ - y) ≥ η' / 2 + m y`, whose linear term integrates
  -- to `0` because `S` and the Pólya law are symmetric.
  have hin : η' / 2 * P.real S ≤ ∫ y in S, Δ (x₀ + δ - y) ∂P := by
    calc η' / 2 * P.real S = ∫ y in S, (η' / 2 + m * y) ∂P := by
          rw [integral_add (integrableOn_const ..) (hidOn.const_mul m), setIntegral_const,
            integral_const_mul, setIntegral_polyaMeasure_abs_lt hL, smul_eq_mul]
          ring
      _ ≤ ∫ y in S, Δ (x₀ + δ - y) ∂P :=
          setIntegral_mono_on ((integrableOn_const ..).add (hidOn.const_mul m))
            hΔ_int.integrableOn hS fun y hy ↦ by
              have hyδ : y < δ := (abs_lt.1 (show |y| < δ from hy)).2
              have := hmono (show x₀ ≤ x₀ + δ - y by linarith)
              linarith
  -- Off `S`, `Δ ≥ -η`, and the tail bound controls the mass of `Sᶜ`.
  have hout : -η * P.real Sᶜ ≤ ∫ y in Sᶜ, Δ (x₀ + δ - y) ∂P := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const ..) hΔ_int.integrableOn hS.compl
      fun y _ ↦ by linarith [neg_abs_le (Δ (x₀ + δ - y)), hη (x₀ + δ - y)]
  have hp : P.real Sᶜ ≤ 8 * m / (π * L * η') := by
    rw [hSc]
    calc P.real {y | δ ≤ |y|} ≤ 4 / (π * L * δ) := measureReal_polyaMeasure_tail_le hL.le hδpos
      _ = 8 * m / (π * L * η') := by rw [hδ]; field_simp; ring
  have hηnn : 0 ≤ η' / 2 + η := by linarith [abs_nonneg (Δ x₀), hη x₀]
  have hPS : P.real S = 1 - P.real Sᶜ := by rw [probReal_compl_eq_one_sub hS]; ring
  rw [hPS] at hin
  rw [← integral_add_compl hS hΔ_int]
  linarith [mul_le_mul_of_nonneg_left hp hηnn]

/-- The two-sided step of the smoothing lemma: if `|Δ x₀| > η' > 0` and the smoothed function is
bounded by `c`, then `η' / 2 - (η' / 2 + η) * 8 m / (π L η') ≤ c`. The case `Δ x₀ < -η'` reduces
to the case `Δ x₀ > η'` for the reflection `x ↦ -Δ (-x)`, since the Pólya law is symmetric. -/
private theorem le_of_lt_abs (hm : 0 < m) (hL : 0 < L) (hmono : Monotone fun x ↦ Δ x + m * x)
    {η : ℝ} (hη : ∀ x, |Δ x| ≤ η) (hc : ∀ t, |∫ y, Δ (t - y) ∂polyaMeasure L| ≤ c) {η' x₀ : ℝ}
    (hη' : 0 < η') (hx₀ : η' < |Δ x₀|) :
    η' / 2 - (η' / 2 + η) * (8 * m / (π * L * η')) ≤ c := by
  have := isNegInvariant_polyaMeasure hL
  rcases le_or_gt η' (Δ x₀) with h | h
  · exact (le_integral_polyaMeasure_of_le hm hL hmono hη hη' h).trans
      ((le_abs_self _).trans (hc _))
  have hmono' : Monotone fun x ↦ -Δ (-x) + m * x := fun a b hab ↦ by
    have := hmono (neg_le_neg hab)
    simp only at this
    linarith
  have hx₀' : η' ≤ -Δ (-(-x₀)) := by
    rw [neg_neg]
    rcases lt_abs.1 hx₀ with h' | h' <;> linarith
  refine (le_integral_polyaMeasure_of_le hm hL hmono' (fun x ↦ by rw [abs_neg]; exact hη _) hη'
    hx₀').trans ?_
  have hrefl (t : ℝ) :
      ∫ y, -Δ (-(t - y)) ∂polyaMeasure L = -∫ y, Δ (-t - y) ∂polyaMeasure L := by
    rw [integral_neg, ← integral_neg_eq_self (fun y ↦ Δ (-(t - y)))]
    congr 2 with y
    ring_nf
  rw [hrefl]
  exact (neg_le_abs _).trans (hc _)

/-- The smoothing lemma for a positive rate `m`; `abs_le_of_abs_integral_polyaMeasure_le` removes
the positivity. -/
private theorem abs_le_of_abs_integral_polyaMeasure_le_of_pos (hm : 0 < m) (hL : 0 < L)
    (hmono : Monotone fun x ↦ Δ x + m * x) (hΔ : BddAbove (range fun x ↦ |Δ x|))
    (hc : ∀ t, |∫ y, Δ (t - y) ∂polyaMeasure L| ≤ c) (x : ℝ) :
    |Δ x| ≤ 2 * c + 24 * m / (π * L) := by
  set η := ⨆ x, |Δ x|
  have hη : ∀ x, |Δ x| ≤ η := fun x ↦ le_ciSup hΔ x
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  set K := m / (π * L)
  have hK : 0 < K := by positivity
  rw [show 24 * m / (π * L) = 24 * K by ring]
  refine (hη x).trans ?_
  rcases le_or_gt η 0 with hη0 | hη0
  · linarith
  -- The bound `f η' ≤ c` holds for every `η' ∈ (0, η)`; let `η' ↑ η`.
  set f : ℝ → ℝ := fun η' ↦ η' / 2 - (η' / 2 + η) * (8 * m / (π * L * η'))
  have hcont : ContinuousAt f η := by
    have : η ≠ 0 := hη0.ne'
    fun_prop (disch := positivity)
  have hfη : f η ≤ c := le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) (by
    filter_upwards [Ioo_mem_nhdsLT hη0] with η' ⟨hη'0, hη'η⟩
    obtain ⟨x₀, hx₀⟩ := exists_lt_of_lt_ciSup hη'η
    exact le_of_lt_abs hm hL hmono hη hc hη'0 hx₀)
  have : f η = η / 2 - 12 * K := by
    simp only [f, K]
    field_simp
    ring
  linarith

/-- **The smoothing lemma.** Let `Δ : ℝ → ℝ` be bounded with `x ↦ Δ x + m x` monotone, `m ≥ 0`.
If its smoothing by the Pólya law of a parameter `L > 0` satisfies
`|∫ Δ (t - y) d(polyaMeasure L)(y)| ≤ c` for every `t`, then `|Δ x| ≤ 2 c + 24 m / (π L)` for
every `x`. -/
theorem abs_le_of_abs_integral_polyaMeasure_le (hm : 0 ≤ m) (hL : 0 < L)
    (hmono : Monotone fun x ↦ Δ x + m * x) (hΔ : BddAbove (range fun x ↦ |Δ x|))
    (hc : ∀ t, |∫ y, Δ (t - y) ∂polyaMeasure L| ≤ c) (x : ℝ) :
    |Δ x| ≤ 2 * c + 24 * m / (π * L) := by
  -- A rate `m` is also a rate `m + ε π L / 24` for every `ε > 0`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hm' : 0 < m + ε * (π * L) / 24 := by positivity
  have hmono' : Monotone fun x ↦ Δ x + (m + ε * (π * L) / 24) * x := fun a b hab ↦ by
    have := hmono hab
    have : ε * (π * L) / 24 * a ≤ ε * (π * L) / 24 * b := by gcongr
    simp only at *
    linarith
  calc |Δ x| ≤ 2 * c + 24 * (m + ε * (π * L) / 24) / (π * L) :=
        abs_le_of_abs_integral_polyaMeasure_le_of_pos hm' hL hmono' hΔ hc x
    _ = 2 * c + 24 * m / (π * L) + ε := by field_simp; ring

/-- **The smoothing lemma for distribution functions.** Let `P` be a measure on `ℝ` and `g` an
integrable function with `|g| ≤ m`. If the difference
`Δ x = cdf P x - ∫_{-∞}^{x} g` satisfies `|∫ Δ (t - y) d(polyaMeasure L)(y)| ≤ c` for every `t`,
where `L > 0`, then `|Δ x| ≤ 2 c + 24 m / (π L)` for every `x`. No finiteness of `P` is needed,
since Mathlib's `cdf P` is monotone with values in `[0, 1]` for every measure; it is the
distribution function of `P` when `P` is a probability measure. -/
theorem abs_cdf_sub_integral_Iic_le_of_abs_integral_polyaMeasure_le (P : Measure ℝ)
    {g : ℝ → ℝ} (hg : Integrable g) (hgm : ∀ x, |g x| ≤ m) (hL : 0 < L)
    (hc : ∀ t, |∫ y, (cdf P (t - y) - ∫ z in Iic (t - y), g z) ∂polyaMeasure L| ≤ c) (x : ℝ) :
    |cdf P x - ∫ z in Iic x, g z| ≤ 2 * c + 24 * m / (π * L) := by
  have hm : 0 ≤ m := (abs_nonneg _).trans (hgm 0)
  refine abs_le_of_abs_integral_polyaMeasure_le (Δ := fun x ↦ cdf P x - ∫ z in Iic x, g z) hm hL
    (fun a b hab ↦ ?_) ⟨1 + ∫ z, |g z|, ?_⟩ hc x
  · -- `∫_{-∞}^{x} g` grows at rate at most `m`, and `cdf P` is monotone.
    have hG : (∫ z in Iic b, g z) - ∫ z in Iic a, g z ≤ m * (b - a) := by
      rw [intervalIntegral.integral_Iic_sub_Iic hg.integrableOn hg.integrableOn]
      calc ∫ z in a..b, g z ≤ ∫ _ in a..b, m :=
            intervalIntegral.integral_mono_on hab hg.intervalIntegrable intervalIntegrable_const
              fun z _ ↦ (le_abs_self _).trans (hgm z)
        _ = m * (b - a) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hF := monotone_cdf P hab
    simp only
    linarith
  · rintro _ ⟨y, rfl⟩
    have hG : |∫ z in Iic y, g z| ≤ ∫ z, |g z| :=
      (abs_integral_le_integral_abs).trans
        (setIntegral_le_integral hg.abs (ae_of_all _ fun _ ↦ abs_nonneg _))
    have hF : |cdf P y| ≤ 1 := by
      rw [abs_of_nonneg (cdf_nonneg P y)]
      exact cdf_le_one P y
    simp only
    calc |cdf P y - ∫ z in Iic y, g z| ≤ |cdf P y| + |∫ z in Iic y, g z| := abs_sub _ _
      _ ≤ 1 + ∫ z, |g z| := add_le_add hF hG

end TauCeti.Probability
