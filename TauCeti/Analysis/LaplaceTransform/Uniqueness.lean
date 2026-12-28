/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.LaplaceTransform.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.IntegrableUniqueness
import TauCeti.Analysis.LaplaceTransform.Fourier
import TauCeti.MeasureTheory.Integral.Exp.Damped
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Uniqueness of Laplace integrals

Let `f : ℝ → E` take values in a complex Banach space and let `t ↦ e^{-σt} f(t)` be integrable on
`(0, ∞)`, so that the Laplace integral `F(z) = ∫₀^∞ e^{-zt} f(t) dt` converges absolutely for
`Re z ≥ σ`. Lerch's theorem says that the values of `F` at the points `σ + nb` (`n ∈ ℕ`) of one
arithmetic progression with step `b > 0` already determine `f` almost everywhere on `(0, ∞)`.

Consequently two such functions whose Laplace integrals agree at every sufficiently large real
point agree almost everywhere on `(0, ∞)`, and everywhere there if both are continuous on
`(0, ∞)`: this is the uniqueness statement of DLMF §1.14(iii).

Neither conclusion can be strengthened. Agreement at finitely many points is not enough: the
transform of `t ↦ (1 - 3t) e^{-t}` is `s ↦ (s - 2) / (s + 1)²`, which vanishes at `s = 2` but not
at `s = 1`. And the conclusion is only almost everywhere: the indicator of `{1}` has the same
Laplace integrals as `0`.

## Main results

* `TauCeti.ae_eq_of_integral_exp_mul_eq`: **Lerch's theorem**. If `F(σ + nb) = G(σ + nb)` for
  every `n : ℕ`, then `f = g` almost everywhere on `(0, ∞)`.
* `TauCeti.ae_eq_of_integral_exp_neg_mul_smul_eq`: the form of Lerch's theorem for real Banach
  spaces, with real weights `e^{-(σ + nb)t}`; it covers real-valued `f` and `g`.
* `TauCeti.ae_eq_of_eventually_integral_exp_mul_eq`: if `F(s) = G(s)` for every sufficiently
  large real `s`, then `f = g` almost everywhere on `(0, ∞)`.
* `TauCeti.eqOn_of_eventually_integral_exp_mul_eq`: the same, with `f = g` everywhere on `(0, ∞)`
  when `f` and `g` are continuous there.
* `TauCeti.HasLaplace.ae_eq_of_verticalLine`: on any null-measurable set of times, the absolutely
  convergent Laplace transform on one vertical line determines the function almost everywhere.

## Implementation notes

The vertical-line criterion follows from Fourier uniqueness applied to the damped functions
extended by zero. For Lerch's theorem we use the following argument.

The scalar case reduces to the determinacy of a finite measure on `ℝ≥0` by its Laplace transform
at the natural numbers, `TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq`. For a
real integrable `w` on `(0, ∞)` whose transform vanishes at every `nb`, the positive and negative
parts of `w` are densities of two finite measures on `(0, ∞)`; their images under `t ↦ bt` in
`ℝ≥0` have equal transforms at the natural numbers, hence are equal. Dividing by `b` recovers the
two measures, so the two densities agree almost everywhere
(`MeasureTheory.withDensity_eq_iff_of_sigmaFinite`), that is `w = 0` almost everywhere.
Banach-space values reduce to the scalar case through continuous linear functionals
(`MeasureTheory.ae_eq_zero_of_forall_dual_of_isSeparable`).

## References

* W. Arendt, C. J. K. Batty, M. Hieber and F. Neubrander, *Vector-valued Laplace Transforms and
  Cauchy Problems*, 2nd ed., Monographs in Mathematics 96, Birkhäuser, 2011, Proposition 1.7.2
  and Theorem 1.7.3, p. 40.
* A. M. Cohen, *Numerical Methods for Laplace Transform Inversion*, Numerical Methods and
  Algorithms 5, Springer, 2007, Theorem 2.1, p. 23.
* NIST *Digital Library of Mathematical Functions*, §1.14(iii), <https://dlmf.nist.gov/1.14.iii>.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal

namespace TauCeti

/-! ### The scalar case -/

/-- The Laplace transform at `n`, on `ℝ≥0`, of the image under `t ↦ bt` of the measure with
density `max (w t) 0` on `(0, ∞)` is the integral of `e^{-nbt} max (w t) 0` over `(0, ∞)`. -/
private theorem integral_exp_neg_natCast_mul_map_withDensity {w : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hw : IntegrableOn w (Ioi 0)) (n : ℕ) :
    ∫ x, Real.exp (-(n : ℝ) * (x : ℝ))
        ∂((volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (w t))).map
          (fun t ↦ Real.toNNReal (b * t)) =
      ∫ t in Ioi 0, Real.exp (-(n * b) * t) * max (w t) 0 := by
  rw [integral_map (by fun_prop) (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul₀ hw.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [ENNReal.toReal_ofReal', smul_eq_mul, mul_comm, Real.coe_toNNReal _ (by positivity),
    neg_mul, neg_mul, mul_assoc]

/-- If two measures on `(0, ∞)` have the same image under `t ↦ bt` in `ℝ≥0`, with `b > 0`, they
are equal. -/
private theorem eq_of_map_toNNReal_mul_eq {ν₁ ν₂ : Measure ℝ} {b : ℝ} (hb : 0 < b)
    (h₁ : ∀ᵐ t ∂ν₁, 0 < t) (h₂ : ∀ᵐ t ∂ν₂, 0 < t)
    (h : ν₁.map (fun t ↦ Real.toNNReal (b * t)) = ν₂.map (fun t ↦ Real.toNNReal (b * t))) :
    ν₁ = ν₂ := by
  have hφ : Measurable fun t : ℝ ↦ Real.toNNReal (b * t) := by fun_prop
  have hψ : Measurable fun x : ℝ≥0 ↦ (x : ℝ) / b := by fun_prop
  have hinv : ∀ ν : Measure ℝ, (∀ᵐ t ∂ν, 0 < t) →
      (ν.map fun t ↦ Real.toNNReal (b * t)).map (fun x : ℝ≥0 ↦ (x : ℝ) / b) = ν := by
    intro ν hν
    rw [Measure.map_map hψ hφ]
    conv_rhs => rw [← Measure.map_id (μ := ν)]
    refine Measure.map_congr ?_
    filter_upwards [hν] with t ht
    simp [Real.coe_toNNReal _ (mul_pos hb ht).le, hb.ne']
  rw [← hinv ν₁ h₁, ← hinv ν₂ h₂, h]

/-- Integrability on `(0, ∞)` survives the weight `e^{-ct}` for `c ≥ 0`: the case `σ = 0` of
`TauCeti.integrable_exp_neg_mul_smul_of_le`. -/
private theorem integrableOn_exp_neg_mul_smul_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : ℝ → E} {c : ℝ} (hh : IntegrableOn h (Ioi 0)) (hc : 0 ≤ c) :
    IntegrableOn (fun t ↦ Real.exp (-c * t) • h t) (Ioi 0) :=
  integrable_exp_neg_mul_smul_of_le (σ := 0) (by simpa using hh.integrable)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ le_of_lt ht) hc

/-- **Lerch's theorem, scalar form.** A real function integrable on `(0, ∞)` whose integrals
against `e^{-nbt}` all vanish, for one `b > 0`, vanishes almost everywhere on `(0, ∞)`. The
Banach-space case reduces to this one through continuous linear functionals. -/
private theorem ae_eq_zero_of_integral_exp_neg_natCast_mul_eq_zero {w : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hw : IntegrableOn w (Ioi 0))
    (h : ∀ n : ℕ, ∫ t in Ioi 0, Real.exp (-(n * b) * t) * w t = 0) :
    w =ᵐ[volume.restrict (Ioi 0)] 0 := by
  set μ : Measure ℝ := volume.restrict (Ioi 0)
  set ν₁ := μ.withDensity fun t ↦ ENNReal.ofReal (w t)
  set ν₂ := μ.withDensity fun t ↦ ENNReal.ofReal ((-w) t)
  have : IsFiniteMeasure ν₁ := isFiniteMeasure_withDensity_ofReal hw.2
  have : IsFiniteMeasure ν₂ := isFiniteMeasure_withDensity_ofReal hw.neg.2
  have hpos : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hmap : ν₁.map (fun t ↦ Real.toNNReal (b * t)) = ν₂.map (fun t ↦ Real.toNNReal (b * t)) := by
    refine Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq fun n ↦ ?_
    have hnb : (0 : ℝ) ≤ n * b := by positivity
    have h₁ : IntegrableOn (fun t ↦ Real.exp (-(n * b) * t) * max (w t) 0) (Ioi 0) :=
      integrableOn_exp_neg_mul_smul_of_nonneg hw.pos_part hnb
    have h₂ : IntegrableOn (fun t ↦ Real.exp (-(n * b) * t) * max ((-w) t) 0) (Ioi 0) :=
      integrableOn_exp_neg_mul_smul_of_nonneg hw.neg.pos_part hnb
    rw [integral_exp_neg_natCast_mul_map_withDensity hb.le hw,
      integral_exp_neg_natCast_mul_map_withDensity hb.le hw.neg, ← sub_eq_zero,
      ← integral_sub h₁ h₂]
    simpa only [Pi.neg_apply, ← mul_sub, max_zero_sub_max_neg_zero_eq_self] using h n
  have hν := eq_of_map_toNNReal_mul_eq hb
    ((withDensity_absolutelyContinuous μ _).ae_le hpos)
    ((withDensity_absolutelyContinuous μ _).ae_le hpos) hmap
  rw [withDensity_eq_iff_of_sigmaFinite hw.aemeasurable.ennreal_ofReal
    hw.neg.aemeasurable.ennreal_ofReal] at hν
  filter_upwards [hν] with t ht
  have ht' := congrArg ENNReal.toReal ht
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at ht'
  rw [Pi.zero_apply, ← max_zero_sub_max_neg_zero_eq_self (w t), ht', Pi.neg_apply, sub_self]

/-- **Lerch's theorem in a real Banach space, at `σ = 0`.** A function integrable on `(0, ∞)`
whose integrals against `e^{-nbt}` all vanish, for one `b > 0`, vanishes almost everywhere on
`(0, ∞)`. -/
private theorem ae_eq_zero_of_integral_exp_neg_natCast_mul_smul_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {h : ℝ → E} {b : ℝ} (hb : 0 < b)
    (hh : IntegrableOn h (Ioi 0))
    (H : ∀ n : ℕ, ∫ t in Ioi 0, Real.exp (-(n * b) * t) • h t = 0) :
    h =ᵐ[volume.restrict (Ioi 0)] 0 := by
  obtain ⟨s, hs, hmem⟩ := hh.aestronglyMeasurable.isSeparable_ae_range
  refine ae_eq_zero_of_forall_dual_of_isSeparable ℝ hs (fun c ↦ ?_) hmem
  refine ae_eq_zero_of_integral_exp_neg_natCast_mul_eq_zero hb (c.integrable_comp hh) fun n ↦ ?_
  calc ∫ t in Ioi 0, Real.exp (-(n * b) * t) * c (h t)
      = ∫ t in Ioi 0, c (Real.exp (-(n * b) * t) • h t) := by simp only [map_smul, smul_eq_mul]
    _ = c (∫ t in Ioi 0, Real.exp (-(n * b) * t) • h t) := c.integral_comp_comm
      (integrableOn_exp_neg_mul_smul_of_nonneg hh (by positivity))
    _ = 0 := by rw [H n, map_zero]

/-! ### Lerch's theorem -/

/-- **Lerch's uniqueness theorem, with real weights.** Let `f` and `g` take values in a real
Banach space, with `e^{-σt} f(t)` and `e^{-σt} g(t)` integrable on `(0, ∞)`. If their integrals
against `e^{-st}` agree at every point `s = σ + nb` (`n ∈ ℕ`) of a progression with step `b > 0`,
then `f = g` almost everywhere on `(0, ∞)`.

This form covers real-valued `f` and `g`; for a complex Banach space it is
`TauCeti.ae_eq_of_integral_exp_mul_eq`. -/
theorem ae_eq_of_integral_exp_neg_mul_smul_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f g : ℝ → E} {σ b : ℝ} (hb : 0 < b)
    (hf : IntegrableOn (fun t ↦ Real.exp (-σ * t) • f t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-σ * t) • g t) (Ioi 0))
    (h : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), Real.exp (-(σ + n * b) * t) • f t =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(σ + n * b) * t) • g t) :
    f =ᵐ[volume.restrict (Ioi 0)] g := by
  have hpos : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ le_of_lt ht
  have hσ : ∀ n : ℕ, σ ≤ σ + n * b := fun n ↦ le_add_of_nonneg_right (by positivity)
  have hsmul : ∀ (n : ℕ) (u : ℝ → E) (t : ℝ),
      Real.exp (-(n * b) * t) • (Real.exp (-σ * t) • u t) = Real.exp (-(σ + n * b) * t) • u t := by
    intro n u t
    rw [smul_smul, ← Real.exp_add]
    ring_nf
  have hzero := ae_eq_zero_of_integral_exp_neg_natCast_mul_smul_eq_zero hb (hf.sub hg) fun n ↦ by
    simp only [Pi.sub_apply, smul_sub, hsmul]
    rw [integral_sub (integrable_exp_neg_mul_smul_of_le hf hpos (hσ n))
      (integrable_exp_neg_mul_smul_of_le hg hpos (hσ n)), h n, sub_self]
  filter_upwards [hzero] with t ht
  rw [Pi.sub_apply, ← smul_sub, Pi.zero_apply, smul_eq_zero] at ht
  exact sub_eq_zero.1 (ht.resolve_left (Real.exp_pos _).ne')

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Lerch's uniqueness theorem.** Let `f` and `g` take values in a complex Banach space, with
`e^{-σt} f(t)` and `e^{-σt} g(t)` integrable on `(0, ∞)`. If their Laplace integrals
`F(z) = ∫₀^∞ e^{-zt} f(t) dt` and `G(z)` agree at every point `σ + nb` (`n ∈ ℕ`) of a progression
with step `b > 0`, then `f = g` almost everywhere on `(0, ∞)`.

Completeness of the target is needed: in an incomplete space every Bochner integral is `0`, so
the hypothesis on the integrals would hold for any `f` and `g`. -/
theorem ae_eq_of_integral_exp_mul_eq [CompleteSpace E] {f g : ℝ → E} {σ b : ℝ} (hb : 0 < b)
    (hf : IntegrableOn (fun t ↦ Real.exp (-σ * t) • f t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-σ * t) • g t) (Ioi 0))
    (h : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), Complex.exp (-((σ + n * b : ℝ) * t)) • f t =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-((σ + n * b : ℝ) * t)) • g t) :
    f =ᵐ[volume.restrict (Ioi 0)] g := by
  have hcexp : ∀ (s t : ℝ) (v : E), Complex.exp (-(s * t : ℂ)) • v = Real.exp (-s * t) • v := by
    intro s t v
    rw [← Complex.coe_smul, Complex.ofReal_exp]
    push_cast
    ring_nf
  refine ae_eq_of_integral_exp_neg_mul_smul_eq hb hf hg fun n ↦ ?_
  simpa only [hcexp] using h n

/-- **Uniqueness of the Laplace integral.** Let `f` and `g` take values in a complex Banach space,
with `e^{-σt} f(t)` and `e^{-σt} g(t)` integrable on `(0, ∞)`. If their Laplace integrals agree at
every sufficiently large real point, then `f = g` almost everywhere on `(0, ∞)`. -/
theorem ae_eq_of_eventually_integral_exp_mul_eq [CompleteSpace E] {f g : ℝ → E} {σ : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-σ * t) • f t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-σ * t) • g t) (Ioi 0))
    (h : ∀ᶠ s : ℝ in atTop, ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) • f t =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) • g t) :
    f =ᵐ[volume.restrict (Ioi 0)] g := by
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 h
  have hpos : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ le_of_lt ht
  refine ae_eq_of_integral_exp_mul_eq one_pos
    (integrable_exp_neg_mul_smul_of_le hf hpos (le_max_left σ s₀))
    (integrable_exp_neg_mul_smul_of_le hg hpos (le_max_left σ s₀)) fun n ↦ hs₀ _ ?_
  have : (0 : ℝ) ≤ n * 1 := by positivity
  linarith [le_max_right σ s₀]

/-- **Uniqueness of the Laplace integral for continuous functions.** Let `f` and `g` be continuous
on `(0, ∞)` with values in a complex Banach space, with `e^{-σt} f(t)` and `e^{-σt} g(t)`
integrable on `(0, ∞)`. If their Laplace integrals agree at every sufficiently large real point,
then `f = g` on `(0, ∞)`. -/
theorem eqOn_of_eventually_integral_exp_mul_eq [CompleteSpace E] {f g : ℝ → E} {σ : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-σ * t) • f t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-σ * t) • g t) (Ioi 0))
    (hfc : ContinuousOn f (Ioi 0)) (hgc : ContinuousOn g (Ioi 0))
    (h : ∀ᶠ s : ℝ in atTop, ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) • f t =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) • g t) :
    EqOn f g (Ioi 0) :=
  Measure.eqOn_open_of_ae_eq (ae_eq_of_eventually_integral_exp_mul_eq hf hg h) isOpen_Ioi hfc hgc

/-! ### Uniqueness on a vertical line -/

open Complex in
open scoped FourierTransform Real in
/-- Two functions with the same absolutely convergent Laplace transform on one vertical line
over a null-measurable set of times `A` agree almost everywhere on `A`. -/
theorem HasLaplace.ae_eq_of_verticalLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f g : ℝ → E} {F : ℂ → E} {x : ℝ}
    {A : Set ℝ} (hA : NullMeasurableSet A)
    (hf : ∀ s : ℂ, s.re = x → HasLaplace f s (F s) (volume.restrict A))
    (hg : ∀ s : ℂ, s.re = x → HasLaplace g s (F s) (volume.restrict A)) :
    f =ᵐ[volume.restrict A] g := by
  have hi {k : ℝ → E}
      (hk : ∀ s : ℂ, s.re = x → HasLaplace k s (F s) (volume.restrict A)) :
      Integrable (A.indicator fun t : ℝ ↦ cexp (-(x : ℂ) * t) • k t) :=
    (integrable_indicator_iff₀ hA).2 (hk x (ofReal_re x)).integrableOn
  have hfourier {k : ℝ → E}
      (hk : ∀ s : ℂ, s.re = x → HasLaplace k s (F s) (volume.restrict A)) (ξ : ℝ) :
      𝓕 (A.indicator fun t : ℝ ↦ cexp (-(x : ℂ) * t) • k t) ξ = F (x + 2 * π * ξ * I) :=
    (hk _ (by simp)).fourier_indicator_eq hA
  have h := (hi hf).ae_eq_of_fourier_eq (hi hg)
    (funext fun ξ ↦ (hfourier hf ξ).trans (hfourier hg ξ).symm)
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem₀ hA] with t ht htA
  simpa only [indicator_of_mem htA, smul_right_inj (exp_ne_zero _)] using ht

end TauCeti
