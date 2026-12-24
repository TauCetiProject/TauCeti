/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import Mathlib.Probability.Moments.Variance

import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.PointProcess.Poisson.Mecke

/-!
# The covariance of integrals against a Poisson random measure

Let `N` be a Poisson random measure with intensity `Λ` on a measurable space `X`. For real
functions `f` and `g` which are both integrable and square integrable against `Λ`, the integral
`∫ f dN` is square integrable and

`Cov (∫ f dN, ∫ g dN) = ∫ f g dΛ`,

so in particular `Var (∫ f dN) = ∫ f² dΛ`. No σ-finiteness of `Λ` is needed.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_lintegral_mul_lintegral`: for σ-finite
  `Λ` and measurable `p, q ≥ 0`, `𝔼[∫ p dN · ∫ q dN] = ∫ p q dΛ + ∫ p dΛ · ∫ q dΛ` in `ℝ≥0∞`.
* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_lintegral_mul_lintegral_of_ne_top`: the
  same identity for any `Λ`, when `∫ p dΛ` and `∫ q dΛ` are finite.
* `TauCeti.Probability.IsPoissonRandomMeasure.memLp_two_integral`: `∫ f dN` is square
  integrable.
* `TauCeti.Probability.IsPoissonRandomMeasure.integral_integral_mul_integral`: the mixed second
  moment `𝔼[∫ f dN · ∫ g dN] = ∫ f g dΛ + ∫ f dΛ · ∫ g dΛ`.
* `TauCeti.Probability.IsPoissonRandomMeasure.covariance_integral`: the covariance formula.
* `TauCeti.Probability.IsPoissonRandomMeasure.variance_integral`: the variance formula.

## Implementation notes

The mixed second moment of nonnegative functions is the Mecke equation
`TauCeti.Probability.IsPoissonRandomMeasure.lintegral_mecke` applied to
`(x, μ) ↦ p x ∫ q dμ`: adding the point `x` to `N` adds `q x` to `∫ q dN`. The Mecke equation
needs a σ-finite intensity, and `Λ` restricted to the set where `p + q` does not vanish is
σ-finite when `∫ p dΛ` and `∫ q dΛ` are finite
(`TauCeti.sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top`). Signed functions are split into
positive and negative parts, and functions which are only almost everywhere strongly measurable
are replaced by measurable versions: functions equal `Λ`-almost everywhere have almost surely
equal integrals against `N`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 4.1 (the Mecke equation) and Lemma 12.2 (the covariance).
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

section Lintegral

variable {p q : X → ℝ≥0∞}

/-- The mean of `∫ q dN` is `∫ q dΛ`, in `ℝ≥0∞`. -/
private theorem IsPoissonRandomMeasure.lintegral_lintegral (h : IsPoissonRandomMeasure P N Λ)
    (hq : Measurable q) : ∫⁻ ω, ∫⁻ x, q x ∂N ω ∂P = ∫⁻ x, q x ∂Λ := by
  rw [← h.intensity_eq, Measure.lintegral_intensity h.measurable.aemeasurable hq.aemeasurable]

/-- **The mixed second moment** of integrals of nonnegative functions against a Poisson random
measure with σ-finite intensity: `𝔼[∫ p dN · ∫ q dN] = ∫ p q dΛ + ∫ p dΛ · ∫ q dΛ`, an identity
in `ℝ≥0∞`. -/
theorem IsPoissonRandomMeasure.lintegral_lintegral_mul_lintegral [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) (hp : Measurable p) (hq : Measurable q) :
    ∫⁻ ω, (∫⁻ x, p x ∂N ω) * ∫⁻ x, q x ∂N ω ∂P =
      ∫⁻ x, p x * q x ∂Λ + (∫⁻ x, p x ∂Λ) * ∫⁻ x, q x ∂Λ := by
  have := h.isProbabilityMeasure
  have hQ : Measurable fun μ : Measure X ↦ ∫⁻ y, q y ∂μ := Measure.measurable_lintegral hq
  have hNq : Measurable fun ω ↦ ∫⁻ y, q y ∂N ω := hQ.comp h.measurable
  have hmecke := h.lintegral_mecke (f := fun x μ ↦ p x * ∫⁻ y, q y ∂μ)
    ((hp.comp measurable_fst).mul (hQ.comp measurable_snd))
  simp only [lintegral_mul_const _ hp] at hmecke
  -- Adding the point `x` to `N` adds `q x` to `∫ q dN`.
  have hadd (x : X) :
      ∫⁻ ω, p x * ∫⁻ y, q y ∂(N ω + Measure.dirac x) ∂P = p x * (∫⁻ y, q y ∂Λ + q x) := by
    simp_rw [lintegral_add_measure, lintegral_dirac' x hq]
    rw [lintegral_const_mul _ (hNq.add_const _),
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      h.lintegral_lintegral hq]
  rw [hmecke]
  simp_rw [hadd, mul_add]
  rw [lintegral_add_left (hp.mul_const _), lintegral_mul_const _ hp, add_comm]

/-- **The mixed second moment** of integrals of nonnegative functions against a Poisson random
measure: `𝔼[∫ p dN · ∫ q dN] = ∫ p q dΛ + ∫ p dΛ · ∫ q dΛ` in `ℝ≥0∞` when `∫ p dΛ` and `∫ q dΛ`
are finite. No σ-finiteness of `Λ` is needed. -/
theorem IsPoissonRandomMeasure.lintegral_lintegral_mul_lintegral_of_ne_top
    (h : IsPoissonRandomMeasure P N Λ) (hp : Measurable p) (hq : Measurable q)
    (hpfin : ∫⁻ x, p x ∂Λ ≠ ∞) (hqfin : ∫⁻ x, q x ∂Λ ≠ ∞) :
    ∫⁻ ω, (∫⁻ x, p x ∂N ω) * ∫⁻ x, q x ∂N ω ∂P =
      ∫⁻ x, p x * q x ∂Λ + (∫⁻ x, p x ∂Λ) * ∫⁻ x, q x ∂Λ := by
  have hpq : Measurable fun x ↦ p x + q x := hp.add hq
  have : SigmaFinite (Λ.restrict {x | 0 < p x + q x}) :=
    sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top hpq.aemeasurable one_pos (by
      simp_rw [ENNReal.rpow_one]
      rw [lintegral_add_left hp]
      exact ENNReal.add_ne_top.mpr ⟨hpfin, hqfin⟩)
  have hpS : support p ⊆ {x | 0 < p x + q x} := fun x hx ↦
    (pos_iff_ne_zero.mpr hx).trans_le le_self_add
  have hqS : support q ⊆ {x | 0 < p x + q x} := fun x hx ↦
    (pos_iff_ne_zero.mpr hx).trans_le le_add_self
  have hpqS : support (fun x ↦ p x * q x) ⊆ {x | 0 < p x + q x} := fun x hx ↦
    hpS (left_ne_zero_of_mul hx)
  have hS : MeasurableSet {x | 0 < p x + q x} := measurableSet_lt measurable_const hpq
  have h' := (h.restrict hS).lintegral_lintegral_mul_lintegral hp hq
  simpa only [setLIntegral_eq_of_support_subset hpS, setLIntegral_eq_of_support_subset hqS,
    setLIntegral_eq_of_support_subset hpqS] using h'

end Lintegral

section Real

variable {f g : X → ℝ}

/-- Functions equal `Λ`-almost everywhere have almost surely equal integrals against `N`. -/
private theorem IsPoissonRandomMeasure.ae_integral_eq_of_ae_eq
    (h : IsPoissonRandomMeasure P N Λ) (hfg : f =ᵐ[Λ] g) :
    (fun ω ↦ ∫ x, f x ∂N ω) =ᵐ[P] fun ω ↦ ∫ x, g x ∂N ω := by
  rw [← h.intensity_eq, Measure.intensity_def] at hfg
  filter_upwards [Measure.ae_ae_of_ae_bind h.measurable.aemeasurable hfg] with ω hω
  exact integral_congr_ae hω

/-- For `f` integrable against `Λ`, `∫ f⁺ dN` is almost surely finite. -/
private theorem IsPoissonRandomMeasure.ae_lintegral_ofReal_lt_top
    (h : IsPoissonRandomMeasure P N Λ) (hf : Measurable f) (hf₁ : Integrable f Λ) :
    ∀ᵐ ω ∂P, ∫⁻ x, ENNReal.ofReal (f x) ∂N ω < ∞ :=
  MeasureTheory.ae_lt_top ((Measure.measurable_lintegral hf.ennreal_ofReal).comp h.measurable)
    (by rw [h.lintegral_lintegral hf.ennreal_ofReal]; exact hf₁.lintegral_lt_top.ne)

/-- The Bochner integral of a nonnegative measurable `f` is the real value of its lower Lebesgue
integral. -/
private theorem integral_eq_toReal_lintegral (hf : Measurable f) (hf0 : 0 ≤ f) (μ : Measure X) :
    ∫ x, f x ∂μ = (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal :=
  integral_eq_lintegral_of_nonneg_ae (.of_forall hf0) hf.aestronglyMeasurable

/-- For nonnegative square integrable `f` and `g`, `∫⁻ f g dΛ` is the integral of `f g`. -/
private theorem lintegral_ofReal_mul_ofReal (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hf₂ : MemLp f 2 Λ)
    (hg₂ : MemLp g 2 Λ) :
    ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂Λ = ENNReal.ofReal (∫ x, f x * g x ∂Λ) := by
  simp_rw [← ENNReal.ofReal_mul (hf0 _)]
  exact (ofReal_integral_eq_lintegral_ofReal (hf₂.integrable_mul hg₂)
    (.of_forall fun x ↦ mul_nonneg (hf0 x) (hg0 x))).symm

/-- The mixed second moment for nonnegative measurable integrands, together with the square
integrability of `∫ f dN`. -/
private theorem IsPoissonRandomMeasure.memLp_two_integral_and_integral_mul_of_nonneg
    (h : IsPoissonRandomMeasure P N Λ) (hf : Measurable f) (hf0 : 0 ≤ f)
    (hf₁ : Integrable f Λ) (hf₂ : MemLp f 2 Λ) (hg : Measurable g) (hg0 : 0 ≤ g)
    (hg₁ : Integrable g Λ) (hg₂ : MemLp g 2 Λ) :
    MemLp (fun ω ↦ ∫ x, f x ∂N ω) 2 P ∧
      ∫ ω, (∫ x, f x ∂N ω) * ∫ x, g x ∂N ω ∂P =
        ∫ x, f x * g x ∂Λ + (∫ x, f x ∂Λ) * ∫ x, g x ∂Λ := by
  set A : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂N ω
  set B : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (g x) ∂N ω
  have hA : Measurable A := (Measure.measurable_lintegral hf.ennreal_ofReal).comp h.measurable
  have hB : Measurable B := (Measure.measurable_lintegral hg.ennreal_ofReal).comp h.measurable
  have hFA : (fun ω ↦ ∫ x, f x ∂N ω) = fun ω ↦ (A ω).toReal :=
    funext fun ω ↦ integral_eq_toReal_lintegral hf hf0 (N ω)
  have hFG : (fun ω ↦ (∫ x, f x ∂N ω) * ∫ x, g x ∂N ω) = fun ω ↦ (A ω * B ω).toReal :=
    funext fun ω ↦ by
      rw [integral_eq_toReal_lintegral hf hf0 (N ω), integral_eq_toReal_lintegral hg hg0 (N ω),
        ENNReal.toReal_mul]
  have hfΛ := hf₁.lintegral_lt_top.ne
  have hgΛ := hg₁.lintegral_lt_top.ne
  have hAA : ∫⁻ ω, A ω * A ω ∂P = ENNReal.ofReal (∫ x, f x * f x ∂Λ) +
      (∫⁻ x, ENNReal.ofReal (f x) ∂Λ) * ∫⁻ x, ENNReal.ofReal (f x) ∂Λ := by
    rw [← lintegral_ofReal_mul_ofReal hf0 hf0 hf₂ hf₂]
    exact h.lintegral_lintegral_mul_lintegral_of_ne_top hf.ennreal_ofReal hf.ennreal_ofReal
      hfΛ hfΛ
  have hAB : ∫⁻ ω, A ω * B ω ∂P = ENNReal.ofReal (∫ x, f x * g x ∂Λ) +
      (∫⁻ x, ENNReal.ofReal (f x) ∂Λ) * ∫⁻ x, ENNReal.ofReal (g x) ∂Λ := by
    rw [← lintegral_ofReal_mul_ofReal hf0 hg0 hf₂ hg₂]
    exact h.lintegral_lintegral_mul_lintegral_of_ne_top hf.ennreal_ofReal hg.ennreal_ofReal
      hfΛ hgΛ
  refine ⟨?_, ?_⟩
  · rw [hFA, memLp_two_iff_integrable_sq hA.ennreal_toReal.aestronglyMeasurable]
    have hint : Integrable (fun ω ↦ (A ω * A ω).toReal) P :=
      integrable_toReal_of_lintegral_ne_top (hA.mul hA).aemeasurable
        (by
          show ∫⁻ ω, A ω * A ω ∂P ≠ ∞
          rw [hAA]
          exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top hfΛ hfΛ⟩)
    simpa only [ENNReal.toReal_mul, sq] using hint
  · have hAfin := h.ae_lintegral_ofReal_lt_top hf hf₁
    have hBfin := h.ae_lintegral_ofReal_lt_top hg hg₁
    rw [hFG, integral_toReal (f := fun ω ↦ A ω * B ω) (hA.mul hB).aemeasurable
      (by filter_upwards [hAfin, hBfin] with ω hAω hBω using ENNReal.mul_lt_top hAω hBω),
      hAB, ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hfΛ hgΛ),
      ENNReal.toReal_mul, ← ofReal_integral_eq_lintegral_ofReal hf₁ (.of_forall hf0),
      ← ofReal_integral_eq_lintegral_ofReal hg₁ (.of_forall hg0),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ mul_nonneg (hf0 x) (hg0 x)),
      ENNReal.toReal_ofReal (integral_nonneg hf0), ENNReal.toReal_ofReal (integral_nonneg hg0)]

/-- For `f` integrable against `Λ`, almost surely `∫ f dN = ∫ f⁺ dN - ∫ f⁻ dN`. -/
private theorem IsPoissonRandomMeasure.ae_integral_eq_sub (h : IsPoissonRandomMeasure P N Λ)
    (hf : Measurable f) (hf₁ : Integrable f Λ) :
    (fun ω ↦ ∫ x, f x ∂N ω) =ᵐ[P]
      fun ω ↦ ∫ x, max (f x) 0 ∂N ω - ∫ x, max (-f x) 0 ∂N ω := by
  have hpos : Measurable fun x ↦ max (f x) 0 := hf.max measurable_const
  have hneg : Measurable fun x ↦ max (-f x) 0 := hf.neg.max measurable_const
  filter_upwards [h.ae_lintegral_ofReal_lt_top hpos hf₁.pos_part,
    h.ae_lintegral_ofReal_lt_top hneg hf₁.neg_part] with ω hpω hnω
  have hint {u : X → ℝ} (hu : Measurable u) (hu0 : ∀ x, 0 ≤ u x)
      (hlt : ∫⁻ x, ENNReal.ofReal (u x) ∂N ω < ∞) : Integrable u (N ω) :=
    ⟨hu.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hu0)).mpr hlt⟩
  rw [← integral_sub (hint hpos (fun _ ↦ le_max_right _ _) hpω)
    (hint hneg (fun _ ↦ le_max_right _ _) hnω)]
  simp only [max_zero_sub_max_neg_zero_eq_self]

/-- Expanding the integral of a product of two differences of square integrable functions. -/
private theorem integral_sub_mul_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u₁ u₂ v₁ v₂ : α → ℝ} (hu₁ : MemLp u₁ 2 μ) (hu₂ : MemLp u₂ 2 μ) (hv₁ : MemLp v₁ 2 μ)
    (hv₂ : MemLp v₂ 2 μ) :
    ∫ a, (u₁ a - u₂ a) * (v₁ a - v₂ a) ∂μ =
      ∫ a, u₁ a * v₁ a ∂μ - ∫ a, u₁ a * v₂ a ∂μ - ∫ a, u₂ a * v₁ a ∂μ +
        ∫ a, u₂ a * v₂ a ∂μ := by
  have h₁₁ := hu₁.integrable_mul hv₁
  have h₁₂ := hu₁.integrable_mul hv₂
  have h₂₁ := hu₂.integrable_mul hv₁
  have h₂₂ := hu₂.integrable_mul hv₂
  have hexp : (fun a ↦ (u₁ a - u₂ a) * (v₁ a - v₂ a)) =
      fun a ↦ (u₁ a * v₁ a - u₁ a * v₂ a) - (u₂ a * v₁ a - u₂ a * v₂ a) := by
    ext a
    ring
  rw [hexp, integral_sub (f := fun a ↦ u₁ a * v₁ a - u₁ a * v₂ a)
    (g := fun a ↦ u₂ a * v₁ a - u₂ a * v₂ a) (h₁₁.sub h₁₂) (h₂₁.sub h₂₂),
    integral_sub (f := fun a ↦ u₁ a * v₁ a) (g := fun a ↦ u₁ a * v₂ a) h₁₁ h₁₂,
    integral_sub (f := fun a ↦ u₂ a * v₁ a) (g := fun a ↦ u₂ a * v₂ a) h₂₁ h₂₂]
  ring

/-- The square integrability of `∫ f dN` and the mixed second moment, for measurable integrands. -/
private theorem IsPoissonRandomMeasure.memLp_two_integral_and_integral_mul_of_measurable
    (h : IsPoissonRandomMeasure P N Λ) (hf : Measurable f) (hf₁ : Integrable f Λ)
    (hf₂ : MemLp f 2 Λ) (hg : Measurable g) (hg₁ : Integrable g Λ) (hg₂ : MemLp g 2 Λ) :
    MemLp (fun ω ↦ ∫ x, f x ∂N ω) 2 P ∧
      ∫ ω, (∫ x, f x ∂N ω) * ∫ x, g x ∂N ω ∂P =
        ∫ x, f x * g x ∂Λ + (∫ x, f x ∂Λ) * ∫ x, g x ∂Λ := by
  have hpos {u : X → ℝ} (hu : Measurable u) : Measurable fun x ↦ max (u x) 0 :=
    hu.max measurable_const
  have hneg {u : X → ℝ} (hu : Measurable u) : Measurable fun x ↦ max (-u x) 0 :=
    hu.neg.max measurable_const
  have h0 (u : X → ℝ) : 0 ≤ fun x ↦ max (u x) 0 := fun _ ↦ le_max_right _ _
  have h0' (u : X → ℝ) : 0 ≤ fun x ↦ max (-u x) 0 := fun _ ↦ le_max_right _ _
  -- The four products of positive and negative parts.
  have hpp := h.memLp_two_integral_and_integral_mul_of_nonneg (hpos hf) (h0 f) hf₁.pos_part
    hf₂.pos_part (hpos hg) (h0 g) hg₁.pos_part hg₂.pos_part
  have hpn := h.memLp_two_integral_and_integral_mul_of_nonneg (hpos hf) (h0 f) hf₁.pos_part
    hf₂.pos_part (hneg hg) (h0' g) hg₁.neg_part hg₂.neg_part
  have hnp := h.memLp_two_integral_and_integral_mul_of_nonneg (hneg hf) (h0' f) hf₁.neg_part
    hf₂.neg_part (hpos hg) (h0 g) hg₁.pos_part hg₂.pos_part
  have hnn := h.memLp_two_integral_and_integral_mul_of_nonneg (hneg hf) (h0' f) hf₁.neg_part
    hf₂.neg_part (hneg hg) (h0' g) hg₁.neg_part hg₂.neg_part
  have hGp := (h.memLp_two_integral_and_integral_mul_of_nonneg (hpos hg) (h0 g) hg₁.pos_part
    hg₂.pos_part (hpos hg) (h0 g) hg₁.pos_part hg₂.pos_part).1
  have hGn := (h.memLp_two_integral_and_integral_mul_of_nonneg (hneg hg) (h0' g) hg₁.neg_part
    hg₂.neg_part (hneg hg) (h0' g) hg₁.neg_part hg₂.neg_part).1
  have hF := h.ae_integral_eq_sub hf hf₁
  have hG := h.ae_integral_eq_sub hg hg₁
  refine ⟨(hpp.1.sub hnp.1).ae_eq hF.symm, ?_⟩
  have hFG : ∫ ω, (∫ x, f x ∂N ω) * ∫ x, g x ∂N ω ∂P =
      ∫ ω, (∫ x, max (f x) 0 ∂N ω - ∫ x, max (-f x) 0 ∂N ω) *
        (∫ x, max (g x) 0 ∂N ω - ∫ x, max (-g x) 0 ∂N ω) ∂P :=
    integral_congr_ae (hF.mul hG)
  have hfg : ∫ x, f x * g x ∂Λ = ∫ x, (max (f x) 0 - max (-f x) 0) *
      (max (g x) 0 - max (-g x) 0) ∂Λ := by
    simp only [max_zero_sub_max_neg_zero_eq_self]
  have hfΛ : ∫ x, f x ∂Λ = ∫ x, max (f x) 0 ∂Λ - ∫ x, max (-f x) 0 ∂Λ := by
    rw [← integral_sub hf₁.pos_part hf₁.neg_part]
    simp only [max_zero_sub_max_neg_zero_eq_self]
  have hgΛ : ∫ x, g x ∂Λ = ∫ x, max (g x) 0 ∂Λ - ∫ x, max (-g x) 0 ∂Λ := by
    rw [← integral_sub hg₁.pos_part hg₁.neg_part]
    simp only [max_zero_sub_max_neg_zero_eq_self]
  rw [hFG, integral_sub_mul_sub hpp.1 hnp.1 hGp hGn, hpp.2, hpn.2,
    hnp.2, hnn.2, hfg, integral_sub_mul_sub hf₂.pos_part hf₂.neg_part hg₂.pos_part
    hg₂.neg_part, hfΛ, hgΛ]
  ring

/-- For `f` integrable and square integrable against the intensity `Λ` of a Poisson random
measure `N`, the integral `∫ f dN` is square integrable. No σ-finiteness of `Λ` is needed. -/
theorem IsPoissonRandomMeasure.memLp_two_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf₁ : Integrable f Λ) (hf₂ : MemLp f 2 Λ) : MemLp (fun ω ↦ ∫ x, f x ∂N ω) 2 P := by
  have hff' := hf₁.1.ae_eq_mk
  have hm := hf₁.1.stronglyMeasurable_mk.measurable
  exact ((h.memLp_two_integral_and_integral_mul_of_measurable hm (hf₁.congr hff')
    (hf₂.ae_eq hff') hm (hf₁.congr hff') (hf₂.ae_eq hff')).1).ae_eq
    (h.ae_integral_eq_of_ae_eq hff').symm

/-- **The mixed second moment** of integrals against a Poisson random measure: for `f` and `g`
integrable and square integrable against the intensity `Λ`,
`𝔼[∫ f dN · ∫ g dN] = ∫ f g dΛ + ∫ f dΛ · ∫ g dΛ`. No σ-finiteness of `Λ` is needed. -/
theorem IsPoissonRandomMeasure.integral_integral_mul_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf₁ : Integrable f Λ) (hf₂ : MemLp f 2 Λ) (hg₁ : Integrable g Λ) (hg₂ : MemLp g 2 Λ) :
    ∫ ω, (∫ x, f x ∂N ω) * ∫ x, g x ∂N ω ∂P =
      ∫ x, f x * g x ∂Λ + (∫ x, f x ∂Λ) * ∫ x, g x ∂Λ := by
  have hff' := hf₁.1.ae_eq_mk
  have hgg' := hg₁.1.ae_eq_mk
  set f' := hf₁.1.mk f
  set g' := hg₁.1.mk g
  have hN : ∫ ω, (∫ x, f x ∂N ω) * ∫ x, g x ∂N ω ∂P =
      ∫ ω, (∫ x, f' x ∂N ω) * ∫ x, g' x ∂N ω ∂P :=
    integral_congr_ae ((h.ae_integral_eq_of_ae_eq hff').mul (h.ae_integral_eq_of_ae_eq hgg'))
  have hΛ : ∫ x, f x * g x ∂Λ = ∫ x, f' x * g' x ∂Λ := integral_congr_ae (hff'.mul hgg')
  rw [hN, hΛ, integral_congr_ae hff', integral_congr_ae hgg']
  exact (h.memLp_two_integral_and_integral_mul_of_measurable
    hf₁.1.stronglyMeasurable_mk.measurable (hf₁.congr hff') (hf₂.ae_eq hff')
    hg₁.1.stronglyMeasurable_mk.measurable (hg₁.congr hgg') (hg₂.ae_eq hgg')).2

/-- **The covariance of Poisson integrals**: for `f` and `g` integrable and square integrable
against the intensity `Λ` of a Poisson random measure `N`,
`Cov (∫ f dN, ∫ g dN) = ∫ f g dΛ`. No σ-finiteness of `Λ` is needed. -/
theorem IsPoissonRandomMeasure.covariance_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf₁ : Integrable f Λ) (hf₂ : MemLp f 2 Λ) (hg₁ : Integrable g Λ) (hg₂ : MemLp g 2 Λ) :
    cov[fun ω ↦ ∫ x, f x ∂N ω, fun ω ↦ ∫ x, g x ∂N ω; P] = ∫ x, f x * g x ∂Λ := by
  have := h.isProbabilityMeasure
  rw [covariance_eq_sub (h.memLp_two_integral hf₁ hf₂) (h.memLp_two_integral hg₁ hg₂)]
  simp only [Pi.mul_apply]
  rw [h.integral_integral_mul_integral hf₁ hf₂ hg₁ hg₂, h.integral_integral hf₁,
    h.integral_integral hg₁]
  ring

/-- **The variance of a Poisson integral**: for `f` integrable and square integrable against the
intensity `Λ` of a Poisson random measure `N`, `Var (∫ f dN) = ∫ f² dΛ`. No σ-finiteness of `Λ`
is needed. -/
theorem IsPoissonRandomMeasure.variance_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf₁ : Integrable f Λ) (hf₂ : MemLp f 2 Λ) :
    Var[fun ω ↦ ∫ x, f x ∂N ω; P] = ∫ x, f x ^ 2 ∂Λ := by
  rw [← covariance_self (h.memLp_two_integral hf₁ hf₂).aestronglyMeasurable.aemeasurable,
    h.covariance_integral hf₁ hf₂ hf₁ hf₂]
  simp only [sq]

end Real

end TauCeti.Probability
