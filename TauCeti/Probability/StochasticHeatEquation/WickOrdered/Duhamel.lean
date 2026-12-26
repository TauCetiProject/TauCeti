/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.StochasticHeatEquation.WickOrdered.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Duhamel integrands of a convolution kernel

Let `p t x` be a kernel on `(0, ∞) × X`, such as a heat kernel, and let `f` be a function of
`(y, s) ∈ X × ℝ`. The mild form of `∂ₜ u = A u + β u ξ`, where `p` is the kernel of `exp(tA)`,
integrates over the past `0 < s < t` the function `p (t - s) (x - y) u(y, s)`. For space-time noise
this is a function of `(s, y)`, the *Duhamel integrand*; for noise that does not depend on time it
is first integrated over `s`, which gives a function of `y`, the *Duhamel integral*.

Both are integrands of Wick-ordered mild solutions in the sense of `TauCeti.IsWickIntegrand` as soon
as the masses `∫ |p t x| dx` are bounded for `t ∈ (0, T]`. The reason is Tonelli's theorem: for an
integrable random field `u` and almost every `(x, t)`, the function `p (t - s) (x - y) u(y, s)` is
integrable in `(s, y, ω)`. The free part of the equation is the flow `∫ p t (x - y) dς(y)` of the
initial measure `ς`. We show that it solves the equation without noise, under a bound on the `L²`
norms of the products `p (t - s) (x - ·) p s (· - w)`.

## Main definitions

* `TauCeti.WickOrdered.duhamelIntegrand p f (x, t) (s, y)`: the function
  `1_{0 < s < t} p (t - s) (x - y) f (y, s)`.
* `TauCeti.WickOrdered.duhamelIntegral p f (x, t) y`: its integral over `s`.
* `TauCeti.WickOrdered.kernelFlow p ς (x, t)`: the flow `∫ p t (x - y) dς(y)` of a measure `ς`.

## Main results

* `TauCeti.WickOrdered.ae_integrable_duhamelIntegrand`: Duhamel integrands of integrable random
  fields are integrable.
* `TauCeti.WickOrdered.isWickIntegrand_duhamelIntegrand` and
  `TauCeti.WickOrdered.isWickIntegrand_duhamelIntegral`: the structural properties used by the
  general theory.
* `TauCeti.WickOrdered.integrable_kernelFlow`: the flow of a finite measure is integrable.
* `TauCeti.WickOrdered.memLp_two_duhamelIntegrand_kernelFlow` and
  `TauCeti.WickOrdered.memLp_two_duhamelIntegral_kernelFlow`: the integrands of the flow are square
  integrable.

## References

* J. Quastel, A. Ramírez, B. Virág, *KPZ fluctuations in the planar stochastic heat equation*,
  Duke Math. J. 174 (2025), arXiv:2210.13607, Definitions 1 and 34.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.WickOrdered

variable {X Ω : Type*} {p : ℝ → X → ℝ}

section Defs

variable [Sub X]

/-- The Duhamel integrand `1_{0 < s < t} p (t - s) (x - y) f (y, s)` of a function `f` on
`X × ℝ` at the point `z = (x, t)`, as a function of `(s, y)`, time first. -/
noncomputable def duhamelIntegrand (p : ℝ → X → ℝ) (f : X × ℝ → ℝ) (z : X × ℝ) (q : ℝ × X) : ℝ :=
  (Ioo 0 z.2).indicator (fun s ↦ p (z.2 - s) (z.1 - q.2) * f (q.2, s)) q.1

/-- The Duhamel integral `∫₀ᵗ p (t - s) (x - y) f (y, s) ds` of a function `f` on `X × ℝ` at the
point `z = (x, t)`, as a function of `y`. -/
noncomputable def duhamelIntegral (p : ℝ → X → ℝ) (f : X × ℝ → ℝ) (z : X × ℝ) (y : X) : ℝ :=
  ∫ s in Ioo 0 z.2, p (z.2 - s) (z.1 - y) * f (y, s)

/-- The flow `∫ p t (x - y) dς(y)` of a measure `ς` under the kernel `p`, at the point `(x, t)`. -/
noncomputable def kernelFlow [MeasurableSpace X] (p : ℝ → X → ℝ) (ς : Measure X) (z : X × ℝ) : ℝ :=
  ∫ y, p z.2 (z.1 - y) ∂ς

theorem duhamelIntegrand_def (p : ℝ → X → ℝ) (f : X × ℝ → ℝ) (z : X × ℝ) (q : ℝ × X) :
    duhamelIntegrand p f z q =
      (Ioo 0 z.2).indicator (fun s ↦ p (z.2 - s) (z.1 - q.2) * f (q.2, s)) q.1 :=
  (rfl)

theorem duhamelIntegral_def (p : ℝ → X → ℝ) (f : X × ℝ → ℝ) (z : X × ℝ) (y : X) :
    duhamelIntegral p f z y = ∫ s in Ioo 0 z.2, p (z.2 - s) (z.1 - y) * f (y, s) :=
  (rfl)

theorem kernelFlow_def [MeasurableSpace X] (p : ℝ → X → ℝ) (ς : Measure X) (z : X × ℝ) :
    kernelFlow p ς z = ∫ y, p z.2 (z.1 - y) ∂ς :=
  (rfl)

/-- The flow of the unit mass at `y` is the kernel started from `y`. -/
@[simp]
theorem kernelFlow_dirac [MeasurableSpace X] [MeasurableSingletonClass X] (p : ℝ → X → ℝ)
    (y : X) (z : X × ℝ) :
    kernelFlow p (.dirac y) z = p z.2 (z.1 - y) := by
  rw [kernelFlow_def, integral_dirac]

/-- The flow of a sum of measures is the sum of the flows. -/
theorem kernelFlow_add_measure [MeasurableSpace X] {ς ς' : Measure X}
    (h : ∀ z : X × ℝ, Integrable (fun y ↦ p z.2 (z.1 - y)) ς)
    (h' : ∀ z : X × ℝ, Integrable (fun y ↦ p z.2 (z.1 - y)) ς') :
    kernelFlow p (ς + ς') = fun z ↦ kernelFlow p ς z + kernelFlow p ς' z :=
  funext fun z ↦ integral_add_measure (h z) (h' z)

/-- The flow of a multiple of a measure is the multiple of the flow. -/
theorem kernelFlow_smul_measure [MeasurableSpace X] (p : ℝ → X → ℝ) (c : ℝ≥0) (ς : Measure X) :
    kernelFlow p (c • ς) = fun z ↦ c * kernelFlow p ς z :=
  funext fun _ ↦ integral_smul_nnreal_measure _ c

/-- The Duhamel integral is the integral over time of the Duhamel integrand. -/
theorem duhamelIntegral_eq_integral_duhamelIntegrand (p : ℝ → X → ℝ) (f : X × ℝ → ℝ) (z : X × ℝ)
    (y : X) : duhamelIntegral p f z y = ∫ s, duhamelIntegrand p f z (s, y) := by
  simp_rw [duhamelIntegrand_def]
  rw [integral_indicator measurableSet_Ioo, duhamelIntegral_def]

theorem duhamelIntegrand_const_mul (p : ℝ → X → ℝ) (c : ℝ) (f : X × ℝ → ℝ) (z : X × ℝ)
    (q : ℝ × X) :
    duhamelIntegrand p (fun z' ↦ c * f z') z q = c * duhamelIntegrand p f z q := by
  by_cases h : q.1 ∈ Ioo 0 z.2 <;> simp [duhamelIntegrand_def, h, mul_left_comm]

theorem duhamelIntegral_const_mul (p : ℝ → X → ℝ) (c : ℝ) (f : X × ℝ → ℝ) (z : X × ℝ) (y : X) :
    duhamelIntegral p (fun z' ↦ c * f z') z y = c * duhamelIntegral p f z y := by
  simp only [duhamelIntegral_eq_integral_duhamelIntegrand, duhamelIntegrand_const_mul,
    integral_const_mul]

theorem duhamelIntegrand_add (p : ℝ → X → ℝ) (f g : X × ℝ → ℝ) (z : X × ℝ) (q : ℝ × X) :
    duhamelIntegrand p (fun z' ↦ f z' + g z') z q =
      duhamelIntegrand p f z q + duhamelIntegrand p g z q := by
  by_cases h : q.1 ∈ Ioo 0 z.2 <;> simp [duhamelIntegrand_def, h, mul_add]

end Defs

variable [AddGroup X] [MeasurableSpace X] [MeasurableSub₂ X] {ρ : Measure X} {T : ℝ}

section Measurable

variable [MeasurableSpace Ω] {u : X × ℝ → Ω → ℝ}

/-- The Duhamel integrand of a jointly measurable random field is jointly measurable in the point,
the integration variables and the randomness. -/
theorem measurable_duhamelIntegrand (hp : Measurable (Function.uncurry p))
    (hu : Measurable (Function.uncurry u)) :
    Measurable fun a : (X × ℝ) × (ℝ × X) × Ω ↦ duhamelIntegrand p (u · a.2.2) a.1 a.2.1 := by
  have hs : MeasurableSet {a : (X × ℝ) × (ℝ × X) × Ω | a.2.1.1 ∈ Ioo 0 a.1.2} :=
    (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))
  have h1 : Measurable fun a : (X × ℝ) × (ℝ × X) × Ω ↦ p (a.1.2 - a.2.1.1) (a.1.1 - a.2.1.2) :=
    hp.comp (f := fun a : (X × ℝ) × (ℝ × X) × Ω ↦ (a.1.2 - a.2.1.1, a.1.1 - a.2.1.2))
      (by fun_prop)
  have h2 : Measurable fun a : (X × ℝ) × (ℝ × X) × Ω ↦ u (a.2.1.2, a.2.1.1) a.2.2 :=
    hu.comp (f := fun a : (X × ℝ) × (ℝ × X) × Ω ↦ ((a.2.1.2, a.2.1.1), a.2.2)) (by fun_prop)
  exact (h1.mul h2).indicator hs

/-- The Duhamel integrand of a measurable function is measurable in the integration variables. -/
theorem measurable_duhamelIntegrand_right {f : X × ℝ → ℝ} (hp : Measurable (Function.uncurry p))
    (hf : Measurable f) (z : X × ℝ) : Measurable (duhamelIntegrand p f z) :=
  (measurable_duhamelIntegrand (u := fun z' (_ : Unit) ↦ f z') hp (hf.comp measurable_fst)).comp
    (f := fun q : ℝ × X ↦ (z, q, ())) (by fun_prop)

/-- The Duhamel integral of a measurable function is measurable. -/
theorem measurable_duhamelIntegral {f : X × ℝ → ℝ} (hp : Measurable (Function.uncurry p))
    (hf : Measurable f) (z : X × ℝ) : Measurable (duhamelIntegral p f z) := by
  simp only [funext (duhamelIntegral_eq_integral_duhamelIntegrand p f z)]
  exact (measurable_duhamelIntegrand_right hp
    hf z).stronglyMeasurable.integral_prod_left'.measurable

/-- The flow of a measure is measurable. -/
theorem measurable_kernelFlow (hp : Measurable (Function.uncurry p)) (ς : Measure X) [SFinite ς] :
    Measurable (kernelFlow p ς) :=
  (hp.comp (f := fun a : (X × ℝ) × X ↦ (a.1.2, a.1.1 - a.2))
    (by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable

end Measurable

section Integrable

variable [SFinite ρ] {C : ℝ≥0∞}

omit [AddGroup X] [MeasurableSub₂ X] [SFinite ρ] in
/-- Almost every point of `X × (0, T]` has time coordinate in `(0, T]`. -/
private theorem ae_snd_mem_Ioc :
    ∀ᵐ z ∂ρ.prod (volume.restrict (Ioc 0 T)), z.2 ∈ Ioc 0 T :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)

/-- The mass of the backward kernel over the endpoints `(x, t)`, `t ∈ (0, T]`. -/
private theorem lintegral_indicator_eNorm_kernel_le [ρ.IsAddRightInvariant]
    (hp : Measurable (Function.uncurry p)) (hC : ∀ t ∈ Ioc 0 T, ∫⁻ x, ‖p t x‖ₑ ∂ρ ≤ C) {s : ℝ}
    (hs : 0 ≤ s) (y : X) :
    ∫⁻ z, (Iio z.2).indicator (fun s ↦ ‖p (z.2 - s) (z.1 - y)‖ₑ) s
      ∂ρ.prod (volume.restrict (Ioc 0 T)) ≤ C * ENNReal.ofReal T := by
  -- Translations are measurable, since `c + x = c - (0 - x)` and `x + c = x - (-c)`.
  have : MeasurableAdd X :=
    { measurable_const_add := fun c ↦ by simpa using (measurable_const_sub (0 : X)).const_sub c
      measurable_add_const := fun c ↦ by simpa using measurable_sub_const (-c) }
  have hm : Measurable fun z : X × ℝ ↦
      (Iio z.2).indicator (fun s ↦ ‖p (z.2 - s) (z.1 - y)‖ₑ) s := by
    refine Measurable.indicator (s := {z : X × ℝ | s < z.2})
      (f := fun z ↦ ‖p (z.2 - s) (z.1 - y)‖ₑ) (Measurable.eNorm ?_)
      (measurableSet_lt (by fun_prop) (by fun_prop))
    exact hp.comp (f := fun z : X × ℝ ↦ (z.2 - s, z.1 - y)) (by fun_prop)
  rw [lintegral_prod_symm' _ hm]
  calc _ ≤ ∫⁻ _ in Ioc 0 T, C := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
        by_cases h : s < t
        · simp only [mem_Iio, h, indicator_of_mem]
          rw [lintegral_sub_right_eq_self fun x ↦ ‖p (t - s) x‖ₑ]
          exact hC _ ⟨sub_pos.2 h, (sub_le_self t hs).trans ht.2⟩
        · simp [h]
    _ = _ := by simp

/-- **Duhamel integrands of integrable random fields are integrable.** If the masses `∫ |p t x| dx`,
`t ∈ (0, T]`, are at most `C < ∞` and `u` is integrable on `X × (0, T] × Ω`, then for almost every
point `(x, t)` with `t ∈ (0, T]` the Duhamel integrand of `u` is integrable in all of
`(s, y, ω)`. -/
theorem ae_integrable_duhamelIntegrand [ρ.IsAddRightInvariant] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] {u : X × ℝ → Ω → ℝ} (hp : Measurable (Function.uncurry p))
    (hC : ∀ t ∈ Ioc 0 T, ∫⁻ x, ‖p t x‖ₑ ∂ρ ≤ C) (hC' : C ≠ ∞)
    (hint : Integrable (Function.uncurry u) ((ρ.prod (volume.restrict (Ioc 0 T))).prod P)) :
    ∀ᵐ z ∂ρ.prod (volume.restrict (Ioc 0 T)),
      Integrable (fun a : (ℝ × X) × Ω ↦ duhamelIntegrand p (u · a.2) z a.1)
        (((volume : Measure ℝ).prod ρ).prod P) := by
  -- For `t ≤ T` the integrand is a product `k z a * v a`, with `v` integrable.
  let k : X × ℝ → (ℝ × X) × Ω → ℝ := fun z a ↦
    (Ioo 0 z.2).indicator (fun s ↦ p (z.2 - s) (z.1 - a.1.2)) a.1.1
  let v : (ℝ × X) × Ω → ℝ :=
    ((Ioc 0 T ×ˢ univ) ×ˢ univ).indicator fun a ↦ u (a.1.2, a.1.1) a.2
  have hk : Measurable (Function.uncurry k) := by
    refine Measurable.indicator (s := {a : (X × ℝ) × (ℝ × X) × Ω | a.2.1.1 ∈ Ioo 0 a.1.2})
      (f := fun a ↦ p (a.1.2 - a.2.1.1) (a.1.1 - a.2.1.2)) ?_ ?_
    · exact hp.comp (f := fun a : (X × ℝ) × (ℝ × X) × Ω ↦ (a.1.2 - a.2.1.1, a.1.1 - a.2.1.2))
        (by fun_prop)
    · exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))
  have hv : Integrable v (((volume : Measure ℝ).prod ρ).prod P) := by
    rw [integrable_indicator_iff ((measurableSet_Ioc.prod .univ).prod .univ), IntegrableOn,
      ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_univ]
    exact (Measure.measurePreserving_swap.prod (.id P)).integrable_comp_of_integrable hint
  have hB (a : (ℝ × X) × Ω) :
      ∫⁻ z, ‖k z a‖ₑ ∂ρ.prod (volume.restrict (Ioc 0 T)) ≤ C * ENNReal.ofReal T := by
    rcases lt_or_ge a.1.1 0 with ha | ha
    · simp [k, ha.not_gt]
    · refine (lintegral_mono fun z ↦ ?_).trans (lintegral_indicator_eNorm_kernel_le hp hC ha a.1.2)
      by_cases h : a.1.1 ∈ Ioo 0 z.2
      · simp [k, h, h.2]
      · simp [k, h]
  have hschur := lintegral_rpow_lintegral_mul_le (μ := ρ.prod (volume.restrict (Ioc 0 T)))
    (ν := ((volume : Measure ℝ).prod ρ).prod P) (k := fun z a ↦ ‖k z a‖ₑ) (g := fun a ↦ ‖v a‖ₑ)
    hk.eNorm.aemeasurable hv.1.eNorm le_rfl (A := ∞) (.of_forall fun _ ↦ le_top) (.of_forall hB)
  simp only [ENNReal.rpow_one, sub_self, ENNReal.rpow_zero, one_mul] at hschur
  have hm : AEMeasurable (fun q : (X × ℝ) × (ℝ × X) × Ω ↦ ‖k q.1 q.2‖ₑ * ‖v q.2‖ₑ)
      ((ρ.prod (volume.restrict (Ioc 0 T))).prod (((volume : Measure ℝ).prod ρ).prod P)) :=
    hk.eNorm.aemeasurable.mul hv.1.eNorm.comp_snd
  have hfin := ae_lt_top' hm.lintegral_prod_right' (hschur.trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC'.lt_top ENNReal.ofReal_lt_top) hv.2)).ne
  filter_upwards [hfin, ae_snd_mem_Ioc] with z hz hzT
  have heq : (fun a : (ℝ × X) × Ω ↦ duhamelIntegrand p (u · a.2) z a.1) = fun a ↦ k z a * v a := by
    ext a
    by_cases h : a.1.1 ∈ Ioo 0 z.2
    · have h' : a.1.1 ∈ Ioc 0 T := ⟨h.1, h.2.le.trans hzT.2⟩
      simp [duhamelIntegrand_def, k, v, h, h']
    · simp [duhamelIntegrand_def, k, h]
  rw [heq]
  exact ⟨(hk.comp measurable_prodMk_left).aestronglyMeasurable.mul hv.1,
    lt_of_eq_of_lt (lintegral_congr fun a ↦ eNorm_mul _ _) hz⟩

/-- The flow of a finite measure is integrable on `X × (0, T]`. -/
theorem integrable_kernelFlow [ρ.IsAddRightInvariant] (hp : Measurable (Function.uncurry p))
    (hC : ∀ t ∈ Ioc 0 T, ∫⁻ x, ‖p t x‖ₑ ∂ρ ≤ C) (hC' : C ≠ ∞) (ς : Measure X) [IsFiniteMeasure ς] :
    Integrable (kernelFlow p ς) (ρ.prod (volume.restrict (Ioc 0 T))) := by
  have hm : Measurable fun a : (X × ℝ) × X ↦ p a.1.2 (a.1.1 - a.2) :=
    hp.comp (f := fun a : (X × ℝ) × X ↦ (a.1.2, a.1.1 - a.2)) (by fun_prop)
  suffices h : Integrable (fun a : (X × ℝ) × X ↦ p a.1.2 (a.1.1 - a.2))
      ((ρ.prod (volume.restrict (Ioc 0 T))).prod ς) from h.integral_prod_left
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm' _ hm.eNorm]
  calc _ ≤ ∫⁻ _, C * ENNReal.ofReal T ∂ς := by
        refine lintegral_mono fun y ↦ (lintegral_mono_ae ?_).trans
          (lintegral_indicator_eNorm_kernel_le hp hC le_rfl y)
        filter_upwards [ae_snd_mem_Ioc] with z hz
        simp [hz.1]
    _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC'.lt_top ENNReal.ofReal_lt_top)
          (measure_lt_top ς _)

omit [MeasurableSub₂ X] in
/-- The Duhamel integrand at a time `t ≤ T` depends only on the almost everywhere class of the
function on `X × (0, T]`. -/
theorem duhamelIntegrand_congr_ae {f g : X × ℝ → ℝ}
    (hfg : f =ᵐ[ρ.prod (volume.restrict (Ioc 0 T))] g) {z : X × ℝ} (hz : z.2 ≤ T) :
    duhamelIntegrand p f z =ᵐ[(volume : Measure ℝ).prod ρ] duhamelIntegrand p g z := by
  have h : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc 0 T)).prod ρ, f q.swap = g q.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hfg
  rw [Measure.restrict_prod_eq_prod_univ,
    ae_restrict_iff' (measurableSet_Ioc.prod .univ)] at h
  filter_upwards [h] with q hq
  by_cases hq' : q.1 ∈ Ioo 0 z.2
  · have : f (q.2, q.1) = g (q.2, q.1) := hq ⟨⟨hq'.1, hq'.2.le.trans hz⟩, mem_univ _⟩
    simp [duhamelIntegrand_def, hq', this]
  · simp [duhamelIntegrand_def, hq']

end Integrable

section IsWickIntegrand

variable [SFinite ρ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The Duhamel integrand is an integrand of Wick-ordered mild solutions for **space-time noise**,
a noise on `ℝ × X`. -/
theorem isWickIntegrand_duhamelIntegrand (hp : Measurable (Function.uncurry p))
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ρ) → Ω → ℝ) :
    IsWickIntegrand P W (ρ.prod (volume.restrict (Ioc 0 T))) (duhamelIntegrand p) where
  measurable u hu z := by
    let _ : MeasurableSpace Ω := isonormalSigma W
    exact (measurable_duhamelIntegrand hp hu).comp measurable_prodMk_left
  congr_ae := ae_snd_mem_Ioc.mono fun _ hz _ _ h ↦ duhamelIntegrand_congr_ae h hz.2
  const_mul := duhamelIntegrand_const_mul p
  add u v _ _ _ _ := .of_forall fun z ↦ .of_forall fun ω ↦ .of_forall fun q ↦
    duhamelIntegrand_add p (u · ω) (v · ω) z q

/-- The Duhamel integral is an integrand of Wick-ordered mild solutions for noise in **space**, a
noise on `X` that does not depend on time. -/
theorem isWickIntegrand_duhamelIntegral [SFinite P] [ρ.IsAddRightInvariant] {C : ℝ≥0∞}
    (hp : Measurable (Function.uncurry p)) (hC : ∀ t ∈ Ioc 0 T, ∫⁻ x, ‖p t x‖ₑ ∂ρ ≤ C)
    (hC' : C ≠ ∞) (W : Lp ℝ 2 ρ → Ω → ℝ) :
    IsWickIntegrand P W (ρ.prod (volume.restrict (Ioc 0 T))) (duhamelIntegral p) where
  measurable u hu z := by
    let _ : MeasurableSpace Ω := isonormalSigma W
    simp only [duhamelIntegral_eq_integral_duhamelIntegrand]
    exact ((measurable_duhamelIntegrand hp hu).comp
      (f := fun a : (X × Ω) × ℝ ↦ (z, (a.2, a.1.1), a.1.2))
      (by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable
  congr_ae := by
    filter_upwards [ae_snd_mem_Ioc] with z hz f g h
    have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (duhamelIntegrand_congr_ae (p := p) h hz.2)
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
    simp only [duhamelIntegral_eq_integral_duhamelIntegrand]
    exact integral_congr_ae hy
  const_mul := duhamelIntegral_const_mul p
  add u v _ _ hu hv := by
    filter_upwards [ae_integrable_duhamelIntegrand hp hC hC' hu,
      ae_integrable_duhamelIntegrand hp hC hC' hv] with z hzu hzv
    filter_upwards [hzu.prod_left_ae, hzv.prod_left_ae] with ω hωu hωv
    filter_upwards [hωu.prod_left_ae, hωv.prod_left_ae] with y hyu hyv
    simp only [duhamelIntegral_eq_integral_duhamelIntegrand, duhamelIntegrand_add]
    exact integral_add hyu hyv

end IsWickIntegrand

section KernelFlow

variable [SFinite ρ] {ς : Measure X} [IsFiniteMeasure ς] {N : ℝ → ℝ≥0∞} {z : X × ℝ}

/-- The slices of the Duhamel integrand of the flow of `ς` in `L²`, by Minkowski's inequality. -/
private theorem eLpNorm_mul_kernelFlow_le (hp : Measurable (Function.uncurry p)) {s t : ℝ} {x : X}
    {M : ℝ≥0∞} (hM : ∀ w, ∫⁻ y, ‖p (t - s) (x - y) * p s (y - w)‖ₑ ^ 2 ∂ρ ≤ M) :
    eLpNorm (fun y ↦ p (t - s) (x - y) * kernelFlow p ς (y, s)) 2 ρ ≤
      M ^ (1 / 2 : ℝ) * ς univ := by
  have hm : Measurable fun a : X × X ↦ p (t - s) (x - a.1) * p s (a.1 - a.2) :=
    (hp.comp (f := fun a : X × X ↦ (t - s, x - a.1)) (by fun_prop)).mul
      (hp.comp (f := fun a : X × X ↦ (s, a.1 - a.2)) (by fun_prop))
  simp only [kernelFlow_def, ← integral_const_mul]
  calc _ ≤ ∫⁻ w, eLpNorm (fun y ↦ p (t - s) (x - y) * p s (y - w)) 2 ρ ∂ς :=
        eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hm.aestronglyMeasurable one_le_two
          (by simp)
    _ ≤ ∫⁻ _, M ^ (1 / 2 : ℝ) ∂ς := by
        refine lintegral_mono fun w ↦ ?_
        rw [← ENNReal.rpow_le_rpow_iff (z := 2) two_pos, ← ENNReal.rpow_mul,
          one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_two,
          eLpNorm_two_sq_eq_lintegral (f := fun y ↦ p (t - s) (x - y) * p s (y - w))
            (hm.comp measurable_prodMk_right).aestronglyMeasurable]
        exact hM w
    _ = _ := lintegral_const _

/-- **The Duhamel integral of a flow is square integrable** when the square integrals of the
products `p (t - s) (x - ·) p s (· - w)` are bounded by a function `N s` whose square root is
integrable over `(0, t)`. -/
theorem memLp_two_duhamelIntegral_kernelFlow (hp : Measurable (Function.uncurry p))
    (hN : ∀ s ∈ Ioo 0 z.2, ∀ w, ∫⁻ y, ‖p (z.2 - s) (z.1 - y) * p s (y - w)‖ₑ ^ 2 ∂ρ ≤ N s)
    (hN' : ∫⁻ s in Ioo 0 z.2, N s ^ (1 / 2 : ℝ) ≠ ∞) :
    MemLp (duhamelIntegral p (kernelFlow p ς) z) 2 ρ := by
  have hm : Measurable fun a : X × ℝ ↦ p (z.2 - a.2) (z.1 - a.1) * kernelFlow p ς (a.1, a.2) :=
    (hp.comp (f := fun a : X × ℝ ↦ (z.2 - a.2, z.1 - a.1)) (by fun_prop)).mul
      ((measurable_kernelFlow hp ς).comp (by fun_prop))
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  calc _ ≤ ∫⁻ s in Ioo 0 z.2,
        eLpNorm (fun y ↦ p (z.2 - s) (z.1 - y) * kernelFlow p ς (y, s)) 2 ρ :=
        eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hm.aestronglyMeasurable one_le_two
          (by simp)
    _ ≤ ∫⁻ s in Ioo 0 z.2, N s ^ (1 / 2 : ℝ) * ς univ :=
        setLIntegral_mono' measurableSet_Ioo fun s hs ↦ eLpNorm_mul_kernelFlow_le hp (hN s hs)
    _ < ∞ := by
        rw [lintegral_mul_const' _ _ (measure_ne_top ς _)]
        exact ENNReal.mul_lt_top hN'.lt_top (measure_lt_top ς _)

/-- **The Duhamel integrand of a flow is square integrable** when the square integrals of the
products `p (t - s) (x - ·) p s (· - w)` are bounded by a function `N s` that is integrable over
`(0, t)`. -/
theorem memLp_two_duhamelIntegrand_kernelFlow (hp : Measurable (Function.uncurry p))
    (hN : ∀ s ∈ Ioo 0 z.2, ∀ w, ∫⁻ y, ‖p (z.2 - s) (z.1 - y) * p s (y - w)‖ₑ ^ 2 ∂ρ ≤ N s)
    (hN' : ∫⁻ s in Ioo 0 z.2, N s ≠ ∞) :
    MemLp (duhamelIntegrand p (kernelFlow p ς) z) 2 ((volume : Measure ℝ).prod ρ) := by
  have hm := measurable_duhamelIntegrand_right hp (measurable_kernelFlow hp ς) z
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  suffices h : eLpNorm (duhamelIntegrand p (kernelFlow p ς) z) 2 ((volume : Measure ℝ).prod ρ) ^ 2
      < ∞ from (ENNReal.pow_lt_top_iff.1 h).resolve_right two_ne_zero
  rw [eLpNorm_two_sq_eq_lintegral hm.aestronglyMeasurable,
    lintegral_prod _ (hm.eNorm.pow_const 2).aemeasurable]
  calc _ ≤ ∫⁻ s in Ioo 0 z.2, (N s ^ (1 / 2 : ℝ) * ς univ) ^ 2 := by
        rw [← lintegral_indicator measurableSet_Ioo]
        refine lintegral_mono fun s ↦ ?_
        by_cases hs : s ∈ Ioo 0 z.2
        · simp only [duhamelIntegrand_def, hs, indicator_of_mem]
          rw [← eLpNorm_two_sq_eq_lintegral]
          · gcongr
            exact eLpNorm_mul_kernelFlow_le hp (hN s hs)
          · exact ((hp.comp (f := fun y ↦ (z.2 - s, z.1 - y)) (by fun_prop)).mul
              ((measurable_kernelFlow hp ς).comp (by fun_prop))).aestronglyMeasurable
        · simp [duhamelIntegrand_def, hs]
    _ < ∞ := by
        have hsq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
          simpa using ENNReal.rpow_inv_natCast_pow two_ne_zero a
        simp only [mul_pow, hsq]
        rw [lintegral_mul_const' _ _ (by finiteness)]
        exact ENNReal.mul_lt_top hN'.lt_top (by finiteness)

end KernelFlow

section CouplingZero

variable [SFinite ρ] [ρ.IsAddRightInvariant] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {C : ℝ≥0∞} {N : ℝ → ℝ → ℝ≥0∞} {ς : Measure X} [IsFiniteMeasure ς]

/-- The Duhamel integrand of the flow of a finite measure is integrable, for almost every point. -/
private theorem ae_integrable_duhamelIntegrand_kernelFlow (hp : Measurable (Function.uncurry p))
    (hC : ∀ t ∈ Ioc 0 T, ∫⁻ x, ‖p t x‖ₑ ∂ρ ≤ C) (hC' : C ≠ ∞) :
    ∀ᵐ z ∂ρ.prod (volume.restrict (Ioc 0 T)),
      Integrable (duhamelIntegrand p (kernelFlow p ς) z) ((volume : Measure ℝ).prod ρ) := by
  filter_upwards [ae_integrable_duhamelIntegrand (P := Measure.dirac ())
    (u := fun z _ ↦ kernelFlow p ς z) hp hC hC'
    ((integrable_kernelFlow hp hC hC' ς).comp_fst _)] with z hz
  exact hz.prod_left_ae.exists.choose_spec

/-- **The equation without noise, for space-time noise.** For `β = 0` the flow of a finite measure
is a Wick-ordered mild solution, when the square integrals of the products
`p (t - s) (x - ·) p s (· - w)` are bounded by a function `N t s` of `s` that is integrable over
`(0, t)`. -/
theorem _root_.TauCeti.IsIsonormal.isWickMildSolution_coupling_zero_duhamelIntegrand
    {W : Lp ℝ 2 ((volume : Measure ℝ).prod ρ) → Ω → ℝ} (hW : IsIsonormal W P)
    {b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((volume : Measure ℝ).prod ρ))}
    (hb : ∀ n, MemLp (b n) ∞ ((volume : Measure ℝ).prod ρ))
    (hp : Measurable (Function.uncurry p)) (hC : ∀ t ∈ Ioc 0 T, ∫⁻ x, ‖p t x‖ₑ ∂ρ ≤ C)
    (hC' : C ≠ ∞) (hN : ∀ t ∈ Ioc 0 T, ∀ s ∈ Ioo 0 t, ∀ x w,
      ∫⁻ y, ‖p (t - s) (x - y) * p s (y - w)‖ₑ ^ 2 ∂ρ ≤ N t s)
    (hN' : ∀ t ∈ Ioc 0 T, ∫⁻ s in Ioo 0 t, N t s ≠ ∞) :
    IsWickMildSolution P W b (ρ.prod (volume.restrict (Ioc 0 T))) (duhamelIntegrand p) 0
      (kernelFlow p ς) fun z _ ↦ kernelFlow p ς z :=
  hW.isWickMildSolution_coupling_zero hb (measurable_kernelFlow hp ς)
    (integrable_kernelFlow hp hC hC' ς)
    (.of_forall (measurable_duhamelIntegrand_right hp (measurable_kernelFlow hp ς)))
    (ae_integrable_duhamelIntegrand_kernelFlow hp hC hC')
    (ae_snd_mem_Ioc.mono fun z hz ↦ memLp_two_duhamelIntegrand_kernelFlow hp
      (fun s hs ↦ hN z.2 hz s hs z.1) (hN' z.2 hz))

/-- **The equation without noise, for noise in space.** For `β = 0` the flow of a finite measure is
a Wick-ordered mild solution, when the square integrals of the products
`p (t - s) (x - ·) p s (· - w)` are bounded by a function `N t s` of `s` whose square root is
integrable over `(0, t)`. -/
theorem _root_.TauCeti.IsIsonormal.isWickMildSolution_coupling_zero_duhamelIntegral
    {W : Lp ℝ 2 ρ → Ω → ℝ} (hW : IsIsonormal W P) {b : HilbertBasis ℕ ℝ (Lp ℝ 2 ρ)}
    (hb : ∀ n, MemLp (b n) ∞ ρ)
    (hp : Measurable (Function.uncurry p)) (hC : ∀ t ∈ Ioc 0 T, ∫⁻ x, ‖p t x‖ₑ ∂ρ ≤ C)
    (hC' : C ≠ ∞) (hN : ∀ t ∈ Ioc 0 T, ∀ s ∈ Ioo 0 t, ∀ x w,
      ∫⁻ y, ‖p (t - s) (x - y) * p s (y - w)‖ₑ ^ 2 ∂ρ ≤ N t s)
    (hN' : ∀ t ∈ Ioc 0 T, ∫⁻ s in Ioo 0 t, N t s ^ (1 / 2 : ℝ) ≠ ∞) :
    IsWickMildSolution P W b (ρ.prod (volume.restrict (Ioc 0 T))) (duhamelIntegral p) 0
      (kernelFlow p ς) fun z _ ↦ kernelFlow p ς z :=
  hW.isWickMildSolution_coupling_zero hb (measurable_kernelFlow hp ς)
    (integrable_kernelFlow hp hC hC' ς)
    (.of_forall (measurable_duhamelIntegral hp (measurable_kernelFlow hp ς)))
    ((ae_integrable_duhamelIntegrand_kernelFlow hp hC hC').mono fun z hz ↦ by
      simp only [funext (duhamelIntegral_eq_integral_duhamelIntegrand p _ z)]
      exact hz.integral_prod_right)
    (ae_snd_mem_Ioc.mono fun z hz ↦ memLp_two_duhamelIntegral_kernelFlow hp
      (fun s hs ↦ hN z.2 hz s hs z.1) (hN' z.2 hz))

end CouplingZero

end TauCeti.WickOrdered
