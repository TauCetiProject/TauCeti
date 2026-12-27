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
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Integral.Kernel.Potential
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Duhamel integrands of a convolution kernel

Let `p t x` be a kernel on `(0, ∞) × X`, such as a heat kernel, and let `f` be a function of
`(y, s) ∈ X × ℝ`. The mild form of `∂ₜ u = A u + β u ξ`, where `p` is the kernel of `exp(tA)`,
integrates over the past `0 < s < t` the function `p (t - s) (x - y) u(y, s)`. For space-time noise
this is a function of `(s, y)`, the *Duhamel integrand*; for noise that does not depend on time it
is first integrated over `s`, which gives a function of `y`, the *Duhamel integral*.

Both are integrands of Wick-ordered mild solutions in the sense of `TauCeti.IsWickIntegrand`. For
the Duhamel integrand it is enough that `p` is measurable, since it is additive at every point. The
Duhamel integral is additive only where the integrals over time converge. We show this when the
masses `∫ |p t x| dx` are bounded for `t ∈ (0, T]` and the measure on `X` is right invariant: then,
by Tonelli's theorem, for an integrable random field `u` and almost every `(x, t)`, the function
`p (t - s) (x - y) u(y, s)` is integrable in `(s, y, ω)`.

The free part of the equation is the flow `∫ p t (x - y) dς(y)` of the initial measure `ς`. It
solves the equation without noise as soon as its Duhamel integrand, or its Duhamel integral, is
square integrable; we deduce this from a bound on the `L²` norms of the products
`p (t - s) (x - ·) p s (· - w)`.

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
* `TauCeti.WickOrdered.ae_integrable_duhamelIntegrand_kernelFlow` and
  `TauCeti.WickOrdered.ae_integrable_duhamelIntegral_kernelFlow`: the integrands of the flow are
  integrable, at almost every point.
* `TauCeti.WickOrdered.memLp_two_duhamelIntegrand_kernelFlow` and
  `TauCeti.WickOrdered.memLp_two_duhamelIntegral_kernelFlow`: the integrands of the flow are square
  integrable.
* `TauCeti.IsIsonormal.isWickMildSolution_coupling_zero_duhamelIntegrand` and
  `TauCeti.IsIsonormal.isWickMildSolution_coupling_zero_duhamelIntegral`: for `β = 0` the flow is a
  solution.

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

/-- At times `0 < s < t` the Duhamel integrand is `p (t - s) (x - y) f (y, s)`. -/
@[simp]
theorem duhamelIntegrand_of_mem {z : X × ℝ} {q : ℝ × X} (h : q.1 ∈ Ioo 0 z.2) (p : ℝ → X → ℝ)
    (f : X × ℝ → ℝ) :
    duhamelIntegrand p f z q = p (z.2 - q.1) (z.1 - q.2) * f (q.2, q.1) := by
  rw [duhamelIntegrand_def, indicator_of_mem h]

/-- The Duhamel integrand vanishes at times outside `(0, t)`. -/
@[simp]
theorem duhamelIntegrand_of_notMem {z : X × ℝ} {q : ℝ × X} (h : q.1 ∉ Ioo 0 z.2) (p : ℝ → X → ℝ)
    (f : X × ℝ → ℝ) : duhamelIntegrand p f z q = 0 := by
  rw [duhamelIntegrand_def, indicator_of_notMem h]

/-- The Duhamel integrand is `0` at points `(x, t)` with `t ≤ 0`. -/
theorem duhamelIntegrand_eq_zero_of_time_nonpos {z : X × ℝ} (hz : z.2 ≤ 0) (p : ℝ → X → ℝ)
    (f : X × ℝ → ℝ) : duhamelIntegrand p f z = 0 := by
  ext q
  exact duhamelIntegrand_of_notMem (by simp [Ioo_eq_empty_of_le hz]) p f

/-- The Duhamel integral is `0` at points `(x, t)` with `t ≤ 0`. -/
theorem duhamelIntegral_eq_zero_of_time_nonpos {z : X × ℝ} (hz : z.2 ≤ 0) (p : ℝ → X → ℝ)
    (f : X × ℝ → ℝ) : duhamelIntegral p f z = 0 := by
  ext y
  simp [duhamelIntegral_def, Ioo_eq_empty_of_le hz]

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
    kernelFlow p (ς + ς') = fun z ↦ kernelFlow p ς z + kernelFlow p ς' z := by
  ext z
  simp only [kernelFlow_def, integral_add_measure (h z) (h' z)]

/-- The flow of a multiple of a measure is the multiple of the flow. -/
theorem kernelFlow_smul_measure [MeasurableSpace X] (p : ℝ → X → ℝ) (c : ℝ≥0) (ς : Measure X) :
    kernelFlow p (c • ς) = fun z ↦ c * kernelFlow p ς z := by
  ext z
  simp only [kernelFlow_def, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

/-- The Duhamel integral is the integral over time of the Duhamel integrand. -/
theorem duhamelIntegral_eq_integral_duhamelIntegrand (p : ℝ → X → ℝ) (f : X × ℝ → ℝ) (z : X × ℝ)
    (y : X) : duhamelIntegral p f z y = ∫ s, duhamelIntegrand p f z (s, y) := by
  simp_rw [duhamelIntegrand_def]
  rw [integral_indicator measurableSet_Ioo, duhamelIntegral_def]

theorem duhamelIntegrand_const_mul (p : ℝ → X → ℝ) (c : ℝ) (f : X × ℝ → ℝ) (z : X × ℝ)
    (q : ℝ × X) :
    duhamelIntegrand p (fun z' ↦ c * f z') z q = c * duhamelIntegrand p f z q := by
  by_cases h : q.1 ∈ Ioo 0 z.2 <;> simp [h, mul_left_comm]

theorem duhamelIntegral_const_mul (p : ℝ → X → ℝ) (c : ℝ) (f : X × ℝ → ℝ) (z : X × ℝ) (y : X) :
    duhamelIntegral p (fun z' ↦ c * f z') z y = c * duhamelIntegral p f z y := by
  simp only [duhamelIntegral_eq_integral_duhamelIntegrand, duhamelIntegrand_const_mul,
    integral_const_mul]

theorem duhamelIntegrand_add (p : ℝ → X → ℝ) (f g : X × ℝ → ℝ) (z : X × ℝ) (q : ℝ × X) :
    duhamelIntegrand p (fun z' ↦ f z' + g z') z q =
      duhamelIntegrand p f z q + duhamelIntegrand p g z q := by
  by_cases h : q.1 ∈ Ioo 0 z.2 <;> simp [h, mul_add]

/-- The Duhamel integral is additive at the points where the integrals over time converge. -/
theorem duhamelIntegral_add {f g : X × ℝ → ℝ} {z : X × ℝ} {y : X}
    (hf : Integrable fun s ↦ duhamelIntegrand p f z (s, y))
    (hg : Integrable fun s ↦ duhamelIntegrand p g z (s, y)) :
    duhamelIntegral p (fun z' ↦ f z' + g z') z y =
      duhamelIntegral p f z y + duhamelIntegral p g z y := by
  simp only [duhamelIntegral_eq_integral_duhamelIntegrand, duhamelIntegrand_add]
  exact integral_add hf hg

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
  simp only [duhamelIntegrand_def, indicator_apply]
  exact Measurable.ite hs (h1.mul h2) measurable_const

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
    Measurable (kernelFlow p ς) := by
  rw [funext (kernelFlow_def p ς)]
  exact (hp.comp (f := fun a : (X × ℝ) × X ↦ (a.1.2, a.1.1 - a.2))
    (by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable

end Measurable

section Integrable

variable [SFinite ρ] {C : ℝ≥0∞}

omit [AddGroup X] [MeasurableSub₂ X] [SFinite ρ] in
/-- Almost every point of `X × (0, T]` has time coordinate in `(0, T]`. -/
private theorem ae_snd_mem_Ioc :
    ∀ᵐ z ∂ρ.prod (volume.restrict (Ioc 0 T)), z.2 ∈ Ioc 0 T :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)

omit [AddGroup X] [MeasurableSub₂ X] in
private theorem prod_restrict_Ioc_eq :
    ρ.prod (volume.restrict (Ioc 0 T)) = (ρ.prod volume).restrict (univ ×ˢ Ioc 0 T) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]

/-- The kernel, cut off to times in `(0, T]`, is an integrable convolution kernel on `X × ℝ`: its
translates, weighted by an integrable function of the shift, are jointly integrable. -/
private theorem integrable_prod_indicator_kernel_mul [ρ.IsAddRightInvariant]
    (hp : Measurable (Function.uncurry p)) (hC : ∀ t ∈ Ioc 0 T, ∫⁻ x, ‖p t x‖ₑ ∂ρ ≤ C)
    (hC' : C ≠ ∞) {S : Type*} [MeasurableSpace S] {μ : Measure S} {c : S → X × ℝ} {v : S → ℝ}
    (hc : Measurable c) (hv : Integrable v μ) :
    Integrable (fun q : S × (X × ℝ) ↦
      (univ ×ˢ Ioc 0 T).indicator (fun z : X × ℝ ↦ p z.2 z.1) (q.2 - c q.1) * v q.1)
      (μ.prod (ρ.prod volume)) := by
  have hm : Measurable fun z : X × ℝ ↦ p z.2 z.1 := hp.comp measurable_swap
  have hk : Integrable ((univ ×ˢ Ioc 0 T).indicator fun z : X × ℝ ↦ p z.2 z.1)
      (ρ.prod volume) := by
    rw [integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Ioc), IntegrableOn,
      ← prod_restrict_Ioc_eq]
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm' _ hm.eNorm]
    calc _ ≤ ∫⁻ _ in Ioc 0 T, C := setLIntegral_mono' measurableSet_Ioc hC
      _ < ∞ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top hC'.lt_top measure_Ioc_lt_top
  have := measurableAdd_of_measurableSub (G := X)
  have : MeasurableSub₂ (X × ℝ) :=
    ⟨(measurable_fst.fst.sub measurable_snd.fst).prodMk
      (measurable_fst.snd.sub measurable_snd.snd)⟩
  exact hk.integrable_prod_comp_sub_mul hc.aemeasurable hv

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
  -- For `t ≤ T` the integrand is a translate of the kernel times the weight `v`.
  let v : (ℝ × X) × Ω → ℝ :=
    ((Ioc 0 T ×ˢ univ) ×ˢ univ).indicator fun a ↦ u (a.1.2, a.1.1) a.2
  have hv : Integrable v (((volume : Measure ℝ).prod ρ).prod P) := by
    rw [integrable_indicator_iff ((measurableSet_Ioc.prod .univ).prod .univ), IntegrableOn,
      ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_univ]
    exact (Measure.measurePreserving_swap.prod (.id P)).integrable_comp_of_integrable hint
  have h := (integrable_prod_indicator_kernel_mul hp hC hC'
    (c := fun a : (ℝ × X) × Ω ↦ (a.1.2, a.1.1)) (by fun_prop) hv).prod_left_ae
  rw [prod_restrict_Ioc_eq]
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)]
    with z hz hzT
  refine hz.congr (.of_forall fun a ↦ ?_)
  beta_reduce
  by_cases ha : a.1.1 ∈ Ioo 0 z.2
  · have h1 : a.1.1 ∈ Ioc 0 T := ⟨ha.1, ha.2.le.trans hzT.2.2⟩
    have h2 : z.2 - a.1.1 ∈ Ioc 0 T :=
      ⟨sub_pos.2 ha.2, (sub_le_self _ ha.1.le).trans hzT.2.2⟩
    simp [v, ha, h1, h2, -mem_Ioc, -mem_Ioo]
  · rw [duhamelIntegrand_of_notMem ha]
    by_cases h1 : 0 < a.1.1
    · have h2 : ¬ 0 < z.2 - a.1.1 := fun h ↦ ha ⟨h1, sub_pos.1 h⟩
      simp [h2, -sub_pos]
    · simp [v, h1]

/-- The flow of a finite measure is integrable on `X × (0, T]`. -/
theorem integrable_kernelFlow [ρ.IsAddRightInvariant] (hp : Measurable (Function.uncurry p))
    (hC : ∀ t ∈ Ioc 0 T, ∫⁻ x, ‖p t x‖ₑ ∂ρ ≤ C) (hC' : C ≠ ∞) (ς : Measure X) [IsFiniteMeasure ς] :
    Integrable (kernelFlow p ς) (ρ.prod (volume.restrict (Ioc 0 T))) := by
  have h := (integrable_prod_indicator_kernel_mul hp hC hC' (c := fun y : X ↦ (y, 0))
    (by fun_prop) (integrable_const (μ := ς) 1)).integral_prod_right
  rw [prod_restrict_Ioc_eq]
  refine h.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)] with z hz
  simp [kernelFlow_def, hz.2, -mem_Ioc]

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
    simp [hq', this]
  · simp [hq']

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
    exact duhamelIntegral_add hyu hyv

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
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, funext (duhamelIntegral_def p _ z)]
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
  rw [hm.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top,
    lintegral_prod _ (hm.eNorm.pow_const 2).aemeasurable]
  calc _ ≤ ∫⁻ s in Ioo 0 z.2, (N s ^ (1 / 2 : ℝ) * ς univ) ^ 2 := by
        rw [← lintegral_indicator measurableSet_Ioo]
        refine lintegral_mono fun s ↦ ?_
        by_cases hs : s ∈ Ioo 0 z.2
        · simp only [duhamelIntegrand_of_mem, hs, indicator_of_mem]
          rw [← eLpNorm_two_sq_eq_lintegral]
          · gcongr
            exact eLpNorm_mul_kernelFlow_le hp (hN s hs)
          · exact ((hp.comp (f := fun y ↦ (z.2 - s, z.1 - y)) (by fun_prop)).mul
              ((measurable_kernelFlow hp ς).comp (by fun_prop))).aestronglyMeasurable
        · simp [hs]
    _ < ∞ := by
        have hsq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
          simpa using ENNReal.rpow_inv_natCast_pow two_ne_zero a
        simp only [mul_pow, hsq]
        rw [lintegral_mul_const' _ _ (by finiteness)]
        exact ENNReal.mul_lt_top hN'.lt_top (by finiteness)

end KernelFlow

section CouplingZero

variable [SFinite ρ] [ρ.IsAddRightInvariant] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {C : ℝ≥0∞} {ς : Measure X} [IsFiniteMeasure ς]

/-- The Duhamel integrand of the flow of a finite measure is integrable, for almost every point. -/
theorem ae_integrable_duhamelIntegrand_kernelFlow (hp : Measurable (Function.uncurry p))
    (hC : ∀ t ∈ Ioc 0 T, ∫⁻ x, ‖p t x‖ₑ ∂ρ ≤ C) (hC' : C ≠ ∞) :
    ∀ᵐ z ∂ρ.prod (volume.restrict (Ioc 0 T)),
      Integrable (duhamelIntegrand p (kernelFlow p ς) z) ((volume : Measure ℝ).prod ρ) := by
  filter_upwards [ae_integrable_duhamelIntegrand (P := Measure.dirac ())
    (u := fun z _ ↦ kernelFlow p ς z) hp hC hC'
    ((integrable_kernelFlow hp hC hC' ς).comp_fst _)] with z hz
  exact hz.prod_left_ae.exists.choose_spec

/-- The Duhamel integral of the flow of a finite measure is integrable, for almost every point. -/
theorem ae_integrable_duhamelIntegral_kernelFlow (hp : Measurable (Function.uncurry p))
    (hC : ∀ t ∈ Ioc 0 T, ∫⁻ x, ‖p t x‖ₑ ∂ρ ≤ C) (hC' : C ≠ ∞) :
    ∀ᵐ z ∂ρ.prod (volume.restrict (Ioc 0 T)),
      Integrable (duhamelIntegral p (kernelFlow p ς) z) ρ := by
  filter_upwards [ae_integrable_duhamelIntegrand_kernelFlow (ς := ς) hp hC hC'] with z hz
  rw [funext (duhamelIntegral_eq_integral_duhamelIntegrand p _ z)]
  exact hz.integral_prod_right

/-- **The equation without noise, for space-time noise.** For `β = 0` the flow of a finite measure
is a Wick-ordered mild solution, when its Duhamel integrand is square integrable at almost every
point; see `TauCeti.WickOrdered.memLp_two_duhamelIntegrand_kernelFlow`. -/
theorem _root_.TauCeti.IsIsonormal.isWickMildSolution_coupling_zero_duhamelIntegrand
    {W : Lp ℝ 2 ((volume : Measure ℝ).prod ρ) → Ω → ℝ} (hW : IsIsonormal W P)
    {b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((volume : Measure ℝ).prod ρ))}
    (hb : ∀ n, MemLp (b n) ∞ ((volume : Measure ℝ).prod ρ))
    (hp : Measurable (Function.uncurry p)) (hC : ∀ t ∈ Ioc 0 T, ∫⁻ x, ‖p t x‖ₑ ∂ρ ≤ C)
    (hC' : C ≠ ∞) (hL2 : ∀ᵐ z ∂ρ.prod (volume.restrict (Ioc 0 T)),
      MemLp (duhamelIntegrand p (kernelFlow p ς) z) 2 ((volume : Measure ℝ).prod ρ)) :
    IsWickMildSolution P W b (ρ.prod (volume.restrict (Ioc 0 T))) (duhamelIntegrand p) 0
      (kernelFlow p ς) fun z _ ↦ kernelFlow p ς z :=
  hW.isWickMildSolution_coupling_zero hb (measurable_kernelFlow hp ς)
    (integrable_kernelFlow hp hC hC' ς)
    (.of_forall (measurable_duhamelIntegrand_right hp (measurable_kernelFlow hp ς)))
    (ae_integrable_duhamelIntegrand_kernelFlow hp hC hC') hL2

/-- **The equation without noise, for noise in space.** For `β = 0` the flow of a finite measure is
a Wick-ordered mild solution, when its Duhamel integral is square integrable at almost every point;
see `TauCeti.WickOrdered.memLp_two_duhamelIntegral_kernelFlow`. -/
theorem _root_.TauCeti.IsIsonormal.isWickMildSolution_coupling_zero_duhamelIntegral
    {W : Lp ℝ 2 ρ → Ω → ℝ} (hW : IsIsonormal W P) {b : HilbertBasis ℕ ℝ (Lp ℝ 2 ρ)}
    (hb : ∀ n, MemLp (b n) ∞ ρ)
    (hp : Measurable (Function.uncurry p)) (hC : ∀ t ∈ Ioc 0 T, ∫⁻ x, ‖p t x‖ₑ ∂ρ ≤ C)
    (hC' : C ≠ ∞) (hL2 : ∀ᵐ z ∂ρ.prod (volume.restrict (Ioc 0 T)),
      MemLp (duhamelIntegral p (kernelFlow p ς) z) 2 ρ) :
    IsWickMildSolution P W b (ρ.prod (volume.restrict (Ioc 0 T))) (duhamelIntegral p) 0
      (kernelFlow p ς) fun z _ ↦ kernelFlow p ς z :=
  hW.isWickMildSolution_coupling_zero hb (measurable_kernelFlow hp ς)
    (integrable_kernelFlow hp hC hC' ς)
    (.of_forall (measurable_duhamelIntegral hp (measurable_kernelFlow hp ς)))
    (ae_integrable_duhamelIntegral_kernelFlow hp hC hC') hL2

end CouplingZero

end TauCeti.WickOrdered
