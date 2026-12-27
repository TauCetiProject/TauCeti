/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.BranchingRandomWalk.BranchingProperty
public import TauCeti.Probability.BranchingRandomWalk.Intensity
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.BranchingRandomWalk.ManyToOne

/-!
# The derivative martingale of a branching random walk

Let `wₙ(x) = e^{-tx} / m(t)ⁿ` be the weight of a particle at position `x` in generation `n`, and
let `μₜ = ∫ x νₜ(dx)` be the mean of the tilted step law `νₜ(dx) = w₁(x) λ(dx)`. The *derivative
weight* of a particle at `x` in generation `n` is the signed quantity

`(x - n μₜ) wₙ(x)`,

which is `-∂ₜ wₙ(x)` when `m` is finite near `t`, since the Laplace exponent `ψ = log m` then has
derivative `ψ'(t) = -μₜ`. Summing it over a generation gives the *derivative martingale*

`Dₙ = ∑_{|u| = n} (V(u) - n μₜ) wₙ(V(u)) = ∫ (x - n μₜ) wₙ(x) populationₙ(dx)`.

In the boundary case `m(1) = 1`, `μ₁ = 0` of a branching random walk, it is the signed sum
`Dₙ = ∑_{|u| = n} V(u) e^{-V(u)}`
(`TauCeti.BranchingRandomWalk.derivativeMartingale_eq_integral_mul_exp`). There the additive
martingale `∑_{|u| = n} e^{-V(u)}` tends to zero, and the limit of `Dₙ` describes the rate of
this decay (the Seneta–Heyde scaling).

The summands of `Dₙ` have both signs and a generation may be infinite. We assume that the tilted
step law has a first moment. By the many-to-one formula, the expected sum of the absolute values
of the summands over generation `n` is then `E|Sₙ - n μₜ| < ∞`, where `S` is the random walk with
steps of law `νₜ`
(`TauCeti.BranchingRandomWalk.lintegral_lintegral_eNorm_derivativeWeight_lt_top`). So almost
surely every generation sum converges absolutely and `Dₙ` is integrable. The martingale property
comes from the conditional first-moment recursion on the events of the first `n` generations,
applied to the positive and negative parts of the summands separately: a parent at `y` contributes
in expectation

`∫ (y + z - (n + 1) μₜ) w_{n+1}(y + z) λ(dz) = wₙ(y) ∫ (y + z - (n + 1) μₜ) νₜ(dz)
  = (y - n μₜ) wₙ(y)`

to the next generation. Outside the admissible range `0 < m(t) < ∞` every `Dₙ` vanishes almost
surely, so no admissibility hypothesis is needed.

## Main definitions

* `TauCeti.BranchingRandomWalk.derivativeWeight L t n x`: the derivative weight
  `(x - n μₜ) wₙ(x)`.
* `TauCeti.BranchingRandomWalk.derivativeMartingale L t n ω`: the generation sum
  `Dₙ = ∫ (x - n μₜ) wₙ(x) populationₙ(dx)`.

## Main statements

* `TauCeti.BranchingRandomWalk.lintegral_lintegral_eNorm_derivativeWeight_lt_top`,
  `TauCeti.BranchingRandomWalk.ae_integrable_derivativeWeight`: absolute summability of the
  generation sums, in mean and almost surely.
* `TauCeti.BranchingRandomWalk.integral_derivativeWeight_succ_add`: the derivative weights are
  harmonic, `∫ (x + y - (n + 1) μₜ) w_{n+1}(x + y) λ(dy) = (x - n μₜ) wₙ(x)`.
* `TauCeti.BranchingRandomWalk.setIntegral_derivativeMartingale_succ`: conditioning on the first
  `n` generations, `D_{n+1}` has the same integrals as `Dₙ`.
* `TauCeti.BranchingRandomWalk.martingale_derivativeMartingale`: `Dₙ` is a martingale for the
  filtration of the families below each generation.
* `TauCeti.BranchingRandomWalk.integral_derivativeMartingale`: `Dₙ` has mean zero.
* `TauCeti.BranchingRandomWalk.derivativeMartingale_eq_integral_mul_exp`: when `m(t) = 1` and
  `μₜ = 0`, `Dₙ = ∑_{|u| = n} V(u) e^{-tV(u)}`.

## References

* J. D. Biggins and A. E. Kyprianou, *Measure change in multitype branching*, Adv. in Appl.
  Probab. 36 (2004), §5.
* P. Boutaud and P. Maillard, *A revisited proof of the Seneta–Heyde norming for branching random
  walks under optimal assumptions*, arXiv:1902.05330v3, (1.1)–(1.2).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.BranchingRandomWalk

variable (L : Measure Family)

/-- The derivative weight `(x - n μₜ) wₙ(x)` of a particle at position `x` in generation `n`, where
`wₙ(x) = e^{-tx} / m(t)ⁿ` is its weight and `μₜ` is the mean of the tilted step law. It is the
summand of the derivative martingale. -/
noncomputable def derivativeWeight (t : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (x - n * ∫ y, y ∂stepLaw L t) * (weight L t n x).toReal

/-- The derivative martingale `Dₙ = ∑_{|u| = n} (V(u) - n μₜ) wₙ(V(u))`, as the integral of the
derivative weight against the population of generation `n`. -/
noncomputable def derivativeMartingale (t : ℝ) (n : ℕ) (ω : Environment) : ℝ :=
  ∫ x, derivativeWeight L t n x ∂population n ω

theorem derivativeWeight_def (t : ℝ) (n : ℕ) (x : ℝ) :
    derivativeWeight L t n x = (x - n * ∫ y, y ∂stepLaw L t) * (weight L t n x).toReal :=
  (rfl)

theorem derivativeMartingale_def (t : ℝ) (n : ℕ) (ω : Environment) :
    derivativeMartingale L t n ω = ∫ x, derivativeWeight L t n x ∂population n ω :=
  (rfl)

variable {L}

@[fun_prop]
theorem measurable_derivativeWeight (t : ℝ) (n : ℕ) : Measurable (derivativeWeight L t n) := by
  rw [show derivativeWeight L t n = _ from funext (derivativeWeight_def L t n)]
  fun_prop

@[simp] theorem derivativeWeight_zero (t x : ℝ) :
    derivativeWeight L t 0 x = x * Real.exp (-t * x) := by
  simp [derivativeWeight_def, (Real.exp_pos _).le]

/-- The derivative weights obey a Leibniz rule along a path:
`D_{n+k}(x + y) = wₙ(x) D_k(y) + Dₙ(x) w_k(y)`. -/
theorem derivativeWeight_add (t : ℝ) (n k : ℕ) (x y : ℝ) :
    derivativeWeight L t (n + k) (x + y) =
      (weight L t n x).toReal * derivativeWeight L t k y +
        derivativeWeight L t n x * (weight L t k y).toReal := by
  simp only [derivativeWeight_def, weight_add, ENNReal.toReal_mul]
  push_cast
  ring

@[simp] theorem derivativeMartingale_zero (t : ℝ) (ω : Environment) :
    derivativeMartingale L t 0 ω = 0 := by
  simp [derivativeMartingale_def]

/-- When `m(t) = 1` and the tilted step law is centred, the derivative weight is `x e^{-tx}`. -/
theorem derivativeWeight_eq_mul_exp {t : ℝ} (h1 : laplace L t = 1)
    (h0 : ∫ y, y ∂stepLaw L t = 0) (n : ℕ) (x : ℝ) :
    derivativeWeight L t n x = x * Real.exp (-t * x) := by
  simp [derivativeWeight_def, toReal_weight, h0, h1]

/-- When `m(t) = 1` and the tilted step law is centred, the derivative martingale is the signed
sum `∑_{|u| = n} V(u) e^{-tV(u)}`. -/
theorem derivativeMartingale_eq_integral_mul_exp {t : ℝ} (h1 : laplace L t = 1)
    (h0 : ∫ y, y ∂stepLaw L t = 0) (n : ℕ) (ω : Environment) :
    derivativeMartingale L t n ω = ∫ x, x * Real.exp (-t * x) ∂population n ω := by
  simp_rw [derivativeMartingale_def, derivativeWeight_eq_mul_exp h1 h0]

/-! ### Measurability -/

/-- The derivative martingale is adapted to the filtration of the families below each
generation. -/
theorem stronglyAdapted_derivativeMartingale (t : ℝ) :
    StronglyAdapted familyFiltration (derivativeMartingale L t) := fun n ↦ by
  -- The population of generation `n` as a kernel for the families below generation `n`.
  let κ : @Kernel Environment ℝ (familyFiltration n) _ :=
    @Kernel.mk _ _ (familyFiltration n) _ (population n) (measurable_population_familyFiltration n)
  exact StronglyMeasurable.integral_kernel (κ := κ)
    (measurable_derivativeWeight t n).stronglyMeasurable

@[fun_prop]
theorem measurable_derivativeMartingale (t : ℝ) (n : ℕ) :
    Measurable (derivativeMartingale L t n) :=
  ((stronglyAdapted_derivativeMartingale t n).mono (familyFiltration.le n)).measurable

/-! ### Outside the admissible range -/

/-- Outside the admissible range the derivative weights vanish at almost every particle: either
the weights vanish from generation one on, or the families are almost surely empty. -/
private theorem ae_ae_derivativeWeight_eq_zero {t : ℝ} (ht : ¬ Admissible L t) :
    ∀ᵐ ω ∂fieldLaw L, ∀ n, ∀ᵐ x ∂population n ω, derivativeWeight L t n x = 0 := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  rw [ae_all_iff]
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · refine ae_of_all _ fun ω ↦ ?_
    rw [population_zero, ae_dirac_eq]
    simp
  rw [admissible_def, not_and_or, not_not, not_not] at ht
  rcases ht with h0 | htop
  · -- The expected exponential moment `m(t)ⁿ` of generation `n` vanishes, so does the population.
    have hmeas : Measurable fun ω ↦
        ∫⁻ x, ENNReal.ofReal (Real.exp (-t * x)) ∂population n ω :=
      (Measure.measurable_lintegral (by fun_prop)).comp (measurable_population n)
    have h := lintegral_lintegral_exp_population (L := L) t n
    rw [h0, zero_pow hn.ne', lintegral_eq_zero_iff hmeas] at h
    filter_upwards [h] with ω hω
    rw [Pi.zero_apply, lintegral_eq_zero_iff (by fun_prop)] at hω
    filter_upwards [hω] with x hx
    rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
    exact absurd hx (Real.exp_pos _).not_ge
  · exact ae_of_all _ fun ω ↦ ae_of_all _ fun x ↦ by
      simp [derivativeWeight_def, weight_def, htop, hn.ne']

/-- Outside the admissible range the derivative martingale vanishes almost surely. -/
private theorem ae_derivativeMartingale_eq_zero {t : ℝ} (ht : ¬ Admissible L t) :
    ∀ᵐ ω ∂fieldLaw L, ∀ n, derivativeMartingale L t n ω = 0 := by
  filter_upwards [ae_ae_derivativeWeight_eq_zero ht] with ω hω n
  rw [derivativeMartingale_def, integral_congr_ae (hω n), integral_zero]

/-! ### Absolute summability -/

/-- The derivative weight is bounded in absolute value by the weight times the distance of the
position from `n μₜ`. -/
private theorem eNorm_derivativeWeight_le (t : ℝ) (n : ℕ) (x : ℝ) :
    ‖derivativeWeight L t n x‖ₑ ≤ weight L t n x * ‖x - n * ∫ y, y ∂stepLaw L t‖ₑ := by
  rw [derivativeWeight_def, eNorm_mul, mul_comm, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  gcongr
  exact ENNReal.ofReal_toReal_le

/-- **Absolute summability of the derivative martingale in mean.** If the tilted step law has a
first moment, the expected sum over generation `n` of the absolute values of the derivative
weights is finite. -/
theorem lintegral_lintegral_eNorm_derivativeWeight_lt_top {t : ℝ}
    (hm : Integrable (fun y ↦ y) (stepLaw L t)) (n : ℕ) :
    ∫⁻ ω, ∫⁻ x, ‖derivativeWeight L t n x‖ₑ ∂population n ω ∂fieldLaw L < ∞ := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  by_cases ht : Admissible L t
  swap
  · -- Almost every inner integral vanishes.
    have h : ∀ᵐ ω ∂fieldLaw L, ∫⁻ x, ‖derivativeWeight L t n x‖ₑ ∂population n ω = 0 := by
      filter_upwards [ae_ae_derivativeWeight_eq_zero ht] with ω hω
      rw [lintegral_congr_ae ((hω n).mono fun x hx ↦ by rw [hx, eNorm_zero]), lintegral_zero]
    rw [lintegral_congr_ae h, lintegral_zero]
    exact ENNReal.zero_lt_top
  have := isProbabilityMeasure_stepLaw ht
  -- By the many-to-one formula, the bound is the first absolute moment of the centred walk.
  have hS : Integrable (fun y : Fin n → ℝ ↦ ∑ i, y i - n * ∫ y, y ∂stepLaw L t)
      (Measure.pi fun _ : Fin n ↦ stepLaw L t) :=
    (integrable_finsetSum _ fun i _ ↦
      (measurePreserving_eval (fun _ : Fin n ↦ stepLaw L t) i).integrable_comp_of_integrable
        hm).sub (integrable_const _)
  calc ∫⁻ ω, ∫⁻ x, ‖derivativeWeight L t n x‖ₑ ∂population n ω ∂fieldLaw L
      ≤ ∫⁻ ω, ∫⁻ x, weight L t n x * ‖x - n * ∫ y, y ∂stepLaw L t‖ₑ ∂population n ω
          ∂fieldLaw L :=
        lintegral_mono fun ω ↦ lintegral_mono fun x ↦ eNorm_derivativeWeight_le t n x
    _ = ∫⁻ y, ‖∑ i, y i - n * ∫ y, y ∂stepLaw L t‖ₑ ∂Measure.pi fun _ : Fin n ↦ stepLaw L t :=
        lintegral_lintegral_weight_mul_population t n (by fun_prop)
    _ < ∞ := hS.2

/-- By Campbell's formula, a function whose absolute value has finite expected integral against
the population of generation `n` is integrable against the intensity of that population. -/
private theorem integrable_intensity_population {μ : Measure Environment} {n : ℕ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (Measure.intensity μ (population n)))
    (hfin : ∫⁻ ω, ∫⁻ x, ‖f x‖ₑ ∂population n ω ∂μ ≠ ∞) :
    Integrable f (Measure.intensity μ (population n)) :=
  ⟨hf, by
    rw [hasFiniteIntegral_def,
      Measure.lintegral_intensity (measurable_population n).aemeasurable hf.eNorm]
    exact hfin.lt_top⟩

/-- **Absolute summability of the derivative martingale.** If the tilted step law has a first
moment, then almost surely, for every `n`, the derivative weight is integrable against the
population of generation `n`: the sum defining `Dₙ` converges absolutely. -/
theorem ae_integrable_derivativeWeight {t : ℝ} (hm : Integrable (fun y ↦ y) (stepLaw L t)) :
    ∀ᵐ ω ∂fieldLaw L, ∀ n, Integrable (derivativeWeight L t n) (population n ω) := by
  rw [ae_all_iff]
  intro n
  have hi := integrable_intensity_population (measurable_derivativeWeight t n).aestronglyMeasurable
    (lintegral_lintegral_eNorm_derivativeWeight_lt_top hm n).ne
  rw [Measure.intensity_def] at hi
  exact ((Measure.integrable_bind_iff (measurable_population n).aemeasurable hi.1).1 hi).1

/-- If the tilted step law has a first moment, the derivative martingale is integrable. -/
theorem integrable_derivativeMartingale {t : ℝ} (hm : Integrable (fun y ↦ y) (stepLaw L t))
    (n : ℕ) : Integrable (derivativeMartingale L t n) (fieldLaw L) := by
  rw [show derivativeMartingale L t n = _ from funext (derivativeMartingale_def L t n)]
  exact Measure.integrable_integral_intensity (measurable_population n).aemeasurable
    (integrable_intensity_population (measurable_derivativeWeight t n).aestronglyMeasurable
      (lintegral_lintegral_eNorm_derivativeWeight_lt_top hm n).ne)

/-! ### The martingale property -/

/-- The children of a parent at `x` in generation `n` see the derivative weight as `wₙ(x)` times
the weight of their step times their centred position. -/
private theorem derivativeWeight_succ_add_eq (t : ℝ) (n : ℕ) (x y : ℝ) :
    derivativeWeight L t (n + 1) (x + y) = (weight L t n x).toReal *
      ((weight L t 1 y).toReal • (x + y - (n + 1) * ∫ z, z ∂stepLaw L t)) := by
  rw [derivativeWeight_add, derivativeWeight_def L t 1, derivativeWeight_def L t n, smul_eq_mul]
  push_cast
  ring

/-- If the tilted step law has a first moment, the derivative weights of the children of a parent
at `x` in generation `n` are integrable against the offspring intensity. -/
theorem integrable_derivativeWeight_succ_add {t : ℝ}
    (hm : Integrable (fun y ↦ y) (stepLaw L t)) (n : ℕ) (x : ℝ) :
    Integrable (fun y ↦ derivativeWeight L t (n + 1) (x + y)) (intensity L) := by
  simp_rw [derivativeWeight_succ_add_eq]
  exact (integrable_stepLaw_iff.1
    (((integrable_const x).add hm).sub (integrable_const _))).const_mul _

/-- **The derivative weights are harmonic.** At an admissible parameter with a first moment of the
tilted step law, the children of a parent at `x` in generation `n` carry, in expectation, its
derivative weight: `∫ D_{n+1}(x + y) λ(dy) = Dₙ(x)`. -/
theorem integral_derivativeWeight_succ_add {t : ℝ} (ht : Admissible L t)
    (hm : Integrable (fun y ↦ y) (stepLaw L t)) (n : ℕ) (x : ℝ) :
    ∫ y, derivativeWeight L t (n + 1) (x + y) ∂intensity L = derivativeWeight L t n x := by
  have := isProbabilityMeasure_stepLaw ht
  set μ := ∫ y, y ∂stepLaw L t
  have hxy : Integrable (fun y ↦ x + y) (stepLaw L t) := (integrable_const x).add hm
  have hmean : ∫ y, x + y - (n + 1) * μ ∂stepLaw L t = x - n * μ := by
    rw [integral_sub hxy (integrable_const _), integral_add (integrable_const x) hm]
    simp only [integral_const, probReal_univ, one_smul, μ]
    ring
  -- Integrate against the tilted step law.
  simp_rw [derivativeWeight_succ_add_eq]
  rw [integral_const_mul, ← integral_withDensity_eq_integral_toReal_smul (measurable_weight t 1)
    (ae_weight_lt_top t 1), ← stepLaw_eq_withDensity, hmean, derivativeWeight_def]
  ring

/-- The harmonicity `integral_derivativeWeight_succ_add`, stated for the positive and negative
parts in `[0, ∞]`. -/
private theorem lintegral_ofReal_derivativeWeight_succ_add {t : ℝ} (ht : Admissible L t)
    (hm : Integrable (fun y ↦ y) (stepLaw L t)) (n : ℕ) (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (derivativeWeight L t (n + 1) (x + y)) ∂intensity L +
        ENNReal.ofReal (-derivativeWeight L t n x) =
      ∫⁻ y, ENNReal.ofReal (-derivativeWeight L t (n + 1) (x + y)) ∂intensity L +
        ENNReal.ofReal (derivativeWeight L t n x) := by
  have hi := integrable_derivativeWeight_succ_add hm n x
  have hI := integral_derivativeWeight_succ_add ht hm n x
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi] at hI
  -- Both parts are finite, so the identity can be checked after conversion to the reals.
  have ha : ∫⁻ y, ENNReal.ofReal (derivativeWeight L t (n + 1) (x + y)) ∂intensity L ≠ ∞ :=
    hi.lintegral_lt_top.ne
  have hb : ∫⁻ y, ENNReal.ofReal (-derivativeWeight L t (n + 1) (x + y)) ∂intensity L ≠ ∞ :=
    hi.neg.lintegral_lt_top.ne
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add ha ENNReal.ofReal_ne_top, ENNReal.toReal_add hb ENNReal.ofReal_ne_top]
  rcases le_total 0 (derivativeWeight L t n x) with hr | hr
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 hr), ENNReal.toReal_ofReal hr, ENNReal.toReal_zero]
    linarith
  · rw [ENNReal.ofReal_of_nonpos hr, ENNReal.toReal_ofReal (neg_nonneg.2 hr), ENNReal.toReal_zero]
    linarith

/-- An integral against the population whose absolute value has finite expectation splits into
its positive and negative parts. -/
private theorem integral_integral_population_eq {μ : Measure Environment} {n : ℕ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (Measure.intensity μ (population n)))
    (hfin : ∫⁻ ω, ∫⁻ x, ‖f x‖ₑ ∂population n ω ∂μ ≠ ∞) :
    ∫ ω, ∫ x, f x ∂population n ω ∂μ =
      (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (f x) ∂population n ω ∂μ).toReal -
        (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (-f x) ∂population n ω ∂μ).toReal := by
  have hN := (measurable_population n).aemeasurable (μ := μ)
  have hi := integrable_intensity_population hf hfin
  rw [← Measure.integral_intensity hN hi, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    Measure.lintegral_intensity hN hf.aemeasurable.ennreal_ofReal,
    Measure.lintegral_intensity (f := fun x ↦ ENNReal.ofReal (-f x)) hN
      hf.aemeasurable.neg.ennreal_ofReal]

/-- **The martingale identity.** If the tilted step law has a first moment, then on every event of
the families below generation `n`, the derivative martingale at generation `n + 1` has the same
integral as at generation `n`. -/
theorem setIntegral_derivativeMartingale_succ {t : ℝ}
    (hm : Integrable (fun y ↦ y) (stepLaw L t)) {n : ℕ} {A : Set Environment}
    (hA : MeasurableSet[familyFiltration n] A) :
    ∫ ω in A, derivativeMartingale L t (n + 1) ω ∂fieldLaw L =
      ∫ ω in A, derivativeMartingale L t n ω ∂fieldLaw L := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  by_cases ht : Admissible L t
  swap
  · have h := ae_restrict_of_ae (s := A) (ae_derivativeMartingale_eq_zero ht)
    rw [integral_congr_ae (h.mono fun ω hω ↦ hω (n + 1)),
      integral_congr_ae (h.mono fun ω hω ↦ hω n)]
  -- The positive and negative parts of the generation sums, integrated over `A`.
  set P : ℕ → ℝ≥0∞ := fun k ↦
    ∫⁻ ω in A, ∫⁻ x, ENNReal.ofReal (derivativeWeight L t k x) ∂population k ω ∂fieldLaw L
  set N : ℕ → ℝ≥0∞ := fun k ↦
    ∫⁻ ω in A, ∫⁻ x, ENNReal.ofReal (-derivativeWeight L t k x) ∂population k ω ∂fieldLaw L
  have hfin (k : ℕ) :
      ∫⁻ ω in A, ∫⁻ x, ‖derivativeWeight L t k x‖ₑ ∂population k ω ∂fieldLaw L ≠ ∞ :=
    ne_top_of_le_ne_top (lintegral_lintegral_eNorm_derivativeWeight_lt_top hm k).ne
      (setLIntegral_le_lintegral _ _)
  have hP (k : ℕ) : P k ≠ ∞ := ne_top_of_le_ne_top (hfin k)
    (lintegral_mono fun ω ↦ lintegral_mono fun x ↦ Real.ofReal_le_eNorm _)
  have hN (k : ℕ) : N k ≠ ∞ := ne_top_of_le_ne_top (hfin k)
    (lintegral_mono fun ω ↦ lintegral_mono fun x ↦
      (Real.ofReal_le_eNorm _).trans_eq (eNorm_neg _))
  have hmeas {g : ℝ → ℝ≥0∞} (hg : Measurable g) : Measurable fun ω ↦ ∫⁻ x, g x ∂population n ω :=
    (Measure.measurable_lintegral hg).comp (measurable_population n)
  -- Conditioning on the first `n` generations, the harmonicity of the derivative weights gives
  -- `P (n + 1) + N n = N (n + 1) + P n`.
  have key : P (n + 1) + N n = N (n + 1) + P n := by
    simp only [P, N]
    rw [setLIntegral_lintegral_population_succ hA (by fun_prop),
      setLIntegral_lintegral_population_succ hA (by fun_prop),
      ← lintegral_add_left (hmeas (by fun_prop)), ← lintegral_add_left (hmeas (by fun_prop))]
    refine lintegral_congr fun ω ↦ ?_
    rw [← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop)]
    simp_rw [lintegral_ofReal_derivativeWeight_succ_add ht hm]
  simp_rw [derivativeMartingale_def]
  rw [integral_integral_population_eq (measurable_derivativeWeight t _).aestronglyMeasurable
      (hfin _),
    integral_integral_population_eq (measurable_derivativeWeight t _).aestronglyMeasurable
      (hfin _)]
  have h := congrArg ENNReal.toReal key
  rw [ENNReal.toReal_add (hP _) (hN _), ENNReal.toReal_add (hN _) (hP _)] at h
  simp only [P, N] at h
  linarith

/-- **The derivative martingale.** If the tilted step law has a first moment, then
`Dₙ = ∑_{|u| = n} (V(u) - n μₜ) wₙ(V(u))` is a martingale for the filtration of the families below
each generation. -/
theorem martingale_derivativeMartingale {t : ℝ} (hm : Integrable (fun y ↦ y) (stepLaw L t)) :
    Martingale (derivativeMartingale L t) familyFiltration (fieldLaw L) := by
  by_cases hL : IsProbabilityMeasure L
  · exact martingale_of_setIntegral_eq_succ (stronglyAdapted_derivativeMartingale t)
      (integrable_derivativeMartingale hm) fun n _ hA ↦
        (setIntegral_derivativeMartingale_succ hm hA).symm
  · rw [fieldLaw_eq_zero hL]
    exact martingale_of_setIntegral_eq_succ (stronglyAdapted_derivativeMartingale t)
      (fun _ ↦ integrable_zero_measure) fun _ _ _ ↦ by simp

/-- If the tilted step law has a first moment, the derivative martingale has mean zero. -/
theorem integral_derivativeMartingale {t : ℝ} (hm : Integrable (fun y ↦ y) (stepLaw L t))
    (n : ℕ) : ∫ ω, derivativeMartingale L t n ω ∂fieldLaw L = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← setIntegral_univ, setIntegral_derivativeMartingale_succ hm MeasurableSet.univ,
      setIntegral_univ, ih]

end TauCeti.BranchingRandomWalk
