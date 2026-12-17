/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Telegraph.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Mean and second moment of the telegraph process

Let the holding times `T 0, T 1, …` be independent with the exponential law of rate `a`, so that
the number `N_t` of switches up to time `t` is a Poisson process of rate `a`, and let `V` and `X`
be the velocity and the position of the telegraph process with speed `c` and initial sign `σ`
(`TauCeti.Probability.telegraphVelocity`, `TauCeti.Probability.telegraphPosition`). This file
computes, at times `s, u, t ≥ 0`,

* `E V_t = c E[σ] e^(-2at)` and `E X_t = c E[σ] (1 - e^(-2at)) / (2a)` when `σ` is independent of
  the holding times;
* `E[V_s V_u] = c² e^(-2a|u - s|)` and `E X_t² = (c² / a) (t - (1 - e^(-2at)) / (2a))` when
  `σ = ±1`.

The second moment is `c² t² + O(t³)` for small `t` (ballistic motion) and `(c² / a) t + O(1)` for
large `t` (diffusive motion). The decay rate `2a` of the correlations comes from the Poisson law
of the increments of the count: `E[(-1)^(N_u - N_s)] = e^(-2a(u - s))` for `s ≤ u`. The moments
of the position follow by Fubini's theorem.

## Main statements

* `TauCeti.Probability.integral_telegraphVelocity`: `E V_t = c E[σ] e^(-2at)`.
* `TauCeti.Probability.integral_telegraphVelocity_mul_telegraphVelocity`:
  `E[V_s V_u] = c² e^(-2a|u - s|)`.
* `TauCeti.Probability.integral_telegraphPosition`: `E X_t = c E[σ] (1 - e^(-2at)) / (2a)`.
* `TauCeti.Probability.integral_telegraphPosition_sq`:
  `E X_t² = (c² / a) (t - (1 - e^(-2at)) / (2a))`.

## References

* Stefano M. Iacus and Nakahiro Yoshida, *Estimation for the discretely observed telegraph
  process*, arXiv:math/0612784v1 (2006), §2, (2.1) and (2.2), for the symmetric start, crediting
  Enzo Orsingher, *Probability law, flow function, maximum distribution of wave-governed random
  motions and their connections with Kirchoff's laws*, Stochastic Process. Appl. 34 (1990).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Interval

namespace TauCeti.Probability

/-! ### Exponential integrals -/

/-- The integral of `u ↦ e^(ku - d)` over `[a, b]`. -/
private theorem integral_exp_mul_sub {k : ℝ} (hk : k ≠ 0) (d a b : ℝ) :
    ∫ u in a..b, Real.exp (k * u - d) = (Real.exp (k * b - d) - Real.exp (k * a - d)) / k := by
  rw [intervalIntegral.integral_comp_mul_sub (f := Real.exp) hk d, integral_exp, smul_eq_mul,
    inv_mul_eq_div]

/-- For `0 ≤ s ≤ t`, `∫₀ᵗ e^(-k|s - u|) du = (2 - e^(-ks) - e^(-k(t - s))) / k`. -/
private theorem integral_exp_neg_mul_abs_sub {k : ℝ} (hk : k ≠ 0) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    ∫ u in (0 : ℝ)..t, Real.exp (-(k * |s - u|)) =
      (2 - Real.exp (-(k * s)) - Real.exp (-(k * (t - s)))) / k := by
  have hc : Continuous fun u ↦ Real.exp (-(k * |s - u|)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := s) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h₁ : ∫ u in (0 : ℝ)..s, Real.exp (-(k * |s - u|)) =
      ∫ u in (0 : ℝ)..s, Real.exp (k * u - k * s) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hs] at hu
    simp only [abs_of_nonneg (sub_nonneg.2 hu.2)]
    ring_nf
  have h₂ : ∫ u in s..t, Real.exp (-(k * |s - u|)) =
      ∫ u in s..t, Real.exp (-k * u - -k * s) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hst] at hu
    simp only [abs_of_nonpos (sub_nonpos.2 hu.1)]
    ring_nf
  rw [h₁, h₂, integral_exp_mul_sub hk, integral_exp_mul_sub (neg_ne_zero.2 hk)]
  simp only [sub_self, Real.exp_zero]
  field_simp
  ring_nf

/-- `∫₀ᵗ ∫₀ᵗ e^(-k|s - u|) du ds = 2 (t - (1 - e^(-kt)) / k) / k` for `t ≥ 0`. -/
private theorem integral_integral_exp_neg_mul_abs_sub {k : ℝ} (hk : k ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t, Real.exp (-(k * |s - u|)) =
      2 * (t - (1 - Real.exp (-(k * t))) / k) / k := by
  have h : EqOn (fun s ↦ ∫ u in (0 : ℝ)..t, Real.exp (-(k * |s - u|)))
      (fun s ↦ (2 - Real.exp (-k * s - 0) - Real.exp (k * s - k * t)) / k) (uIcc 0 t) := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    simp only [integral_exp_neg_mul_abs_sub hk hs.1 hs.2]
    ring_nf
  have hc₁ : Continuous fun s ↦ Real.exp (-k * s - 0) := by fun_prop
  have hc₂ : Continuous fun s ↦ Real.exp (k * s - k * t) := by fun_prop
  have hc₃ : Continuous fun s ↦ 2 - Real.exp (-k * s - 0) := by fun_prop
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hc₃.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const (hc₁.intervalIntegrable _ _),
    integral_exp_mul_sub (neg_ne_zero.2 hk), integral_exp_mul_sub hk,
    intervalIntegral.integral_const]
  simp only [mul_zero, sub_zero, sub_self, Real.exp_zero, smul_eq_mul]
  field_simp
  ring_nf

/-! ### Correlations of the velocity -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {a : ℝ≥0}
  {σ : Ω → ℝ}

/-- A sign independent of the holding times is independent of the unit-speed velocity, which is a
function of the holding times. -/
private theorem indepFun_telegraphVelocity_one (hσT : IndepFun σ (fun ω n ↦ T n ω) P) (t : ℝ) :
    IndepFun σ (telegraphVelocity 1 (fun _ ↦ 1) T t) P := by
  have hG : Measurable (telegraphVelocity 1 (fun _ ↦ 1) (fun n (w : ℕ → ℝ≥0) ↦ w n) t) :=
    measurable_telegraphVelocity (fun n ↦ measurable_pi_apply n) measurable_const t
  have hcomp : telegraphVelocity 1 (fun _ ↦ 1) T t =
      telegraphVelocity 1 (fun _ ↦ 1) (fun n (w : ℕ → ℝ≥0) ↦ w n) t ∘ fun ω n ↦ T n ω :=
    funext fun ω ↦ telegraphVelocity_comp 1 (fun _ ↦ 1) (fun n (w : ℕ → ℝ≥0) ↦ w n)
      (fun ω n ↦ T n ω) t ω
  rw [hcomp]
  exact hσT.comp measurable_id hG

/-- A sign independent of the holding times is independent of the unit-speed position, which is a
function of the holding times. -/
private theorem indepFun_telegraphPosition_one (hσT : IndepFun σ (fun ω n ↦ T n ω) P) (t : ℝ) :
    IndepFun σ (telegraphPosition 1 (fun _ ↦ 1) T t) P := by
  have hG : Measurable (telegraphPosition 1 (fun _ ↦ 1) (fun n (w : ℕ → ℝ≥0) ↦ w n) t) :=
    measurable_telegraphPosition (fun n ↦ measurable_pi_apply n) measurable_const t
  have hcomp : telegraphPosition 1 (fun _ ↦ 1) T t =
      telegraphPosition 1 (fun _ ↦ 1) (fun n (w : ℕ → ℝ≥0) ↦ w n) t ∘ fun ω n ↦ T n ω :=
    funext fun ω ↦ telegraphPosition_comp 1 (fun _ ↦ 1) (fun n (w : ℕ → ℝ≥0) ↦ w n)
      (fun ω n ↦ T n ω) t ω
  rw [hcomp]
  exact hσT.comp measurable_id hG

/-- **Mean of the velocity.** For independent exponential holding times of rate `a` and an initial
sign `σ` independent of them, `E V_t = c E[σ] e^(-2at)` at every time `t ≥ 0`. -/
theorem integral_telegraphVelocity (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P) (hσ : AEMeasurable σ P)
    (hσT : IndepFun σ (fun ω n ↦ T n ω) P) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, telegraphVelocity c σ T t ω ∂P = c * (∫ ω, σ ω ∂P) * Real.exp (-(2 * a * t)) := by
  have hε : ∫ ω, telegraphVelocity 1 (fun _ ↦ 1) T t ω ∂P = Real.exp (-(2 * a * t)) := by
    have h := congrFun
      (hasLaw_renewalCountNat_poissonMeasure hindep hlaw t.toNNReal).pgf_poissonMeasure (-1)
    simp only [pgf_def] at h
    simp only [telegraphVelocity_def, one_mul, h, NNReal.coe_mul, Real.coe_toNNReal _ ht]
    ring_nf
  simp_rw [telegraphVelocity_eq_mul c σ T t, mul_assoc]
  rw [integral_const_mul, (indepFun_telegraphVelocity_one hσT t).integral_fun_mul_eq_mul_integral
    hσ.aestronglyMeasurable
    (measurable_telegraphVelocity hT measurable_const t).aestronglyMeasurable, hε]
  ring_nf

/-- The correlation `E[V_s V_u] = e^(-2a(u - s))` of the unit-speed velocity for `0 ≤ s ≤ u`: the
product of the signs is `(-1)^(N_u - N_s)`, and `N_u - N_s` is Poisson of mean `a (u - s)`. -/
private theorem integral_telegraphVelocity_one_mul_of_le (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P) (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    ∫ ω, telegraphVelocity 1 (fun _ ↦ 1) T s ω * telegraphVelocity 1 (fun _ ↦ 1) T u ω ∂P =
      Real.exp (-(2 * a * (u - s))) := by
  have hle : s.toNNReal ≤ u.toNNReal := Real.toNNReal_le_toNNReal hsu
  have hprod (ω : Ω) : telegraphVelocity 1 (fun _ ↦ 1) T s ω *
      telegraphVelocity 1 (fun _ ↦ 1) T u ω =
      (-1 : ℝ) ^ (renewalCountNat T u.toNNReal ω - renewalCountNat T s.toNNReal ω) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (monotone_renewalCountNat T ω hle)
    simp only [telegraphVelocity_def, one_mul, hd, Nat.add_sub_cancel_left, pow_add, ← mul_assoc,
      ← mul_pow]
    simp
  have h := congrFun (hasLaw_renewalCountNat_sub_renewalCountNat_poissonMeasure hT hindep hlaw
    s.toNNReal u.toNNReal).pgf_poissonMeasure (-1)
  simp only [pgf_def] at h
  simp only [hprod, h, NNReal.coe_mul, NNReal.coe_sub hle, Real.coe_toNNReal _ hs,
    Real.coe_toNNReal _ (hs.trans hsu)]
  ring_nf

/-- **Correlations of the velocity.** For independent exponential holding times of rate `a` and an
initial sign `σ = ±1`, `E[V_s V_u] = c² e^(-2a|u - s|)` at all times `s, u ≥ 0`. -/
theorem integral_telegraphVelocity_mul_telegraphVelocity (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P) (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P)
    (hσ : ∀ᵐ ω ∂P, σ ω = 1 ∨ σ ω = -1) (c : ℝ) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    ∫ ω, telegraphVelocity c σ T s ω * telegraphVelocity c σ T u ω ∂P =
      c ^ 2 * Real.exp (-(2 * a * |u - s|)) := by
  have h : ∀ᵐ ω ∂P, telegraphVelocity c σ T s ω * telegraphVelocity c σ T u ω =
      c ^ 2 * (telegraphVelocity 1 (fun _ ↦ 1) T s ω * telegraphVelocity 1 (fun _ ↦ 1) T u ω) := by
    filter_upwards [hσ] with ω hω
    rw [telegraphVelocity_eq_mul c σ T s, telegraphVelocity_eq_mul c σ T u]
    rcases hω with h | h <;> rw [h] <;> ring
  rw [integral_congr_ae h, integral_const_mul]
  rcases le_total s u with hsu | hus
  · rw [integral_telegraphVelocity_one_mul_of_le hT hindep hlaw hs hsu,
      abs_of_nonneg (sub_nonneg.2 hsu)]
  · simp_rw [mul_comm (telegraphVelocity 1 (fun _ ↦ 1) T s _)]
    rw [integral_telegraphVelocity_one_mul_of_le hT hindep hlaw hu hus,
      abs_of_nonpos (sub_nonpos.2 hus), neg_sub]

/-! ### Moments of the position -/

/-- **Fubini's theorem for the unit-speed position.** For a bounded measurable `g`,
`E[X_t g] = ∫₀ᵗ E[V_s g] ds`. -/
private theorem integral_telegraphPosition_one_mul [IsFiniteMeasure P]
    (hT : ∀ n, Measurable (T n)) {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hgC : ∀ ω, |g ω| ≤ C)
    (t : ℝ) :
    ∫ ω, telegraphPosition 1 (fun _ ↦ 1) T t ω * g ω ∂P =
      ∫ s in (0 : ℝ)..t, ∫ ω, telegraphVelocity 1 (fun _ ↦ 1) T s ω * g ω ∂P := by
  have : IsFiniteMeasure (volume.restrict (Ι (0 : ℝ) t)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hint : Integrable (Function.uncurry fun s ω ↦ telegraphVelocity 1 (fun _ ↦ 1) T s ω * g ω)
      ((volume.restrict (Ι (0 : ℝ) t)).prod P) := by
    refine Integrable.of_bound ?_ C (ae_of_all _ fun p ↦ ?_)
    · exact ((measurable_uncurry_telegraphVelocity hT measurable_const).mul
        (hg.comp measurable_snd)).aestronglyMeasurable
    · obtain ⟨s, ω⟩ := p
      simpa [Real.norm_eq_abs, abs_mul] using hgC ω
  rw [intervalIntegral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [telegraphPosition_def, intervalIntegral.integral_mul_const]

/-- **Mean of the position.** For independent exponential holding times of rate `a` and an initial
sign `σ` independent of them, `E X_t = c E[σ] (1 - e^(-2at)) / (2a)` at every time `t ≥ 0`. -/
theorem integral_telegraphPosition (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P) (hσ : AEMeasurable σ P)
    (hσT : IndepFun σ (fun ω n ↦ T n ω) P) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, telegraphPosition c σ T t ω ∂P =
      c * (∫ ω, σ ω ∂P) * (1 - Real.exp (-(2 * a * t))) / (2 * a) := by
  have := hindep.isProbabilityMeasure
  have ha : (0 : ℝ) < a := by exact_mod_cast pos_of_hasLaw_expMeasure (hlaw 0)
  have hY : ∫ ω, telegraphPosition 1 (fun _ ↦ 1) T t ω ∂P =
      (1 - Real.exp (-(2 * a * t))) / (2 * a) := by
    have h := integral_telegraphPosition_one_mul (P := P) hT (g := fun _ ↦ 1) measurable_const
      (C := 1) (by simp) t
    have hε : EqOn (fun s ↦ ∫ ω, telegraphVelocity 1 (fun _ ↦ 1) T s ω * 1 ∂P)
        (fun s ↦ Real.exp (-(2 * a) * s - 0)) (uIcc 0 t) := by
      intro s hs
      rw [uIcc_of_le ht] at hs
      simpa [neg_mul] using integral_telegraphVelocity hT hindep hlaw aemeasurable_const
        (indepFun_const_left 1 _) 1 hs.1
    simp only [mul_one] at h hε
    rw [h, intervalIntegral.integral_congr hε, integral_exp_mul_sub (neg_ne_zero.2 (by positivity))]
    simp only [mul_zero, sub_zero, Real.exp_zero]
    field_simp
    ring_nf
  simp_rw [telegraphPosition_eq_mul c σ T t, mul_assoc]
  rw [integral_const_mul, (indepFun_telegraphPosition_one hσT t).integral_fun_mul_eq_mul_integral
    hσ.aestronglyMeasurable
    (measurable_telegraphPosition hT measurable_const t).aestronglyMeasurable, hY]
  ring_nf

/-- **Second moment of the position.** For independent exponential holding times of rate `a` and
an initial sign `σ = ±1`, `E X_t² = (c² / a) (t - (1 - e^(-2at)) / (2a))` at every time `t ≥ 0`. -/
theorem integral_telegraphPosition_sq (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P)
    (hσ : ∀ᵐ ω ∂P, σ ω = 1 ∨ σ ω = -1) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, telegraphPosition c σ T t ω ^ 2 ∂P =
      c ^ 2 / a * (t - (1 - Real.exp (-(2 * a * t))) / (2 * a)) := by
  have := hindep.isProbabilityMeasure
  have ha : (0 : ℝ) < a := by exact_mod_cast pos_of_hasLaw_expMeasure (hlaw 0)
  have hY := measurable_telegraphPosition (c := 1) (σ := fun _ ↦ 1) hT measurable_const t
  have hYb (ω : Ω) : |telegraphPosition 1 (fun _ ↦ 1) T t ω| ≤ t := by
    simpa [abs_of_nonneg ht] using abs_telegraphPosition_le 1 (fun _ ↦ 1) T t ω
  have h : ∀ᵐ ω ∂P, telegraphPosition c σ T t ω ^ 2 =
      c ^ 2 * (telegraphPosition 1 (fun _ ↦ 1) T t ω * telegraphPosition 1 (fun _ ↦ 1) T t ω) := by
    filter_upwards [hσ] with ω hω
    rw [telegraphPosition_eq_mul]
    rcases hω with h | h <;> rw [h] <;> ring
  -- `E[V_s X_t] = ∫₀ᵗ E[V_u V_s] du = ∫₀ᵗ e^(-2a|s - u|) du` for `s ∈ [0, t]`.
  have hin : EqOn (fun s ↦ ∫ ω, telegraphVelocity 1 (fun _ ↦ 1) T s ω *
        telegraphPosition 1 (fun _ ↦ 1) T t ω ∂P)
      (fun s ↦ ∫ u in (0 : ℝ)..t, Real.exp (-(2 * a * |s - u|))) (uIcc 0 t) := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    simp only [mul_comm (telegraphVelocity 1 (fun _ ↦ 1) T s _)]
    rw [integral_telegraphPosition_one_mul hT (measurable_telegraphVelocity hT measurable_const s)
      (C := 1) (by simp)]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le ht] at hu
    simpa using integral_telegraphVelocity_mul_telegraphVelocity hT hindep hlaw
      (ae_of_all _ fun _ ↦ Or.inl rfl) 1 hu.1 hs.1
  rw [integral_congr_ae h, integral_const_mul, integral_telegraphPosition_one_mul hT hY hYb,
    intervalIntegral.integral_congr hin, integral_integral_exp_neg_mul_abs_sub (by positivity) ht]
  field_simp

end TauCeti.Probability
