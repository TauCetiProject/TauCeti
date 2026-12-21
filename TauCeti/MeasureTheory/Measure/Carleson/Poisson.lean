/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
public import TauCeti.MeasureTheory.Measure.Carleson.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling.Strong
import TauCeti.MeasureTheory.Integral.MaximalFunction.RadialKernel

/-!
# The Poisson test for Carleson measures

This file proves the **Poisson test** characterizing Carleson measures on the upper half-space
`ℝⁿ × (0, ∞)` (where `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume`):
for every `1 < p < ∞`, a measure `ν` on `ℝⁿ × ℝ` supported on `{q | 0 < q.2}` is a Carleson
measure if and only if the Poisson extension `f ↦ P_t * f` is bounded from `L^p(ℝⁿ)` to
`L^p(ν)`.

## Main declarations

* `TauCeti.Carleson.isDoubling_addHaar`: every additive Haar measure on a finite-dimensional real
  normed
  space is doubling with constant `2 ^ finrank ℝ E`.
* `TauCeti.Carleson.poissonKernel`: the normalized Euclidean Poisson kernel
  `P_t(x) = c_n t (t² + ‖x‖²)^{-(n+1)/2}` with `∫ P_t = 1` for `t > 0`.
* `TauCeti.Carleson.poissonExtension`: the Poisson extension `(y, t) ↦ ∫ z, P_t(y - z) • f z`.
* `TauCeti.Carleson.nontangentialMaximal_poissonExtension_le`: the pointwise bound
  `N(P_t * f) x ≤ 2 ^ (n + 1) * M_u f x`.
* `TauCeti.Carleson.lintegral_enorm_poissonExtension_rpow_le`: Carleson's `L^p` embedding for the
  Poisson extension (`1 < p < ∞`).
* `TauCeti.Carleson.carlesonNorm_le_of_poissonExtension_bound`: the converse direction, testing on
  indicators `1_{B(x, 2r)}`.
* `TauCeti.Carleson.isCarlesonMeasure_iff_poissonExtension`: the combined characterization for
  `1 < p < ∞`.

## References

* L. Carleson, *Interpolations by bounded analytic functions and the corona problem*, Ann. of
  Math. (2) **76** (1962), 547–559.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.2.
-/

public section

namespace TauCeti.Carleson

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

/-- Every additive Haar measure on a finite-dimensional real normed space is doubling with
constant `2 ^ finrank ℝ E`. -/
theorem isDoubling_addHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    IsDoubling μ (2 ^ finrank ℝ E) := by
  rw [isDoubling_iff]
  intro x r
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr, ball_eq_empty.2 (by linarith : 2 * r ≤ 0)]
  · rcases subsingleton_or_nontrivial E with hsub | hnt
    · have h1 : ball x (2 * r) = univ := eq_univ_of_forall fun y => by
        simp [Subsingleton.elim y x, hr]
      have h2 : ball x r = univ := eq_univ_of_forall fun y => by
        simp [Subsingleton.elim y x, hr]
      rw [h1, h2, finrank_zero_of_subsingleton]
      simp
    · rw [Measure.addHaar_ball μ (x := x) (r := 2 * r) (by positivity),
        Measure.addHaar_ball μ (x := x) (r := r) hr.le]
      rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, mul_assoc]
      simp

section PoissonKernel

variable {n : ℕ}

private theorem integrable_poissonProfile (n : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have h := integrable_rpow_neg_one_add_norm_sq
    (E := EuclideanSpace ℝ (Fin n)) (μ := volume) (r := (n : ℝ) + 1) (by simp)
  refine h.congr (.of_forall fun y => ?_)
  ring_nf

private theorem integral_poissonProfile_pos (n : ℕ) :
    0 < ∫ y : EuclideanSpace ℝ (Fin n), (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := by
  refine integral_pos_of_integrable_nonneg_ne_zero
    (x := (0 : EuclideanSpace ℝ (Fin n)))
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun y =>
      Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2)))
    (integrable_poissonProfile n)
    (fun y => Real.rpow_nonneg (by positivity) _)
    (by simp)

/-- The normalization constant `c_n` of the `n`-dimensional Euclidean Poisson kernel, chosen so
that `∫ x, poissonKernel t x = 1` for all `t > 0`. -/
noncomputable def poissonConst (n : ℕ) : ℝ :=
  (∫ y : EuclideanSpace ℝ (Fin n), (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) + 1) / 2))⁻¹

/-- Unfolding lemma for `TauCeti.Carleson.poissonConst`. -/
theorem poissonConst_def (n : ℕ) :
    poissonConst n = (∫ y : EuclideanSpace ℝ (Fin n), (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) + 1) / 2))⁻¹ :=
  (rfl)

/-- The Poisson normalizing constant is positive. -/
theorem poissonConst_pos (n : ℕ) : 0 < poissonConst n :=
  inv_pos.2 (integral_poissonProfile_pos n)

/-- The normalized Euclidean **Poisson kernel** on `ℝⁿ`:
`P_t(x) = c_n t (t² + ‖x‖²)^{-(n+1)/2}`. -/
noncomputable def poissonKernel (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  poissonConst n * t * (t ^ 2 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)

/-- Unfolding lemma for `TauCeti.Carleson.poissonKernel`. -/
theorem poissonKernel_def (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    poissonKernel t x = poissonConst n * t * (t ^ 2 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := (rfl)

/-- The Poisson kernel is nonnegative for nonnegative height. -/
theorem poissonKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ poissonKernel t x :=
  mul_nonneg (mul_nonneg (poissonConst_pos n).le ht) (Real.rpow_nonneg (by positivity) _)

/-- The Poisson kernel is positive for positive height. -/
theorem poissonKernel_pos {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    0 < poissonKernel t x :=
  mul_pos (mul_pos (poissonConst_pos n) ht) (Real.rpow_pos_of_pos (by positivity) _)

/-- Scaling: `poissonKernel t (t • x) = t ^ (-n) * poissonKernel 1 x` for `0 < t`. -/
theorem poissonKernel_scaling {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    poissonKernel t (t • x) = t ^ (-(n : ℝ)) * poissonKernel 1 x := by
  simp only [poissonKernel_def, one_pow, mul_one, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
  have hfac : t ^ 2 + t ^ 2 * ‖x‖ ^ 2 = t ^ 2 * (1 + ‖x‖ ^ 2) := by ring
  rw [hfac, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, Nat.cast_ofNat]
  have hexp : (2 : ℝ) * (-((n : ℝ) + 1) / 2) = -((n : ℝ) + 1) := by ring
  rw [hexp]
  have ht1 : t * t ^ (-((n : ℝ) + 1)) = t ^ (-(n : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht]
    ring_nf
  calc poissonConst n * t * (t ^ (-((n : ℝ) + 1)) * (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1) / 2))
      = poissonConst n * (t * t ^ (-((n : ℝ) + 1))) *
          (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := by ring
    _ = t ^ (-(n : ℝ)) * (poissonConst n * (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)) := by
        rw [ht1]; ring

private theorem integrable_poissonKernel {t : ℝ} (ht : 0 < t) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) => poissonKernel t z) volume := by
  have hsc : Integrable (fun z : EuclideanSpace ℝ (Fin n) => poissonKernel 1 z) volume :=
    ((integrable_poissonProfile n).const_mul (poissonConst n)).congr
      (.of_forall fun z => by simp [poissonKernel_def])
  have hcomp : Integrable (fun z : EuclideanSpace ℝ (Fin n) =>
      poissonKernel 1 (t⁻¹ • z)) volume :=
    hsc.comp_smul (inv_ne_zero ht.ne')
  refine (hcomp.const_mul (t ^ (-(n : ℝ)))).congr (.of_forall fun z => ?_)
  have hz := poissonKernel_scaling ht (t⁻¹ • z)
  rw [smul_inv_smul₀ ht.ne'] at hz
  exact hz.symm

/-- For every `t > 0`, the Poisson kernel has total mass `1`. -/
theorem integral_poissonKernel {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin n), poissonKernel t x = 1 := by
  have hcov := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun x : EuclideanSpace ℝ (Fin n) => poissonKernel t x) t (hR := ht.le)
  rw [finrank_euclideanSpace_fin] at hcov
  have hmul : ∫ x : EuclideanSpace ℝ (Fin n), poissonKernel t x =
      t ^ n * ∫ x : EuclideanSpace ℝ (Fin n), poissonKernel t (t • x) := by
    rw [hcov, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n ht.ne'), one_mul]
  rw [hmul]
  have hsc : (fun x : EuclideanSpace ℝ (Fin n) => poissonKernel t (t • x)) =
      fun x => t ^ (-(n : ℝ)) * poissonKernel 1 x :=
    funext (poissonKernel_scaling ht)
  rw [hsc, integral_const_mul, ← mul_assoc, ← Real.rpow_natCast t n, ← Real.rpow_add ht]
  simp only [add_neg_cancel, Real.rpow_zero, one_mul, poissonKernel_def, one_pow, mul_one,
    integral_const_mul, poissonConst_def]
  exact inv_mul_cancel₀ (integral_poissonProfile_pos n).ne'

/-- Pointwise cone comparison: if `dist y x < t`, then
`P_t(y - z) ≤ 2 ^ (n + 1) * P_t(x - z)` for every `z`. -/
theorem poissonKernel_le_of_dist_lt {t : ℝ} (ht : 0 < t) {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : dist y x < t) (z : EuclideanSpace ℝ (Fin n)) :
    poissonKernel t (y - z) ≤ (2 : ℝ) ^ (n + 1) * poissonKernel t (x - z) := by
  simp only [poissonKernel_def]
  have htri : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)
  have hxy' : ‖x - y‖ < t := by rwa [dist_eq_norm, norm_sub_rev] at hxy
  have hsq : t ^ 2 + ‖x - z‖ ^ 2 ≤ 4 * (t ^ 2 + ‖y - z‖ ^ 2) := by
    have h1 : ‖x - z‖ ^ 2 ≤ (‖x - y‖ + ‖y - z‖) ^ 2 := by gcongr
    have h2 : (‖x - y‖ + ‖y - z‖) ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y - z‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x - y‖ - ‖y - z‖)]
    have h3 : ‖x - y‖ ^ 2 ≤ t ^ 2 := by nlinarith [norm_nonneg (x - y)]
    nlinarith [sq_nonneg t, sq_nonneg ‖y - z‖]
  have hpos1 : 0 < t ^ 2 + ‖y - z‖ ^ 2 := by positivity
  have hexp_neg : -((n : ℝ) + 1) / 2 ≤ 0 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hrpow : (4 * (t ^ 2 + ‖y - z‖ ^ 2)) ^ (-((n : ℝ) + 1) / 2) ≤
      (t ^ 2 + ‖x - z‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hsq hexp_neg
  rw [Real.mul_rpow (by norm_num) hpos1.le] at hrpow
  have h4 : (4 : ℝ) ^ (-((n : ℝ) + 1) / 2) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [this, ← Real.rpow_mul (by norm_num)]
    have hexp : (2 : ℝ) * (-((n : ℝ) + 1) / 2) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [h4] at hrpow
  have hmul : (t ^ 2 + ‖y - z‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) ≤
      (2 : ℝ) ^ (n + 1) * (t ^ 2 + ‖x - z‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    exact (inv_mul_le_iff₀ h2pos).1 hrpow
  have hc : 0 ≤ poissonConst n * t := mul_nonneg (poissonConst_pos n).le ht.le
  calc poissonConst n * t * (t ^ 2 + ‖y - z‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)
      ≤ poissonConst n * t *
          ((2 : ℝ) ^ (n + 1) * (t ^ 2 + ‖x - z‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)) :=
        mul_le_mul_of_nonneg_left hmul hc
    _ = (2 : ℝ) ^ (n + 1) *
          (poissonConst n * t * (t ^ 2 + ‖x - z‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)) := by ring

private theorem setIntegral_poissonKernel_ball_pos (n : ℕ) :
    0 < ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) 1, poissonKernel 1 w := by
  have hint : IntegrableOn (fun w : EuclideanSpace ℝ (Fin n) => poissonKernel 1 w)
      (ball 0 1) volume :=
    (integrable_poissonKernel one_pos).integrableOn
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (.of_forall fun w => poissonKernel_nonneg zero_le_one w) hint]
  have hsupp : Function.support (poissonKernel (n := n) 1) = univ :=
    Function.support_eq_univ fun w => (poissonKernel_pos one_pos w).ne'
  rw [hsupp, univ_inter]
  exact measure_ball_pos volume 0 one_pos

end PoissonKernel

section PoissonExtension

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **Poisson extension** of `f : ℝⁿ → F` to the upper half-space `ℝⁿ × ℝ`:
`(P_t * f)(y) = ∫ z, P_t(y - z) • f z`. -/
noncomputable def poissonExtension (f : EuclideanSpace ℝ (Fin n) → F)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) : F :=
  ∫ z : EuclideanSpace ℝ (Fin n), poissonKernel q.2 (q.1 - z) • f z

/-- Unfolding lemma for `TauCeti.Carleson.poissonExtension`. -/
theorem poissonExtension_def (f : EuclideanSpace ℝ (Fin n) → F)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    poissonExtension f q =
      ∫ z : EuclideanSpace ℝ (Fin n), poissonKernel q.2 (q.1 - z) • f z := (rfl)

@[simp]
theorem poissonExtension_zero (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    poissonExtension (0 : EuclideanSpace ℝ (Fin n) → F) q = 0 := by
  simp [poissonExtension_def]

/-- **Nontangential bound for the Poisson extension.** At every `x ∈ ℝⁿ`,
`N(P_t * f)(x) ≤ 2 ^ (n + 1) * M_u f(x)`. -/
theorem nontangentialMaximal_poissonExtension_le
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : AEMeasurable (fun z => ‖f z‖ₑ) volume)
    (x : EuclideanSpace ℝ (Fin n)) :
    nontangentialMaximal (poissonExtension f) x ≤
      ((2 : ℝ≥0∞) ^ (n + 1)) * uncenteredMaximalFunction volume f x := by
  refine nontangentialMaximal_le_iff.2 fun q hq => ?_
  have ht : 0 < q.2 := snd_pos_of_mem_nontangentialCone hq
  have hstep1 : ‖poissonExtension f q‖ₑ ≤
      ∫⁻ z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (poissonKernel q.2 (q.1 - z)) * ‖f z‖ₑ := by
    rw [poissonExtension_def]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z => ?_)
    rw [eNorm_smul, Real.eNorm_eq_ofReal (poissonKernel_nonneg ht.le _)]
  let ρ : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (poissonConst n * q.2 * (q.2 ^ 2 + s ^ 2) ^ (-((n : ℝ) + 1) / 2))
  have hρ_anti : AntitoneOn ρ (Ici 0) := by
    intro a ha b _ hab
    refine ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (poissonConst_pos n).le ht.le)
    have hexp_neg : -((n : ℝ) + 1) / 2 ≤ 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ hexp_neg
    gcongr
  have hρ_mass : ∫⁻ z : EuclideanSpace ℝ (Fin n), ρ (dist z x) = 1 := by
    have hEq : (fun z : EuclideanSpace ℝ (Fin n) => ρ (dist z x)) =
        fun z => ENNReal.ofReal (poissonKernel q.2 (x - z)) := by
      ext z
      simp only [ρ, poissonKernel_def, dist_eq_norm, norm_sub_rev]
    rw [hEq]
    have hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) => poissonKernel q.2 (x - z)) volume :=
      (integrable_poissonKernel ht).comp_sub_left x
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun z => poissonKernel_nonneg ht.le _)]
    have hshift : ∫ z : EuclideanSpace ℝ (Fin n), poissonKernel q.2 (x - z) =
        ∫ z : EuclideanSpace ℝ (Fin n), poissonKernel q.2 z :=
      integral_sub_left_eq_self (fun z => poissonKernel q.2 z) volume x
    rw [hshift, integral_poissonKernel ht, ENNReal.ofReal_one]
  calc ‖poissonExtension f q‖ₑ
      ≤ ∫⁻ z, ENNReal.ofReal (poissonKernel q.2 (q.1 - z)) * ‖f z‖ₑ := hstep1
    _ ≤ ∫⁻ z, ((2 : ℝ≥0∞) ^ (n + 1) * ρ (dist z x)) * ‖f z‖ₑ := by
        refine lintegral_mono fun z => ?_
        gcongr
        have hle := poissonKernel_le_of_dist_lt ht (mem_nontangentialCone.1 hq) z
        calc ENNReal.ofReal (poissonKernel q.2 (q.1 - z))
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * poissonKernel q.2 (x - z)) :=
              ENNReal.ofReal_le_ofReal hle
          _ = (2 : ℝ≥0∞) ^ (n + 1) * ρ (dist z x) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
                ENNReal.ofReal_ofNat]
              simp [ρ, poissonKernel_def, dist_eq_norm, norm_sub_rev]
    _ = (2 : ℝ≥0∞) ^ (n + 1) * ∫⁻ z, ρ (dist z x) * ‖f z‖ₑ := by
        simp_rw [mul_assoc]
        rw [lintegral_const_mul'' _ (by
          have hanti : Antitone fun s : ℝ => ρ (max s 0) := fun a b hab =>
            hρ_anti (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
          have hmeas : Measurable fun z : EuclideanSpace ℝ (Fin n) => ρ (dist z x) := by
            have : (fun z : EuclideanSpace ℝ (Fin n) => ρ (dist z x)) =
                fun z => ρ (max (dist z x) 0) := by
              ext z; simp
            rw [this]
            exact hanti.measurable.comp (continuous_id.dist continuous_const).measurable
          exact hmeas.aemeasurable.mul hf)]
    _ ≤ (2 : ℝ≥0∞) ^ (n + 1) * ((∫⁻ z, ρ (dist z x)) * maximalFunction volume f x) := by
        gcongr
        exact lintegral_mul_le_lintegral_mul_maximalFunction hρ_anti hf x
    _ = (2 : ℝ≥0∞) ^ (n + 1) * maximalFunction volume f x := by rw [hρ_mass, one_mul]
    _ ≤ (2 : ℝ≥0∞) ^ (n + 1) * uncenteredMaximalFunction volume f x := by
        gcongr
        exact maximalFunction_le_uncenteredMaximalFunction volume f x

/-- **Carleson's `L^p` Poisson embedding (forward direction).** For `1 < p < ∞`, if `ν` is
supported on `{q | 0 < q.2}`, then for every `f` with `‖f ·‖ₑ` a.e. measurable and
`‖poissonExtension f ·‖ₑ` a.e. measurable under `ν`,
`∫⁻ q, ‖poissonExtension f q‖ₑ ^ p ∂ν ≤ C(n, p) * ‖ν‖_C * ∫⁻ x, ‖f x‖ₑ ^ p`. -/
theorem lintegral_enorm_poissonExtension_rpow_le
    {ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ)} (hν : ν {q | q.2 ≤ 0} = 0)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : AEStronglyMeasurable f volume)
    (hPf : AEMeasurable (fun q => ‖poissonExtension f q‖ₑ) ν)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ q, ‖poissonExtension f q‖ₑ ^ p ∂ν ≤
      ((2 : ℝ≥0∞) ^ (2 * n) * (2 : ℝ≥0∞) ^ ((n + 1 : ℝ) * p) *
        ENNReal.ofReal (((2 : ℝ) ^ n) ^ (2 / p) * (p / (p - 1))) ^ p) *
        carlesonNorm ν volume * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hD : IsDoubling (volume : Measure (EuclideanSpace ℝ (Fin n))) (2 ^ n) := by
    simpa [finrank_euclideanSpace_fin] using
      isDoubling_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have hcar := lintegral_enorm_rpow_le_carlesonNorm_mul_lintegral_nontangentialMaximal_rpow
    hD hν hPf hp0
  have hstrong := eLpNorm_uncenteredMaximalFunction_le_of_isDoubling hD f
    (p := ENNReal.ofReal p) (by simpa using (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp)
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le] at hstrong
  have hlp : ∫⁻ x, uncenteredMaximalFunction volume f x ^ p ≤
      ENNReal.ofReal (((2 : ℝ) ^ n) ^ (2 / p) * (p / (p - 1))) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p := by
    have hpow := ENNReal.rpow_le_rpow hstrong hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at hpow
    have hL : eLpNorm (uncenteredMaximalFunction volume f) (ENNReal.ofReal p) volume ^ p =
        ∫⁻ x, uncenteredMaximalFunction volume f x ^ p := by
      simp only [eLpNorm, (ENNReal.ofReal_pos.2 hp0).ne', ENNReal.ofReal_ne_top, ↓reduceIte,
        eLpNorm', (measurable_uncenteredMaximalFunction volume f).aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        ENNReal.rpow_one, eNorm_eq_self]
    have hR : eLpNorm f (ENNReal.ofReal p) volume ^ p = ∫⁻ x, ‖f x‖ₑ ^ p := by
      simp only [eLpNorm, (ENNReal.ofReal_pos.2 hp0).ne', ENNReal.ofReal_ne_top, ↓reduceIte,
        eLpNorm', hf, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rw [hL, hR] at hpow
    simpa [NNReal.coe_pow, NNReal.coe_ofNat] using hpow
  have hN : ∫⁻ x, nontangentialMaximal (poissonExtension f) x ^ p ≤
      (2 : ℝ≥0∞) ^ ((n + 1 : ℝ) * p) * ∫⁻ x, uncenteredMaximalFunction volume f x ^ p := by
    calc ∫⁻ x, nontangentialMaximal (poissonExtension f) x ^ p
        ≤ ∫⁻ x, (((2 : ℝ≥0∞) ^ (n + 1)) * uncenteredMaximalFunction volume f x) ^ p :=
          lintegral_mono fun x =>
            ENNReal.rpow_le_rpow (nontangentialMaximal_poissonExtension_le hf.eNorm x) hp0.le
      _ = ∫⁻ x, (2 : ℝ≥0∞) ^ ((n + 1 : ℝ) * p) *
            uncenteredMaximalFunction volume f x ^ p := by
          refine lintegral_congr fun x => ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_natCast (2 : ℝ≥0∞) (n + 1),
            ← ENNReal.rpow_mul]
          push_cast; rfl
      _ = (2 : ℝ≥0∞) ^ ((n + 1 : ℝ) * p) * ∫⁻ x, uncenteredMaximalFunction volume f x ^ p :=
          lintegral_const_mul'' _
            ((measurable_uncenteredMaximalFunction volume f).pow_const p).aemeasurable
  have hD2 : ((2 ^ n : ℝ≥0) : ℝ≥0∞) ^ 2 = (2 : ℝ≥0∞) ^ (2 * n) := by
    push_cast; rw [← pow_mul, mul_comm]
  calc ∫⁻ q, ‖poissonExtension f q‖ₑ ^ p ∂ν
      ≤ ((2 ^ n : ℝ≥0) : ℝ≥0∞) ^ 2 * carlesonNorm ν volume *
          ∫⁻ x, nontangentialMaximal (poissonExtension f) x ^ p := hcar
    _ ≤ (2 : ℝ≥0∞) ^ (2 * n) * carlesonNorm ν volume *
          ((2 : ℝ≥0∞) ^ ((n + 1 : ℝ) * p) *
            (ENNReal.ofReal (((2 : ℝ) ^ n) ^ (2 / p) * (p / (p - 1))) ^ p *
              ∫⁻ x, ‖f x‖ₑ ^ p)) := by
        rw [hD2]
        gcongr
        exact hN.trans (by gcongr)
    _ = ((2 : ℝ≥0∞) ^ (2 * n) * (2 : ℝ≥0∞) ^ ((n + 1 : ℝ) * p) *
          ENNReal.ofReal (((2 : ℝ) ^ n) ^ (2 / p) * (p / (p - 1))) ^ p) *
          carlesonNorm ν volume * ∫⁻ x, ‖f x‖ₑ ^ p := by ring

/-- Lower bound on the Poisson extension of `1_{B(x₀, 2r)}` on the Carleson box
`S(B(x₀, r))`: it is uniformly bounded below by `c₀(n) = ∫_{B(0, 1)} P_1(w) dw > 0`. -/
theorem poissonExtension_indicator_ball_ge (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    {q : EuclideanSpace ℝ (Fin n) × ℝ} (hq : q ∈ carlesonBox x₀ r) :
    (∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) 1, poissonKernel 1 w) ≤
      poissonExtension ((ball x₀ (2 * r)).indicator (fun _ => (1 : ℝ))) q := by
  rw [mem_carlesonBox] at hq
  have ht : 0 < q.2 := hq.2.1
  have hsub : ball q.1 q.2 ⊆ ball x₀ (2 * r) := by
    intro z hz
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z q.1 x₀]
  have hint_ker : Integrable (fun z : EuclideanSpace ℝ (Fin n) =>
      poissonKernel q.2 (q.1 - z)) volume :=
    (integrable_poissonKernel ht).comp_sub_left q.1
  have hstep : ∫ z in ball q.1 q.2, poissonKernel q.2 (q.1 - z) ≤
      poissonExtension ((ball x₀ (2 * r)).indicator (fun _ => (1 : ℝ))) q := by
    rw [poissonExtension_def]
    have h1 : ∫ z in ball q.1 q.2, poissonKernel q.2 (q.1 - z) =
        ∫ z, (ball q.1 q.2).indicator (fun z => poissonKernel q.2 (q.1 - z)) z :=
      (integral_indicator measurableSet_ball).symm
    rw [h1]
    have hint_rhs : Integrable (fun z : EuclideanSpace ℝ (Fin n) =>
        poissonKernel q.2 (q.1 - z) •
          (ball x₀ (2 * r)).indicator (fun _ => (1 : ℝ)) z) volume := by
      refine (hint_ker.indicator (s := ball x₀ (2 * r)) measurableSet_ball).congr
        (.of_forall fun z => ?_)
      by_cases hz : z ∈ ball x₀ (2 * r) <;> simp [hz]
    refine integral_mono (hint_ker.indicator measurableSet_ball) hint_rhs fun z => ?_
    by_cases hz : z ∈ ball q.1 q.2
    · simp [hz, hsub hz]
    · by_cases hz' : z ∈ ball x₀ (2 * r)
      · simp [hz, hz', poissonKernel_nonneg ht.le]
      · simp [hz, hz']
  refine le_trans ?_ hstep
  have hshift : ∫ z in ball q.1 q.2, poissonKernel q.2 (q.1 - z) =
      ∫ u in ball (0 : EuclideanSpace ℝ (Fin n)) q.2, poissonKernel q.2 u := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have h := integral_sub_left_eq_self
      (fun u => (ball (0 : EuclideanSpace ℝ (Fin n)) q.2).indicator (poissonKernel q.2) u)
      volume q.1
    rw [← h]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ ball q.1 q.2
    · have hu : q.1 - z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) q.2 := by
        simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hz
      simp [hz, hu]
    · have hu : q.1 - z ∉ ball (0 : EuclideanSpace ℝ (Fin n)) q.2 := by
        simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hz
      simp [hz, hu]
  rw [hshift, ← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have hcov := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun u : EuclideanSpace ℝ (Fin n) =>
      (ball (0 : EuclideanSpace ℝ (Fin n)) q.2).indicator (poissonKernel q.2) u) q.2 (hR := ht.le)
  rw [finrank_euclideanSpace_fin] at hcov
  have hmul : ∫ u : EuclideanSpace ℝ (Fin n),
      (ball (0 : EuclideanSpace ℝ (Fin n)) q.2).indicator (poissonKernel q.2) u =
      q.2 ^ n * ∫ w : EuclideanSpace ℝ (Fin n),
        (ball (0 : EuclideanSpace ℝ (Fin n)) q.2).indicator (poissonKernel q.2) (q.2 • w) := by
    rw [hcov, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n ht.ne'), one_mul]
  rw [hmul]
  have hfun : (fun w : EuclideanSpace ℝ (Fin n) =>
      (ball (0 : EuclideanSpace ℝ (Fin n)) q.2).indicator (poissonKernel q.2) (q.2 • w)) =
      fun w => q.2 ^ (-(n : ℝ)) *
        (ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (poissonKernel 1) w := by
    ext w
    by_cases hw : w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · have hqw : q.2 • w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) q.2 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le]
        rw [mem_ball_zero_iff] at hw
        nlinarith
      simp [hw, hqw, poissonKernel_scaling ht]
    · have hqw : q.2 • w ∉ ball (0 : EuclideanSpace ℝ (Fin n)) q.2 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le]
        rw [mem_ball_zero_iff] at hw
        push Not at hw ⊢
        nlinarith
      simp [hw, hqw]
  rw [hfun, integral_const_mul, ← mul_assoc, ← Real.rpow_natCast q.2 n, ← Real.rpow_add ht]
  simp

/-- **Converse of the Poisson test.** If
`∫⁻ q, ‖poissonExtension f q‖ₑ ^ p ∂ν ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p` for every indicator
`f = 1_{B(x₀, 2r)}` (with `0 < p` and `C < ∞`), then `ν` is a Carleson measure. -/
theorem carlesonNorm_le_of_poissonExtension_bound
    {ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ)} {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞}
    (hbound : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ∫⁻ q, ‖poissonExtension ((ball x₀ (2 * r)).indicator (fun _ => (1 : ℝ))) q‖ₑ ^ p ∂ν ≤
        C * ∫⁻ x, ‖(ball x₀ (2 * r)).indicator (fun _ => (1 : ℝ)) x‖ₑ ^ p) :
    carlesonNorm ν volume ≤
      (2 : ℝ≥0∞) ^ n * C /
        (ENNReal.ofReal (∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) 1, poissonKernel 1 w) ^ p) := by
  set c₀ : ℝ := ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) 1, poissonKernel 1 w
  have hc₀_pos : 0 < c₀ := setIntegral_poissonKernel_ball_pos n
  have hc₀_ne : ENNReal.ofReal c₀ ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hc₀_pos) ENNReal.ofReal_ne_top).ne'
  have hc₀_top : ENNReal.ofReal c₀ ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  refine carlesonNorm_le_iff.2 fun x₀ r => ?_
  rcases le_or_gt r 0 with hr | hr
  · simp [carlesonBox_eq_empty_of_nonpos hr]
  have hD : IsDoubling (volume : Measure (EuclideanSpace ℝ (Fin n))) (2 ^ n) := by
    simpa [finrank_euclideanSpace_fin] using
      isDoubling_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have hvol_pos : volume (ball x₀ r) ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
  have hvol_top : volume (ball x₀ r) ≠ ∞ := hD.measure_ball_ne_top x₀ r
  have hbox : ENNReal.ofReal c₀ ^ p * ν (carlesonBox x₀ r) ≤
      C * ((2 : ℝ≥0∞) ^ n * volume (ball x₀ r)) := by
    calc ENNReal.ofReal c₀ ^ p * ν (carlesonBox x₀ r)
        = ∫⁻ _ in carlesonBox x₀ r, ENNReal.ofReal c₀ ^ p ∂ν := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ q in carlesonBox x₀ r,
            ‖poissonExtension ((ball x₀ (2 * r)).indicator (fun _ => (1 : ℝ))) q‖ₑ ^ p ∂ν := by
          refine setLIntegral_mono' (measurableSet_carlesonBox x₀ r) fun q hq => ?_
          have hge := poissonExtension_indicator_ball_ge x₀ hq
          have hnn : 0 ≤ poissonExtension ((ball x₀ (2 * r)).indicator (fun _ => (1 : ℝ))) q :=
            hc₀_pos.le.trans hge
          rw [Real.eNorm_eq_ofReal hnn]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hge) hp.le
      _ ≤ ∫⁻ q, ‖poissonExtension ((ball x₀ (2 * r)).indicator (fun _ => (1 : ℝ))) q‖ₑ ^ p ∂ν :=
          setLIntegral_le_lintegral _ _
      _ ≤ C * ∫⁻ x, ‖(ball x₀ (2 * r)).indicator (fun _ => (1 : ℝ)) x‖ₑ ^ p :=
          hbound x₀ r hr
      _ = C * volume (ball x₀ (2 * r)) := by
          congr 1
          have hEq : (fun x : EuclideanSpace ℝ (Fin n) =>
              ‖(ball x₀ (2 * r)).indicator (fun _ => (1 : ℝ)) x‖ₑ ^ p) =
              (ball x₀ (2 * r)).indicator (fun _ => (1 : ℝ≥0∞)) := by
            ext x
            by_cases hx : x ∈ ball x₀ (2 * r)
            · simp [hx]
            · simp [hx, hp]
          rw [hEq, lintegral_indicator measurableSet_ball, setLIntegral_const, one_mul]
      _ ≤ C * ((2 : ℝ≥0∞) ^ n * volume (ball x₀ r)) := by
          gcongr
          simpa using hD.measure_ball_two_mul_le x₀ r
  rw [ENNReal.div_le_iff hvol_pos hvol_top, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl hc₀_ne) (Or.inl hc₀_top)]
  calc ν (carlesonBox x₀ r) * ENNReal.ofReal c₀ ^ p
      = ENNReal.ofReal c₀ ^ p * ν (carlesonBox x₀ r) := mul_comm _ _
    _ ≤ C * ((2 : ℝ≥0∞) ^ n * volume (ball x₀ r)) := hbox
    _ = (2 : ℝ≥0∞) ^ n * C * volume (ball x₀ r) := by ring

/-- **The Poisson test for Carleson measures.** For `1 < p < ∞`, a measure `ν` on `ℝⁿ × ℝ`
supported on `{q | 0 < q.2}` is a Carleson measure if and only if the Poisson extension is
bounded from `L^p(ℝⁿ)` to `L^p(ν)`. -/
theorem isCarlesonMeasure_iff_poissonExtension
    {ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ)} (hν : ν {q | q.2 ≤ 0} = 0)
    {p : ℝ} (hp : 1 < p) :
    IsCarlesonMeasure ν volume ↔
      ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        MemLp f (ENNReal.ofReal p) volume →
        AEMeasurable (fun q => ‖poissonExtension f q‖ₑ) ν →
        ∫⁻ q, ‖poissonExtension f q‖ₑ ^ p ∂ν ≤ (C : ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  constructor
  · intro hcar
    set K : ℝ≥0∞ :=
      ((2 : ℝ≥0∞) ^ (2 * n) * (2 : ℝ≥0∞) ^ ((n + 1 : ℝ) * p) *
        ENNReal.ofReal (((2 : ℝ) ^ n) ^ (2 / p) * (p / (p - 1))) ^ p) *
        carlesonNorm ν volume
    have hK_top : K ≠ ∞ := by
      refine ENNReal.mul_ne_top ?_ hcar.carlesonNorm_ne_top
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ?_) ?_
      · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofNat_ne_top
      · exact ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
    refine ⟨K.toNNReal, fun f hf hPf => ?_⟩
    rw [ENNReal.coe_toNNReal hK_top]
    exact lintegral_enorm_poissonExtension_rpow_le hν hf.aestronglyMeasurable hPf hp
  · rintro ⟨C, hC⟩
    have hbound : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
        ∫⁻ q, ‖poissonExtension ((ball x₀ (2 * r)).indicator (fun _ => (1 : ℝ))) q‖ₑ ^ p ∂ν ≤
          (C : ℝ≥0∞) * ∫⁻ x, ‖(ball x₀ (2 * r)).indicator (fun _ => (1 : ℝ)) x‖ₑ ^ p := by
      intro x₀ r _
      have hmem : MemLp ((ball x₀ (2 * r)).indicator (fun _ => (1 : ℝ)))
          (ENNReal.ofReal p) volume :=
        memLp_indicator_const (ENNReal.ofReal p)
          (measurableSet_ball (x := x₀) (ε := 2 * r)).nullMeasurableSet (1 : ℝ)
          (Or.inr measure_ball_lt_top.ne)
      have hPf : AEMeasurable (fun q =>
          ‖poissonExtension ((ball x₀ (2 * r)).indicator (fun _ => (1 : ℝ))) q‖ₑ) ν := by
        have hmeas : Measurable (fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
            poissonExtension ((ball x₀ (2 * r)).indicator (fun _ => (1 : ℝ))) q) := by
          unfold poissonExtension
          refine (StronglyMeasurable.integral_prod_right ?_).measurable
          have h1 : Measurable (fun p : (EuclideanSpace ℝ (Fin n) × ℝ) ×
              EuclideanSpace ℝ (Fin n) => poissonKernel p.1.2 (p.1.1 - p.2)) := by
            unfold poissonKernel
            fun_prop
          have h2 : Measurable (fun p : (EuclideanSpace ℝ (Fin n) × ℝ) ×
              EuclideanSpace ℝ (Fin n) =>
              (ball x₀ (2 * r)).indicator (fun _ => (1 : ℝ)) p.2) :=
            (measurable_const.indicator measurableSet_ball).comp measurable_snd
          exact (h1.smul h2).stronglyMeasurable
        exact hmeas.eNorm.aemeasurable
      exact hC _ hmem hPf
    rw [isCarlesonMeasure_iff]
    have hle := carlesonNorm_le_of_poissonExtension_bound hp0 hbound
    refine hle.trans_lt ?_
    exact ENNReal.div_lt_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ENNReal.coe_ne_top)
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (setIntegral_poissonKernel_ball_pos n))
        ENNReal.ofReal_ne_top).ne'

end PoissonExtension

end TauCeti.Carleson
