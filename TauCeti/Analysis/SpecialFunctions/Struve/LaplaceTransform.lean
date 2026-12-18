/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Struve.Poisson
import TauCeti.MeasureTheory.Function.Jacobian.OneDim

/-!
# Laplace transforms of the Struve functions of orders zero and one

With principal square roots and logarithms, the Struve functions `𝐇₀`, `𝐇₁` have the Laplace
transforms (DLMF 11.7.13–11.7.14), for `Re a > 0`,

`∫₀^∞ e^{−at} 𝐇₀(t) dt = (2/(π (1 + a²)^{1/2})) ln((1 + (1 + a²)^{1/2})/a)`,
`∫₀^∞ e^{−at} 𝐇₁(t) dt = 2/(πa) − (2a/(π (1 + a²)^{1/2})) ln((1 + (1 + a²)^{1/2})/a)`,

and the modified Struve functions `𝐋₀`, `𝐋₁` have the Laplace transforms (DLMF 11.7.15–11.7.16),
for `Re a > 1`,

`∫₀^∞ e^{−at} 𝐋₀(t) dt = (2/(π (a² − 1)^{1/2})) arctan((a² − 1)^{−1/2})`,
`∫₀^∞ e^{−at} 𝐋₁(t) dt = (2a/(π (a² − 1)^{1/2})) arctan((a² − 1)^{−1/2}) − 2/(πa)`.

All four integrals converge absolutely, and they are stated with `TauCeti.HasLaplace`. The
transforms of `𝐇₀` and `𝐋₀` follow from Poisson's integrals
`𝐇₀(t) = (2/π) ∫₀¹ (1 − s²)^{−1/2} sin(ts) ds` and the same with `sinh` for `𝐋₀`, by Fubini's
theorem, the elementary transforms of `sin(ts)` and `sinh(ts)`, the substitution `s = cos θ`,
`u = sin θ`, and the elementary integrals of `1/(1 + a² − u²)` and `1/(a² − 1 + u²)` over
`[0, 1]`. The transforms of `𝐇₁` and `𝐋₁` follow from `𝐇₀′ = 2/π − 𝐇₁` and `𝐋₀′ = 2/π + 𝐋₁` by
the rule for the transform of a derivative. In the last two formulas `arctan((a² − 1)^{−1/2})`
replaces DLMF's `arcsin(1/a)`: Mathlib has the principal complex arctangent but no complex
arcsine.

## Main results

* `Complex.hasLaplace_struveH_zero`, `Complex.hasLaplace_struveH_one`: DLMF 11.7.13–11.7.14.
* `Complex.hasLaplace_struveL_zero`, `Complex.hasLaplace_struveL_one`: DLMF 11.7.15–11.7.16.

The proofs are adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Struve/Representations/IntegralRelations.lean` (`hasIntegralAtTop_exp_mul_struveH_zero`,
`hasIntegralAtTop_exp_mul_struveH_one`, `hasIntegralAtTop_exp_mul_struveL_zero`,
`hasIntegralAtTop_exp_mul_struveL_one`,
`integral_recip_one_add_sq_sub_sq`, `integral_recip_sq_sub_one_add_sq_arctan`) and
`DLMF/Struve/Representations/Mellin.lean` (`laplace_poissonWeight`, `laplace_sin_mul`,
`laplace_sinh_mul`).

## References

* *NIST Digital Library of Mathematical Functions*, §11.7(iv), <https://dlmf.nist.gov/11.7.iv>,
  equations 11.7.13–11.7.16.
* I. S. Gradshteyn and I. M. Ryzhik, *Table of Integrals, Series, and Products*, 7th ed.,
  Academic Press, 2007, 6.821.3–6.821.4, p. 762.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped Real

namespace Complex

/-! ### Poisson's integrals at order zero and growth bounds -/

/-- Poisson's prefactor `2 (z/2)^0 / (√π Γ(½))` is `2/π`. -/
private theorem poisson_prefactor_zero (z : ℂ) :
    2 * (z / 2) ^ (0 : ℂ) * ((√π : ℂ) * Gamma (0 + 1 / 2))⁻¹ = 2 / π := by
  rw [cpow_zero, zero_add, Gamma_one_half_eq_sqrt, mul_self_ofReal_sqrt Real.pi_pos.le]
  ring

/-- Poisson's integral at order zero: `𝐇₀(z) = (2/π) ∫₀¹ (1 − s²)^{−1/2} sin(zs) ds`. -/
private theorem struveH_zero_eq_integral (z : ℂ) :
    struveH 0 z = 2 / π * ∫ s in (0 : ℝ)..1, (1 - (s : ℂ) ^ 2) ^ (-(1 / 2) : ℂ) * sin (z * s) := by
  rw [struveH_eq_integral (by norm_num) z, poisson_prefactor_zero, zero_sub]

/-- Poisson's integral at order zero: `𝐋₀(z) = (2/π) ∫₀¹ (1 − s²)^{−1/2} sinh(zs) ds`. -/
private theorem struveL_zero_eq_integral (z : ℂ) :
    struveL 0 z = 2 / π * ∫ s in (0 : ℝ)..1, (1 - (s : ℂ) ^ 2) ^ (-(1 / 2) : ℂ) * sinh (z * s) := by
  rw [struveL_eq_integral (by norm_num) z, poisson_prefactor_zero, zero_sub]

/-- For real `x` and `y`, `‖sin(xy)‖ ≤ 1`. -/
private theorem norm_sin_ofReal_mul_le (x y : ℝ) : ‖sin ((x : ℂ) * y)‖ ≤ 1 := by
  rw [← ofReal_mul, ← ofReal_sin, norm_real, Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

/-- For `x ≥ 0` and `|y| ≤ 1`, `‖sinh(xy)‖ ≤ e^x`. -/
private theorem norm_sinh_ofReal_mul_le {x y : ℝ} (hx : 0 ≤ x) (hy : |y| ≤ 1) :
    ‖sinh ((x : ℂ) * y)‖ ≤ Real.exp x := by
  rw [← ofReal_mul, ← ofReal_sinh, norm_real, Real.norm_eq_abs, Real.abs_sinh, abs_mul,
    abs_of_nonneg hx]
  calc Real.sinh (x * |y|) ≤ Real.sinh x := Real.sinh_le_sinh.2 (mul_le_of_le_one_right hx hy)
    _ ≤ Real.exp x := by rw [Real.sinh_eq]; linarith [Real.exp_pos x, Real.exp_pos (-x)]

/-- Poisson's prefactor at order one has norm at most a constant times `x ≥ 0`, and the
Poisson integral at order one of a kernel bounded by `M` has norm at most a constant times
`M x`. -/
private theorem exists_norm_poisson_one_le :
    ∃ C : ℝ, ∀ {x M : ℝ} {k : ℝ → ℂ}, 0 ≤ x → (∀ t ∈ Icc (0 : ℝ) 1, ‖k t‖ ≤ M) →
      ‖2 * ((x : ℂ) / 2) ^ (1 : ℂ) * ((√π : ℂ) * Gamma (1 + 1 / 2))⁻¹ *
        ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ ((1 : ℂ) - 1 / 2) * k t‖ ≤ C * (M * x) := by
  set w : ℝ → ℂ := fun t => (1 - (t : ℂ) ^ 2) ^ ((1 : ℂ) - 1 / 2)
  have hw : IntervalIntegrable w volume 0 1 := intervalIntegrable_one_sub_sq_cpow (by norm_num)
  refine ⟨‖((√π : ℂ) * Gamma (1 + 1 / 2))⁻¹‖ * ∫ t in (0 : ℝ)..1, ‖w t‖,
    fun {x M k} hx hM => ?_⟩
  have hint : ‖∫ t in (0 : ℝ)..1, w t * k t‖ ≤ ∫ t in (0 : ℝ)..1, M * ‖w t‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (.of_forall fun t ht => ?_) (hw.norm.const_mul M)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hint
  have h2 : ‖2 * ((x : ℂ) / 2) ^ (1 : ℂ)‖ = x := by
    rw [cpow_one, mul_div_cancel₀ _ two_ne_zero, norm_real, Real.norm_of_nonneg hx]
  rw [norm_mul, norm_mul, h2]
  calc x * ‖((√π : ℂ) * Gamma (1 + 1 / 2))⁻¹‖ * ‖∫ t in (0 : ℝ)..1, w t * k t‖
      ≤ x * ‖((√π : ℂ) * Gamma (1 + 1 / 2))⁻¹‖ * (M * ∫ t in (0 : ℝ)..1, ‖w t‖) := by gcongr
    _ = _ := by ring

/-- An a.e. strongly measurable function bounded by `C e^{βt} t` on `(0, ∞)` has an absolutely
convergent Laplace integral at every `a` with `β < Re a`. -/
private theorem integrable_cexp_neg_mul_of_norm_le {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) {a : ℂ}
    {β C : ℝ} (hβ : β < a.re) (hb : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ C * (Real.exp (β * t) * t)) :
    Integrable (fun t : ℝ => exp (-a * t) • f t) (volume.restrict (Ioi 0)) := by
  have hg := ((hasLaplace_exp_mul_pow 1 hβ).integrable.norm).const_mul C
  refine hg.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_))
  have ht : 0 < t := ht
  rw [norm_smul, norm_smul, pow_one, norm_real, Real.norm_of_nonneg (by positivity)]
  calc ‖exp (-a * t)‖ * ‖f t‖ ≤ ‖exp (-a * t)‖ * (C * (Real.exp (β * t) * t)) := by
        gcongr; exact hb t ht
    _ = C * (‖exp (-a * t)‖ * (Real.exp (β * t) * t)) := by ring

/-- `t ↦ 𝐇_{n−1}(t)` is continuous on the real line for `n : ℕ`. -/
private theorem continuous_struveH_natCast_sub_one (n : ℕ) :
    Continuous fun t : ℝ => struveH (n - 1) t :=
  continuous_iff_continuousAt.2 fun t =>
    (analyticAt_struveH_natCast_sub_one n t).continuousAt.comp continuous_ofReal.continuousAt

/-- `t ↦ 𝐋_{n−1}(t)` is continuous on the real line for `n : ℕ`. -/
private theorem continuous_struveL_natCast_sub_one (n : ℕ) :
    Continuous fun t : ℝ => struveL (n - 1) t :=
  continuous_iff_continuousAt.2 fun t =>
    (analyticAt_struveL_natCast_sub_one n t).continuousAt.comp continuous_ofReal.continuousAt

/-! ### Fubini's theorem and the elementary transforms -/

/-- Fubini's theorem for the Laplace transform of a Poisson integral of order zero: if the
kernel `k(t, s)` is measurable and bounded by `e^{βt}` for `t > 0`, `s ∈ (0, 1]`, then for
`β < Re a` the function `t ↦ ∫₀¹ (1 − s²)^{−1/2} k(t, s) ds` has Laplace transform
`∫₀¹ (1 − s²)^{−1/2} ∫₀^∞ e^{−at} k(t, s) dt ds`. -/
private theorem hasLaplace_integral_poissonWeight {a : ℂ} {β : ℝ} (hβ : β < a.re)
    {k : ℝ → ℝ → ℂ} (hk : Measurable (Function.uncurry k))
    (hkb : ∀ t s : ℝ, 0 < t → s ∈ Ioc (0 : ℝ) 1 → ‖k t s‖ ≤ Real.exp (β * t)) :
    HasLaplace (fun t : ℝ => ∫ s in (0 : ℝ)..1, (1 - (s : ℂ) ^ 2) ^ (-(1 / 2) : ℂ) * k t s) a
      (∫ s in (0 : ℝ)..1, (1 - (s : ℂ) ^ 2) ^ (-(1 / 2) : ℂ) *
        ∫ t in Ioi (0 : ℝ), exp (-a * t) • k t s) := by
  set w : ℝ → ℂ := fun s => (1 - (s : ℂ) ^ 2) ^ (-(1 / 2) : ℂ)
  have hw : IntegrableOn w (Ioc 0 1) := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    zero_le_one).1 (intervalIntegrable_one_sub_sq_cpow (by norm_num))
  let μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) 1))
  set F : ℝ × ℝ → ℂ := fun p => exp (-a * p.1) * (w p.2 * k p.1 p.2)
  have hFm : AEStronglyMeasurable F μ := by
    have hk' : Measurable fun p : ℝ × ℝ => k p.1 p.2 := hk
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hG : Integrable (fun p : ℝ × ℝ => Real.exp ((β - a.re) * p.1) * ‖w p.2‖) μ :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).mul_prod hw.norm
  have hF : Integrable F μ := by
    refine hG.mono' hFm ?_
    simp only [μ]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
    obtain ⟨ht, hs⟩ := hp
    have hre : (-a * (p.1 : ℂ)).re = -a.re * p.1 := by simp
    rw [norm_mul, norm_mul, norm_exp, hre]
    calc Real.exp (-a.re * p.1) * (‖w p.2‖ * ‖k p.1 p.2‖)
        ≤ Real.exp (-a.re * p.1) * (‖w p.2‖ * Real.exp (β * p.1)) := by
          gcongr; exact hkb p.1 p.2 ht hs
      _ = Real.exp ((β - a.re) * p.1) * ‖w p.2‖ := by
        rw [show (β - a.re) * p.1 = -a.re * p.1 + β * p.1 by ring, Real.exp_add]; ring
  have hinner (t : ℝ) : ∫ s in Ioc (0 : ℝ) 1, F (t, s) =
      exp (-a * t) • ∫ s in (0 : ℝ)..1, w s * k t s := by
    simp only [F]
    rw [integral_const_mul, intervalIntegral.integral_of_le zero_le_one, smul_eq_mul]
  refine HasLaplace.intro ((hF.integral_prod_left).congr (.of_forall hinner)) ?_
  rw [intervalIntegral.integral_of_le zero_le_one]
  convert integral_integral_swap (f := fun t s => F (t, s)) hF using 1
  · exact integral_congr_ae (.of_forall fun t => (hinner t).symm)
  · refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [F, smul_eq_mul, ← integral_const_mul]
    congr 1
    funext t
    ring

/-- For `Re a > 0` and real `s`, `∫₀^∞ e^{−at} sin(ts) dt = s/(a² + s²)`. -/
private theorem hasLaplace_sin_ofReal_mul {a : ℂ} (ha : 0 < a.re) (s : ℝ) :
    HasLaplace (fun t : ℝ => sin ((t : ℂ) * s)) a (s / (a ^ 2 + s ^ 2)) := by
  have h1 := hasLaplace_cexp_mul (w := -(s * I)) (s := a) (by simpa using ha)
  have h2 := hasLaplace_cexp_mul (w := s * I) (s := a) (by simpa using ha)
  have hp : a + s * I ≠ 0 := fun h => by simpa [ha.ne'] using congrArg re h
  have hm : a - s * I ≠ 0 := fun h => by simpa [ha.ne'] using congrArg re h
  have h := (h1.sub h2).const_smul (I / 2)
  have hv : (I / 2) • ((a - -(s * I))⁻¹ - (a - s * I)⁻¹) = s / (a ^ 2 + s ^ 2) := by
    have hq : a ^ 2 + (s : ℂ) ^ 2 = (a + s * I) * (a - s * I) := by
      linear_combination (s : ℂ) ^ 2 * I_sq
    rw [sub_neg_eq_add, smul_eq_mul, inv_sub_inv hp hm, ← hq, ← mul_div_assoc]
    congr 1
    linear_combination (-(s : ℂ)) * I_sq
  rw [hv] at h
  refine h.congr_ae (.of_forall fun t => ?_)
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sin]
  rw [show -((t : ℂ) * s) * I = -(s * I) * t by ring, show (t : ℂ) * s * I = s * I * t by ring]
  ring

/-- For real `s` with `|s| < Re a`, `∫₀^∞ e^{−at} sinh(ts) dt = s/(a² − s²)`. -/
private theorem hasLaplace_sinh_ofReal_mul {a : ℂ} {s : ℝ} (hs : |s| < a.re) :
    HasLaplace (fun t : ℝ => sinh ((t : ℂ) * s)) a (s / (a ^ 2 - s ^ 2)) := by
  have h1 := hasLaplace_cexp_mul (w := (s : ℂ)) (s := a)
    (by simpa using (le_abs_self s).trans_lt hs)
  have h2 := hasLaplace_cexp_mul (w := -(s : ℂ)) (s := a)
    (by simpa using (neg_le_abs s).trans_lt hs)
  have hp : a - s ≠ 0 := fun h => by
    have h' := congrArg re h
    simp only [sub_re, ofReal_re, zero_re] at h'
    linarith [le_abs_self s]
  have hm : a + s ≠ 0 := fun h => by
    have h' := congrArg re h
    simp only [add_re, ofReal_re, zero_re] at h'
    linarith [neg_le_abs s]
  have h := (h1.sub h2).const_smul (1 / 2 : ℂ)
  have hv : (1 / 2 : ℂ) • ((a - s)⁻¹ - (a - -(s : ℂ))⁻¹) = s / (a ^ 2 - s ^ 2) := by
    have hq : a ^ 2 - (s : ℂ) ^ 2 = (a - s) * (a + s) := by ring
    rw [sub_neg_eq_add, smul_eq_mul, inv_sub_inv hp hm, ← hq, ← mul_div_assoc]
    congr 1
    ring
  rw [hv] at h
  refine h.congr_ae (.of_forall fun t => ?_)
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sinh]
  rw [show -((t : ℂ) * s) = -(s : ℂ) * t by ring, mul_comm (t : ℂ)]
  ring

/-! ### The elementary integrals -/

/-- For `Re a > 0`, `a²` lies in the slit plane. -/
private theorem sq_mem_slitPlane_of_re_pos {a : ℂ} (ha : 0 < a.re) : a ^ 2 ∈ slitPlane := by
  rw [sq]
  exact mul_mem_slitPlane_of_re_pos ha ha

/-- For `Re a > 1`, `a² − 1` lies in the slit plane. -/
private theorem sq_sub_one_mem_slitPlane_of_one_lt_re {a : ℂ} (ha : 1 < a.re) :
    a ^ 2 - 1 ∈ slitPlane :=
  sq_sub_one_mem_slitPlane (mem_slitPlane_iff.2 (.inl (by simp; linarith))) (by linarith)

/-- For `Re z > 0`, the principal square root of `z²` is `z`. -/
private theorem sqrt_sq_of_re_pos {z : ℂ} (hz : 0 < z.re) : sqrt (z ^ 2) = z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sq_sqrt (z ^ 2)) with h | h
  · exact h
  · have h' := (sqrt_re_pos_iff (z ^ 2)).2 (sq_mem_slitPlane_of_re_pos hz)
    rw [h, neg_re] at h'
    linarith

/-- If `Q` has derivative `Q'` at `u` and `Q(u)` lies in the slit plane, then `x ↦ √(Q x)` has
derivative `Q' / (2 √(Q u))` at `u`. -/
private theorem hasDerivAt_sqrt_comp {Q : ℝ → ℂ} {Q' : ℂ} {u : ℝ} (hQ : HasDerivAt Q Q' u)
    (hu : Q u ∈ slitPlane) : HasDerivAt (fun x => sqrt (Q x)) (Q' / (2 * sqrt (Q u))) u := by
  have h := (hasDerivAt_sqrt hu).comp u hQ
  have hne : sqrt (Q u) ≠ 0 := fun h0 => by simpa [h0] using (sqrt_re_pos_iff _).2 hu
  have hsq : HasDerivAt (fun x => sqrt (Q x) ^ 2) Q' u := by
    simpa only [sq_sqrt] using hQ
  have heq := (h.pow 2).unique hsq
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at heq
  refine h.congr_deriv ?_
  rw [eq_div_iff (mul_ne_zero two_ne_zero hne)]
  linear_combination heq

/-- The substitution `s = cos θ`, `u = sin θ`: for every `G`,
`∫₀¹ (1 − s²)^{−1/2} s G(1 − s²) ds = ∫₀¹ G(u²) du`. -/
private theorem integral_poissonWeight_mul_comp (G : ℝ → ℂ) :
    ∫ s in (0 : ℝ)..1, (1 - (s : ℂ) ^ 2) ^ (-(1 / 2) : ℂ) * (s * G (1 - s ^ 2)) =
      ∫ u in (0 : ℝ)..1, G (u ^ 2) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun φ => Real.sin φ • G (Real.cos φ ^ 2)) (π / 2) (a := 0) (b := π / 2)
  simp only [sub_self, sub_zero, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub] at h
  rw [integral_one_sub_sq_cpow_mul_eq_integral_sin, show (2 * (-(1 / 2)) + 1 : ℂ) = 0 by norm_num,
    intervalIntegral.integral_zero_one_eq_integral_sin_smul_comp_cos, ← h]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [real_smul, cpow_zero, mul_one, ← Real.sin_sq]

/-- `∫₀¹ du/(a² + 1 − u²) = ln((1 + b)/a)/b` with `b = (1 + a²)^{1/2}`, for `Re a > 0`. -/
private theorem integral_inv_sq_add_one_sub_sq {a : ℂ} (ha : 0 < a.re) :
    ∫ u in (0 : ℝ)..1, (a ^ 2 + 1 - ((u ^ 2 : ℝ) : ℂ))⁻¹ =
      log ((1 + sqrt (1 + a ^ 2)) / a) / sqrt (1 + a ^ 2) := by
  set b := sqrt (1 + a ^ 2)
  have ha2 := sq_mem_slitPlane_of_re_pos ha
  have hQ (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : a ^ 2 + ((1 - u ^ 2 : ℝ) : ℂ) ∈ slitPlane := by
    rw [uIcc_of_le zero_le_one] at hu
    exact add_ofReal_mem_slitPlane ha2 (by nlinarith [hu.1, hu.2])
  set r : ℝ → ℂ := fun u => sqrt (a ^ 2 + ((1 - u ^ 2 : ℝ) : ℂ))
  have hrre (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : 0 < (r u).re := (sqrt_re_pos_iff _).2 (hQ u hu)
  have hrne (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : r u ≠ 0 := fun h => by
    simpa [h] using hrre u hu
  have hb2 : b ^ 2 = 1 + a ^ 2 := sq_sqrt _
  have hr2 (u : ℝ) : r u ^ 2 = b ^ 2 - (u : ℂ) ^ 2 := by
    simp only [r, sq_sqrt, hb2]; push_cast; ring
  have hr0 : r 0 = b := by
    simp only [r, b]; congr 1; push_cast; ring
  have hr1 : r 1 = a := by
    simp only [r]
    rw [one_pow, sub_self, ofReal_zero, add_zero]
    exact sqrt_sq_of_re_pos ha
  have hden (u : ℝ) : a ^ 2 + 1 - ((u ^ 2 : ℝ) : ℂ) = r u ^ 2 := by
    rw [hr2, hb2]; push_cast; ring
  have hbre : 0 < b.re := by rw [← hr0]; exact hrre 0 (by simp)
  have hbne : b ≠ 0 := fun h => by simp [h] at hbre
  have hderiv (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : HasDerivAt (fun u : ℝ => log ((b + u) / r u) / b)
      (a ^ 2 + 1 - ((u ^ 2 : ℝ) : ℂ))⁻¹ u := by
    have hu' := hu
    rw [uIcc_of_le zero_le_one] at hu'
    have hpre : 0 < (b + u).re := by simp only [add_re, ofReal_re]; linarith [hu'.1]
    have hpne : b + (u : ℂ) ≠ 0 := fun h => by simp [h] at hpre
    have hq : HasDerivAt (fun u : ℝ => a ^ 2 + ((1 - u ^ 2 : ℝ) : ℂ)) (-(2 * u : ℝ)) u := by
      simpa using ((hasDerivAt_pow 2 u).const_sub 1).ofReal_comp.const_add (a ^ 2)
    have hr : HasDerivAt r (-(2 * u : ℝ) / (2 * r u)) u := hasDerivAt_sqrt_comp hq (hQ u hu)
    have hp : HasDerivAt (fun u : ℝ => b + (u : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp.const_add b
    have hlog := ((hp.div hr (hrne u hu)).clog_real
      (div_mem_slitPlane_of_re_pos (hrre u hu) hpre)).div_const b
    convert hlog using 1
    have hrn := hrne u hu
    rw [hden]
    simp only [Pi.div_apply]
    push_cast
    field_simp
    linear_combination -hr2 u
  have hcont : ContinuousOn (fun u : ℝ => (a ^ 2 + 1 - ((u ^ 2 : ℝ) : ℂ))⁻¹) (uIcc 0 1) :=
    (by fun_prop : Continuous fun u : ℝ => a ^ 2 + 1 - ((u ^ 2 : ℝ) : ℂ)).continuousOn.inv₀
      fun u hu => by rw [hden]; exact pow_ne_zero 2 (hrne u hu)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, hr0, hr1]
  simp [div_self hbne, add_comm]

/-- `∫₀¹ du/(a² − 1 + u²) = arctan(c⁻¹)/c` with `c = (a² − 1)^{1/2}`, for `Re a > 1`. -/
private theorem integral_inv_sq_sub_one_add_sq {a : ℂ} (ha : 1 < a.re) :
    ∫ u in (0 : ℝ)..1, (a ^ 2 - 1 + ((u ^ 2 : ℝ) : ℂ))⁻¹ =
      arctan (sqrt (a ^ 2 - 1))⁻¹ / sqrt (a ^ 2 - 1) := by
  set c := sqrt (a ^ 2 - 1)
  have hc1 := sq_sub_one_mem_slitPlane_of_one_lt_re ha
  have hcre : 0 < c.re := (sqrt_re_pos_iff _).2 hc1
  have hcne : c ≠ 0 := fun h => by simp [h] at hcre
  have hc2 : c ^ 2 = a ^ 2 - 1 := sq_sqrt _
  have hNre (u : ℝ) : 0 < (c + u * I).re := by simpa using hcre
  have hDre (u : ℝ) : 0 < (c - u * I).re := by simpa using hcre
  have hNne (u : ℝ) : c + u * I ≠ 0 := fun h => by simpa [h] using hNre u
  have hDne (u : ℝ) : c - u * I ≠ 0 := fun h => by simpa [h] using hDre u
  have hden (u : ℝ) : a ^ 2 - 1 + ((u ^ 2 : ℝ) : ℂ) = (c + u * I) * (c - u * I) := by
    push_cast
    linear_combination -hc2 + (u : ℂ) ^ 2 * I_sq
  have hderiv (u : ℝ) (_ : u ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => -I / 2 * log ((c + u * I) / (c - u * I)) / c)
        (a ^ 2 - 1 + ((u ^ 2 : ℝ) : ℂ))⁻¹ u := by
    have hN : HasDerivAt (fun u : ℝ => c + u * I) I u := by
      simpa using ((hasDerivAt_id u).ofReal_comp.mul_const I).const_add c
    have hD : HasDerivAt (fun u : ℝ => c - u * I) (-I) u := by
      simpa using ((hasDerivAt_id u).ofReal_comp.mul_const I).const_sub c
    have hlog := (((hN.div hD (hDne u)).clog_real
      (div_mem_slitPlane_of_re_pos (hDre u) (hNre u))).const_mul (-I / 2)).div_const c
    convert hlog using 1
    have := hNne u
    have := hDne u
    rw [hden]
    simp only [Pi.div_apply]
    field_simp
    linear_combination 2 * c * I_sq
  have hcont : ContinuousOn (fun u : ℝ => (a ^ 2 - 1 + ((u ^ 2 : ℝ) : ℂ))⁻¹) (uIcc 0 1) :=
    (by fun_prop : Continuous fun u : ℝ => a ^ 2 - 1 + ((u ^ 2 : ℝ) : ℂ)).continuousOn.inv₀
      fun u _ => by rw [hden]; exact mul_ne_zero (hNne u) (hDne u)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  -- `Complex.arctan` is defined by `arctan z = -I / 2 * log ((1 + z * I) / (1 - z * I))`.
  rw [arctan, ofReal_one, ofReal_zero, zero_mul, add_zero, sub_zero, div_self hcne, log_one,
    mul_zero, zero_div, sub_zero, one_mul]
  congr 3
  symm
  rw [← mul_div_mul_left _ _ hcne, mul_add, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hcne,
    one_mul]

/-! ### The Laplace transforms -/

/-- **The Laplace transform of `𝐇₀`** (DLMF 11.7.13): for `Re a > 0`, with principal square
root and logarithm,
`∫₀^∞ e^{−at} 𝐇₀(t) dt = (2/(π (1 + a²)^{1/2})) ln((1 + (1 + a²)^{1/2})/a)`, and the integral
converges absolutely. -/
theorem hasLaplace_struveH_zero {a : ℂ} (ha : 0 < a.re) :
    HasLaplace (fun t : ℝ => struveH 0 t) a
      (2 / (π * sqrt (1 + a ^ 2)) * log ((1 + sqrt (1 + a ^ 2)) / a)) := by
  have hk : Measurable (Function.uncurry fun t s : ℝ => sin ((t : ℂ) * s)) := by
    simp only [Function.uncurry_def]; fun_prop
  have h := (hasLaplace_integral_poissonWeight (β := 0) (by simpa using ha) hk
    fun t s _ _ => by rw [zero_mul, Real.exp_zero]; exact norm_sin_ofReal_mul_le t s).const_smul
    (2 / π : ℂ)
  have hv := integral_poissonWeight_mul_comp fun v => (a ^ 2 + 1 - (v : ℂ))⁻¹
  rw [integral_inv_sq_add_one_sub_sq ha] at hv
  have hin : ∫ s in (0 : ℝ)..1, (1 - (s : ℂ) ^ 2) ^ (-(1 / 2) : ℂ) *
      ∫ t in Ioi (0 : ℝ), exp (-a * t) • sin ((t : ℂ) * s) =
      ∫ s in (0 : ℝ)..1, (1 - (s : ℂ) ^ 2) ^ (-(1 / 2) : ℂ) *
        (s * (a ^ 2 + 1 - ((1 - s ^ 2 : ℝ) : ℂ))⁻¹) :=
    intervalIntegral.integral_congr fun s _ => by
      rw [(hasLaplace_sin_ofReal_mul ha s).integral_eq, div_eq_mul_inv]
      push_cast
      ring_nf
  rw [hin, hv] at h
  convert h.congr_ae (g := fun t : ℝ => struveH 0 t) (.of_forall fun t => ?_) using 1
  · rw [smul_eq_mul]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, struveH_zero_eq_integral]

/-- **The Laplace transform of `𝐇₁`** (DLMF 11.7.14): for `Re a > 0`, with principal square
root and logarithm,
`∫₀^∞ e^{−at} 𝐇₁(t) dt = 2/(πa) − (2a/(π (1 + a²)^{1/2})) ln((1 + (1 + a²)^{1/2})/a)`, and the
integral converges absolutely. -/
theorem hasLaplace_struveH_one {a : ℂ} (ha : 0 < a.re) :
    HasLaplace (fun t : ℝ => struveH 1 t) a
      (2 / (π * a) - 2 * a / (π * sqrt (1 + a ^ 2)) * log ((1 + sqrt (1 + a ^ 2)) / a)) := by
  have hH1 : Continuous fun t : ℝ => struveH 1 t := by
    have h := continuous_struveH_natCast_sub_one 2
    rwa [Nat.cast_ofNat, show (2 : ℂ) - 1 = 1 by norm_num] at h
  obtain ⟨C, hC⟩ := exists_norm_poisson_one_le
  have hint : Integrable (fun t : ℝ => exp (-a * t) • struveH 1 t) (volume.restrict (Ioi 0)) := by
    refine integrable_cexp_neg_mul_of_norm_le hH1.aestronglyMeasurable (β := 0) (C := C)
      (by simpa using ha) fun t ht => ?_
    rw [struveH_eq_integral (by norm_num), zero_mul, Real.exp_zero]
    exact hC ht.le fun s _ => norm_sin_ofReal_mul_le t s
  have hderiv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun t : ℝ => struveH 0 t) (2 / π - struveH 1 t) t := by
    refine (hasDerivAt_struveH 0 (ofReal_mem_slitPlane.2 ht)).comp_ofReal.congr_deriv ?_
    simp only [zero_div, zero_mul, zero_sub, zero_add, cpow_zero]
    rw [Gamma_three_halves, ← mul_div_assoc, mul_self_ofReal_sqrt Real.pi_pos.le]
    ring
  have hcont : ContinuousWithinAt (fun t : ℝ => struveH 0 t) (Ici 0) 0 := by
    simpa using (continuous_struveH_natCast_sub_one 1).continuousWithinAt
  have hd := hasLaplace_deriv hcont hderiv (hasLaplace_struveH_zero ha)
    (by simpa only [Pi.sub_def, smul_sub] using
      (hasLaplace_const (2 / π : ℂ) ha).integrable.sub hint)
  have h := (hasLaplace_const (2 / π : ℂ) ha).sub hd
  rw [ofReal_zero, struveH_zero_right (by norm_num)] at h
  have ha0 : a ≠ 0 := fun h0 => by simp [h0] at ha
  convert h using 1
  · funext t
    simp
  · simp only [smul_eq_mul, sub_zero]
    field_simp

/-- **The Laplace transform of `𝐋₀`** (DLMF 11.7.15): for `Re a > 1`, with principal square
root and arctangent,
`∫₀^∞ e^{−at} 𝐋₀(t) dt = (2/(π (a² − 1)^{1/2})) arctan((a² − 1)^{−1/2})`, and the integral
converges absolutely. -/
theorem hasLaplace_struveL_zero {a : ℂ} (ha : 1 < a.re) :
    HasLaplace (fun t : ℝ => struveL 0 t) a
      (2 / (π * sqrt (a ^ 2 - 1)) * arctan (sqrt (a ^ 2 - 1))⁻¹) := by
  have hk : Measurable (Function.uncurry fun t s : ℝ => sinh ((t : ℂ) * s)) := by
    simp only [Function.uncurry_def]; fun_prop
  have h := (hasLaplace_integral_poissonWeight (β := 1) ha hk
    fun t s ht hs => by
      rw [one_mul]
      exact norm_sinh_ofReal_mul_le ht.le (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)).const_smul
    (2 / π : ℂ)
  have hv := integral_poissonWeight_mul_comp fun v => (a ^ 2 - 1 + (v : ℂ))⁻¹
  rw [integral_inv_sq_sub_one_add_sq ha] at hv
  have hin : ∫ s in (0 : ℝ)..1, (1 - (s : ℂ) ^ 2) ^ (-(1 / 2) : ℂ) *
      ∫ t in Ioi (0 : ℝ), exp (-a * t) • sinh ((t : ℂ) * s) =
      ∫ s in (0 : ℝ)..1, (1 - (s : ℂ) ^ 2) ^ (-(1 / 2) : ℂ) *
        (s * (a ^ 2 - 1 + ((1 - s ^ 2 : ℝ) : ℂ))⁻¹) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      have hsa : |s| < a.re := (abs_le.2 ⟨by linarith [hs.1], hs.2⟩).trans_lt ha
      rw [(hasLaplace_sinh_ofReal_mul hsa).integral_eq, div_eq_mul_inv]
      push_cast
      ring_nf
  rw [hin, hv] at h
  convert h.congr_ae (g := fun t : ℝ => struveL 0 t) (.of_forall fun t => ?_) using 1
  · rw [smul_eq_mul]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, struveL_zero_eq_integral]

/-- **The Laplace transform of `𝐋₁`** (DLMF 11.7.16): for `Re a > 1`, with principal square
root and arctangent,
`∫₀^∞ e^{−at} 𝐋₁(t) dt = (2a/(π (a² − 1)^{1/2})) arctan((a² − 1)^{−1/2}) − 2/(πa)`, and the
integral converges absolutely. -/
theorem hasLaplace_struveL_one {a : ℂ} (ha : 1 < a.re) :
    HasLaplace (fun t : ℝ => struveL 1 t) a
      (2 * a / (π * sqrt (a ^ 2 - 1)) * arctan (sqrt (a ^ 2 - 1))⁻¹ - 2 / (π * a)) := by
  have ha' : 0 < a.re := by linarith
  have hL1 : Continuous fun t : ℝ => struveL 1 t := by
    have h := continuous_struveL_natCast_sub_one 2
    rwa [Nat.cast_ofNat, show (2 : ℂ) - 1 = 1 by norm_num] at h
  obtain ⟨C, hC⟩ := exists_norm_poisson_one_le
  have hint : Integrable (fun t : ℝ => exp (-a * t) • struveL 1 t) (volume.restrict (Ioi 0)) := by
    refine integrable_cexp_neg_mul_of_norm_le hL1.aestronglyMeasurable (β := 1) (C := C) ha
      fun t ht => ?_
    rw [struveL_eq_integral (by norm_num), one_mul]
    exact hC ht.le fun s hs => norm_sinh_ofReal_mul_le ht.le (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)
  have hderiv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun t : ℝ => struveL 0 t) (struveL 1 t + 2 / π) t := by
    refine (hasDerivAt_struveL 0 (ofReal_mem_slitPlane.2 ht)).comp_ofReal.congr_deriv ?_
    simp only [zero_div, zero_mul, zero_add, cpow_zero]
    rw [Gamma_three_halves, ← mul_div_assoc, mul_self_ofReal_sqrt Real.pi_pos.le]
    ring
  have hcont : ContinuousWithinAt (fun t : ℝ => struveL 0 t) (Ici 0) 0 := by
    simpa using (continuous_struveL_natCast_sub_one 1).continuousWithinAt
  have hd := hasLaplace_deriv hcont hderiv (hasLaplace_struveL_zero ha)
    (by simpa only [Pi.add_def, smul_add] using
      hint.add (hasLaplace_const (2 / π : ℂ) ha').integrable)
  have h := hd.sub (hasLaplace_const (2 / π : ℂ) ha')
  rw [ofReal_zero, struveL_zero_right (by norm_num)] at h
  have ha0 : a ≠ 0 := fun h0 => by simp [h0] at ha'
  convert h using 1
  · funext t
    simp
  · simp only [smul_eq_mul, sub_zero]
    field_simp

end Complex
