/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Pfaff
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Binomial

/-!
# Transposition and reflection of the degree for `𝔓^τ_{mn}(cosh t)`

For `τ ∈ ℂ`, real `n` and `m = n + k` with `k ∈ ℤ`, the matrix elements `𝔓^τ_{mn}(cosh t)` of
the boosts of `SU(1,1)` (`TauCeti.SU11.boostMatrixElement`) satisfy two symmetries, stated with
reciprocal Gamma functions so that they hold at the poles too (Vilenkin–Klimyk, §6.5.5):

* **transposition**,
  `𝔓^τ_{mn} / (Γ(τ + n + 1) Γ(τ − n + 1)) = 𝔓^τ_{nm} / (Γ(τ + m + 1) Γ(τ − m + 1))`;
* **reflection of the degree**,
  `𝔓^{−τ−1}_{mn} / (Γ(τ − m + 1) Γ(τ + m + 1)) = (−1)^k 𝔓^τ_{mn} / (Γ(τ − n + 1) Γ(τ + n + 1))`.

## Main results

* `TauCeti.SU11.boostMatrixElement_swap`: transposition of the weights.
* `TauCeti.SU11.boostMatrixElement_reflect`: reflection `τ ↦ −τ − 1` of the degree.
* `TauCeti.SU11.boostMatrixElement_im_eq_zero_of_re_eq_neg_half`: on the principal line
  `Re τ = −1/2`, the diagonal matrix elements `𝔓^τ_{mm}` are real.

## Implementation notes

For a natural shift `k`, both sides are read off the `tanh²` form
`𝔓^τ_{n+k,n} = cosh(t/2)^{2τ} (−(τ − n))^{(k)} (−tanh(t/2))^k ₂F₁(−τ + n + k, −τ − n; k + 1;
tanh²(t/2))` (`TauCeti.SU11.boostMatrixElement_add_natCast_eq_ordinaryHypergeometric`), where the
Pochhammer factor combines with the reciprocal Gamma functions. Transposition then follows from the
symmetry of `₂F₁` in its upper parameters, after sign reversal `𝔓^τ_{n,n+k} = 𝔓^τ_{−n,−n−k}`;
reflection follows from Euler's transformation
`₂F₁(a, b; c; x) = (1 − x)^{c−a−b} ₂F₁(c − a, c − b; c; x)` with `1 − tanh²(t/2) = cosh⁻²(t/2)`.
Euler's transformation is obtained from Pfaff's transformation
(`Complex.regularizedGaussHGFun_pfaff`) applied twice on a real segment, and continued to the unit
disc by the identity theorem. Negative shifts reduce to natural ones by sign reversal.

The statements and the route through the hypergeometric form follow
`SFVK/SU11/MatrixElementSpecialFunctions.lean` of B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), adapted to the Tau Ceti API.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.5.
* NIST Digital Library of Mathematical Functions, 15.8.1, <https://dlmf.nist.gov/15.8>.
-/

public section

noncomputable section

open Complex Filter Set
open scoped ComplexConjugate Nat Real Topology

namespace TauCeti.SU11

/-! ### Euler's transformation -/

/-- Euler's transformation on the real segment `|x| < 1/2`, by Pfaff's transformation applied
twice. -/
private theorem regularizedGaussHGFun_euler_ofReal (a b c : ℂ) {x : ℝ} (hx : |x| < 1 / 2) :
    regularizedGaussHGFun a b c x =
      (1 - (x : ℂ)) ^ (c - a - b) * regularizedGaussHGFun (c - a) (c - b) c x := by
  obtain ⟨-, hx₂⟩ := abs_lt.1 hx
  have hx1 : x - 1 ≠ 0 := by linarith
  set w : ℝ := x / (x - 1) with hw_def
  have hxw : w / (w - 1) = x := by
    rw [hw_def]
    field_simp
    ring
  have hw₁ : |w| < 1 := by
    rw [hw_def, abs_div, div_lt_one (abs_pos.2 hx1), abs_of_neg (by linarith : x - 1 < 0)]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have h₁ := regularizedGaussHGFun_pfaff a b c (z := x) (by rw [Real.norm_eq_abs]; linarith)
    (by rwa [Real.norm_eq_abs, ← hw_def])
  have h₂ := regularizedGaussHGFun_pfaff (c - b) a c (z := w) (by rwa [Real.norm_eq_abs])
    (by rw [Real.norm_eq_abs, hxw]; linarith)
  have hwC : (x : ℂ) / ((x : ℂ) - 1) = w := by rw [hw_def]; push_cast; rfl
  have hxC : (w : ℂ) / ((w : ℂ) - 1) = x := by exact_mod_cast hxw
  have h1w : 1 - (w : ℂ) = (1 - (x : ℂ))⁻¹ := by
    rw [hw_def]
    push_cast
    have : (x : ℂ) - 1 ≠ 0 := by exact_mod_cast hx1
    have : (1 : ℂ) - x ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
      linarith
    field_simp
    ring
  have hx' : ‖(x : ℂ)‖ < 1 := by rw [norm_real, Real.norm_eq_abs]; linarith
  have hslit : 1 - (x : ℂ) ∈ slitPlane := by
    simpa [sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one (z := -(x : ℂ)) (by simpa using hx')
  have hpos : (1 - (x : ℂ)).arg ≠ π := slitPlane_arg_ne_pi hslit
  have hne : 1 - (x : ℂ) ≠ 0 := slitPlane_ne_zero hslit
  rw [h₁, hwC, regularizedGaussHGFun_symm a (c - b) c, h₂, hxC, h1w, inv_cpow _ _ hpos,
    ← cpow_neg, neg_neg, regularizedGaussHGFun_symm (c - b) (c - a) c, ← mul_assoc,
    ← cpow_add _ _ hne]
  congr 2
  ring

/-- Euler's transformation (DLMF 15.8.1) for the regularized Gauss function on the unit disc:
`𝐅(a, b; c; z) = (1 − z)^{c−a−b} 𝐅(c − a, c − b; c; z)`. -/
private theorem regularizedGaussHGFun_euler (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedGaussHGFun a b c z =
      (1 - z) ^ (c - a - b) * regularizedGaussHGFun (c - a) (c - b) c z := by
  have hslit : ∀ w : ℂ, ‖w‖ < 1 → 1 - w ∈ slitPlane := fun w hw => by
    simpa [sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one (z := -w) (by simpa using hw)
  -- the identity theorem on the unit disc
  have hf : AnalyticOnNhd ℂ (regularizedGaussHGFun a b c) (Metric.ball 0 1) :=
    analyticOnNhd_regularizedGaussHGFun a b c
  have hg : AnalyticOnNhd ℂ (fun w => (1 - w) ^ (c - a - b) *
      regularizedGaussHGFun (c - a) (c - b) c w) (Metric.ball 0 1) := fun w hw => by
    have hw' : ‖w‖ < 1 := by simpa using hw
    exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const (hslit w hw')).mul
      (analyticOnNhd_regularizedGaussHGFun _ _ _ w hw)
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] 0, regularizedGaussHGFun a b c x =
      (1 - (x : ℂ)) ^ (c - a - b) * regularizedGaussHGFun (c - a) (c - b) c x := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2))] with x hx
    exact regularizedGaussHGFun_euler_ofReal a b c (abs_lt.2 hx)
  have htend : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_ofReal.tendsto' 0 0 ofReal_zero |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun x hx => by simpa using hx)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_ball 0 1).isPreconnected
    (Metric.mem_ball_self one_pos) (htend.frequently hev.frequently) (by simpa using hz)

/-- Euler's transformation (DLMF 15.8.1) for `₂F₁` on the unit disc, for `c ∉ −ℕ`. -/
private theorem ordinaryHypergeometric_euler (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) {z : ℂ}
    (hz : ‖z‖ < 1) :
    ₂F₁ a b c z = (1 - z) ^ (c - a - b) * ₂F₁ (c - a) (c - b) c z := by
  have hΓ : Gamma c ≠ 0 := Gamma_ne_zero hc
  have h₁ := ordinaryHypergeometric_div_Gamma_eq (a := a) (b := b) (z := z) hc
  have h₂ := ordinaryHypergeometric_div_Gamma_eq (a := c - a) (b := c - b) (z := z) hc
  rw [div_eq_iff hΓ] at h₁ h₂
  rw [h₁, h₂, regularizedGaussHGFun_euler a b c hz]
  ring

/-! ### The `tanh²` form with reciprocal Gamma factors -/

/-- The `tanh²` form, with the Pochhammer factor absorbed into `1 / Γ(τ − n + 1)`:
`𝔓^τ_{n+k,n} / Γ(τ − n + 1) = cosh(t/2)^{2τ} tanh(t/2)^k / (k! Γ(τ − n − k + 1)) ₂F₁(…)`. -/
private theorem boostMatrixElement_mul_inv_Gamma_sub (τ : ℂ) (n t : ℝ) (k : ℕ) :
    boostMatrixElement τ (n + k) n t * (Gamma (τ - n + 1))⁻¹ =
      (Real.cosh (t / 2) : ℂ) ^ (2 * τ) * ((Real.tanh (t / 2) : ℂ) ^ k * (k ! : ℂ)⁻¹ *
        (Gamma (τ - n - k + 1))⁻¹ *
          ₂F₁ (-(τ - n) + k) (-(τ + n)) (k + 1 : ℂ) ((Real.tanh (t / 2) : ℂ) ^ 2)) := by
  -- `(−a)^{(k)} (−1)^k / Γ(a + 1) = 1 / (k! Γ(a − k + 1))` with `a = τ − n`
  have hΓ := inv_Gamma_eq_ascPochhammer_eval_mul_inv_Gamma_add_natCast (τ - n - k + 1) k
  rw [show τ - n - k + 1 + k = τ - n + 1 by ring] at hΓ
  have hpoch : (ascPochhammer ℂ k).eval (-(τ - n)) =
      (-1) ^ k * (ascPochhammer ℂ k).eval (τ - n - k + 1) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_ascPochhammer]
  have hsign : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [boostMatrixElement_add_natCast_eq_ordinaryHypergeometric,
    TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer, hpoch, hΓ, neg_pow]
  linear_combination ((Real.cosh (t / 2) : ℂ) ^ (2 * τ) * (k ! : ℂ)⁻¹ *
    (ascPochhammer ℂ k).eval (τ - n - k + 1) * (Gamma (τ - n + 1))⁻¹ *
      (Real.tanh (t / 2) : ℂ) ^ k *
        ₂F₁ (-(τ - n) + k) (-(τ + n)) (k + 1 : ℂ) ((Real.tanh (t / 2) : ℂ) ^ 2)) * hsign

/-- The `tanh²` form, with the Pochhammer factor absorbed into `1 / Γ(n − τ + k)`:
`𝔓^τ_{n+k,n} / Γ(n − τ + k) = cosh(t/2)^{2τ} (−tanh(t/2))^k / (k! Γ(n − τ)) ₂F₁(…)`. -/
private theorem boostMatrixElement_mul_inv_Gamma_add (τ : ℂ) (n t : ℝ) (k : ℕ) :
    boostMatrixElement τ (n + k) n t * (Gamma (-(τ - n) + k))⁻¹ =
      (Real.cosh (t / 2) : ℂ) ^ (2 * τ) * ((-(Real.tanh (t / 2) : ℂ)) ^ k * (k ! : ℂ)⁻¹ *
        (Gamma (-(τ - n)))⁻¹ *
          ₂F₁ (-(τ - n) + k) (-(τ + n)) (k + 1 : ℂ) ((Real.tanh (t / 2) : ℂ) ^ 2)) := by
  rw [boostMatrixElement_add_natCast_eq_ordinaryHypergeometric,
    TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
    inv_Gamma_eq_ascPochhammer_eval_mul_inv_Gamma_add_natCast (-(τ - n)) k]
  ring

/-! ### Transposition -/

/-- Transposition for a natural shift `k`. -/
private theorem boostMatrixElement_swap_natCast (τ : ℂ) (n : ℝ) (k : ℕ) (t : ℝ) :
    boostMatrixElement τ (n + k) n t * ((Gamma (τ + n + 1))⁻¹ * (Gamma (τ - n + 1))⁻¹) =
      boostMatrixElement τ n (n + k) t *
        ((Gamma (τ + (n + k : ℝ) + 1))⁻¹ * (Gamma (τ - (n + k : ℝ) + 1))⁻¹) := by
  -- sign reversal: `𝔓^τ_{n,n+k} = 𝔓^τ_{N+k,N}` with `N = −(n + k)`
  have hrev : boostMatrixElement τ n (n + k) t =
      boostMatrixElement τ (-(n + k) + k) (-(n + k)) t := by
    have h := boostMatrixElement_neg_neg τ (n + k) (-(k : ℤ)) t
    rw [show n + (k : ℝ) + ((-(k : ℤ) : ℤ) : ℝ) = n by push_cast; ring] at h
    rw [← h, show -(n + (k : ℝ)) + k = -n by ring]
  have h₁ := boostMatrixElement_mul_inv_Gamma_sub τ n t k
  have h₂ := boostMatrixElement_mul_inv_Gamma_sub τ (-(n + k)) t k
  -- the two `₂F₁` agree by the symmetry in the upper parameters
  have hF : ₂F₁ (-(τ - ((-(n + k) : ℝ) : ℂ)) + k) (-(τ + ((-(n + k) : ℝ) : ℂ))) (k + 1 : ℂ)
      ((Real.tanh (t / 2) : ℂ) ^ 2) =
      ₂F₁ (-(τ - n) + k) (-(τ + n)) (k + 1 : ℂ) ((Real.tanh (t / 2) : ℂ) ^ 2) := by
    rw [ordinaryHypergeometric, ordinaryHypergeometricSeries_symm, ← ordinaryHypergeometric]
    congr 1 <;> push_cast <;> ring
  rw [hF] at h₂
  rw [hrev]
  have e₁ : τ - ((-(n + k) : ℝ) : ℂ) + 1 = τ + ((n + k : ℝ) : ℂ) + 1 := by push_cast; ring
  have e₂ : τ - ((-(n + k) : ℝ) : ℂ) - k + 1 = τ + n + 1 := by push_cast; ring
  rw [e₁, e₂] at h₂
  rw [show τ - n - k + 1 = τ - ((n + k : ℝ) : ℂ) + 1 by push_cast; ring] at h₁
  linear_combination (Gamma (τ + n + 1))⁻¹ * h₁ - (Gamma (τ - ((n + k : ℝ) : ℂ) + 1))⁻¹ * h₂

/-- **Transposition** (Vilenkin–Klimyk, §6.5.5): for `τ ∈ ℂ`, real `n`, `m = n + k` with
`k ∈ ℤ`, and real `t`,
`𝔓^τ_{mn} / (Γ(τ + n + 1) Γ(τ − n + 1)) = 𝔓^τ_{nm} / (Γ(τ + m + 1) Γ(τ − m + 1))`, with
reciprocal Gamma functions, so that both sides vanish at the poles. -/
theorem boostMatrixElement_swap (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    boostMatrixElement τ (n + k) n t * ((Gamma (τ + n + 1))⁻¹ * (Gamma (τ - n + 1))⁻¹) =
      boostMatrixElement τ n (n + k) t *
        ((Gamma (τ + (n + k : ℝ) + 1))⁻¹ * (Gamma (τ - (n + k : ℝ) + 1))⁻¹) := by
  obtain ⟨l, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa only [Int.cast_natCast] using boostMatrixElement_swap_natCast τ n l t
  · have h := boostMatrixElement_swap_natCast τ (n - l) l t
    simp only [sub_add_cancel] at h
    simp only [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg]
    rw [ofReal_sub] at h ⊢
    linear_combination -h

/-! ### Reflection of the degree -/

/-- For `cosh(t/2)`, `cosh(t/2)^{−2τ−2} ₂F₁(τ + 1 + n + k, τ + 1 − n; k + 1; tanh²(t/2))` equals
`cosh(t/2)^{2τ} ₂F₁(−τ + n + k, −τ − n; k + 1; tanh²(t/2))`, by Euler's transformation and
`1 − tanh²(t/2) = cosh⁻²(t/2)`. -/
private theorem cosh_cpow_mul_ordinaryHypergeometric_reflect (τ : ℂ) (n t : ℝ) (k : ℕ) :
    (Real.cosh (t / 2) : ℂ) ^ (2 * (-τ - 1)) *
        ₂F₁ (-(-τ - 1 - n) + k) (-(-τ - 1 + n)) (k + 1 : ℂ) ((Real.tanh (t / 2) : ℂ) ^ 2) =
      (Real.cosh (t / 2) : ℂ) ^ (2 * τ) *
        ₂F₁ (-(τ - n) + k) (-(τ + n)) (k + 1 : ℂ) ((Real.tanh (t / 2) : ℂ) ^ 2) := by
  have hc : ∀ j : ℕ, (k + 1 : ℂ) ≠ -j := fun j h => by
    have h' := congrArg re h
    simp only [add_re, natCast_re, one_re, neg_re] at h'
    linarith [(j.cast_nonneg : (0 : ℝ) ≤ j), (k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hz : ‖(Real.tanh (t / 2) : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
    have h := Real.abs_tanh_lt_one (t / 2)
    nlinarith [abs_nonneg (Real.tanh (t / 2)), sq_abs (Real.tanh (t / 2))]
  -- the upper parameters after Euler's transformation, up to order
  have hsymm : ₂F₁ (k + 1 - (-(-τ - 1 - n) + k)) (k + 1 - -(-τ - 1 + n)) (k + 1 : ℂ)
      ((Real.tanh (t / 2) : ℂ) ^ 2) =
      ₂F₁ (-(τ - n) + k) (-(τ + n)) (k + 1 : ℂ) ((Real.tanh (t / 2) : ℂ) ^ 2) := by
    rw [ordinaryHypergeometric, ordinaryHypergeometricSeries_symm, ← ordinaryHypergeometric]
    congr 1 <;> ring
  -- `cosh(t/2)^{−2τ−2} (1 − tanh²(t/2))^{−2τ−1} = cosh(t/2)^{2τ}`
  have hc0 : 0 < Real.cosh (t / 2) := Real.cosh_pos _
  have h1z : 1 - (Real.tanh (t / 2) : ℂ) ^ 2 = ((Real.cosh (t / 2) ^ 2)⁻¹ : ℝ) := by
    have h : 1 - Real.tanh (t / 2) ^ 2 = (Real.cosh (t / 2) ^ 2)⁻¹ := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.cosh_sq]
      field_simp
      ring
    exact_mod_cast h
  have hlog : log ((Real.cosh (t / 2) ^ 2)⁻¹ : ℝ) = -(2 * log (Real.cosh (t / 2))) := by
    rw [← ofReal_log (by positivity), ← ofReal_log hc0.le, Real.log_inv, Real.log_pow]
    push_cast
    ring
  rw [ordinaryHypergeometric_euler _ _ hc hz, hsymm, ← mul_assoc, h1z,
    cpow_def_of_ne_zero (ofReal_ne_zero.2 hc0.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.2 (by positivity)), hlog,
    cpow_def_of_ne_zero (ofReal_ne_zero.2 hc0.ne'), ← Complex.exp_add]
  congr 2
  ring

/-- Reflection for a natural shift `k`. -/
private theorem boostMatrixElement_reflect_natCast (τ : ℂ) (n : ℝ) (k : ℕ) (t : ℝ) :
    boostMatrixElement (-τ - 1) (n + k) n t *
        ((Gamma (τ - (n + k : ℝ) + 1))⁻¹ * (Gamma (τ + (n + k : ℝ) + 1))⁻¹) =
      (-1 : ℂ) ^ k * boostMatrixElement τ (n + k) n t *
        ((Gamma (τ - n + 1))⁻¹ * (Gamma (τ + n + 1))⁻¹) := by
  have h₁ := boostMatrixElement_mul_inv_Gamma_add (-τ - 1) n t k
  have h₂ := boostMatrixElement_mul_inv_Gamma_sub τ n t k
  have hCF := cosh_cpow_mul_ordinaryHypergeometric_reflect τ n t k
  rw [show Gamma (-(-τ - 1 - (n : ℂ)) + k) = Gamma (τ + ((n + k : ℝ) : ℂ) + 1) by
      congr 1; push_cast; ring,
    show Gamma (-(-τ - 1 - (n : ℂ))) = Gamma (τ + n + 1) by congr 1; ring, neg_pow] at h₁
  rw [show τ - n - k + 1 = τ - ((n + k : ℝ) : ℂ) + 1 by push_cast; ring] at h₂
  linear_combination (Gamma (τ - ((n + k : ℝ) : ℂ) + 1))⁻¹ * h₁ -
    (-1 : ℂ) ^ k * (Gamma (τ + n + 1))⁻¹ * h₂ +
    (-1 : ℂ) ^ k * (Real.tanh (t / 2) : ℂ) ^ k * (k ! : ℂ)⁻¹ * (Gamma (τ + n + 1))⁻¹ *
      (Gamma (τ - ((n + k : ℝ) : ℂ) + 1))⁻¹ * hCF


/-- **Reflection of the degree** (Vilenkin–Klimyk, §6.5.5): for `τ ∈ ℂ`, real `n`, `m = n + k`
with `k ∈ ℤ`, and real `t`,
`𝔓^{−τ−1}_{mn} / (Γ(τ − m + 1) Γ(τ + m + 1)) = (−1)^k 𝔓^τ_{mn} / (Γ(τ − n + 1) Γ(τ + n + 1))`,
with reciprocal Gamma functions, so that both sides vanish at the poles. -/
theorem boostMatrixElement_reflect (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    boostMatrixElement (-τ - 1) (n + k) n t *
        ((Gamma (τ - (n + k : ℝ) + 1))⁻¹ * (Gamma (τ + (n + k : ℝ) + 1))⁻¹) =
      (-1 : ℂ) ^ k * boostMatrixElement τ (n + k) n t *
        ((Gamma (τ - n + 1))⁻¹ * (Gamma (τ + n + 1))⁻¹) := by
  obtain ⟨l, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa only [Int.cast_natCast, zpow_natCast] using boostMatrixElement_reflect_natCast τ n l t
  · -- sign reversal turns the shift `−l` at `n` into the shift `l` at `−n`
    have h := boostMatrixElement_reflect_natCast τ (-n) l t
    have hm : -n + (l : ℝ) = -(n + ((-l : ℤ) : ℝ)) := by push_cast; ring
    rw [hm, boostMatrixElement_neg_neg, boostMatrixElement_neg_neg] at h
    have hpow : (-1 : ℂ) ^ (-(l : ℤ)) = (-1) ^ l := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one, zpow_natCast]
    rw [hpow]
    push_cast at h ⊢
    rw [show τ - -(n + -(l : ℂ)) + 1 = τ + (n + -l) + 1 by ring,
      show τ + -(n + -(l : ℂ)) + 1 = τ - (n + -l) + 1 by ring,
      show τ - -(n : ℂ) + 1 = τ + n + 1 by ring, show τ + -(n : ℂ) + 1 = τ - n + 1 by ring] at h
    linear_combination h

/-- On the principal line `Re τ = −1/2`, the diagonal matrix elements `𝔓^τ_{nn}(cosh t)` are
real: by conjugation `conj 𝔓^τ_{nn} = 𝔓^{−τ−1}_{nn}`, which equals `𝔓^τ_{nn}` by reflection of
the degree when `Im τ ≠ 0`, and `τ = −1/2` is real. -/
theorem boostMatrixElement_im_eq_zero_of_re_eq_neg_half {τ : ℂ} (hτ : τ.re = -1 / 2)
    (n t : ℝ) : (boostMatrixElement τ n n t).im = 0 := by
  have h0 : ∀ σ : ℂ, boostMatrixElement σ n n t = boostMatrixElement σ (n + (0 : ℤ)) n t :=
    fun σ => by rw [Int.cast_zero, add_zero]
  rcases eq_or_ne τ.im 0 with hρ | hρ
  · rw [h0]
    exact boostMatrixElement_im_eq_zero_of_degree_im_eq_zero n 0 t hρ
  have hΓ : ∀ s : ℝ, Gamma (τ + s + 1) ≠ 0 := fun s => Gamma_ne_zero fun m h => hρ (by
    simpa using congrArg im h)
  have hconj : conj τ = -τ - 1 := Complex.ext (by simp; linarith) (by simp)
  have hrefl := boostMatrixElement_reflect τ n 0 t
  simp only [Int.cast_zero, add_zero, zpow_zero, one_mul] at hrefl
  have hΓ' : Gamma (τ - n + 1) ≠ 0 := by simpa [sub_eq_add_neg] using hΓ (-n)
  have heq : boostMatrixElement (-τ - 1) n n t = boostMatrixElement τ n n t :=
    mul_right_cancel₀ (mul_ne_zero (inv_ne_zero hΓ') (inv_ne_zero (hΓ n))) hrefl
  apply Complex.conj_eq_iff_im.mp
  rw [h0, conj_boostMatrixElement, ← h0, hconj, heq]
  exact h0 τ

end TauCeti.SU11
