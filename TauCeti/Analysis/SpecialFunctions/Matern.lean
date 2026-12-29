/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.PositiveAxisK
import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The Matérn correlation function

For a smoothness `ν` and a scale `θ`, the Matérn correlation function is
`φ_{ν,θ}(t) = 2^{1 - ν} / Γ(ν) (|t| / θ)^ν K_ν(|t| / θ)` for `t ≠ 0`, with `φ_{ν,θ}(0) = 1`, where
`K_ν` is the modified Bessel function of the second kind, here
`Complex.positiveAxisBesselK`. It is used for `ν, θ > 0`. For `θ ≤ 0` and `t ≠ 0` the value is
`0`, because `Complex.positiveAxisBesselK` vanishes at nonpositive arguments.

For `θ > 0` and `t ≥ 0`, at half-integer orders the Matérn correlation is elementary:
`φ_{1/2,θ}(t) = e^{-t/θ}`,
`φ_{3/2,θ}(t) = (1 + t/θ) e^{-t/θ}`, and in general `φ_{m+1/2,θ}(t)` is `e^{-t/θ}` times a
polynomial of degree `m` in `t/θ`. This follows from `K_{1/2}` and from the
recurrence `φ_{ν+1,θ}(t) = φ_{ν,θ}(t) + (t/θ)² / (4 ν (ν - 1)) φ_{ν-1,θ}(t)`, a form of the
three-term recurrence of `K_ν` in the order, for `ν ≠ 0, 1`.

## Main definitions

* `TauCeti.maternCorrelation`: the Matérn correlation function `φ_{ν,θ}`.

## Main results

* `TauCeti.maternCorrelation_zero`, `TauCeti.maternCorrelation_of_ne_zero`,
  `TauCeti.maternCorrelation_neg`, `TauCeti.maternCorrelation_abs`,
  `TauCeti.maternCorrelation_of_nonpos`: the values at `0` and off `0`, evenness in `t`, and the
  value `0` for `θ ≤ 0` and `t ≠ 0`.
* `TauCeti.maternCorrelation_eq_two_div_Gamma_mul`: the normalization
  `φ_{ν,θ}(t) = 2 / Γ(ν) (x / 2)^ν K_ν(x)`, `x = |t| / θ`, for `t ≠ 0`.
* `TauCeti.continuousAt_maternCorrelation_zero`: continuity at `t = 0`, for `ν, θ > 0`.
* `TauCeti.hasDerivAt_maternCorrelation_add_one`,
  `TauCeti.hasDerivAt_maternCorrelation_add_one_of_ne_zero`: the derivative at `t ≠ 0` of the
  correlation of order `ν + 1`, in terms of `K_ν`, and in terms of `φ_{ν,θ}` for `ν ≠ 0`.
* `TauCeti.maternCorrelation_add_one`: the recurrence in the order, for `ν ≠ 0, 1`.
* For `θ > 0` and `t ≥ 0`, `TauCeti.maternCorrelation_half` gives
  `φ_{1/2,θ}(t) = e^{-t/θ}`.
* For `θ > 0` and `t ≥ 0`, `TauCeti.maternCorrelation_threeHalves` gives
  `φ_{3/2,θ}(t) = (1 + t/θ) e^{-t/θ}`.
* `TauCeti.maternCorrelation_halfInteger_exists_polynomial` supplies a polynomial of degree `m`
  working for every `θ > 0` and `t ≥ 0`; `TauCeti.maternCorrelation_halfInteger` specializes it
  to a fixed positive scale: `φ_{m+1/2,θ}(t)` is `e^{-t/θ}` times that polynomial in `t/θ`.

## References

* T. Gneiting and P. Guttorp, Continuous parameter stochastic process theory, in *Handbook of
  Spatial Statistics* (A. E. Gelfand, P. J. Diggle, M. Fuentes and P. Guttorp, eds.), CRC Press,
  2010, Table 2.2, p. 24.
* T. Gneiting, Strictly and non-strictly positive definite functions on spheres, *Bernoulli* 19
  (2013), 1327–1349, p. 1345.

The definition, the recurrence in the order and the half-integer orders are adapted from
`maternCorrelation`, `maternCorrelation_add_one`, `maternCorrelation_half`,
`maternCorrelation_threeHalves` and `maternCorrelation_halfInteger` of B. Braams, `lean-MSSS`,
file `MSSS/RandomFields/Matern/Basic.lean` (<https://github.com/bjbraams/lean-MSSS>).
-/

public section

open Complex (positiveAxisBesselK)
open Filter
open scoped Topology

namespace TauCeti

/-- The **Matérn correlation** `φ_{ν,θ}(t) = 2^{1 - ν} / Γ(ν) (|t| / θ)^ν K_ν(|t| / θ)`, with the
value `1` at `t = 0`. It is used for `ν, θ > 0`. -/
noncomputable def maternCorrelation (ν θ t : ℝ) : ℝ :=
  if t = 0 then 1 else
    2 ^ (1 - ν) / Real.Gamma ν * (|t| / θ) ^ ν * (positiveAxisBesselK ν (|t| / θ)).re

/-- The defining formula of the Matérn correlation. -/
theorem maternCorrelation_def (ν θ t : ℝ) :
    maternCorrelation ν θ t = if t = 0 then 1 else
      2 ^ (1 - ν) / Real.Gamma ν * (|t| / θ) ^ ν * (positiveAxisBesselK ν (|t| / θ)).re :=
  (rfl)

/-- The Matérn correlation is `1` at `t = 0`, for all `ν` and `θ`. -/
@[simp]
theorem maternCorrelation_zero (ν θ : ℝ) : maternCorrelation ν θ 0 = 1 := by
  rw [maternCorrelation_def, ite_eq_left rfl]

/-- The Matérn correlation off `t = 0`. -/
theorem maternCorrelation_of_ne_zero (ν θ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    maternCorrelation ν θ t =
      2 ^ (1 - ν) / Real.Gamma ν * (|t| / θ) ^ ν * (positiveAxisBesselK ν (|t| / θ)).re := by
  rw [maternCorrelation_def, ite_eq_right ht]

/-- The Matérn correlation is even in `t`. -/
@[simp]
theorem maternCorrelation_neg (ν θ t : ℝ) :
    maternCorrelation ν θ (-t) = maternCorrelation ν θ t := by
  simp only [maternCorrelation_def, neg_eq_zero, abs_neg]

/-- The Matérn correlation depends on `t` through `|t|`. -/
@[simp]
theorem maternCorrelation_abs (ν θ t : ℝ) :
    maternCorrelation ν θ |t| = maternCorrelation ν θ t := by
  rcases abs_choice t with h | h
  · rw [h]
  · rw [h, maternCorrelation_neg]

/-- For `θ ≤ 0` the Matérn correlation is `0` off `t = 0`, because `K_ν` is extended by `0` to
nonpositive arguments. -/
@[simp]
theorem maternCorrelation_of_nonpos (ν : ℝ) {θ t : ℝ} (hθ : θ ≤ 0) (ht : t ≠ 0) :
    maternCorrelation ν θ t = 0 := by
  rw [maternCorrelation_of_ne_zero ν θ ht, Complex.positiveAxisBesselK_of_nonpos _
    (div_nonpos_of_nonneg_of_nonpos (abs_nonneg t) hθ), Complex.zero_re, mul_zero]

/-- The Matérn correlation off `t = 0`, normalized as in the small-argument limit of `K_ν`:
`φ_{ν,θ}(t) = 2 / Γ(ν) (x / 2)^ν K_ν(x)` with `x = |t| / θ`. -/
theorem maternCorrelation_eq_two_div_Gamma_mul (ν θ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    maternCorrelation ν θ t = 2 / Real.Gamma ν *
      ((|t| / θ / 2) ^ ν * (positiveAxisBesselK ν (|t| / θ)).re) := by
  rcases le_or_gt θ 0 with hθ | hθ
  · rw [maternCorrelation_of_nonpos ν hθ ht, Complex.positiveAxisBesselK_of_nonpos _
      (div_nonpos_of_nonneg_of_nonpos (abs_nonneg t) hθ), Complex.zero_re, mul_zero, mul_zero]
  rw [maternCorrelation_of_ne_zero ν θ ht, Real.div_rpow (by positivity) zero_le_two,
    Real.rpow_sub two_pos, Real.rpow_one]
  ring

/-- For `ν, θ > 0` the Matérn correlation is continuous at `t = 0`. -/
theorem continuousAt_maternCorrelation_zero {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 < θ) :
    ContinuousAt (maternCorrelation ν θ) 0 := by
  have hx : Tendsto (fun t : ℝ ↦ |t| / θ) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun t : ℝ ↦ |t| / θ := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using div_pos (abs_pos.2 ht) hθ
  have h := ((Complex.tendsto_rpow_mul_re_positiveAxisBesselK_nhdsGT_zero hν).comp hx).const_mul
    (2 / Real.Gamma ν)
  rw [div_mul_div_cancel₀ (Real.Gamma_pos_of_pos hν).ne', div_self two_ne_zero] at h
  rw [continuousAt_iff_punctured_nhds, maternCorrelation_zero]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [maternCorrelation_eq_two_div_Gamma_mul ν θ ht, Function.comp_apply]

/-- **The recurrence of the Matérn correlation in the order.** For `ν ≠ 0, 1`,
`φ_{ν+1,θ}(t) = φ_{ν,θ}(t) + (t/θ)² / (4 ν (ν - 1)) φ_{ν-1,θ}(t)`, for all `θ` and `t`. -/
theorem maternCorrelation_add_one {ν : ℝ} (hν₀ : ν ≠ 0) (hν₁ : ν ≠ 1) (θ t : ℝ) :
    maternCorrelation (ν + 1) θ t = maternCorrelation ν θ t +
      (t / θ) ^ 2 / (4 * ν * (ν - 1)) * maternCorrelation (ν - 1) θ t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases le_or_gt θ 0 with hθ | hθ
  · simp only [maternCorrelation_of_nonpos _ hθ ht, mul_zero, add_zero]
  have hx : 0 < |t| / θ := div_pos (abs_pos.2 ht) hθ
  have hsq : (t / θ) ^ 2 = (|t| / θ) ^ 2 := by rw [div_pow, div_pow, sq_abs]
  -- `K_ν(x) = x (K_{ν+1}(x) - K_{ν-1}(x)) / (2 ν)`
  have hK : (positiveAxisBesselK ν (|t| / θ)).re = |t| / θ *
      ((positiveAxisBesselK ((ν : ℂ) + 1) (|t| / θ)).re -
        (positiveAxisBesselK ((ν : ℂ) - 1) (|t| / θ)).re) / (2 * ν) :=
    (eq_div_iff (mul_ne_zero two_ne_zero hν₀)).2 <| by
      linear_combination -Complex.re_positiveAxisBesselK_add_one_sub_sub_one ν (|t| / θ)
  have hΓ : Real.Gamma ν = (ν - 1) * Real.Gamma (ν - 1) := by
    rw [← Real.Gamma_add_one (sub_ne_zero.2 hν₁), sub_add_cancel]
  simp only [maternCorrelation_of_ne_zero _ _ ht, hsq, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_one]
  -- Shift each exponent to expose the powers occurring at order `ν`.
  have hexp_add : 1 - (ν + 1) = (1 - ν) - 1 := by ring
  have hexp_sub : 1 - (ν - 1) = (1 - ν) + 1 := by ring
  rw [hK, Real.Gamma_add_one hν₀, hΓ]
  simp only [hexp_add, hexp_sub, Real.rpow_add_one two_ne_zero, Real.rpow_sub_one two_ne_zero,
    Real.rpow_add_one hx.ne', Real.rpow_sub_one hx.ne']
  rcases eq_or_ne (Real.Gamma (ν - 1)) 0 with hg | hg
  · simp only [hg, mul_zero, div_zero, zero_mul, add_zero]
  have hν₁' : ν - 1 ≠ 0 := sub_ne_zero.2 hν₁
  have hx0 : |t| / θ ≠ 0 := hx.ne'
  generalize |t| / θ = x at hx0 ⊢
  field_simp
  ring

/-- The derivative of the Matérn correlation of order `ν + 1` at `t ≠ 0`, in terms of `K_ν`, for
all `ν` and `θ`: `φ_{ν+1,θ}'(t) = -(t / θ²) 2^{-ν} / Γ(ν + 1) x^ν K_ν(x)` with `x = |t| / θ`. -/
theorem hasDerivAt_maternCorrelation_add_one (ν θ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (maternCorrelation (ν + 1) θ)
      (-(t / θ ^ 2) * (2 ^ (-ν) / Real.Gamma (ν + 1) * (|t| / θ) ^ ν *
        (positiveAxisBesselK ν (|t| / θ)).re)) t := by
  have he : maternCorrelation (ν + 1) θ =ᶠ[𝓝 t] fun s ↦ 2 ^ (-ν) / Real.Gamma (ν + 1) *
      ((|s| / θ) ^ (ν + 1) * (positiveAxisBesselK ((ν + 1 : ℝ) : ℂ) (|s| / θ)).re) := by
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs
    rw [maternCorrelation_of_ne_zero _ _ hs, mul_assoc, sub_add_cancel_right]
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  rcases eq_or_ne θ 0 with rfl | hθ
  · simpa only [div_zero, Complex.positiveAxisBesselK_of_nonpos _ le_rfl, Complex.zero_re,
      mul_zero] using hasDerivAt_const t (0 : ℝ)
  have hx : |t| / θ ≠ 0 := div_ne_zero (abs_ne_zero.2 ht) hθ
  refine (((Complex.hasDerivAt_rpow_mul_re_positiveAxisBesselK (ν + 1) hx).scomp t
    ((hasDerivAt_abs ht).div_const θ)).const_mul _).congr_deriv ?_
  rw [Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_right, Real.rpow_add_one hx,
    smul_eq_mul]
  linear_combination (-(2 ^ (-ν) / Real.Gamma (ν + 1) * (|t| / θ) ^ ν *
    (positiveAxisBesselK ν (|t| / θ)).re) / θ ^ 2) * sign_mul_abs t

/-- **The derivative of the Matérn correlation** lowers the order by one: for `ν ≠ 0` and `t ≠ 0`,
`φ_{ν+1,θ}'(t) = -t / (2 ν θ²) φ_{ν,θ}(t)`. -/
theorem hasDerivAt_maternCorrelation_add_one_of_ne_zero {ν : ℝ} (hν : ν ≠ 0) (θ : ℝ) {t : ℝ}
    (ht : t ≠ 0) :
    HasDerivAt (maternCorrelation (ν + 1) θ)
      (-(t / (2 * ν * θ ^ 2)) * maternCorrelation ν θ t) t := by
  refine (hasDerivAt_maternCorrelation_add_one ν θ ht).congr_deriv ?_
  rw [maternCorrelation_of_ne_zero ν θ ht, Real.Gamma_add_one hν, sub_eq_neg_add,
    Real.rpow_add_one two_ne_zero]
  ring

/-- **The Matérn correlation of order `1/2`** is the exponential correlation: for `θ > 0` and
`t ≥ 0`, `φ_{1/2,θ}(t) = e^{-t/θ}`. -/
theorem maternCorrelation_half {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t) :
    maternCorrelation (1 / 2) θ t = Real.exp (-t / θ) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have h2 : √2 ≠ 0 := by positivity
  have hπ : √Real.pi ≠ 0 := by positivity
  have hsx : √(t / θ) ≠ 0 := by positivity
  simp only [maternCorrelation_of_ne_zero _ _ ht.ne', abs_of_pos ht,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hexp : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hexp]
  rw [Complex.positiveAxisBesselK_one_half, Complex.ofReal_re, Real.Gamma_one_half_eq]
  simp only [← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le,
    Real.sqrt_mul zero_le_two, neg_div]
  field_simp

/-- **The Matérn correlation of order `3/2`**: for `θ > 0` and `t ≥ 0`,
`φ_{3/2,θ}(t) = (1 + t/θ) e^{-t/θ}`. -/
theorem maternCorrelation_threeHalves {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t) :
    maternCorrelation (3 / 2) θ t = (1 + t / θ) * Real.exp (-t / θ) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hx : 0 < t / θ := div_pos ht hθ
  have h := maternCorrelation_half hθ ht.le
  simp only [maternCorrelation_of_ne_zero _ _ ht.ne', abs_of_pos ht] at h ⊢
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one,
    Complex.positiveAxisBesselK_three_halves, Complex.re_ofReal_mul] at h ⊢
  have hπ : √Real.pi ≠ 0 := by positivity
  -- These shifts recover the powers in the half-order expression.
  have hexp : (1 - 3 / 2 : ℝ) = (1 - 1 / 2) - 1 := by norm_num
  have horder : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  rw [← h, Real.Gamma_three_halves, Real.Gamma_one_half_eq, hexp]
  rw [horder]
  simp only [Real.rpow_sub_one two_ne_zero, Real.rpow_add_one hx.ne']
  field_simp
  ring

/-- At each half-integer order, one polynomial of degree `m` gives the Matérn correlation
at every positive scale: for `θ > 0` and `t ≥ 0` it is `e^{-t/θ} p(t/θ)`. -/
theorem maternCorrelation_halfInteger_exists_polynomial (m : ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree = m ∧ ∀ θ, 0 < θ → ∀ t, 0 ≤ t →
      maternCorrelation (m + 1 / 2) θ t = Real.exp (-t / θ) * p.eval (t / θ) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    refine ⟨1, Polynomial.natDegree_one, fun θ hθ t ht ↦ ?_⟩
    rw [Nat.cast_zero, zero_add, Polynomial.eval_one, mul_one, maternCorrelation_half hθ ht]
  | one =>
    refine ⟨Polynomial.X + 1, ?_, fun θ hθ t ht ↦ ?_⟩
    · rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C]
    · have horder : (1 + 1 / 2 : ℝ) = 3 / 2 := by norm_num
      rw [Nat.cast_one, horder]
      simp only [maternCorrelation_threeHalves hθ ht, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      ring
  | more n hn hsucc =>
    obtain ⟨p, hp, hpval⟩ := hn
    obtain ⟨q, hq, hqval⟩ := hsucc
    have hν : (0 : ℝ) < 4 * (n + 3 / 2) * (n + 3 / 2 - 1) :=
      mul_pos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    -- the value `1` at `t = 0` shows that `p` is nonzero
    have hpnz : p ≠ 0 := fun h ↦ by
      have h0 := hpval 1 zero_lt_one 0 le_rfl
      rw [maternCorrelation_zero, h, Polynomial.eval_zero, mul_zero] at h0
      exact one_ne_zero h0
    have hdeg : (Polynomial.C (4 * (n + 3 / 2) * (n + 3 / 2 - 1) : ℝ)⁻¹ *
        (Polynomial.X ^ 2 * p)).natDegree = n + 2 := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hν.ne'),
        Polynomial.natDegree_X_pow_mul 2 hpnz, hp]
    refine ⟨q + Polynomial.C (4 * (n + 3 / 2) * (n + 3 / 2 - 1) : ℝ)⁻¹ * (Polynomial.X ^ 2 * p),
      (Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw [hq, hdeg]; omega)).trans hdeg,
      fun θ hθ t ht ↦ ?_⟩
    have h := maternCorrelation_add_one (ν := n + 3 / 2) (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) θ t
    -- Align the three orders with the two induction hypotheses and the new order.
    have hnext : (n : ℝ) + 3 / 2 + 1 = (n + 2 : ℕ) + 1 / 2 := by push_cast; ring
    have hprev : (n : ℝ) + 3 / 2 - 1 = n + 1 / 2 := by ring
    have hcurr : (n : ℝ) + 3 / 2 = (n + 1 : ℕ) + 1 / 2 := by push_cast; ring
    rw [hnext, hprev, hcurr, hpval θ hθ t ht, hqval θ hθ t ht] at h
    simp only [h, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    push_cast
    ring

/-- **Half-integer orders.** For `θ > 0` and a natural number `m`, the Matérn correlation of
order `m + 1/2` is, for `t ≥ 0`, `e^{-t/θ}` times a polynomial of degree `m` in `t/θ`. -/
theorem maternCorrelation_halfInteger {θ : ℝ} (hθ : 0 < θ) (m : ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree = m ∧ ∀ t, 0 ≤ t →
      maternCorrelation (m + 1 / 2) θ t = Real.exp (-t / θ) * p.eval (t / θ) := by
  obtain ⟨p, hp, hval⟩ := maternCorrelation_halfInteger_exists_polynomial m
  exact ⟨p, hp, hval θ hθ⟩

end TauCeti
