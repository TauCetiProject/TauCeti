/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.PositiveAxisK
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Matérn correlation function

For a smoothness `ν` and a scale `θ`, the Matérn correlation function is
`φ_{ν,θ}(t) = 2^{1 - ν} / Γ(ν) (|t| / θ)^ν K_ν(|t| / θ)` for `t ≠ 0`, with `φ_{ν,θ}(0) = 1`, where
`K_ν` is the modified Bessel function of the second kind, here
`Complex.positiveAxisBesselK`. It is used for `ν, θ > 0`. For `θ ≤ 0` and `t ≠ 0` the value is
`0`, because `Complex.positiveAxisBesselK` vanishes at nonpositive arguments.

At half-integer orders the Matérn correlation is elementary: `φ_{1/2,θ}(t) = e^{-t/θ}`,
`φ_{3/2,θ}(t) = (1 + t/θ) e^{-t/θ}`, and in general `φ_{m+1/2,θ}(t)` is `e^{-t/θ}` times a
polynomial of degree `m` in `t/θ`, for `t ≥ 0`. This follows from `K_{1/2}` and from the
recurrence `φ_{ν+1,θ}(t) = φ_{ν,θ}(t) + (t/θ)² / (4 ν (ν - 1)) φ_{ν-1,θ}(t)`, a form of the
three-term recurrence of `K_ν` in the order.

## Main definitions

* `TauCeti.maternCorrelation`: the Matérn correlation function `φ_{ν,θ}`.

## Main results

* `TauCeti.maternCorrelation_zero`, `TauCeti.maternCorrelation_of_ne_zero`,
  `TauCeti.maternCorrelation_neg`, `TauCeti.maternCorrelation_abs`,
  `TauCeti.maternCorrelation_of_nonpos`: the values at `0` and off `0`, evenness in `t`, and the
  value `0` for `θ ≤ 0`.
* `TauCeti.maternCorrelation_add_one`: the recurrence in the order, for `ν ≠ 0, 1`.
* `TauCeti.maternCorrelation_half`: `φ_{1/2,θ}(t) = e^{-t/θ}`.
* `TauCeti.maternCorrelation_threeHalves`: `φ_{3/2,θ}(t) = (1 + t/θ) e^{-t/θ}`.
* `TauCeti.maternCorrelation_halfInteger`: `φ_{m+1/2,θ}(t)` is `e^{-t/θ}` times a polynomial of
  degree `m` in `t/θ`.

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
theorem maternCorrelation_of_nonpos (ν : ℝ) {θ t : ℝ} (hθ : θ ≤ 0) (ht : t ≠ 0) :
    maternCorrelation ν θ t = 0 := by
  rw [maternCorrelation_of_ne_zero ν θ ht, Complex.positiveAxisBesselK_of_nonpos _
    (div_nonpos_of_nonneg_of_nonpos (abs_nonneg t) hθ), Complex.zero_re, mul_zero]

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
  rw [maternCorrelation_of_ne_zero _ _ ht, maternCorrelation_of_ne_zero _ _ ht,
    maternCorrelation_of_ne_zero _ _ ht, hsq, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, hK, Real.Gamma_add_one hν₀, hΓ, show 1 - (ν + 1) = 1 - ν - 1 by ring,
    show 1 - (ν - 1) = 1 - ν + 1 by ring, Real.rpow_sub two_pos, Real.rpow_add two_pos,
    Real.rpow_add hx, Real.rpow_sub hx, Real.rpow_one, Real.rpow_one]
  rcases eq_or_ne (Real.Gamma (ν - 1)) 0 with hg | hg
  · simp only [hg, mul_zero, div_zero, zero_mul, add_zero]
  have hν₁' : ν - 1 ≠ 0 := sub_ne_zero.2 hν₁
  have hx0 : |t| / θ ≠ 0 := hx.ne'
  generalize |t| / θ = x at hx0 ⊢
  field_simp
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
  rw [maternCorrelation_of_ne_zero _ _ ht.ne', abs_of_pos ht,
    show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl, Complex.positiveAxisBesselK_one_half,
    Complex.ofReal_re, Real.Gamma_one_half_eq, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le,
    Real.sqrt_mul zero_le_two, neg_div]
  field_simp

/-- **The Matérn correlation of order `3/2`**: for `θ > 0` and `t ≥ 0`,
`φ_{3/2,θ}(t) = (1 + t/θ) e^{-t/θ}`. -/
theorem maternCorrelation_threeHalves {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t) :
    maternCorrelation (3 / 2) θ t = (1 + t / θ) * Real.exp (-t / θ) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hx : 0 < t / θ := div_pos ht hθ
  -- `K_{3/2}(x) = (1 + 1/x) K_{1/2}(x)`, from the recurrence at `ν = 1/2` and `K_{-1/2} = K_{1/2}`
  have hK := Complex.re_positiveAxisBesselK_add_one_sub_sub_one (1 / 2) (t / θ)
  rw [show ((1 / 2 : ℝ) : ℂ) - 1 = -((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.positiveAxisBesselK_neg, show ((1 / 2 : ℝ) : ℂ) + 1 = ((3 / 2 : ℝ) : ℂ) by
      push_cast; ring] at hK
  have hK' : (positiveAxisBesselK ((3 / 2 : ℝ) : ℂ) (t / θ)).re =
      (1 + 1 / (t / θ)) * (positiveAxisBesselK ((1 / 2 : ℝ) : ℂ) (t / θ)).re := by
    generalize t / θ = x at hx hK ⊢
    field_simp
    linear_combination hK
  have h := maternCorrelation_half hθ ht.le
  rw [maternCorrelation_of_ne_zero _ _ ht.ne', abs_of_pos ht] at h ⊢
  have hΓ : Real.Gamma (3 / 2) = 1 / 2 * Real.Gamma (1 / 2) := by
    rw [← Real.Gamma_add_one (by norm_num)]
    norm_num
  have hg : Real.Gamma (1 / 2) ≠ 0 := by
    rw [Real.Gamma_one_half_eq]
    positivity
  rw [hK', ← h, hΓ, show (1 - 3 / 2 : ℝ) = 1 - 1 / 2 - 1 by norm_num,
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_sub two_pos, Real.rpow_add hx,
    Real.rpow_one, Real.rpow_one]
  field_simp
  ring

/-- **Half-integer orders.** For `θ > 0` and a natural number `m`, the Matérn correlation of
order `m + 1/2` is, for `t ≥ 0`, `e^{-t/θ}` times a polynomial of degree `m` in `t/θ`. -/
theorem maternCorrelation_halfInteger {θ : ℝ} (hθ : 0 < θ) (m : ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree = m ∧ ∀ t, 0 ≤ t →
      maternCorrelation (m + 1 / 2) θ t = Real.exp (-t / θ) * p.eval (t / θ) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    refine ⟨1, Polynomial.natDegree_one, fun t ht ↦ ?_⟩
    rw [Nat.cast_zero, zero_add, Polynomial.eval_one, mul_one, maternCorrelation_half hθ ht]
  | one =>
    refine ⟨Polynomial.X + 1, ?_, fun t ht ↦ ?_⟩
    · rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C]
    · rw [Nat.cast_one, show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num,
        maternCorrelation_threeHalves hθ ht, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
      ring
  | more n hn hsucc =>
    obtain ⟨p, hp, hpval⟩ := hn
    obtain ⟨q, hq, hqval⟩ := hsucc
    have hν : (0 : ℝ) < 4 * (n + 3 / 2) * (n + 3 / 2 - 1) :=
      mul_pos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    -- the value `1` at `t = 0` shows that `p` is nonzero
    have hpnz : p ≠ 0 := fun h ↦ by
      have h0 := hpval 0 le_rfl
      rw [maternCorrelation_zero, h, Polynomial.eval_zero, mul_zero] at h0
      exact one_ne_zero h0
    have hdeg : (Polynomial.C (4 * (n + 3 / 2) * (n + 3 / 2 - 1) : ℝ)⁻¹ *
        (Polynomial.X ^ 2 * p)).natDegree = n + 2 := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hν.ne'),
        Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hpnz,
        Polynomial.natDegree_X_pow, hp, Nat.add_comm]
    refine ⟨q + Polynomial.C (4 * (n + 3 / 2) * (n + 3 / 2 - 1) : ℝ)⁻¹ * (Polynomial.X ^ 2 * p),
      (Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw [hq, hdeg]; omega)).trans hdeg,
      fun t ht ↦ ?_⟩
    have h := maternCorrelation_add_one (ν := n + 3 / 2) (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) θ t
    rw [show (n : ℝ) + 3 / 2 + 1 = (n + 2 : ℕ) + 1 / 2 by push_cast; ring,
      show (n : ℝ) + 3 / 2 - 1 = n + 1 / 2 by ring, hpval t ht,
      show (n : ℝ) + 3 / 2 = (n + 1 : ℕ) + 1 / 2 by push_cast; ring, hqval t ht] at h
    rw [h, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    push_cast
    ring

end TauCeti
