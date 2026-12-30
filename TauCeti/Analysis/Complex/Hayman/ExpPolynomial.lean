/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.Analysis.Complex.Hayman.Admissible
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.Analytic.Daffodil
import TauCeti.Analysis.Complex.Asymptotics
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.Polynomial.Conjugation
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Exponentials of polynomials are Hayman-admissible

Let `P = ∑ pⱼ zʲ` be a real polynomial with `pⱼ ≥ 0` for `j ≥ 1`, whose support has greatest common
divisor `1`: for every `d ≥ 2` some nonzero coefficient has an index not divisible by `d`. Then
`G(z) = e^{P(z)}` is Hayman-admissible on the whole plane
(`TauCeti.isHaymanAdmissible_exp_polynomial`), with `a(r) = r P′(r)` and
`b(r) = r P′(r) + r² P′′(r)`. Hayman's theorem then gives the asymptotics of the coefficients of
`e^{P(z)}` found by Moser and Wyman (`TauCeti.coeff_exp_polynomial_isEquivalent`): if `rₙ > 0` and
`rₙ P′(rₙ) = n`, then
`[zⁿ] e^{P(z)} ∼ e^{P(rₙ)}/(rₙⁿ √(2π λₙ))` with `λₙ = rₙ P′(rₙ) + rₙ² P′′(rₙ)`.

The constant coefficient of `P` is arbitrary. Both conditions on the other coefficients are needed:
`e^{-z}` has `b(r) = -r`, and `G(z) = e^{z²}` has `|G(-r)| = G(r)`, so neither is admissible.

The angle in the definition of admissibility is `θ₀(r) = b(r) ^ (-5/12)` for large `r`. The
exponent on the circle of radius `r` is `P(r e^{iθ}) = ∑ pⱼ rʲ e^{ijθ}`; it differs from its
quadratic Taylor polynomial in `θ` by `O(|θ|³ b(r))`, which is `O(b(r) ^ (-1/4))` for `|θ| ≤ θ₀(r)`.
Its real part is `P(r) - ∑ pⱼ rʲ (1 - cos jθ)`. With `d` the degree of `P`, the sum here is at least
`(2/π²) θ² b(r)` for `|θ| ≤ π/d`, and at least a positive multiple of `r` for `π/d ≤ |θ| ≤ π` and
`r ≥ 1`, by the Daffodil lemma and compactness.

## Main results

* `TauCeti.haymanA_exp_polynomial`, `TauCeti.haymanB_exp_polynomial`: Hayman's `a` and `b` of
  `e^{P(z)}`, for every real polynomial `P`.
* `TauCeti.isHaymanAdmissible_exp_polynomial`: `e^{P(z)}` is Hayman-admissible.
* `TauCeti.coeff_exp_polynomial_isEquivalent`: the asymptotics of the coefficients of `e^{P(z)}`.

The cases `P = z` (Stirling's formula) and `P = z + z²/2` (involutions) are in
`TauCeti.Examples.Analysis.Complex.HaymanChecks`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Chapter VIII: (55), p. 566; Corollary VIII.2, pp. 568–569.
-/

public section

noncomputable section

open Complex Filter Topology Asymptotics Polynomial
open scoped Real

namespace TauCeti

variable {P : ℝ[X]}

/-! ### The saddle-point quantities -/

/-- For a real polynomial `P` and `G(z) = e^{P(z)}`, Hayman's `a(r)` is `r P′(r)`. -/
theorem haymanA_exp_polynomial (P : ℝ[X]) (r : ℝ) :
    haymanA (fun z ↦ exp (aeval z P)) r = r * P.derivative.eval r := by
  rw [haymanA_cexp P.differentiableAt_aeval, Polynomial.deriv_aeval, ← ofReal_aeval,
    coe_aeval_eq_eval, ← ofReal_mul, ofReal_re]

/-- For a real polynomial `P` and `G(z) = e^{P(z)}`, Hayman's `b(r)` is `r P′(r) + r² P′′(r)`. -/
theorem haymanB_exp_polynomial (P : ℝ[X]) (r : ℝ) :
    haymanB (fun z ↦ exp (aeval z P)) r =
      r * P.derivative.eval r + r ^ 2 * P.derivative.derivative.eval r := by
  rw [haymanB_def, funext (haymanA_exp_polynomial P),
    ((hasDerivAt_id' r).fun_mul (P.derivative.hasDerivAt r)).deriv]
  ring

/-- For `P = ∑ pⱼ zʲ` and `G(z) = e^{P(z)}`, `a(r) = ∑ j pⱼ rʲ`. -/
private theorem haymanA_exp_polynomial_eq_sum (P : ℝ[X]) (r : ℝ) :
    haymanA (fun z ↦ exp (aeval z P)) r = ∑ j ∈ P.support, P.coeff j * j * r ^ j := by
  have h := eval_iterate_X_mul_derivative P r 1
  simpa [haymanA_exp_polynomial, sum_def] using h

/-- For `P = ∑ pⱼ zʲ` and `G(z) = e^{P(z)}`, `b(r) = ∑ j² pⱼ rʲ`. -/
private theorem haymanB_exp_polynomial_eq_sum (P : ℝ[X]) (r : ℝ) :
    haymanB (fun z ↦ exp (aeval z P)) r = ∑ j ∈ P.support, P.coeff j * j ^ 2 * r ^ j := by
  have h := eval_iterate_X_mul_derivative P r 2
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
    derivative_mul, derivative_X, one_mul, eval_mul, eval_add, eval_X, sum_def] at h
  rw [haymanB_exp_polynomial, ← h]
  ring

/-! ### The exponent on a circle -/

/-- On the circle of radius `r ≥ 0` the exponent `P(r e^{iθ})` differs from its quadratic Taylor
polynomial `P(r) + iθ a(r) - θ² b(r)/2` by at most `d |θ|³ b(r)`, where `d` is the degree of `P`. -/
private theorem norm_aeval_mul_exp_sub_le (hP : ∀ j ≠ 0, 0 ≤ P.coeff j) {r : ℝ} (hr : 0 ≤ r)
    (θ : ℝ) :
    ‖aeval (r * exp (θ * I)) P - (aeval (r : ℂ) P +
        (θ * haymanA (fun z ↦ exp (aeval z P)) r * I -
          θ ^ 2 * haymanB (fun z ↦ exp (aeval z P)) r / 2))‖ ≤
      P.natDegree * |θ| ^ 3 * haymanB (fun z ↦ exp (aeval z P)) r := by
  have hsum : aeval (r * exp (θ * I)) P - (aeval (r : ℂ) P +
      (θ * haymanA (fun z ↦ exp (aeval z P)) r * I -
        θ ^ 2 * haymanB (fun z ↦ exp (aeval z P)) r / 2)) =
      ∑ j ∈ P.support, ((P.coeff j * r ^ j : ℝ) : ℂ) *
        (exp ((j * θ : ℝ) * I) - (1 + (j * θ : ℝ) * I - ((j * θ : ℝ) : ℂ) ^ 2 / 2)) := by
    have hexp (j : ℕ) : exp ((j * θ : ℝ) * I) = exp (θ * I) ^ j := by
      rw [← exp_natCast_mul, ofReal_mul, ofReal_natCast, mul_assoc]
    rw [← ofReal_aeval, coe_aeval_eq_eval, eval_eq_sum, haymanA_exp_polynomial_eq_sum,
      haymanB_exp_polynomial_eq_sum, aeval_def, eval₂_eq_sum, sum_def, sum_def]
    simp only [hexp, mul_pow, coe_algebraMap]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, haymanB_exp_polynomial_eq_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun j hj ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  have hc := mul_nonneg (hP j hj0) (pow_nonneg hr j)
  have hd : (j : ℝ) ≤ P.natDegree := Nat.cast_le.2 (le_natDegree_of_mem_supp j hj)
  rw [norm_mul, Complex.norm_of_nonneg hc]
  calc _ ≤ P.coeff j * r ^ j * |j * θ| ^ 3 := by
        gcongr
        exact (norm_exp_ofReal_mul_I_sub_le_cube _).trans
          (div_le_self (by positivity) (by norm_num))
    _ = j * |θ| ^ 3 * (P.coeff j * r ^ j * j ^ 2) := by
        rw [abs_mul, Nat.abs_cast]; ring
    _ ≤ P.natDegree * |θ| ^ 3 * (P.coeff j * r ^ j * j ^ 2) := by gcongr
    _ = _ := by ring

/-- The modulus of `e^{P}` on the circle of radius `r`. -/
private theorem norm_exp_aeval_mul_exp (P : ℝ[X]) (r θ : ℝ) :
    ‖exp (aeval (r * exp (θ * I)) P)‖ =
      Real.exp (P.eval r - ∑ j ∈ P.support, P.coeff j * r ^ j * (1 - Real.cos (j * θ))) := by
  rw [norm_exp, aeval_def, eval₂_eq_sum, eval_eq_sum, sum_def, sum_def, re_sum,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coe_algebraMap, re_ofReal_mul, mul_pow, ← ofReal_pow, re_ofReal_mul,
    re_exp_ofReal_mul_I_pow]
  ring

/-- For `|θ| ≤ π/d`, with `d` the degree of `P`, the loss in the exponent is at least
`(2/π²) θ² b(r)`. -/
private theorem mul_haymanB_le_sum (hP : ∀ j ≠ 0, 0 ≤ P.coeff j) {r θ : ℝ} (hr : 0 ≤ r)
    (hθ : P.natDegree * |θ| ≤ π) :
    2 / π ^ 2 * θ ^ 2 * haymanB (fun z ↦ exp (aeval z P)) r ≤
      ∑ j ∈ P.support, P.coeff j * r ^ j * (1 - Real.cos (j * θ)) := by
  rw [haymanB_exp_polynomial_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  have hc := mul_nonneg (hP j hj0) (pow_nonneg hr j)
  have hjθ : |j * θ| ≤ π := by
    rw [abs_mul, Nat.abs_cast]
    refine le_trans ?_ hθ
    gcongr
    exact le_natDegree_of_mem_supp j hj
  calc _ = P.coeff j * r ^ j * (2 / π ^ 2 * (j * θ) ^ 2) := by ring
    _ ≤ _ := by
      gcongr
      linarith [Real.cos_le_one_sub_mul_cos_sq hjθ]

/-- **Aperiodicity.** If the support of `P` has greatest common divisor `1`, the loss in the
exponent on the unit circle is positive for `0 < |θ| ≤ π`. -/
private theorem sum_mul_one_sub_cos_pos (hP : ∀ j ≠ 0, 0 ≤ P.coeff j)
    (hgcd : ∀ d : ℕ, 2 ≤ d → ∃ j, P.coeff j ≠ 0 ∧ ¬d ∣ j) {θ : ℝ} (hθ : θ ≠ 0) (hθπ : |θ| ≤ π) :
    0 < ∑ j ∈ P.support, P.coeff j * (1 - Real.cos (j * θ)) := by
  -- Replace the constant coefficient by `1`, and apply the Daffodil lemma at `z = e^{iθ}`.
  set q : ℕ → ℝ := fun j ↦ if j = 0 then 1 else P.coeff j with hq
  have hqj {j : ℕ} (hj : j ≠ 0) : q j = P.coeff j := ite_eq_right hj
  have hq_nonneg (j : ℕ) : 0 ≤ q j := by
    rcases eq_or_ne j 0 with rfl | hj
    · simp [hq]
    · exact hqj hj ▸ hP j hj
  have hq_supp : ∀ j ∉ insert 0 P.support, q j = 0 := fun j hj ↦ by
    rw [Finset.mem_insert, not_or, notMem_support_iff] at hj
    rw [hqj hj.1, hj.2]
  have hz : (exp (θ * I)).im ≠ 0 ∨ (exp (θ * I)).re < 0 := by
    rw [exp_ofReal_mul_I_im, exp_ofReal_mul_I_re]
    by_contra! h
    have hcos : Real.cos θ = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have := abs_le.1 hθπ
    exact hθ ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).1 hcos)
  have hlt := norm_tsum_lt_of_aperiodic_of_summable hq_nonneg (fun d hd ↦ by
    obtain ⟨j, hj, hdj⟩ := hgcd d hd
    have hj0 : j ≠ 0 := by rintro rfl; exact hdj (dvd_zero d)
    exact ⟨0, j, by simp [hq], hqj hj0 ▸ hj, fun h ↦ hdj (Nat.modEq_zero_iff_dvd.1 h.symm)⟩)
    (summable_of_ne_finset_zero (s := insert 0 P.support) fun j hj ↦ by
      rw [hq_supp j hj, zero_mul]) hz
  rw [tsum_eq_sum (s := insert 0 P.support) fun j hj ↦ by rw [hq_supp j hj, ofReal_zero, zero_mul],
    tsum_eq_sum (s := insert 0 P.support) fun j hj ↦ by rw [hq_supp j hj, zero_mul]] at hlt
  replace hlt := (re_le_norm _).trans_lt hlt
  simp only [re_sum, re_ofReal_mul, re_exp_ofReal_mul_I_pow, norm_exp_ofReal_mul_I, one_pow,
    mul_one] at hlt
  calc 0 < ∑ j ∈ insert 0 P.support, q j * (1 - Real.cos (j * θ)) := by
        simpa only [mul_sub, mul_one, Finset.sum_sub_distrib, sub_pos] using hlt
    _ = ∑ j ∈ P.support, q j * (1 - Real.cos (j * θ)) :=
        Finset.sum_insert_of_eq_zero_if_notMem fun _ ↦ by simp
    _ = _ := Finset.sum_congr rfl fun j _ ↦ by
        rcases eq_or_ne j 0 with rfl | hj
        · simp
        · rw [hqj hj]

/-- For `δ ≤ |θ| ≤ π`, with `δ > 0`, the loss in the exponent is at least `m r` for `r ≥ 1`, with a
constant `m > 0`. -/
private theorem exists_mul_le_sum (hP : ∀ j ≠ 0, 0 ≤ P.coeff j)
    (hgcd : ∀ d : ℕ, 2 ≤ d → ∃ j, P.coeff j ≠ 0 ∧ ¬d ∣ j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m > 0, ∀ r : ℝ, 1 ≤ r → ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ π →
      m * r ≤ ∑ j ∈ P.support, P.coeff j * r ^ j * (1 - Real.cos (j * θ)) := by
  have hK : IsCompact ({θ : ℝ | δ ≤ |θ|} ∩ Set.Icc (-π) π) :=
    isCompact_Icc.inter_left (isClosed_le continuous_const continuous_abs)
  obtain ⟨m, hm, hmle⟩ := hK.exists_forall_le' (a := 0)
    (f := fun θ ↦ ∑ j ∈ P.support, P.coeff j * (1 - Real.cos (j * θ)))
    (by fun_prop) fun θ hθ ↦
      sum_mul_one_sub_cos_pos hP hgcd (abs_pos.1 (hδ.trans_le hθ.1)) (abs_le.2 hθ.2)
  refine ⟨m, hm, fun r hr θ hθ hθπ ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_right (hmle θ ⟨hθ, abs_le.1 hθπ⟩) (by linarith)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  have hc := mul_nonneg (hP j hj0) (sub_nonneg.2 (Real.cos_le_one (j * θ)))
  calc _ ≤ P.coeff j * (1 - Real.cos (j * θ)) * r ^ j := by
        gcongr
        exact le_self_pow₀ hr hj0
    _ = _ := by ring

/-- A polynomial whose support has greatest common divisor `1` has a nonzero coefficient of
positive index. -/
private theorem exists_coeff_ne_zero (hgcd : ∀ d : ℕ, 2 ≤ d → ∃ j, P.coeff j ≠ 0 ∧ ¬d ∣ j) :
    ∃ j ≠ 0, P.coeff j ≠ 0 := by
  obtain ⟨j, hj, hj2⟩ := hgcd 2 le_rfl
  exact ⟨j, fun h ↦ hj2 (h ▸ dvd_zero 2), hj⟩

/-! ### The size of `b` -/

/-- If some coefficient of positive index is nonzero, then `b(r) > 0` for `r > 0`. -/
private theorem haymanB_exp_polynomial_pos (hP : ∀ j ≠ 0, 0 ≤ P.coeff j)
    (hne : ∃ j ≠ 0, P.coeff j ≠ 0) {r : ℝ} (hr : 0 < r) :
    0 < haymanB (fun z ↦ exp (aeval z P)) r := by
  obtain ⟨j, hj0, hj⟩ := hne
  rw [haymanB_exp_polynomial_eq_sum]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨j, mem_support_iff.2 hj, ?_⟩
  · rcases eq_or_ne i 0 with rfl | hi
    · simp
    · have := hP i hi
      positivity
  · have := (hP j hj0).lt_of_ne' hj
    positivity

/-- For `r ≥ 1`, `b(1) r ≤ b(r) ≤ b(1) r ^ d`, with `d` the degree of `P`. -/
private theorem haymanB_exp_polynomial_mem_Icc (hP : ∀ j ≠ 0, 0 ≤ P.coeff j) {r : ℝ}
    (hr : 1 ≤ r) :
    haymanB (fun z ↦ exp (aeval z P)) r ∈
      Set.Icc (haymanB (fun z ↦ exp (aeval z P)) 1 * r)
        (haymanB (fun z ↦ exp (aeval z P)) 1 * r ^ P.natDegree) := by
  simp only [haymanB_exp_polynomial_eq_sum, one_pow, mul_one, Finset.sum_mul]
  refine ⟨Finset.sum_le_sum fun j _ ↦ ?_, Finset.sum_le_sum fun j hj ↦ ?_⟩ <;>
    rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · have := hP j hj0
    gcongr
    exact le_self_pow₀ hr hj0
  · simp
  · have := hP j hj0
    gcongr
    exact le_natDegree_of_mem_supp j hj

/-- `b(r) → ∞` as `r → ∞`, if some coefficient of positive index is nonzero. -/
private theorem tendsto_haymanB_exp_polynomial (hP : ∀ j ≠ 0, 0 ≤ P.coeff j)
    (hne : ∃ j ≠ 0, P.coeff j ≠ 0) :
    Tendsto (haymanB fun z ↦ exp (aeval z P)) atTop atTop :=
  tendsto_atTop_mono' _ ((eventually_ge_atTop 1).mono fun _ hr ↦
    (haymanB_exp_polynomial_mem_Icc hP hr).1)
    (tendsto_id.const_mul_atTop (haymanB_exp_polynomial_pos hP hne one_pos))

/-! ### Locality and decay -/

/-- Locality for `e^{P}` at an angle `θ` with `2 d |θ|³ b(r) ≤ min(ε, 1)`, where `d` is the degree
of `P`. -/
private theorem norm_exp_aeval_sub_le (hP : ∀ j ≠ 0, 0 ≤ P.coeff j) {r θ ε : ℝ} (hr : 0 ≤ r)
    (hε : 2 * (P.natDegree * |θ| ^ 3 * haymanB (fun z ↦ exp (aeval z P)) r) ≤ ε)
    (h1 : 2 * (P.natDegree * |θ| ^ 3 * haymanB (fun z ↦ exp (aeval z P)) r) ≤ 1) :
    ‖exp (aeval (r * exp (θ * I)) P) - exp (aeval (r : ℂ) P) *
        exp (θ * haymanA (fun z ↦ exp (aeval z P)) r * I -
          θ ^ 2 * haymanB (fun z ↦ exp (aeval z P)) r / 2)‖ ≤
      ε * (exp (aeval (r : ℂ) P)).re *
        Real.exp (-(θ ^ 2 * haymanB (fun z ↦ exp (aeval z P)) r / 2)) := by
  have hw := norm_aeval_mul_exp_sub_le hP hr θ
  set b := haymanB (fun z ↦ exp (aeval z P)) r
  set v : ℂ := θ * haymanA (fun z ↦ exp (aeval z P)) r * I - θ ^ 2 * b / 2 with hv
  set w : ℂ := aeval (r * exp (θ * I)) P - (aeval (r : ℂ) P + v) with hwdef
  have hdiff : exp (aeval (r * exp (θ * I)) P) - exp (aeval (r : ℂ) P) * exp v =
      exp (aeval (r : ℂ) P) * exp v * (exp w - 1) := by
    rw [mul_sub_one, ← Complex.exp_add, ← Complex.exp_add, hwdef, add_sub_cancel]
  rw [hdiff, norm_mul, norm_mul, hv, norm_exp_ofReal_mul_I_sub_sq_mul_div_two, ← ofReal_aeval,
    coe_aeval_eq_eval, norm_exp_ofReal, exp_ofReal_re]
  calc _ ≤ Real.exp (P.eval r) * Real.exp (-(θ ^ 2 * b / 2)) * ε := by
        gcongr
        linarith [Complex.norm_exp_sub_one_le (x := w) (by linarith)]
    _ = _ := by ring

/-- A lower bound `s` for the loss in the exponent that beats `½ log b` gives decay. -/
private theorem norm_exp_aeval_le {r θ ε b s : ℝ} (hb : 0 < b) (hε : 0 ≤ ε)
    (hs : s ≤ ∑ j ∈ P.support, P.coeff j * r ^ j * (1 - Real.cos (j * θ)))
    (h : b * Real.exp (-2 * s) ≤ ε ^ 2) :
    ‖exp (aeval (r * exp (θ * I)) P)‖ ≤ ε * (exp (aeval (r : ℂ) P)).re / √b := by
  have hsb : Real.exp (-s) * √b ≤ ε := by
    refine (sq_le_sq₀ (by positivity) hε).1 (le_of_eq_of_le ?_ h)
    rw [mul_pow, Real.sq_sqrt hb.le, ← Real.exp_natCast_mul, mul_comm]
    congr 2
    push_cast
    ring
  rw [norm_exp_aeval_mul_exp, ← ofReal_aeval, coe_aeval_eq_eval, exp_ofReal_re,
    le_div_iff₀ (Real.sqrt_pos.2 hb)]
  calc _ ≤ Real.exp (P.eval r + -s) * √b := by gcongr; linarith
    _ = Real.exp (-s) * √b * Real.exp (P.eval r) := by rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr

/-- Decay for `e^{P}` off the arc `|θ| ≤ b(r) ^ (-5/12)`. -/
private theorem eventually_norm_exp_aeval_le (hP : ∀ j ≠ 0, 0 ≤ P.coeff j)
    (hgcd : ∀ d : ℕ, 2 ≤ d → ∃ j, P.coeff j ≠ 0 ∧ ¬d ∣ j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ θ : ℝ,
      haymanB (fun z ↦ exp (aeval z P)) r ^ (-(5 / 12) : ℝ) ≤ |θ| → |θ| ≤ π →
      ‖exp (aeval (r * exp (θ * I)) P)‖ ≤
        ε * (exp (aeval (r : ℂ) P)).re / √(haymanB (fun z ↦ exp (aeval z P)) r) := by
  have hne := exists_coeff_ne_zero hgcd
  have hd : (0 : ℝ) < P.natDegree := by
    obtain ⟨j, hj0, hj⟩ := hne
    exact_mod_cast (Nat.pos_of_ne_zero hj0).trans_le (le_natDegree_of_ne_zero hj)
  obtain ⟨m, hm, hmle⟩ := exists_mul_le_sum hP hgcd (δ := π / P.natDegree) (by positivity)
  -- On `|θ| ≤ π / d` the loss is at least `(2/π²) b ^ (1/6)`.
  have hnear : Tendsto (fun x : ℝ ↦ (x ^ (1 / 6 : ℝ)) ^ (6 : ℝ) *
      Real.exp (-(4 / π ^ 2) * x ^ (1 / 6 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 _ (by positivity)).comp
      (tendsto_rpow_atTop (by norm_num))
  -- On `π / d ≤ |θ| ≤ π` it is at least `m r`, and `b(r)` grows at most like `r ^ d`.
  have hfar : Tendsto (fun r : ℝ ↦ haymanB (fun z ↦ exp (aeval z P)) 1 *
      (r ^ (P.natDegree : ℝ) * Real.exp (-(2 * m) * r))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero P.natDegree (2 * m)
      (by positivity)).const_mul (haymanB (fun z ↦ exp (aeval z P)) 1)
  filter_upwards [(hnear.comp (tendsto_haymanB_exp_polynomial hP hne)).eventually_le_const
    (pow_pos hε 2), hfar.eventually_le_const (pow_pos hε 2), eventually_ge_atTop 1]
    with r hrn hrf hr θ hθ hθπ
  have hb := haymanB_exp_polynomial_pos hP hne (one_pos.trans_le hr)
  have hbr := (haymanB_exp_polynomial_mem_Icc hP hr).2
  rcases le_total |θ| (π / P.natDegree) with h | h
  · refine norm_exp_aeval_le hb hε.le (mul_haymanB_le_sum hP (by linarith)
      (by rwa [mul_comm, ← le_div_iff₀ hd])) (le_trans ?_ hrn)
    simp only [Function.comp_apply]
    set b := haymanB (fun z ↦ exp (aeval z P)) r
    have hθb : b ^ (1 / 6 : ℝ) ≤ θ ^ 2 * b := by
      calc b ^ (1 / 6 : ℝ) = (b ^ (-(5 / 12) : ℝ)) ^ 2 * b := by
            rw [← Real.rpow_mul_natCast hb.le, ← Real.rpow_add_one hb.ne']
            norm_num
        _ ≤ |θ| ^ 2 * b := by gcongr
        _ = θ ^ 2 * b := by rw [sq_abs]
    have hb6 : (b ^ (1 / 6 : ℝ)) ^ (6 : ℝ) = b := by
      rw [← Real.rpow_mul hb.le]
      norm_num
    rw [hb6]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hb.le
    calc -2 * (2 / π ^ 2 * θ ^ 2 * b) = -(4 / π ^ 2) * (θ ^ 2 * b) := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_left hθb (neg_nonpos.2 (by positivity))
  · refine norm_exp_aeval_le hb hε.le (hmle r hr θ h hθπ) (le_trans ?_ hrf)
    rw [Real.rpow_natCast, ← mul_assoc, ← mul_assoc, neg_mul]
    gcongr

/-! ### Admissibility and the coefficients -/

/-- **Exponentials of polynomials are Hayman-admissible.** Let `P` be a real polynomial whose
coefficients of positive index are nonnegative, and suppose that for every `d ≥ 2` some nonzero
coefficient of `P` has an index not divisible by `d`. Then `e^{P(z)}` is Hayman-admissible on the
whole plane, and real and positive on `(0, ∞)`. -/
theorem isHaymanAdmissible_exp_polynomial (P : ℝ[X]) (hP : ∀ j ≠ 0, 0 ≤ P.coeff j)
    (hgcd : ∀ d : ℕ, 2 ≤ d → ∃ j, P.coeff j ≠ 0 ∧ ¬d ∣ j) :
    IsHaymanAdmissible (fun z ↦ exp (aeval z P)) 0 ⊤ := by
  have hne := exists_coeff_ne_zero hgcd
  have hb := tendsto_haymanB_exp_polynomial hP hne
  refine ⟨P.differentiable_aeval.cexp.differentiableOn, le_rfl, by simp, fun r _ _ ↦ ?_,
    by rwa [leftNhdsRadius_top], ?_⟩
  · rw [← ofReal_aeval, coe_aeval_eq_eval, exp_ofReal_im, exp_ofReal_re]
    exact ⟨rfl, Real.exp_pos _⟩
  -- The angle is `b(r) ^ (-5/12)`, cut off at `1` for the small `r`, where `b(r) < 1`.
  refine ⟨fun r ↦ min (haymanB (fun z ↦ exp (aeval z P)) r ^ (-(5 / 12) : ℝ)) 1,
    fun r hr _ ↦ ⟨lt_min (Real.rpow_pos_of_pos (haymanB_exp_polynomial_pos hP hne hr) _) one_pos,
      (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])⟩, ?_, ?_⟩ <;>
    rw [leftNhdsRadius_top] <;> intro ε hε
  · have hlim : Tendsto (fun r : ℝ ↦ 2 * (P.natDegree *
        haymanB (fun z ↦ exp (aeval z P)) r ^ (-(1 / 4) : ℝ))) atTop (𝓝 0) := by
      simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hb).const_mul
        (P.natDegree : ℝ)).const_mul 2
    filter_upwards [hlim.eventually_le_const hε, hlim.eventually_le_const one_pos,
      eventually_gt_atTop 0] with r hrε hr1 hr θ hθ
    have hbr := haymanB_exp_polynomial_pos hP hne hr
    have hle : 2 * (P.natDegree * |θ| ^ 3 * haymanB (fun z ↦ exp (aeval z P)) r) ≤
        2 * (P.natDegree * haymanB (fun z ↦ exp (aeval z P)) r ^ (-(1 / 4) : ℝ)) := by
      set b := haymanB (fun z ↦ exp (aeval z P)) r
      calc _ ≤ 2 * (P.natDegree * (b ^ (-(5 / 12) : ℝ)) ^ 3 * b) := by
            gcongr
            exact hθ.trans (min_le_left _ _)
        _ = _ := by
            rw [mul_assoc (P.natDegree : ℝ), ← Real.rpow_mul_natCast hbr.le,
              ← Real.rpow_add_one hbr.ne']
            norm_num
    exact norm_exp_aeval_sub_le hP hr.le (hle.trans hrε) (hle.trans hr1)
  · filter_upwards [eventually_norm_exp_aeval_le hP hgcd hε, hb.eventually_ge_atTop 1]
      with r hr hb1 θ hθ
    rw [min_eq_left (Real.rpow_le_one_of_one_le_of_nonpos hb1 (by norm_num))] at hθ
    exact hr θ hθ

/-- **The Moser–Wyman asymptotics.** Let `P` be as in `TauCeti.isHaymanAdmissible_exp_polynomial`,
and let `e^{P(z)} = ∑ aₙ zⁿ`. If `rₙ > 0` and `rₙ P′(rₙ) = n` for all large `n`, then
`aₙ ∼ e^{P(rₙ)}/(rₙⁿ √(2π λₙ))` with `λₙ = rₙ P′(rₙ) + rₙ² P′′(rₙ)`. -/
theorem coeff_exp_polynomial_isEquivalent (P : ℝ[X]) (hP : ∀ j ≠ 0, 0 ≤ P.coeff j)
    (hgcd : ∀ d : ℕ, 2 ≤ d → ∃ j, P.coeff j ≠ 0 ∧ ¬d ∣ j)
    {a : ℕ → ℝ} (ha : ∀ z : ℂ, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (exp (aeval z P)))
    {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n ∧ r n * P.derivative.eval (r n) = n) :
    a ~[atTop] fun n ↦ Real.exp (P.eval (r n)) / (r n ^ n *
      √(2 * π * (r n * P.derivative.eval (r n) +
        r n ^ 2 * P.derivative.derivative.eval (r n)))) := by
  -- `x P′(x)` is bounded on bounded intervals, so the roots `rₙ` tend to `∞`.
  have hr_top : Tendsto r atTop atTop := by
    refine tendsto_atTop.2 fun M ↦ ?_
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := M)).bddAbove_image
      (f := fun x ↦ x * P.derivative.eval x)
      (continuous_id.mul P.derivative.continuous).continuousOn
    filter_upwards [hr, tendsto_natCast_atTop_atTop.eventually_gt_atTop C] with n hn hnC
    by_contra! h
    exact (hnC.trans_eq hn.2.symm).not_ge (hC ⟨r n, ⟨hn.1.le, h.le⟩, rfl⟩)
  refine Complex.isEquivalent_ofReal.1 ?_
  have h := (isHaymanAdmissible_exp_polynomial P hP hgcd).coeff_isEquivalent (fun z _ ↦ ha z)
    (ζ := r) (by rwa [leftNhdsRadius_top])
    (hr.mono fun n hn ↦ by rw [haymanA_exp_polynomial, hn.2])
  refine h.congr_right (.of_forall fun n ↦ ?_)
  simp only [haymanB_exp_polynomial, ← ofReal_aeval, coe_aeval_eq_eval, ofReal_div, ofReal_mul,
    ofReal_pow, ofReal_exp]

end TauCeti

end
