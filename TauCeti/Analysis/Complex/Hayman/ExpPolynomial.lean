/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.Analysis.Complex.Hayman.Admissible
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.Analytic.Daffodil
import TauCeti.Analysis.Complex.Asymptotics
import TauCeti.Analysis.Complex.Polynomial.Conjugation
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Exponentials of polynomials are Hayman-admissible

Let `P = ∑ pₙ Xⁿ` be a real polynomial with nonnegative coefficients whose support is contained in
no `dℕ` with `d ≥ 2`. Then `G(z) = e^{P(z)}` is Hayman-admissible on the whole plane
(`TauCeti.isHaymanAdmissible_exp_polynomial`), and Hayman's theorem gives the coefficients of
`G` in the form of Moser and Wyman (`TauCeti.coeff_exp_polynomial_isEquivalent`):
`[zⁿ] e^{P(z)} ∼ e^{P(r)}/(rⁿ √(2π b(r)))`, where `r = rₙ > 0` solves `r P′(r) = n` and
`b(r) = r P′(r) + r² P′′(r)`. For `P = z` this is Stirling's formula for `1/n!`, and for
`P = z + z²/2` it is the asymptotic number of involutions of `n` points divided by `n!`.

Hayman's quantities of `e^{P}` are `a(r) = r P′(r) = ∑ n pₙ rⁿ` and
`b(r) = r P′(r) + r² P′′(r) = ∑ n² pₙ rⁿ` (`TauCeti.haymanA_exp_aeval`,
`TauCeti.haymanB_exp_aeval` and their sum forms). The angle is `θ₀(r) = b(r) ^ (-5/12)`, and the
proof is direct, without Hayman's closure theorems:

* (locality) on `|θ| ≤ θ₀(r)`, the exponent `P(r e^{iθ})` differs from `P(r) + iθ a(r) - θ² b(r)/2`
  by `∑ pₙ rⁿ (e^{inθ} - 1 - inθ + n²θ²/2)`, at most `d |θ|³ b(r)/6 ≤ d b(r) ^ (-1/4)/6` for
  `d = deg P`;
* (decay) `|e^{P(r e^{iθ})}|/e^{P(r)} = exp(-∑ pₙ rⁿ (1 - cos nθ))`. On `θ₀(r) ≤ |θ| ≤ π/d` every
  `|nθ|` is at most `π`, so the sum is at least `(2/π²) θ² b(r) ≥ (2/π²) b(r) ^ (1/6)`. On
  `π/d ≤ |θ| ≤ π` the Daffodil argument (`TauCeti.sum_one_sub_cos_pos`) and compactness give
  `∑_{n ∈ supp P} (1 - cos nθ) ≥ m > 0`, so the sum is at least `m p r` for `r ≥ 1`, with `p`
  the smallest nonzero coefficient. Both bounds beat `log √b(r) = O(log r)`.

The support condition cannot be dropped: `e^{z²}` has `|G(-r)| = G(r)` and vanishing odd
coefficients, so the Gaussian approximation fails at `θ = π`.

## Main results

* `TauCeti.haymanA_exp_aeval`, `TauCeti.haymanB_exp_aeval`: `a(r) = r P′(r)` and
  `b(r) = r P′(r) + r² P′′(r)` for `G = e^{P}`.
* `TauCeti.isHaymanAdmissible_exp_polynomial`: `e^{P}` is Hayman-admissible with `ρ = ∞`.
* `TauCeti.coeff_exp_polynomial_isEquivalent`: the Moser–Wyman form of the coefficients of `e^{P}`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Chapter VIII: the heuristic (55), p. 566, and Corollary VIII.2, pp. 568–569.
* L. Moser and M. Wyman, *On solutions of `x^d = 1` in symmetric groups*, Canad. J. Math. 7
  (1955), 159–168.
* W. K. Hayman, *A generalisation of Stirling's formula*, J. Reine Angew. Math. 196 (1956), 67–95.
-/

public section

noncomputable section

open Complex Filter Topology Asymptotics Polynomial
open scoped Real

namespace TauCeti

variable {P : ℝ[X]}

/-! ### Hayman's quantities of `e^{P}` -/

/-- For `G = e^{P}` with a real polynomial `P`, Hayman's `a(r)` is `r P′(r)`. -/
theorem haymanA_exp_aeval (P : ℝ[X]) (r : ℝ) :
    haymanA (fun z ↦ exp (aeval z P)) r = r * (derivative P).eval r := by
  rw [haymanA_def, ((P.hasDerivAt_aeval (r : ℂ)).cexp).deriv, ← ofReal_aeval, ← ofReal_aeval,
    mul_left_comm, mul_div_cancel_left₀ _ (exp_ne_zero _), ← ofReal_mul, ofReal_re,
    coe_aeval_eq_eval]

/-- For `G = e^{P}` with a real polynomial `P`, Hayman's `b(r)` is `r P′(r) + r² P′′(r)`. -/
theorem haymanB_exp_aeval (P : ℝ[X]) (r : ℝ) :
    haymanB (fun z ↦ exp (aeval z P)) r =
      r * (derivative P).eval r + r ^ 2 * (derivative (derivative P)).eval r := by
  have h := (hasDerivAt_id' r).fun_mul ((derivative P).hasDerivAt r)
  rw [haymanB_def, funext (haymanA_exp_aeval P), h.deriv]
  ring

/-- For `G = e^{P}` with `P = ∑ pₙ Xⁿ`, Hayman's `a(r)` is `∑ n pₙ rⁿ`. -/
theorem haymanA_exp_aeval_eq_sum (P : ℝ[X]) (r : ℝ) :
    haymanA (fun z ↦ exp (aeval z P)) r = P.sum fun n c ↦ c * n * r ^ n := by
  simpa [haymanA_exp_aeval, mul_comm r] using eval_iterate_X_mul_derivative P r 1

/-- For `G = e^{P}` with `P = ∑ pₙ Xⁿ`, Hayman's `b(r)` is `∑ n² pₙ rⁿ`. -/
theorem haymanB_exp_aeval_eq_sum (P : ℝ[X]) (r : ℝ) :
    haymanB (fun z ↦ exp (aeval z P)) r = P.sum fun n c ↦ c * n ^ 2 * r ^ n := by
  rw [haymanB_exp_aeval, ← eval_iterate_X_mul_derivative P r 2]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    derivative_mul, derivative_X, one_mul, eval_mul, eval_add, eval_X]
  ring

/-! ### `e^{P}` on a circle -/

/-- The value of `P` at `r e^{iθ}`, as a sum over the support. -/
private theorem aeval_ofReal_mul_exp (P : ℝ[X]) (r θ : ℝ) :
    aeval ((r : ℂ) * exp (θ * I)) P =
      ∑ n ∈ P.support, ((P.coeff n * r ^ n : ℝ) : ℂ) * exp ((n * θ : ℝ) * I) := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_pow, ← exp_natCast_mul, Complex.coe_algebraMap]
  push_cast
  ring_nf

/-- The value of `e^{P}` at a real point `r`, which is real and positive. -/
private theorem exp_aeval_ofReal (P : ℝ[X]) (r : ℝ) :
    exp (aeval (r : ℂ) P) = (Real.exp (P.eval r) : ℂ) := by
  rw [← ofReal_aeval, coe_aeval_eq_eval, ofReal_exp]

/-- The modulus of `e^{P}` at `r e^{iθ}`, relative to its value at `r`, is
`exp(-∑ pₙ rⁿ (1 - cos nθ))`. -/
private theorem norm_exp_aeval_ofReal_mul_exp (P : ℝ[X]) (r θ : ℝ) :
    ‖exp (aeval ((r : ℂ) * exp (θ * I)) P)‖ = Real.exp (P.eval r) *
      Real.exp (-∑ n ∈ P.support, P.coeff n * r ^ n * (1 - Real.cos (n * θ))) := by
  rw [norm_exp, ← Real.exp_add, aeval_ofReal_mul_exp, re_sum, eval_eq_sum, Polynomial.sum_def,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [re_ofReal_mul, exp_ofReal_mul_I_re]
  ring

variable (P) in
/-- The second-order Taylor remainder of the exponent: `P(r e^{iθ})` differs from
`P(r) + iθ a(r) - θ² b(r)/2` by at most `deg P · |θ|³ b(r)/6`. -/
private theorem norm_aeval_sub_le (hP : ∀ n, 0 ≤ P.coeff n) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖aeval ((r : ℂ) * exp (θ * I)) P - (P.eval r + θ * haymanA (fun z ↦ exp (aeval z P)) r * I -
        θ ^ 2 * haymanB (fun z ↦ exp (aeval z P)) r / 2)‖ ≤
      P.natDegree * |θ| ^ 3 * haymanB (fun z ↦ exp (aeval z P)) r / 6 := by
  have hsum : aeval ((r : ℂ) * exp (θ * I)) P - (P.eval r +
      θ * haymanA (fun z ↦ exp (aeval z P)) r * I -
        θ ^ 2 * haymanB (fun z ↦ exp (aeval z P)) r / 2) =
      ∑ n ∈ P.support, ((P.coeff n * r ^ n : ℝ) : ℂ) *
        (exp ((n * θ : ℝ) * I) - (1 + (n * θ : ℝ) * I - ((n * θ : ℝ) : ℂ) ^ 2 / 2)) := by
    rw [aeval_ofReal_mul_exp, haymanA_exp_aeval_eq_sum, haymanB_exp_aeval_eq_sum, eval_eq_sum]
    simp only [Polynomial.sum_def, ofReal_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_div,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast
    ring
  rw [hsum, haymanB_exp_aeval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  have hc : 0 ≤ P.coeff n * r ^ n := mul_nonneg (hP n) (pow_nonneg hr n)
  have hn : (n : ℝ) ≤ P.natDegree := by exact_mod_cast le_natDegree_of_mem_supp n hn
  rw [norm_mul, norm_real, Real.norm_of_nonneg hc]
  calc P.coeff n * r ^ n *
        ‖exp ((n * θ : ℝ) * I) - (1 + (n * θ : ℝ) * I - ((n * θ : ℝ) : ℂ) ^ 2 / 2)‖
      ≤ P.coeff n * r ^ n * (|n * θ| ^ 3 / 6) := by
        gcongr
        exact norm_exp_ofReal_mul_I_sub_le_cube _
    _ = P.coeff n * r ^ n * (n * (n ^ 2 * |θ| ^ 3) / 6) := by
        rw [abs_mul, Nat.abs_cast]
        ring
    _ ≤ P.coeff n * r ^ n * (P.natDegree * (n ^ 2 * |θ| ^ 3) / 6) := by gcongr
    _ = _ := by ring

/-! ### Growth of `b` -/

variable (P) in
/-- For `G = e^{P}`, `b(r)` is at least `pₙ r` for every `r ≥ 1` and every `n ≥ 1`. -/
private theorem coeff_mul_le_haymanB (hP : ∀ n, 0 ≤ P.coeff n) {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    (hr : 1 ≤ r) : P.coeff n * r ≤ haymanB (fun z ↦ exp (aeval z P)) r := by
  rw [haymanB_exp_aeval_eq_sum, Polynomial.sum_def]
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  by_cases hs : n ∈ P.support
  · refine le_trans ?_ (Finset.single_le_sum (f := fun n ↦ P.coeff n * n ^ 2 * r ^ n)
      (fun n _ ↦ by have := hP n; positivity) hs)
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
    calc P.coeff n * r = P.coeff n * 1 * r := by ring
      _ ≤ P.coeff n * n ^ 2 * r ^ n := mul_le_mul (mul_le_mul_of_nonneg_left h1 (hP n))
        (le_self_pow₀ hr hn) hr0 (by have := hP n; positivity)
  · rw [notMem_support_iff.1 hs, zero_mul]
    exact Finset.sum_nonneg fun n _ ↦ by have := hP n; positivity

variable (P) in
/-- For `G = e^{P}`, `b(r)` is at most `(∑ n² pₙ) r^{deg P}` for `r ≥ 1`. -/
private theorem haymanB_le (hP : ∀ n, 0 ≤ P.coeff n) {r : ℝ} (hr : 1 ≤ r) :
    haymanB (fun z ↦ exp (aeval z P)) r ≤
      (∑ n ∈ P.support, P.coeff n * n ^ 2) * r ^ P.natDegree := by
  rw [haymanB_exp_aeval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have := hP n
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (le_natDegree_of_mem_supp n hn))
    (by positivity)

/-! ### Admissibility -/

/-- The support condition on `P` gives an index `n ≥ 1` with `pₙ > 0`. -/
private theorem exists_coeff_pos (hP : ∀ n, 0 ≤ P.coeff n)
    (hgcd : ∀ d : ℕ, 2 ≤ d → ∃ n, P.coeff n ≠ 0 ∧ ¬d ∣ n) :
    ∃ n, n ≠ 0 ∧ 0 < P.coeff n := by
  obtain ⟨n, hn, h2⟩ := hgcd 2 le_rfl
  exact ⟨n, by rintro rfl; exact h2 (dvd_zero 2), (hP n).lt_of_ne' hn⟩

/-- For `G = e^{P}`, `b(r) → ∞` as `r → ∞`. -/
private theorem tendsto_haymanB_exp_aeval (hP : ∀ n, 0 ≤ P.coeff n)
    (hgcd : ∀ d : ℕ, 2 ≤ d → ∃ n, P.coeff n ≠ 0 ∧ ¬d ∣ n) :
    Tendsto (haymanB fun z ↦ exp (aeval z P)) atTop atTop := by
  obtain ⟨n₀, hn₀, hp₀⟩ := exists_coeff_pos hP hgcd
  exact tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono fun r hr ↦
    coeff_mul_le_haymanB P hP hn₀ hr) (tendsto_id.const_mul_atTop hp₀)

/-- The angle `θ₀(r) = b(r) ^ (-5/12)` of `e^{P}`, capped at `1` so that it lies in `(0, π)` even
where `b(r) < 1`. -/
private def expPolynomialAngle (P : ℝ[X]) (r : ℝ) : ℝ :=
  min (haymanB (fun z ↦ exp (aeval z P)) r ^ (-(5 / 12) : ℝ)) 1

/-- Locality for `e^{P}` on the arc `|θ| ≤ θ₀(r)`. -/
private theorem eventually_norm_exp_aeval_sub_le (hP : ∀ n, 0 ≤ P.coeff n)
    (hb : Tendsto (haymanB fun z ↦ exp (aeval z P)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ θ : ℝ, |θ| ≤ expPolynomialAngle P r →
      ‖exp (aeval ((r : ℂ) * exp (θ * I)) P) - exp (aeval (r : ℂ) P) *
          exp (θ * haymanA (fun z ↦ exp (aeval z P)) r * I -
            θ ^ 2 * haymanB (fun z ↦ exp (aeval z P)) r / 2)‖ ≤
        ε * (exp (aeval (r : ℂ) P)).re *
          Real.exp (-(θ ^ 2 * haymanB (fun z ↦ exp (aeval z P)) r / 2)) := by
  set b := haymanB fun z ↦ exp (aeval z P)
  set a := haymanA fun z ↦ exp (aeval z P)
  have hlim : Tendsto (fun r ↦ P.natDegree * b r ^ (-(1 / 4) : ℝ) / 3) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hb).const_mul
      (P.natDegree : ℝ)).div_const 3
  filter_upwards [hlim.eventually_lt_const hε, hlim.eventually_lt_const one_pos,
    hb.eventually_ge_atTop 1, eventually_ge_atTop 0] with r hrε hr1 hb1 hr θ hθ
  have hb0 : 0 < b r := one_pos.trans_le hb1
  set w := aeval ((r : ℂ) * exp (θ * I)) P - (P.eval r + θ * a r * I - θ ^ 2 * b r / 2)
    with hw_def
  -- The remainder `w` of the exponent is at most `deg P · b(r) ^ (-1/4)/6`.
  have hw : ‖w‖ ≤ P.natDegree * b r ^ (-(1 / 4) : ℝ) / 6 := by
    refine (norm_aeval_sub_le P hP hr θ).trans ?_
    have hθ' : |θ| ≤ b r ^ (-(5 / 12) : ℝ) := hθ.trans (min_le_left _ _)
    have hcube : |θ| ^ 3 * b r ≤ b r ^ (-(1 / 4) : ℝ) := by
      calc |θ| ^ 3 * b r ≤ (b r ^ (-(5 / 12) : ℝ)) ^ 3 * b r := by gcongr
        _ = b r ^ (-(1 / 4) : ℝ) := by
          rw [← Real.rpow_mul_natCast hb0.le, ← Real.rpow_add_one hb0.ne']
          norm_num
    calc (P.natDegree : ℝ) * |θ| ^ 3 * b r / 6 = P.natDegree * (|θ| ^ 3 * b r) / 6 := by ring
      _ ≤ _ := by gcongr
  have hdiff : exp (aeval ((r : ℂ) * exp (θ * I)) P) -
      exp (aeval (r : ℂ) P) * exp (θ * a r * I - θ ^ 2 * b r / 2) =
      (Real.exp (P.eval r) : ℂ) * exp (θ * a r * I - θ ^ 2 * b r / 2) * (exp w - 1) := by
    have hsplit : aeval ((r : ℂ) * exp (θ * I)) P =
        P.eval r + (θ * a r * I - θ ^ 2 * b r / 2) + w := by
      rw [hw_def]
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_add, exp_aeval_ofReal, ofReal_exp]
    ring
  rw [hdiff, exp_aeval_ofReal, ofReal_re, norm_mul,
    norm_ofReal_mul_exp_ofReal_mul_I_sub_sq_mul_div_two (Real.exp_pos _).le]
  calc Real.exp (P.eval r) * Real.exp (-(θ ^ 2 * b r / 2)) * ‖exp w - 1‖
      ≤ Real.exp (P.eval r) * Real.exp (-(θ ^ 2 * b r / 2)) * ε := by
        gcongr
        refine (norm_exp_sub_one_le (by linarith)).trans ?_
        linarith
    _ = _ := by ring

/-- The Daffodil argument with compactness: away from `θ = 0`, the sum `∑_{n ∈ S} (1 - cos nθ)`
has a positive lower bound. -/
private theorem exists_pos_le_sum_one_sub_cos {S : Finset ℕ}
    (hS : ∀ d : ℕ, 2 ≤ d → ∃ n ∈ S, ¬d ∣ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m > 0, ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ π → m ≤ ∑ n ∈ S, (1 - Real.cos (n * θ)) := by
  set K := {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ π}
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    ((isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)) fun θ hθ ↦ abs_le.1 hθ.2
  rcases K.eq_empty_or_nonempty with hK0 | hne
  · exact ⟨1, one_pos, fun θ h₁ h₂ ↦ absurd (show θ ∈ K from ⟨h₁, h₂⟩) (hK0 ▸ Set.notMem_empty θ)⟩
  have hf : Continuous fun θ : ℝ ↦ ∑ n ∈ S, (1 - Real.cos (n * θ)) := by fun_prop
  obtain ⟨θ₁, hθ₁, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
  refine ⟨_, sum_one_sub_cos_pos hS fun k hk ↦ ?_, fun θ h₁ h₂ ↦ isMinOn_iff.1 hmin θ ⟨h₁, h₂⟩⟩
  -- A multiple `θ₁ = 2πk` of `2π` cannot satisfy `0 < δ ≤ |θ₁| ≤ π`.
  obtain ⟨h₁, h₂⟩ := hθ₁
  rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at h₁ h₂
  rcases eq_or_ne k 0 with hk0 | hk0
  · rw [hk0, Int.cast_zero, abs_zero, zero_mul] at h₁
    linarith
  · have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    nlinarith [Real.pi_pos]

variable (P) in
/-- Near `θ = 0`: if `deg P · |θ| ≤ π`, then `∑ pₙ rⁿ (1 - cos nθ) ≥ (2/π²) θ² b(r)`. -/
private theorem mul_sq_mul_haymanB_le (hP : ∀ n, 0 ≤ P.coeff n) {r θ : ℝ} (hr : 0 ≤ r)
    (hθ : P.natDegree * |θ| ≤ π) :
    2 / π ^ 2 * (θ ^ 2 * haymanB (fun z ↦ exp (aeval z P)) r) ≤
      ∑ n ∈ P.support, P.coeff n * r ^ n * (1 - Real.cos (n * θ)) := by
  rw [haymanB_exp_aeval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hnθ : |n * θ| ≤ π := by
    rw [abs_mul, Nat.abs_cast]
    refine le_trans ?_ hθ
    gcongr
    exact_mod_cast le_natDegree_of_mem_supp n hn
  have := Real.cos_le_one_sub_mul_cos_sq hnθ
  have hc : 0 ≤ P.coeff n * r ^ n := mul_nonneg (hP n) (pow_nonneg hr n)
  calc 2 / π ^ 2 * (θ ^ 2 * (P.coeff n * n ^ 2 * r ^ n))
      = P.coeff n * r ^ n * (2 / π ^ 2 * (n * θ) ^ 2) := by ring
    _ ≤ P.coeff n * r ^ n * (1 - Real.cos (n * θ)) := by gcongr; linarith

variable (P) in
/-- Away from `θ = 0`: if `p` is at most every nonzero coefficient of `P` and `r ≥ 1`, then
`∑ pₙ rⁿ (1 - cos nθ) ≥ p r ∑_{n ∈ supp P} (1 - cos nθ)`. -/
private theorem mul_sum_one_sub_cos_le (hP : ∀ n, 0 ≤ P.coeff n) {p r : ℝ}
    (hpP : ∀ n ∈ P.support, p ≤ P.coeff n) (hr : 1 ≤ r) (θ : ℝ) :
    p * r * ∑ n ∈ P.support, (1 - Real.cos (n * θ)) ≤
      ∑ n ∈ P.support, P.coeff n * r ^ n * (1 - Real.cos (n * θ)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Real.cos_le_one _))
  calc p * r ≤ P.coeff n * r := mul_le_mul_of_nonneg_right (hpP n hn) (by linarith)
    _ ≤ P.coeff n * r ^ n := mul_le_mul_of_nonneg_left (le_self_pow₀ hr hn0) (hP n)

variable (P) in
/-- On `θ₀(r) ≤ |θ| ≤ π/deg P`, where `b(r) ≥ 1`, the decay of `e^{P}` is Gaussian:
`√b(r) exp(-∑ pₙ rⁿ (1 - cos nθ)) ≤ √b(r) exp(-(2/π²) b(r) ^ (1/6))`. -/
private theorem sqrt_mul_exp_neg_le (hP : ∀ n, 0 ≤ P.coeff n) {r θ : ℝ} (hr : 0 ≤ r)
    (hb1 : 1 ≤ haymanB (fun z ↦ exp (aeval z P)) r) (hθ : expPolynomialAngle P r ≤ |θ|)
    (hθN : P.natDegree * |θ| ≤ π) :
    √(haymanB (fun z ↦ exp (aeval z P)) r) *
        Real.exp (-∑ n ∈ P.support, P.coeff n * r ^ n * (1 - Real.cos (n * θ))) ≤
      √(haymanB (fun z ↦ exp (aeval z P)) r) *
        Real.exp (-(2 / π ^ 2) * haymanB (fun z ↦ exp (aeval z P)) r ^ (1 / 6 : ℝ)) := by
  set b := haymanB fun z ↦ exp (aeval z P)
  have hb0 : 0 < b r := one_pos.trans_le hb1
  have hθ₀ : expPolynomialAngle P r = b r ^ (-(5 / 12) : ℝ) :=
    min_eq_left (Real.rpow_le_one_of_one_le_of_nonpos hb1 (by norm_num))
  have hsq : b r ^ (1 / 6 : ℝ) ≤ θ ^ 2 * b r := by
    calc b r ^ (1 / 6 : ℝ) = (b r ^ (-(5 / 12) : ℝ)) ^ 2 * b r := by
          rw [← Real.rpow_mul_natCast hb0.le, ← Real.rpow_add_one hb0.ne']
          norm_num
      _ ≤ |θ| ^ 2 * b r := by gcongr; exact hθ₀ ▸ hθ
      _ = θ ^ 2 * b r := by rw [sq_abs]
  have hD := mul_sq_mul_haymanB_le P hP hr hθN
  have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 / π ^ 2)
  gcongr
  linarith

/-- Decay for `e^{P}` off the arc `|θ| ≤ θ₀(r)`. -/
private theorem eventually_norm_exp_aeval_le (hP : ∀ n, 0 ≤ P.coeff n)
    (hgcd : ∀ d : ℕ, 2 ≤ d → ∃ n, P.coeff n ≠ 0 ∧ ¬d ∣ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ θ : ℝ, expPolynomialAngle P r ≤ |θ| → |θ| ≤ π →
      ‖exp (aeval ((r : ℂ) * exp (θ * I)) P)‖ ≤
        ε * (exp (aeval (r : ℂ) P)).re / √(haymanB (fun z ↦ exp (aeval z P)) r) := by
  have hb := tendsto_haymanB_exp_aeval hP hgcd
  set b := haymanB fun z ↦ exp (aeval z P)
  set N := P.natDegree
  have hN : 0 < N := by
    obtain ⟨n, hn, hpos⟩ := exists_coeff_pos hP hgcd
    exact (Nat.pos_of_ne_zero hn).trans_le (le_natDegree_of_ne_zero hpos.ne')
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨m, hm, hmS⟩ := exists_pos_le_sum_one_sub_cos (fun d hd ↦ by
      obtain ⟨n, hn, hnd⟩ := hgcd d hd
      exact ⟨n, mem_support_iff.2 hn, hnd⟩) (div_pos Real.pi_pos hN')
  -- The smallest nonzero coefficient `p = p_{n₁}`.
  obtain ⟨n₁, hn₁, hmin⟩ := P.support.exists_min_image P.coeff (support_nonempty.2 fun h ↦
    hN.ne' (by simp [N, h]))
  have hp : 0 < P.coeff n₁ := (hP n₁).lt_of_ne' (mem_support_iff.1 hn₁)
  set C := ∑ n ∈ P.support, P.coeff n * n ^ 2
  -- Near `θ = 0` the decay is Gaussian; off it, it is exponential in `r`.
  have hlim₁ : Tendsto (fun r ↦ (b r ^ (1 / 6 : ℝ)) ^ (3 : ℝ) *
      Real.exp (-(2 / π ^ 2) * b r ^ (1 / 6 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 _ (by positivity)).comp
      ((tendsto_rpow_atTop (by norm_num)).comp hb)
  have hlim₂ : Tendsto (fun r : ℝ ↦ C * (r ^ (N : ℝ) * Real.exp (-(m * P.coeff n₁) * r))) atTop
      (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N _ (mul_pos hm hp)).const_mul C
  filter_upwards [hlim₁.eventually_le_const hε, hlim₂.eventually_le_const hε,
    hb.eventually_ge_atTop 1, eventually_ge_atTop 1] with r hr₁ hr₂ hb1 hr θ hθ hθπ
  have hb0 : 0 < b r := one_pos.trans_le hb1
  set D := ∑ n ∈ P.support, P.coeff n * r ^ n * (1 - Real.cos (n * θ))
  -- It suffices that `√b(r) e^{-D} ≤ ε`.
  suffices h : √(b r) * Real.exp (-D) ≤ ε by
    rw [norm_exp_aeval_ofReal_mul_exp, exp_aeval_ofReal, ofReal_re,
      le_div_iff₀ (Real.sqrt_pos.2 hb0)]
    nlinarith [Real.exp_pos (P.eval r)]
  rcases le_total |θ| (π / N) with hθN | hθN
  · -- On `θ₀(r) ≤ |θ| ≤ π/N` the decay is Gaussian.
    have hsqrt : √(b r) = (b r ^ (1 / 6 : ℝ)) ^ (3 : ℝ) := by
      rw [← Real.rpow_mul hb0.le, Real.sqrt_eq_rpow]
      norm_num
    rw [← hsqrt] at hr₁
    exact (sqrt_mul_exp_neg_le P hP (by linarith) hb1 hθ ((le_div_iff₀' hN').1 hθN)).trans hr₁
  · -- On `π/N ≤ |θ| ≤ π`, `D ≥ m p r`, while `√b(r) ≤ b(r) ≤ C r^N`.
    have hD : m * P.coeff n₁ * r ≤ D := by
      have hpr : 0 ≤ P.coeff n₁ * r := (mul_pos hp (by linarith)).le
      calc m * P.coeff n₁ * r = P.coeff n₁ * r * m := by ring
        _ ≤ P.coeff n₁ * r * ∑ n ∈ P.support, (1 - Real.cos (n * θ)) :=
            mul_le_mul_of_nonneg_left (hmS θ hθN hθπ) hpr
        _ ≤ D := mul_sum_one_sub_cos_le P hP hmin hr θ
    have hbC : √(b r) ≤ C * r ^ (N : ℝ) := by
      rw [Real.rpow_natCast]
      exact (Real.sqrt_le_self_iff.2 (Or.inr hb1)).trans (haymanB_le P hP hr)
    calc √(b r) * Real.exp (-D) ≤ C * r ^ (N : ℝ) * Real.exp (-(m * P.coeff n₁) * r) :=
          mul_le_mul hbC (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
            ((Real.sqrt_nonneg _).trans hbC)
      _ ≤ ε := by rw [mul_assoc]; exact hr₂

/-- **Exponentials of polynomials are Hayman-admissible.** Let `P` be a real polynomial with
nonnegative coefficients whose support is contained in no `dℕ` with `d ≥ 2`. Then `e^{P(z)}` is
Hayman-admissible on the whole plane (Flajolet–Sedgewick, Corollary VIII.2). -/
theorem isHaymanAdmissible_exp_polynomial (P : ℝ[X]) (hP : ∀ n, 0 ≤ P.coeff n)
    (hgcd : ∀ d : ℕ, 2 ≤ d → ∃ n, P.coeff n ≠ 0 ∧ ¬d ∣ n) :
    IsHaymanAdmissible (fun z ↦ exp (aeval z P)) 0 ⊤ := by
  obtain ⟨n₀, hn₀, hp₀⟩ := exists_coeff_pos hP hgcd
  have hb := tendsto_haymanB_exp_aeval hP hgcd
  have hbpos (r : ℝ) (hr : 0 < r) : 0 < haymanB (fun z ↦ exp (aeval z P)) r := by
    rw [haymanB_exp_aeval_eq_sum, Polynomial.sum_def]
    exact (by positivity : 0 < P.coeff n₀ * n₀ ^ 2 * r ^ n₀).trans_le
      (Finset.single_le_sum (f := fun n ↦ P.coeff n * n ^ 2 * r ^ n)
        (fun n _ ↦ by have := hP n; positivity) (mem_support_iff.2 hp₀.ne'))
  refine
    { differentiableOn := (P.differentiable_aeval.cexp).differentiableOn
      nonneg := le_rfl
      lt_radius := ENNReal.ofReal_lt_top
      pos := fun r _ _ ↦ by
        rw [exp_aeval_ofReal, ofReal_re, ofReal_im]
        exact ⟨rfl, Real.exp_pos _⟩
      tendsto_b := by rwa [leftNhdsRadius_top]
      locality_decay := ⟨expPolynomialAngle P, fun r hr _ ↦ ⟨lt_min (Real.rpow_pos_of_pos
        (hbpos r hr) _) one_pos,
          (min_le_right _ _).trans_lt (one_lt_two.trans_le Real.two_le_pi)⟩,
        fun _ hε ↦ ?_, fun _ hε ↦ ?_⟩ }
  · rw [leftNhdsRadius_top]
    exact eventually_norm_exp_aeval_sub_le hP hb hε
  · rw [leftNhdsRadius_top]
    exact eventually_norm_exp_aeval_le hP hgcd hε

/-- **Moser–Wyman formula** (Flajolet–Sedgewick, Corollary VIII.2). Let `P` be a real polynomial
with nonnegative coefficients whose support is contained in no `dℕ` with `d ≥ 2`, and let
`e^{P(z)} = ∑ aₙ zⁿ`. If `rₙ > 0` solves `rₙ P′(rₙ) = n`, then
`aₙ ∼ e^{P(rₙ)}/(rₙⁿ √(2π (rₙ P′(rₙ) + rₙ² P′′(rₙ))))`. -/
theorem coeff_exp_polynomial_isEquivalent (P : ℝ[X]) (hP : ∀ n, 0 ≤ P.coeff n)
    (hgcd : ∀ d : ℕ, 2 ≤ d → ∃ n, P.coeff n ≠ 0 ∧ ¬d ∣ n)
    {a : ℕ → ℝ} (ha : ∀ z : ℂ, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (exp (aeval z P)))
    {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n ∧ r n * (derivative P).eval (r n) = n) :
    a ~[atTop] fun n ↦ Real.exp (P.eval (r n)) / (r n ^ n *
      √(2 * π * (r n * (derivative P).eval (r n) +
        r n ^ 2 * (derivative (derivative P)).eval (r n)))) := by
  have hG := isHaymanAdmissible_exp_polynomial P hP hgcd
  -- `x ↦ x P′(x)` is monotone on `[0, ∞)`, so `rₙ P′(rₙ) = n → ∞` forces `rₙ → ∞`.
  have hmono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      x * (derivative P).eval x ≤ y * (derivative P).eval y := by
    rw [← haymanA_exp_aeval, ← haymanA_exp_aeval, haymanA_exp_aeval_eq_sum,
      haymanA_exp_aeval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
    exact Finset.sum_le_sum fun n _ ↦ by have := hP n; gcongr
  have hζ : Tendsto r atTop atTop := by
    refine tendsto_atTop.2 fun M ↦ ?_
    filter_upwards [hr, tendsto_natCast_atTop_atTop.eventually_gt_atTop
      (max M 0 * (derivative P).eval (max M 0))] with n hn hnM
    by_contra! h
    have := hmono hn.1.le (h.le.trans (le_max_left M 0))
    rw [hn.2] at this
    linarith
  have h := hG.coeff_isEquivalent (a := fun n ↦ (a n : ℂ)) (fun z _ ↦ ha z)
    (by rwa [leftNhdsRadius_top]) (hr.mono fun n hn ↦ by rw [haymanA_exp_aeval, hn.2])
  refine Complex.isEquivalent_ofReal.1 (h.congr_right (.of_forall fun n ↦ ?_))
  simp only [exp_aeval_ofReal, haymanB_exp_aeval]
  push_cast
  rfl

end TauCeti
