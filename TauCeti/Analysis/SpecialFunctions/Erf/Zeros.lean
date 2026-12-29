/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
public import TauCeti.Analysis.Complex.GrowthOrder
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Analytic.ZeroSet.Enumeration
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Factorization
import TauCeti.Analysis.SpecialFunctions.Erf.IntegralRepresentation
import TauCeti.Analysis.SpecialFunctions.Erf.Voigt

/-!
# Zeros of the complex error functions

This file locates the zeros of the entire functions `TauCeti.Complex.erf`, `TauCeti.Complex.erfc`
and `TauCeti.faddeeva` (DLMF §7.13(i)–(ii)).

* Every zero of `erf` and of `erfc` is simple, because `erf′ = (2/√π) e^{−z²}` never vanishes.
* `erf` takes every complex value infinitely often, so `erf` and `erfc = 1 − erf` both have
  infinitely many zeros.
* On the real axis `erf` vanishes only at `0`, because the real error function is strictly
  increasing; on the imaginary axis `erf (iy) = (2i/√π) ∫₀^y e^{t²} dt` vanishes only at `y = 0`.
  By its oddness and its conjugation symmetry, the zeros of `erf` are `0` and `±zₙ`, `±conj zₙ`,
  where `zₙ` lists the zeros in the open first quadrant by increasing modulus.
* `erfc` has no zeros outside the open sectors `π/2 < ±ph z < 3π/4`, and its zeros are `zₙ` and
  `conj zₙ`, where `zₙ` lists the zeros with `π/2 < ph z < 3π/4` by increasing modulus. The zeros
  of the Faddeeva function `w(z) = e^{−z²} erfc(−iz)` are `i zₙ` and `i conj zₙ`.

## Main results

* `TauCeti.Complex.analyticOrderAt_erf_eq_one`, `TauCeti.Complex.analyticOrderAt_erfc_eq_one`:
  all zeros of `erf` and `erfc` are simple.
* `TauCeti.Complex.erf_ofReal_eq_zero_iff`, `TauCeti.Complex.erf_I_mul_ofReal_eq_zero_iff`:
  the only zero of `erf` on the real or the imaginary axis is `0`.
* `TauCeti.Complex.orderLE_erf`: `erf` has order at most `2`.
* `TauCeti.Complex.infinite_setOf_erf_eq`, `TauCeti.Complex.infinite_setOf_erfc_eq`: `erf` and
  `erfc` take every complex value infinitely often.
* `TauCeti.Complex.erf_eq_zero_iff`, `TauCeti.Complex.infinite_erf_zeros_firstQuadrant`,
  `TauCeti.Complex.exists_erf_zero_enumeration`: the zeros of `erf` through those in the open first
  quadrant, which are infinitely many, and their enumeration by increasing modulus.
* `TauCeti.Complex.erfc_ne_zero_of_re_nonneg`, `TauCeti.Complex.erfc_ne_zero_of_abs_im_le_neg_re`,
  `TauCeti.Complex.abs_arg_mem_Ioo_of_erfc_eq_zero`: the regions without zeros of `erfc`.
* `TauCeti.Complex.erfc_eq_zero_iff`, `TauCeti.Complex.infinite_erfc_zeros_sector`,
  `TauCeti.Complex.exists_erfc_zero_enumeration`: the zeros of `erfc` through those in the sector
  `π/2 < ph z < 3π/4`, which are infinitely many, and their enumeration by increasing modulus,
  together with the zeros of `w`.

## Implementation notes

That `erf` takes the value `a` infinitely often uses the finite-zero case of Hadamard factorization,
`TauCeti.OrderLE.exists_eq_polynomial_eval_mul_cexp_of_finite_zeros`, since `erf` has order at most
`2`: `|erf z| ≤ (2/√π) |z| e^{|z|²}`. If `erf − a` had finitely many zeros, it would be
`P(z) e^{Q(z)}` for polynomials `P` and `Q`. Comparing with `erf′ = (2/√π) e^{−z²}`, the polynomial
`P′ + P Q′` would have no root, hence be a nonzero constant `r`. Then `e^{Q(z) + z²}` would be
constant, so `Q′ = −2z` and `P′ − 2zP = r`. This is impossible: `P ≠ 0`, and the coefficient of
`z^{deg P + 1}` on the left is `−2` times the leading coefficient of `P`.

For `erfc`, the closed right half-plane is excluded by `Re w > 0` on the closed upper half-plane and
`w(iz) = e^{z²} erfc z`. In the sector `|Im z| ≤ −Re z`, a zero would give `erfc(−z) = 2`, but
`|erfc ζ| ≤ 1` for `|Im ζ| ≤ Re ζ`, by the integral DLMF 7.7.1.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §7.13(i)–(ii),
  <https://dlmf.nist.gov/7.13>.
* E. C. Titchmarsh, *The Theory of Functions*, 2nd ed., Oxford, 1939, Chapter VIII, for
  Hadamard factorization.
-/

public section

noncomputable section

open Complex Filter Asymptotics Bornology Polynomial

open scoped Real ComplexConjugate

namespace TauCeti

namespace Complex

/-! ### Simplicity of the zeros -/

private theorem two_div_sqrt_pi_ne_zero : 2 / (Real.sqrt π : ℂ) ≠ 0 :=
  div_ne_zero two_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')

/-- Every zero of `erf` is simple. -/
theorem analyticOrderAt_erf_eq_one {z : ℂ} (hz : erf z = 0) : analyticOrderAt erf z = 1 :=
  (differentiable_erf.analyticAt z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
    (deriv_erf_ne_zero z)

/-- Every zero of `erfc` is simple. -/
theorem analyticOrderAt_erfc_eq_one {z : ℂ} (hz : erfc z = 0) : analyticOrderAt erfc z = 1 :=
  (differentiable_erfc.analyticAt z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
    (by rw [(hasDerivAt_erfc z).deriv, neg_ne_zero, ← (hasDerivAt_erf z).deriv]
        exact deriv_erf_ne_zero z)

/-! ### Zeros on the axes -/

/-- On the real axis, `erf` vanishes only at `0`. -/
@[simp]
theorem erf_ofReal_eq_zero_iff {x : ℝ} : erf x = 0 ↔ x = 0 := by
  rw [erf_ofReal, ofReal_eq_zero]
  refine ⟨fun h ↦ TauCeti.Real.strictMono_erf.injective (h.trans TauCeti.Real.erf_zero.symm), ?_⟩
  rintro rfl
  exact TauCeti.Real.erf_zero

/-- On the imaginary axis, `erf` vanishes only at `0`. -/
@[simp]
theorem erf_I_mul_ofReal_eq_zero_iff {y : ℝ} : erf (I * y) = 0 ↔ y = 0 := by
  have hpos : 0 < ∫ s in (0 : ℝ)..1, Real.exp ((s * y) ^ 2) :=
    intervalIntegral.intervalIntegral_pos_of_pos
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp ((s * y) ^ 2)).intervalIntegrable _ _)
      (fun _ ↦ Real.exp_pos _) one_pos
  rw [erf_I_mul_ofReal, mul_eq_zero, or_iff_right (mul_ne_zero two_div_sqrt_pi_ne_zero I_ne_zero),
    ofReal_eq_zero, mul_eq_zero, or_iff_left hpos.ne']

/-! ### Order of growth -/

/-- `erf` has order at most `2`. -/
theorem orderLE_erf : OrderLE erf 2 := by
  refine orderLE_def.mpr fun A' hA' ↦ ?_
  refine (IsBigO.of_bound (2 / Real.sqrt π) (Eventually.of_forall fun z ↦ ?_)).trans
    (isBigO_exp_mul_norm_rpow (E := ℂ) 2 hA')
  have hz : ‖z‖ ≤ Real.exp (‖z‖ ^ 2) :=
    (by nlinarith [sq_nonneg (‖z‖ - 1)] : ‖z‖ ≤ ‖z‖ ^ 2 + 1).trans (Real.add_one_le_exp _)
  rw [Real.norm_eq_abs, Real.abs_exp, Real.rpow_two, two_mul, Real.exp_add]
  exact (norm_erf_le z).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le) (by positivity))

/-! ### Every value is taken infinitely often -/

/-- `erf − a` is not a polynomial times the exponential of a polynomial. -/
private theorem not_forall_erf_sub_eq_polynomial_eval_mul_cexp (a : ℂ) (P Q : ℂ[X]) :
    ¬ ∀ z, erf z - a = P.eval z * cexp (Q.eval z) := by
  intro hPQ
  set c : ℂ := 2 / (Real.sqrt π : ℂ)
  set R := derivative P + P * derivative Q
  have hR (z : ℂ) : R.eval z * cexp (Q.eval z) = c * cexp (-z ^ 2) := by
    have h : HasDerivAt (fun z ↦ erf z - a) (R.eval z * cexp (Q.eval z)) z := by
      rw [funext hPQ]
      convert (P.hasDerivAt z).mul (Q.hasDerivAt z).cexp using 1
      simp only [R, eval_add, eval_mul]
      ring
    exact h.unique ((hasDerivAt_erf z).sub_const a)
  have hR0 (z : ℂ) : R.eval z ≠ 0 := fun h0 ↦
    mul_ne_zero two_div_sqrt_pi_ne_zero (Complex.exp_ne_zero _) (by rw [← hR z, h0, zero_mul])
  have hRC : R = C (R.coeff 0) := eq_C_of_degree_le_zero (not_lt.mp fun hdeg ↦
    (Complex.exists_root hdeg).elim fun z hz ↦ hR0 z hz)
  set r := R.coeff 0
  have hr : r ≠ 0 := by simpa [hRC] using hR0 0
  have hexp (z : ℂ) : cexp (Q.eval z) = c / r * cexp (-z ^ 2) := by
    have h := hR z
    rw [hRC, eval_C] at h
    rw [div_mul_eq_mul_div, eq_div_iff hr]
    linear_combination h
  have hQ' (z : ℂ) : (derivative Q).eval z = -2 * z := by
    have h1 := (Q.hasDerivAt z).cexp
    rw [funext hexp] at h1
    have h2 := h1.unique (((hasDerivAt_pow 2 z).neg.cexp).const_mul (c / r))
    rw [hexp z] at h2
    refine mul_left_cancel₀ (mul_ne_zero (div_ne_zero two_div_sqrt_pi_ne_zero hr)
      (Complex.exp_ne_zero (-z ^ 2))) ?_
    linear_combination h2
  have hPpoly : derivative P - C 2 * (X * P) = C r := by
    refine Polynomial.funext fun z ↦ ?_
    have h := congrArg (eval z) hRC
    simp only [R, eval_add, eval_mul, hQ', eval_C] at h
    simp only [eval_sub, eval_mul, eval_C, eval_X, ← h]
    ring
  have hP : P ≠ 0 := by
    rintro rfl
    exact hr (by simpa using congrArg (fun p : ℂ[X] ↦ p.coeff 0) hPpoly.symm)
  -- The coefficient of `X ^ (deg P + 1)` in `P′ − 2XP` is `−2` times the leading coefficient.
  have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff (P.natDegree + 1)) hPpoly
  simp only [coeff_sub, coeff_derivative, coeff_C_mul, coeff_X_mul, coeff_C] at hcoeff
  rw [coeff_eq_zero_of_natDegree_lt (by omega)] at hcoeff
  exact hP (by simpa using hcoeff)

/-- `erf` takes every complex value infinitely often. In particular it has infinitely many zeros,
and neither of its two limits `±1` along the real axis is an omitted value. -/
theorem infinite_setOf_erf_eq (a : ℂ) : {z : ℂ | erf z = a}.Infinite := fun hfin ↦ by
  obtain ⟨P, Q, -, hPQ⟩ := (orderLE_erf.sub (orderLE_const a 2))
    |>.exists_eq_polynomial_eval_mul_cexp_of_finite_zeros (differentiable_erf.sub_const a)
      (by simpa only [sub_eq_zero] using hfin)
  exact not_forall_erf_sub_eq_polynomial_eval_mul_cexp a P Q hPQ

/-- `erfc` takes every complex value infinitely often. In particular it has infinitely many
zeros. -/
theorem infinite_setOf_erfc_eq (a : ℂ) : {z : ℂ | erfc z = a}.Infinite := by
  simpa only [erfc_def, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_comm] using
    infinite_setOf_erf_eq (1 - a)

/-! ### The zeros of `erf` -/

/-- The zeros of `erf` are `0` and the images of its zeros in the open first quadrant under the
symmetries `z ↦ −z` and `z ↦ conj z`. -/
theorem erf_eq_zero_iff {ζ : ℂ} :
    erf ζ = 0 ↔ ζ = 0 ∨ ∃ z, (erf z = 0 ∧ 0 < z.re ∧ 0 < z.im) ∧
      (ζ = z ∨ ζ = -z ∨ ζ = conj z ∨ ζ = -conj z) := by
  constructor
  · intro hζ
    refine or_iff_not_imp_left.2 fun h0 ↦ ?_
    have hre : ζ.re ≠ 0 := fun h ↦ h0 <| by
      have hζ' : ζ = I * ζ.im := by apply Complex.ext <;> simp [h]
      rw [hζ', erf_I_mul_ofReal_eq_zero_iff] at hζ
      rw [hζ', hζ, ofReal_zero, mul_zero]
    have him : ζ.im ≠ 0 := fun h ↦ h0 <| by
      have hζ' : ζ = ζ.re := by apply Complex.ext <;> simp [h]
      rw [hζ', erf_ofReal_eq_zero_iff] at hζ
      rw [hζ', hζ, ofReal_zero]
    rcases hre.lt_or_gt with hre | hre <;> rcases him.lt_or_gt with him | him
    · exact ⟨-ζ, by simp [hζ, hre, him], by simp⟩
    · exact ⟨-conj ζ, by simp [erf_conj, hζ, hre, him], by simp⟩
    · exact ⟨conj ζ, by simp [erf_conj, hζ, hre, him], by simp⟩
    · exact ⟨ζ, ⟨hζ, hre, him⟩, Or.inl rfl⟩
  · rintro (rfl | ⟨z, ⟨hz, -⟩, rfl | rfl | rfl | rfl⟩) <;> simp [erf_conj, *]

/-- `erf` has infinitely many zeros in the open first quadrant. -/
theorem infinite_erf_zeros_firstQuadrant :
    {z : ℂ | erf z = 0 ∧ 0 < z.re ∧ 0 < z.im}.Infinite := by
  set S := {z : ℂ | erf z = 0 ∧ 0 < z.re ∧ 0 < z.im}
  intro hS
  refine infinite_setOf_erf_eq 0 (((((Set.finite_singleton 0).union hS).union
    (hS.image (- ·))).union (hS.image conj)).union (hS.image (-conj ·)) |>.subset ?_)
  intro ζ hζ
  rcases erf_eq_zero_iff.1 hζ with rfl | ⟨z, hz, rfl | rfl | rfl | rfl⟩
  · simp
  · exact .inl (.inl (.inl (.inr hz)))
  · exact .inl (.inl (.inr ⟨z, hz, rfl⟩))
  · exact .inl (.inr ⟨z, hz, rfl⟩)
  · exact .inr ⟨z, hz, rfl⟩

/-- **The zeros of `erf`** (DLMF §7.13(i)). The zeros in the open first quadrant are listed by a
sequence `z₀, z₁, …` without repetitions and with nondecreasing moduli, and the zeros of `erf` are
exactly `0` and the points `±zₙ`, `±conj zₙ`. -/
theorem exists_erf_zero_enumeration :
    ∃ z : ℕ → ℂ, Function.Injective z ∧ Monotone (fun n ↦ ‖z n‖) ∧
      Set.range z = {ζ : ℂ | erf ζ = 0 ∧ 0 < ζ.re ∧ 0 < ζ.im} ∧
      ∀ ζ : ℂ, erf ζ = 0 ↔
        ζ = 0 ∨ ∃ n, ζ = z n ∨ ζ = -z n ∨ ζ = conj (z n) ∨ ζ = -conj (z n) := by
  have han := analyticOnNhd_univ_iff_differentiable.2 differentiable_erf
  obtain ⟨z, hinj, hmono, hr⟩ := han.exists_injective_monotone_norm_range_eq
    (x := 1) (by simpa using (erf_ofReal_eq_zero_iff (x := 1)).not.2 one_ne_zero)
    (fun _ ↦ And.left) infinite_erf_zeros_firstQuadrant
  refine ⟨z, hinj, hmono, hr, fun ζ ↦ ?_⟩
  rw [erf_eq_zero_iff, ← Set.exists_range_iff (p := fun w ↦ ζ = w ∨ ζ = -w ∨ ζ = conj w ∨
    ζ = -conj w), hr]
  simp only [Set.mem_ofPred_eq]

/-! ### The zeros of `erfc` and of the Faddeeva function -/

/-- `erfc` has no zeros in the closed right half-plane. -/
theorem erfc_ne_zero_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) : erfc z ≠ 0 := by
  intro h
  have hw := faddeeva_re_pos (z := I * z) (by simpa using hz)
  simp [faddeeva_I_mul, h] at hw

/-- `erfc` has no zeros in the closed sector `|Im z| ≤ −Re z` about the negative real axis. -/
theorem erfc_ne_zero_of_abs_im_le_neg_re {z : ℂ} (hz : |z.im| ≤ -z.re) : erfc z ≠ 0 := by
  intro h
  have h1 := norm_erfc_le_one (z := -z) (by simpa using hz)
  rw [erfc_neg, h, sub_zero, norm_ofNat] at h1
  norm_num at h1

/-- Every zero of `erfc` lies in one of the open sectors `π/2 < ±ph z < 3π/4`. -/
theorem abs_arg_mem_Ioo_of_erfc_eq_zero {z : ℂ} (hz : erfc z = 0) :
    |arg z| ∈ Set.Ioo (π / 2) (3 * π / 4) := by
  have hre : z.re < 0 := not_le.1 fun h ↦ erfc_ne_zero_of_re_nonneg h hz
  have him : -z.re < |z.im| := not_le.1 fun h ↦ erfc_ne_zero_of_abs_im_le_neg_re h hz
  refine ⟨not_le.1 fun h ↦ hre.not_ge (abs_arg_le_pi_div_two_iff.1 h), not_le.1 fun h ↦ ?_⟩
  -- `|ph z| ≥ 3π/4` would give `Re z = ‖z‖ cos (ph z) ≤ −‖z‖/√2`, that is `|Im z| ≤ −Re z`
  have hcos : Real.cos |arg z| ≤ -(√2 / 2) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (abs_arg_le_pi z)
      (by linarith)
  rw [Real.cos_abs] at hcos
  have hcos2 : 1 / 2 ≤ Real.cos (arg z) ^ 2 := by
    have h2 := pow_le_pow_left₀ (by positivity) (le_neg_of_le_neg hcos) 2
    rw [neg_sq, div_pow, Real.sq_sqrt zero_le_two] at h2
    linarith
  have hsq : ‖z‖ ^ 2 ≤ 2 * z.re ^ 2 := by
    rw [← norm_mul_cos_arg z, mul_pow]
    nlinarith [sq_nonneg ‖z‖]
  rw [Complex.sq_norm, normSq_apply] at hsq
  exact him.not_ge (abs_le_of_sq_le_sq (by nlinarith) (by linarith))

/-- The zeros of `erfc` are its zeros in the open sector `π/2 < ph z < 3π/4` and their complex
conjugates. -/
theorem erfc_eq_zero_iff {ζ : ℂ} :
    erfc ζ = 0 ↔ ∃ z, (erfc z = 0 ∧ π / 2 < arg z ∧ arg z < 3 * π / 4) ∧
      (ζ = z ∨ ζ = conj z) := by
  constructor
  · intro hζ
    have h := abs_arg_mem_Ioo_of_erfc_eq_zero hζ
    rcases le_total 0 (arg ζ) with h0 | h0
    · rw [abs_of_nonneg h0] at h
      exact ⟨ζ, ⟨hζ, h⟩, Or.inl rfl⟩
    · rw [abs_of_nonpos h0] at h
      have hπ : arg ζ ≠ π := by linarith [Real.pi_pos]
      refine ⟨conj ζ, ⟨by rw [erfc_conj, hζ, map_zero], ?_⟩, by simp⟩
      rwa [arg_conj, ite_eq_right hπ]
  · rintro ⟨z, ⟨hz, -⟩, rfl | rfl⟩ <;> simp [erfc_conj, hz]

/-- `erfc` has infinitely many zeros in the open sector `π/2 < ph z < 3π/4`. -/
theorem infinite_erfc_zeros_sector :
    {z : ℂ | erfc z = 0 ∧ π / 2 < arg z ∧ arg z < 3 * π / 4}.Infinite := fun hS ↦ by
  refine infinite_setOf_erfc_eq 0 ((hS.union (hS.image conj)).subset fun ζ hζ ↦ ?_)
  obtain ⟨z, hz, rfl | rfl⟩ := erfc_eq_zero_iff.1 hζ
  exacts [Or.inl hz, Or.inr ⟨z, hz, rfl⟩]

/-- `w(ζ) = 0` if and only if `erfc(−iζ) = 0`. -/
theorem _root_.TauCeti.faddeeva_eq_zero_iff {ζ : ℂ} : faddeeva ζ = 0 ↔ erfc (-I * ζ) = 0 := by
  rw [faddeeva_def, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]

/-- **The zeros of `erfc` and `w`** (DLMF §7.13(ii)). The zeros of `erfc` in the open sector
`π/2 < ph z < 3π/4` are listed by a sequence `z₀, z₁, …` without repetitions and with nondecreasing
moduli. The zeros of `erfc` are exactly the points `zₙ`, `conj zₙ`, and those of the Faddeeva
function `w` are exactly the points `i zₙ`, `i conj zₙ`. -/
theorem exists_erfc_zero_enumeration :
    ∃ z : ℕ → ℂ, Function.Injective z ∧ Monotone (fun n ↦ ‖z n‖) ∧
      Set.range z = {ζ : ℂ | erfc ζ = 0 ∧ π / 2 < arg ζ ∧ arg ζ < 3 * π / 4} ∧
      (∀ ζ : ℂ, erfc ζ = 0 ↔ ∃ n, ζ = z n ∨ ζ = conj (z n)) ∧
      ∀ ζ : ℂ, faddeeva ζ = 0 ↔ ∃ n, ζ = I * z n ∨ ζ = I * conj (z n) := by
  have han := analyticOnNhd_univ_iff_differentiable.2 differentiable_erfc
  obtain ⟨z, hinj, hmono, hr⟩ := han.exists_injective_monotone_norm_range_eq
    (x := 0) (by simp) (fun _ ↦ And.left) infinite_erfc_zeros_sector
  have herfc (ζ : ℂ) : erfc ζ = 0 ↔ ∃ n, ζ = z n ∨ ζ = conj (z n) := by
    rw [erfc_eq_zero_iff, ← Set.exists_range_iff (p := fun w ↦ ζ = w ∨ ζ = conj w), hr]
    simp only [Set.mem_ofPred_eq]
  refine ⟨z, hinj, hmono, hr, herfc, fun ζ ↦ ?_⟩
  have hI (v : ℂ) : -I * ζ = v ↔ ζ = I * v := by
    constructor <;> rintro rfl <;> simp [← mul_assoc]
  simp only [faddeeva_eq_zero_iff, herfc, hI]

end Complex

end TauCeti
