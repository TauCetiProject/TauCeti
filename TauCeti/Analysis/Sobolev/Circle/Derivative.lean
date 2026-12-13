/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Fourier.Monomial

/-!
# The derivative on the circle Sobolev spaces

Differentiating the Fourier monomial `e^{2πinx/T}` on the circle `AddCircle T` multiplies it by
`2πin/T`. On the Fourier-coefficient Sobolev spaces `H^s` of
`TauCeti/Analysis/Sobolev/Circle/Basic.lean`, differentiation is therefore the operator that
multiplies the `n`-th coefficient by `2πin/T`. Since `|n| (1 + |n|) ^ s ≤ (1 + |n|) ^ (s + 1)`, it
is a bounded operator `H^t → H^s` as soon as `s + 1 ≤ t`: differentiation costs exactly one order
of regularity, for every real order, including fractional and negative orders.

For `s > 1/2` the elements of `H^s` are continuous functions. If moreover `s + 1 ≤ t`, then the
continuous representative of `a ∈ H^t` is differentiable in the classical sense, and its derivative
is the continuous representative of the element of `H^s` given by this operator. The loss of one
order is what governs the differentiability of reparametrizations of boundary maps (see
`TauCeti/Analysis/Sobolev/Circle/Rotation.lean`).

## Main definitions

* `TauCeti.CircleSobolev.derivative T h`: for `h : s + 1 ≤ t`, the bounded operator
  `H^t → H^s` multiplying the `n`-th Fourier coefficient by `2πin/T`.

## Main statements

* `TauCeti.CircleSobolev.norm_derivative_le`: `‖derivative T h a‖ ≤ 2π/T ‖a‖`.
* `TauCeti.CircleSobolev.norm_sq_le_of_derivative`: conversely, the `H^(s + 1)` norm is
  controlled by the `H^s` norms of a function and of its derivative.
* `TauCeti.CircleSobolev.derivative_eq_zero_iff`: the kernel of the derivative consists of the
  constant functions.
* `TauCeti.CircleSobolev.exists_inclusion_eq_and_derivative_eq_of_le`: for `s ≤ t + 1`, an
  element of `H^s` whose formal derivative lies in `H^t` lies in `H^(t + 1)`.
* `TauCeti.CircleSobolev.bijective_derivative_add_inclusion`: `ζ ↦ ζ' + ζ` is a bijection
  `H^(s + 1) → H^s`, since it multiplies the `n`-th Fourier coefficient by the nonvanishing factor
  `1 + 2πin/T`; `TauCeti.CircleSobolev.derivativeAddInclusionEquiv` is the resulting continuous
  linear equivalence, whose inverse divides the coefficients by that factor
  (`TauCeti.CircleSobolev.coeff_derivativeAddInclusionEquiv_symm`). More generally
  `ζ ↦ ζ' + c ζ` is a bijection for every `c` with `Re c ≠ 0`
  (`TauCeti.CircleSobolev.bijective_derivative_add_smul_inclusion`).
* `TauCeti.CircleSobolev.hasDerivAt_toContinuousMap`: for `s > 1/2`, the continuous representative
  of `a ∈ H^t` is differentiable, with derivative the continuous representative of
  `derivative T h a`.
* `TauCeti.CircleSobolev.inner_derivative_inclusion`: integration by parts, `⟪a', b⟫ = -⟪a, b'⟫`
  in `H^s`.

## References

* M. E. Taylor, *Partial Differential Equations I*, Chapter 3 (Sobolev spaces on the torus via
  Fourier series).
-/

public section

noncomputable section

open Complex Filter Topology Real

namespace TauCeti

namespace CircleSobolev

variable {s t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (T : ℝ) [hT : Fact (0 < T)]

/-- The derivative factor costs one order of regularity: for `s + 1 ≤ t`,
`(1 + |n|) ^ s |2πin/T| ≤ 2π/T (1 + |n|) ^ t`. -/
private theorem weight_mul_norm_derivFactor_le (h : s + 1 ≤ t) (n : ℤ) :
    weight s n * ‖(2 * π * I * n / T : ℂ)‖ ≤ 2 * π / T * weight t n := by
  have hw : weight s n * |(n : ℝ)| ≤ weight t n := by
    calc weight s n * |(n : ℝ)| ≤ weight s n * (1 + |(n : ℝ)|) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (weight_nonneg s n)
      _ = weight (s + 1) n := (weight_add_one s n).symm
      _ ≤ weight t n := weight_le_weight h n
  have hc : 0 ≤ 2 * π / T := div_nonneg (by positivity) hT.out.le
  rw [norm_two_pi_I_mul_intCast_div hT.out]
  calc weight s n * (2 * π / T * |(n : ℝ)|) = 2 * π / T * (weight s n * |(n : ℝ)|) := by ring
    _ ≤ 2 * π / T * weight t n := mul_le_mul_of_nonneg_left hw hc

/-- For `s + 1 ≤ t`, the derivative `H^t → H^s` on the circle `AddCircle T`: it multiplies the
`n`-th Fourier coefficient by `2πin/T`, the factor by which differentiation multiplies the
monomial `e^{2πinx/T}`. -/
def derivative (h : s + 1 ≤ t) : CircleSobolev t E →L[ℂ] CircleSobolev s E :=
  fourierMultiplierOfBound (fun n ↦ (2 * π * I * n / T : ℂ)) (weight_mul_norm_derivFactor_le T h)

@[simp]
theorem coeff_derivative (h : s + 1 ≤ t) (a : CircleSobolev t E) (n : ℤ) :
    (derivative T h a).coeff n = (2 * π * I * n / T : ℂ) • a.coeff n :=
  coeff_fourierMultiplierOfBound _ a n

/-- Differentiation costs one order of regularity: `‖derivative T h a‖ ≤ 2π/T ‖a‖`. -/
theorem norm_derivative_le (h : s + 1 ≤ t) (a : CircleSobolev t E) :
    ‖derivative T h a‖ ≤ 2 * π / T * ‖a‖ :=
  norm_fourierMultiplierOfBound_le _ a

theorem opNorm_derivative_le (h : s + 1 ≤ t) :
    ‖(derivative T h : CircleSobolev t E →L[ℂ] CircleSobolev s E)‖ ≤ 2 * π / T :=
  ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (by positivity) hT.out.le)
    (norm_derivative_le T h)

/-- Conversely, for `t = s + 1` the norm of `H^t` is controlled by the `H^s` norms of a function
and of its derivative: `‖a‖² ≤ 2 ‖a‖²_{H^s} + 2 (T/2π)² ‖a'‖²_{H^s}`. -/
theorem norm_sq_le_of_derivative (h : s + 1 = t) (a : CircleSobolev t E) :
    ‖a‖ ^ 2 ≤ 2 * ‖inclusion (show s ≤ t by linarith) a‖ ^ 2 +
      2 * (T / (2 * π)) ^ 2 * ‖derivative T h.le a‖ ^ 2 := by
  subst h
  refine hasSum_le (fun n ↦ ?_) (hasSum_sq_weight_mul_norm_coeff a)
    (((hasSum_sq_weight_mul_norm_coeff (inclusion (show s ≤ s + 1 by linarith) a)).mul_left 2).add
      ((hasSum_sq_weight_mul_norm_coeff (derivative T le_rfl a)).mul_left
        (2 * (T / (2 * π)) ^ 2)))
  have hk : T / (2 * π) * (2 * π / T) = 1 := by
    field_simp [hT.out.ne']
  rw [coeff_inclusion, coeff_derivative, norm_smul, norm_two_pi_I_mul_intCast_div hT.out,
    weight_add_one]
  calc (weight s n * (1 + |(n : ℝ)|) * ‖a.coeff n‖) ^ 2
      = (weight s n * ‖a.coeff n‖) ^ 2 * (1 + |(n : ℝ)|) ^ 2 := by ring
    _ ≤ (weight s n * ‖a.coeff n‖) ^ 2 * (2 * (1 + |(n : ℝ)| ^ 2)) := by
        gcongr
        nlinarith [sq_nonneg (1 - |(n : ℝ)|)]
    _ = 2 * (weight s n * ‖a.coeff n‖) ^ 2 + 2 * (T / (2 * π)) ^ 2 *
          (weight s n * (2 * π / T * |(n : ℝ)| * ‖a.coeff n‖)) ^ 2 := by
        linear_combination (-2 * (weight s n * ‖a.coeff n‖) ^ 2 * |(n : ℝ)| ^ 2 *
          (T / (2 * π) * (2 * π / T) + 1)) * hk

@[simp]
theorem derivative_single (h : s + 1 ≤ t) (n : ℤ) (x : E) :
    derivative T h (single n x) = single n ((2 * π * I * n / T : ℂ) • x) :=
  fourierMultiplierOfBound_single _ n x

@[simp]
theorem derivative_inclusion {u : ℝ} (h : s + 1 ≤ t) (htu : t ≤ u) (a : CircleSobolev u E) :
    derivative T h (inclusion htu a) = derivative T (h.trans htu) a :=
  CircleSobolev.ext (funext fun n ↦ by simp)

@[simp]
theorem inclusion_derivative {r : ℝ} (hrs : r ≤ s) (h : s + 1 ≤ t) (a : CircleSobolev t E) :
    inclusion hrs (derivative T h a) = derivative T (by linarith) a :=
  CircleSobolev.ext (funext fun n ↦ by simp)

/-- The kernel of the derivative consists of the constant functions: `derivative T h a = 0`
exactly when every Fourier coefficient of `a` other than the zeroth one vanishes. -/
theorem derivative_eq_zero_iff (h : s + 1 ≤ t) (a : CircleSobolev t E) :
    derivative T h a = 0 ↔ a = single 0 (a.coeff 0) := by
  refine ⟨fun ha ↦ CircleSobolev.ext (funext fun n ↦ ?_), fun ha ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hc : (2 * π * I * n / T : ℂ) ≠ 0 := by
        have := hT.out.ne'
        simp [hn, Real.pi_ne_zero, I_ne_zero, this]
      have := congr_arg (fun b : CircleSobolev s E ↦ b.coeff n) ha
      simpa [hn, hc] using this
  · rw [ha, derivative_single]
    simp

/-- **Regularity from the derivative.** For `s ≤ t + 1`, an element of `H^s` whose formal
derivative lies in `H^t` lies in `H^(t + 1)`: if `2πin/T • a.coeff n` is the coefficient sequence
of some `b ∈ H^t`, then `a` comes from an element of `H^(t + 1)` whose derivative is `b`. -/
theorem exists_inclusion_eq_and_derivative_eq_of_le (hst : s ≤ t + 1) (a : CircleSobolev s E)
    (b : CircleSobolev t E) (hb : ∀ n, b.coeff n = (2 * π * I * n / T : ℂ) • a.coeff n) :
    ∃ c : CircleSobolev (t + 1) E, inclusion hst c = a ∧ derivative T le_rfl c = b := by
  have hc : 0 < 2 * π / T := div_pos (by positivity) hT.out
  -- Away from the constant mode `1 + |n| ≤ 2 |n|`, so `(1 + |n|) ^ (t + 1) ‖a_n‖` is at most
  -- `2 (T / 2π)` times `(1 + |n|) ^ t ‖b_n‖`.
  have hle (n : ℤ) : weight (t + 1) n * ‖a.coeff n‖ ≤
      2 * (2 * π / T)⁻¹ * (weight t n * ‖b.coeff n‖) + if n = 0 then ‖a.coeff 0‖ else 0 := by
    have h0 : 0 ≤ 2 * (2 * π / T)⁻¹ * (weight t n * ‖b.coeff n‖) :=
      mul_nonneg (by positivity) (mul_nonneg (weight_nonneg t n) (norm_nonneg _))
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using h0
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
      exact Int.one_le_abs hn
    simp only [hn, ↓reduceIte, add_zero]
    rw [hb, norm_smul, norm_two_pi_I_mul_intCast_div hT.out, weight_add_one]
    have hw := mul_nonneg (weight_nonneg t n) (norm_nonneg (a.coeff n))
    calc weight t n * (1 + |(n : ℝ)|) * ‖a.coeff n‖
        ≤ weight t n * (2 * |(n : ℝ)|) * ‖a.coeff n‖ := by nlinarith
      _ = 2 * (2 * π / T)⁻¹ * (weight t n * (2 * π / T * |(n : ℝ)| * ‖a.coeff n‖)) := by
        field_simp [hT.out.ne']
  have hfin : Summable fun n : ℤ ↦ (if n = 0 then ‖a.coeff 0‖ else 0) ^ 2 :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp_all
  have hsum : Summable fun n ↦ (weight (t + 1) n * ‖a.coeff n‖) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
      (((hasSum_sq_weight_mul_norm_coeff b).summable.mul_left (2 * (2 * (2 * π / T)⁻¹) ^ 2)).add
        (hfin.mul_left 2))
    have h0 : 0 ≤ weight (t + 1) n * ‖a.coeff n‖ :=
      mul_nonneg (weight_nonneg _ n) (norm_nonneg _)
    nlinarith [hle n, sq_nonneg (2 * (2 * π / T)⁻¹ * (weight t n * ‖b.coeff n‖) -
      if n = 0 then ‖a.coeff 0‖ else 0)]
  refine ⟨⟨a.coeff, (memℓp_weight_smul_iff _).2 hsum⟩, CircleSobolev.ext (by simp),
    CircleSobolev.ext (funext fun n ↦ ?_)⟩
  rw [coeff_derivative, hb]

/-- The case `t = s` of `exists_inclusion_eq_and_derivative_eq_of_le`: an element of `H^s` whose
formal derivative lies in `H^s` lies in `H^(s + 1)`. If the sequence `2πin/T • a.coeff n` is the
coefficient sequence of some `b ∈ H^s`, then `a` comes from an element of `H^(s + 1)` whose
derivative is `b`. -/
theorem exists_inclusion_eq_and_derivative_eq (a b : CircleSobolev s E)
    (hb : ∀ n, b.coeff n = (2 * π * I * n / T : ℂ) • a.coeff n) :
    ∃ c : CircleSobolev (s + 1) E, inclusion (by linarith) c = a ∧ derivative T le_rfl c = b :=
  exists_inclusion_eq_and_derivative_eq_of_le T (by linarith) a b hb

omit hT in
/-- The Fourier multiplier `1 + 2πin/T` of `ζ ↦ ζ' + ζ` does not vanish: its real part is `1`. -/
private theorem one_add_derivFactor_ne_zero (n : ℤ) : (1 + 2 * π * I * n / T : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [Complex.div_re] at this

omit hT in
/-- The Fourier multiplier `c + 2πin/T` of `ζ ↦ ζ' + c ζ` has modulus at least `|Re c|`. -/
private theorem abs_re_le_norm_add_derivFactor (c : ℂ) (n : ℤ) :
    |c.re| ≤ ‖(c + 2 * π * I * n / T : ℂ)‖ := by
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  simp [Complex.div_re]

/-- **`ζ ↦ ζ' + c ζ` is a bijection `H^(s + 1) → H^s` when `Re c ≠ 0`.** It multiplies the `n`-th
Fourier coefficient by `c + 2πin/T`, whose real part `Re c` does not vanish. -/
theorem bijective_derivative_add_smul_inclusion (h : s + 1 = t) {c : ℂ} (hc : c.re ≠ 0) :
    Function.Bijective
      (derivative T h.le + c • inclusion (by linarith) :
        CircleSobolev t E →L[ℂ] CircleSobolev s E) := by
  subst h
  have hne (n : ℤ) : (c + 2 * π * I * n / T : ℂ) ≠ 0 :=
    norm_pos_iff.1 ((abs_pos.2 hc).trans_le (abs_re_le_norm_add_derivFactor T c n))
  refine ⟨fun a b hab ↦ CircleSobolev.ext (funext fun n ↦ ?_), fun b ↦ ?_⟩
  · have hn := congrArg (fun d : CircleSobolev s E ↦ d.coeff n) hab
    simp only [add_apply, coeff_add, Pi.add_apply, coeff_derivative, smul_apply, coeff_smul,
      Pi.smul_apply, coeff_inclusion] at hn
    refine smul_right_injective E (hne n) ?_
    simp only [add_smul]
    rw [add_comm (c • a.coeff n), hn, add_comm]
  · -- Divide the coefficients of `b` by `c + 2πin/T`, then recover one order of regularity.
    set c' : ℤ → ℂ := fun n ↦ (c + 2 * π * I * n / T : ℂ)⁻¹
    have hc' (n : ℤ) : ‖c' n‖ ≤ |c.re|⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ (abs_pos.2 hc) (abs_re_le_norm_add_derivFactor T c n)
    let a : CircleSobolev s E := ⟨fun n ↦ c' n • b.coeff n,
      memℓp_of_forall_le (C := |c.re|⁻¹) fun n ↦ by
        rw [norm_smul, mul_left_comm]
        exact mul_le_mul_of_nonneg_right (hc' n) (mul_nonneg (weight_nonneg s n) (norm_nonneg _))⟩
    obtain ⟨d, hda, hdb⟩ := exists_inclusion_eq_and_derivative_eq T a (b - c • a) fun n ↦ by
      simp only [coeff_sub, Pi.sub_apply, coeff_smul, Pi.smul_apply, a, c', smul_smul]
      have key : (1 : ℂ) - c * (c + 2 * π * I * n / T)⁻¹ =
          2 * π * I * n / T * (c + 2 * π * I * n / T)⁻¹ := by
        field_simp [hne n]
        ring
      rw [← key, sub_smul, one_smul]
    refine ⟨d, ?_⟩
    rw [add_apply, smul_apply, hdb, hda, sub_add_cancel]

/-- **`ζ ↦ ζ' + ζ` is a bijection `H^(s + 1) → H^s`.** It multiplies the `n`-th Fourier
coefficient by `1 + 2πin/T`, which never vanishes. -/
theorem bijective_derivative_add_inclusion (h : s + 1 = t) :
    Function.Bijective
      (derivative T h.le + inclusion (by linarith) :
        CircleSobolev t E →L[ℂ] CircleSobolev s E) := by
  simpa only [one_smul] using
    bijective_derivative_add_smul_inclusion (E := E) T h (c := 1) (by simp)

/-- `ζ ↦ ζ' + ζ`, as a continuous linear equivalence `H^(s + 1) ≃ H^s`. -/
def derivativeAddInclusionEquiv [CompleteSpace E] (h : s + 1 = t) :
    CircleSobolev t E ≃L[ℂ] CircleSobolev s E :=
  ContinuousLinearEquiv.ofBijective (derivative T h.le + inclusion (by linarith))
    (LinearMap.ker_eq_bot.2 (bijective_derivative_add_inclusion T h).injective)
    (LinearMap.range_eq_top.2 (bijective_derivative_add_inclusion T h).surjective)

@[simp]
theorem coe_derivativeAddInclusionEquiv [CompleteSpace E] (h : s + 1 = t) :
    (derivativeAddInclusionEquiv (E := E) T h : CircleSobolev t E →L[ℂ] CircleSobolev s E) =
      derivative T h.le + inclusion (by linarith) :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

@[simp]
theorem derivativeAddInclusionEquiv_apply [CompleteSpace E] (h : s + 1 = t)
    (a : CircleSobolev t E) :
    derivativeAddInclusionEquiv T h a = derivative T h.le a + inclusion (by linarith) a :=
  (rfl)

/-- The inverse of `ζ ↦ ζ' + ζ` divides the `n`-th Fourier coefficient by `1 + 2πin/T`. -/
@[simp]
theorem coeff_derivativeAddInclusionEquiv_symm [CompleteSpace E] (h : s + 1 = t)
    (b : CircleSobolev s E) (n : ℤ) :
    ((derivativeAddInclusionEquiv T h).symm b).coeff n =
      (1 + 2 * π * I * n / T : ℂ)⁻¹ • b.coeff n := by
  have hb := congrArg (fun c : CircleSobolev s E ↦ c.coeff n)
    ((derivativeAddInclusionEquiv T h).apply_symm_apply b)
  simp only [derivativeAddInclusionEquiv_apply, coeff_add, Pi.add_apply, coeff_derivative,
    coeff_inclusion] at hb
  rw [eq_inv_smul_iff₀ (one_add_derivFactor_ne_zero T n), ← hb, add_smul, one_smul, add_comm]

/-- For `s > 1/2` and `s + 1 ≤ t`, the continuous representative `x ↦ a(x)` of `a ∈ H^t` is
differentiable as a function of `x : ℝ`, and its derivative is the continuous representative of
`derivative T h a`. -/
theorem hasDerivAt_toContinuousMap [CompleteSpace E] (hs : 1 / 2 < s) (h : s + 1 ≤ t)
    (a : CircleSobolev t E) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ toContinuousMap T (by linarith) a y)
      (toContinuousMap T hs (derivative T h a) x) x := by
  have ht : 1 / 2 < t := by linarith
  simp_rw [toContinuousMap_apply]
  have hder (n : ℤ) (y : ℝ) : HasDerivAt (fun z : ℝ ↦ AddCircle.fourier n (z : AddCircle T) •
      a.coeff n)
      ((2 * π * I * n / T * AddCircle.fourier n (y : AddCircle T)) • a.coeff n) y :=
    (AddCircle.hasDerivAt_fourier T n y).smul_const (a.coeff n)
  have hbound (n : ℤ) (y : ℝ) :
      ‖(2 * π * I * n / T * AddCircle.fourier n (y : AddCircle T)) • a.coeff n‖ ≤
        ‖(derivative T h a).coeff n‖ := by
    rw [coeff_derivative, mul_comm, ← smul_smul, norm_smul, AddCircle.fourier_apply,
        Circle.norm_coe,
      one_mul]
  convert hasDerivAt_tsum (y₀ := 0) (summable_norm_coeff hs (derivative T h a)) hder hbound
    ((summable_norm_coeff ht a).of_norm_bounded fun n ↦ by
      rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]) x using 1
  exact tsum_congr fun n ↦ by rw [coeff_derivative, smul_smul, mul_comm]

/-- **Integration by parts on the circle.** The derivative is skew-adjoint for the inner product
of `H^s`: `⟪a', b⟫ = -⟪a, b'⟫` for `a, b ∈ H^t` with `s + 1 ≤ t`, both regarded in `H^s`. On the
Fourier side, the factor `2πin/T` of the derivative is purely imaginary. -/
theorem inner_derivative_inclusion {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (h : s + 1 ≤ t) (a b : CircleSobolev t F) :
    inner ℂ (derivative T h a) (inclusion (by linarith) b) =
      -inner ℂ (inclusion (by linarith) a) (derivative T h b) := by
  rw [inner_eq_tsum, inner_eq_tsum, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  simp only [coeff_derivative, coeff_inclusion, inner_smul_left, inner_smul_right, map_div₀,
    map_mul, map_ofNat, conj_ofReal, conj_I, map_intCast]
  ring

end CircleSobolev

end TauCeti
