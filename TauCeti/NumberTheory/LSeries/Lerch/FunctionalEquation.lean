/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds
public import TauCeti.NumberTheory.LSeries.Lerch.Series
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Functional equations of the Lerch zeta function for real parameters

For real `a` and `c`, the even and odd *Lerch theta kernels*
`lerchEvenKernel a c x = ∑_{n ∈ ℤ} e^{2πina} e^{-π(n+c)²x}` and
`lerchOddKernel a c x = ∑_{n ∈ ℤ} e^{2πina} (n + c) e^{-π(n+c)²x}` are the two Gaussian lattice
sums whose Mellin transforms (at `s / 2` and `(s + 1) / 2`) are, by definition, the completed
Lerch zeta functions `Λ₊(s, a, c)` and `Λ₋(s, a, c)`. For `0 < c < 1` and `1 < re s` they equal
`Λ₊(s, a, c) = π^{-s/2} Γ(s/2) (L(s, a, c) + e^{-2πia} L(s, 1 - a, 1 - c))` and
`Λ₋(s, a, c) = π^{-(s+1)/2} Γ((s+1)/2) (L(s, a, c) - e^{-2πia} L(s, 1 - a, 1 - c))`,
where `L(s, a, c) = TauCeti.lerchZeta s a c = ∑_{n ≥ 0} e^{2πina} (n + c)^{-s}`; elsewhere `Λ±` is
the Mellin integral, not this combination of `lerchZeta` series.

Writing the kernels as Jacobi theta functions at `z = a + c i x`, `τ = i x`, Mathlib's
`jacobiTheta₂_functional_equation` and `jacobiTheta₂'_functional_equation` give the twisted
Poisson summation formulas `lerchEvenKernel_functional_equation` and
`lerchOddKernel_functional_equation`: under `x ↦ 1 / x` each kernel becomes its dual kernel at
`(c, -a)`, with root numbers `e^{-2πiac}` and `-i e^{-2πiac}`. The kernels decay exponentially at
infinity (the odd kernel always, the even kernel when `c` is not an integer), so with their duals
they form strong FE-pairs in the sense of Mathlib's `WeakFEPair`. This yields:

* the completed functions `completedLerchZetaEven s a c` and `completedLerchZetaOdd s a c`, defined
  as Mellin transforms of the kernels; they are entire (`differentiable_completedLerchZetaEven`,
  for `a, c ∉ ℤ`, and `differentiable_completedLerchZetaOdd`), with no removable Gamma poles to
  fill;
* the periodicity, parity, `c`-shift and reflection laws of the completed functions in `a` and
  `c`, lifted from the corresponding laws of the kernels;
* the functional equations, for all real `a` and `c`,
  `completedLerchZetaEven_functional_equation`, `Λ₊(s, a, c) = e^{-2πiac} Λ₊(1 - s, 1 - c, a)`,
  and `completedLerchZetaOdd_functional_equation`,
  `Λ₋(s, a, c) = i e^{-2πiac} Λ₋(1 - s, 1 - c, a)`, together with the dual-kernel forms
  `completedLerchZetaEven_one_sub` and `completedLerchZetaOdd_one_sub`; these follow from the
  kernel functional equations by substituting `x ↦ 1 / x` in the Mellin integral. The even
  equations are the classical ones for every `s` when `a, c ∉ ℤ`, but not when `a` or `c` is an
  integer; see below;
* the identification with Dirichlet series for `1 < re s`: over `ℤ`
  (`hasSum_int_completedLerchZetaEven`, when `c` is not an integer, and
  `hasSum_int_completedLerchZetaOdd`, for all real `c`) and, for `0 < c < 1`, with `lerchZeta`
  (`completedLerchZetaEven_eq_Gammaℝ_mul`, `completedLerchZetaOdd_eq_Gammaℝ_mul`).

For integral `a` or `c`, `completedLerchZetaEven` is not the meromorphic continuation in `s` that
Lagarias and Li attach to these parameters (Definition 5.1 and Theorem 2.2, with possible poles at
`s = 0` and `s = 1`). It is still the bare Mellin integral, whose value is `0` by convention where
it diverges: for `a ∈ ℤ` it is `0` when `re s ≤ 1`, for `c ∈ ℤ` it is `0` when `0 ≤ re s`, and when
both are integers it is `0` for every `s`. Where the integral converges it agrees with the
continuation: if exactly one of `a` and `c` is an integer, this is for `re s > 1` (`a ∈ ℤ`) or
`re s < 0` (`c ∈ ℤ`), and there `completedLerchZetaEven_functional_equation` is the classical one.
Elsewhere it remains true but only says `0 = 0`. The dual-kernel form
`completedLerchZetaEven_one_sub` has `1 - s` on its left-hand side, so for it `s` is replaced by
`1 - s` in these half-planes. For example, in `completedLerchZetaEven_functional_equation` at
`a = 0`, `c = 1 / 2`, `s = -1` both sides are `0`,
while the continuation takes the value `-π / 6`. For `a = 0` the continuation is
`2 * HurwitzZeta.completedHurwitzZetaEven c s`. The odd functions need no such exception.

These are the real-parameter Lerch functional equations; continuing them to complex `a` and `c`
on the polycylinder `0 < re a, re c < 1` uses the principal Lerch branch.

The construction follows Mathlib's even and odd Hurwitz zeta functions
(`HurwitzZeta.hurwitzEvenFEPair`, `HurwitzZeta.hurwitzOddFEPair` in
`Mathlib.NumberTheory.LSeries.HurwitzZetaEven` and `Mathlib.NumberTheory.LSeries.HurwitzZetaOdd`),
which are the cases `a = 0` and `c = 0` of these kernels. Unlike `completedLerchZetaEven`, Mathlib's
even functions allow for the constant terms of the kernels at integral parameters, and so are the
meromorphic continuations there too.

## References

* M. Lerch, *Note sur la fonction `𝔎(w, x, s) = ∑ e^{2kπix} / (w + k)^s`*, Acta Math. 11 (1887),
  19–24.
* J. C. Lagarias and W.-C. W. Li, *The Lerch zeta function I. Zeta integrals*, Forum Math. 24
  (2012), 1–48, Theorem 2.1 and §3 for `0 < a, c < 1`; Theorem 2.2 and §5 for all real `a, c`.
-/

public section

open Complex Filter Asymptotics Real Set
open scoped Topology

namespace TauCeti

/-- The even Lerch theta kernel `∑_{n ∈ ℤ} e^{2πina} e^{-π(n+c)²x}`, for real phase `a`, shift
`c` and `0 < x` (for `x ≤ 0` the series diverges and the value is the junk value of `tsum`). Its
Mellin transform at `s / 2` is `completedLerchZetaEven s a c`. -/
noncomputable def lerchEvenKernel (a c x : ℝ) : ℂ :=
  ∑' n : ℤ, cexp (2 * π * I * n * a) * rexp (-π * (n + c) ^ 2 * x)

/-- The odd Lerch theta kernel `∑_{n ∈ ℤ} e^{2πina} (n + c) e^{-π(n+c)²x}`, for real phase `a`,
shift `c` and `0 < x` (for `x ≤ 0` the series diverges and the value is the junk value of
`tsum`). Its Mellin transform at `(s + 1) / 2` is `completedLerchZetaOdd s a c`. -/
noncomputable def lerchOddKernel (a c x : ℝ) : ℂ :=
  ∑' n : ℤ, cexp (2 * π * I * n * a) * (n + c) * rexp (-π * (n + c) ^ 2 * x)

/-- The defining series of `lerchEvenKernel`. -/
theorem lerchEvenKernel_def (a c x : ℝ) : lerchEvenKernel a c x =
    ∑' n : ℤ, cexp (2 * π * I * n * a) * rexp (-π * (n + c) ^ 2 * x) := (rfl)

/-- The defining series of `lerchOddKernel`. -/
theorem lerchOddKernel_def (a c x : ℝ) : lerchOddKernel a c x =
    ∑' n : ℤ, cexp (2 * π * I * n * a) * (n + c) * rexp (-π * (n + c) ^ 2 * x) := (rfl)

/-! ### Jacobi theta form of the kernels -/

/-- Each term of the Lerch theta kernels is a Jacobi theta term at `z = a + c i x`, `τ = i x`. -/
private theorem lerchTerm_eq_jacobiTheta₂_term (a c x : ℝ) (n : ℤ) :
    cexp (2 * π * I * n * a) * rexp (-π * (n + c) ^ 2 * x) =
      cexp (-π * c ^ 2 * x) * jacobiTheta₂_term n (a + c * I * x) (I * x) := by
  rw [jacobiTheta₂_term, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination -(2 * π * n * c * x + π * n ^ 2 * x) * I_sq

private theorem hasSum_lerchEvenKernel_jacobiTheta₂ (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ ↦ cexp (2 * π * I * n * a) * rexp (-π * (n + c) ^ 2 * x))
      (cexp (-π * c ^ 2 * x) * jacobiTheta₂ (a + c * I * x) (I * x)) :=
  ((hasSum_jacobiTheta₂_term (a + c * I * x) (by simpa using hx)).mul_left
    (cexp (-π * c ^ 2 * x))).congr_fun fun n ↦ lerchTerm_eq_jacobiTheta₂_term a c x n

private theorem hasSum_lerchOddKernel_jacobiTheta₂ (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ ↦ cexp (2 * π * I * n * a) * (n + c) * rexp (-π * (n + c) ^ 2 * x))
      (cexp (-π * c ^ 2 * x) * (jacobiTheta₂' (a + c * I * x) (I * x) / (2 * π * I) +
        c * jacobiTheta₂ (a + c * I * x) (I * x))) := by
  have h1 := hasSum_jacobiTheta₂_term (a + c * I * x) (τ := I * x) (by simpa using hx)
  have h2 := hasSum_jacobiTheta₂'_term (a + c * I * x) (τ := I * x) (by simpa using hx)
  refine (((h2.div_const (2 * π * I)).add (h1.mul_left (c : ℂ))).mul_left
    (cexp (-π * c ^ 2 * x))).congr_fun fun n ↦ ?_
  have h := lerchTerm_eq_jacobiTheta₂_term a c x n
  have h' (T : ℂ) : 2 * π * I * n * T / (2 * π * I) = n * T := by
    field_simp
  rw [jacobiTheta₂'_term, h']
  linear_combination (n + c : ℂ) * h

/-- The defining series of `lerchEvenKernel` converges for `0 < x`. -/
theorem hasSum_lerchEvenKernel (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ ↦ cexp (2 * π * I * n * a) * rexp (-π * (n + c) ^ 2 * x))
      (lerchEvenKernel a c x) :=
  (hasSum_lerchEvenKernel_jacobiTheta₂ a c hx).summable.hasSum

/-- The defining series of `lerchOddKernel` converges for `0 < x`. -/
theorem hasSum_lerchOddKernel (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ ↦ cexp (2 * π * I * n * a) * (n + c) * rexp (-π * (n + c) ^ 2 * x))
      (lerchOddKernel a c x) :=
  (hasSum_lerchOddKernel_jacobiTheta₂ a c hx).summable.hasSum

/-- For `x ≤ 0` the defining series of `lerchEvenKernel` diverges (its terms have norm at least
`1`), so the kernel takes the junk value `0`. -/
theorem lerchEvenKernel_undef (a c : ℝ) {x : ℝ} (hx : x ≤ 0) : lerchEvenKernel a c x = 0 := by
  refine tsum_eq_zero_of_not_summable fun h ↦ ?_
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  obtain ⟨n, hn⟩ := (h.tendsto_cofinite_zero.norm.eventually (gt_mem_nhds h0)).exists
  have hexp : 1 ≤ rexp (-π * (n + c) ^ 2 * x) :=
    Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (by nlinarith [pi_pos]) hx)
  have h1 : ‖cexp (2 * π * I * n * a)‖ = 1 := by simp [norm_exp]
  rw [norm_mul, h1, one_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hn
  linarith

/-- For `x ≤ 0` the defining series of `lerchOddKernel` diverges (its terms have norm at least
`1` for all large `n`), so the kernel takes the junk value `0`. -/
theorem lerchOddKernel_undef (a c : ℝ) {x : ℝ} (hx : x ≤ 0) : lerchOddKernel a c x = 0 := by
  refine tsum_eq_zero_of_not_summable fun h ↦ ?_
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hev := (h.tendsto_cofinite_zero.norm.eventually (gt_mem_nhds h0)).filter_mono
    atTop_le_cofinite
  obtain ⟨n, hn, hnc⟩ := (hev.and (eventually_ge_atTop ⌈1 - c⌉)).exists
  have hc : 1 ≤ (n : ℝ) + c := by linarith [Int.ceil_le.mp hnc]
  have hexp : 1 ≤ rexp (-π * (n + c) ^ 2 * x) :=
    Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (by nlinarith [pi_pos]) hx)
  have hnorm : ‖cexp (2 * π * I * n * a) * (n + c) * rexp (-π * (n + c) ^ 2 * x)‖ =
      ((n : ℝ) + c) * rexp (-π * (n + c) ^ 2 * x) := by
    simp [-ofReal_exp, norm_exp, ← ofReal_intCast, ← ofReal_add,
      abs_of_pos (by linarith : 0 < (n : ℝ) + c)]
  rw [hnorm] at hn
  nlinarith

private theorem lerchEvenKernel_eq_jacobiTheta₂ (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    lerchEvenKernel a c x = cexp (-π * c ^ 2 * x) * jacobiTheta₂ (a + c * I * x) (I * x) :=
  (hasSum_lerchEvenKernel_jacobiTheta₂ a c hx).tsum_eq

private theorem lerchOddKernel_eq_jacobiTheta₂ (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    lerchOddKernel a c x = cexp (-π * c ^ 2 * x) *
      (jacobiTheta₂' (a + c * I * x) (I * x) / (2 * π * I) +
        c * jacobiTheta₂ (a + c * I * x) (I * x)) :=
  (hasSum_lerchOddKernel_jacobiTheta₂ a c hx).tsum_eq

/-! ### Twisted Poisson summation: the kernel functional equations -/

/-- The modular transformation `τ ↦ -1 / τ` at `τ = i / x` moves `z = a + c i / x` to
`c - a i x`, and its automorphy factor combines with the Gaussian factors of the kernels. -/
private theorem lerch_modular_data (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    (a + c * I * ↑(1 / x)) / (I * ↑(1 / x)) = c + ↑(-a) * I * x ∧
    -1 / (I * ↑(1 / x)) = I * x ∧
    1 / (-I * (I * ↑(1 / x))) ^ (1 / 2 : ℂ) = ↑(x ^ (1 / 2 : ℝ)) ∧
    cexp (-π * c ^ 2 * ↑(1 / x)) * cexp (-π * I * (a + c * I * ↑(1 / x)) ^ 2 / (I * ↑(1 / x))) =
      cexp (-2 * π * I * a * c) * cexp (-π * ↑(-a) ^ 2 * x) := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · push_cast
    field_simp
    linear_combination (a * x : ℂ) * I_sq
  · push_cast
    field_simp
    linear_combination (-1 : ℂ) * I_sq
  · have hI : -I * (I * (1 / x)) = 1 / (x : ℂ) := by
      rw [← mul_assoc]
      simp
    have hpow := ofReal_cpow (one_div_pos.mpr hx).le (1 / 2)
    rw [Real.div_rpow zero_le_one hx.le, Real.one_rpow] at hpow
    push_cast at hpow ⊢
    rw [hI, ← hpow, one_div_one_div]
  · rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    linear_combination (-c ^ 2 : ℂ) * I_sq

/-- The functional equation of the even Lerch theta kernel, an instance of twisted Poisson
summation for the Gaussian. It holds for every real `x`; for `x ≤ 0` both sides are `0`. -/
theorem lerchEvenKernel_functional_equation (a c x : ℝ) :
    lerchEvenKernel a c (1 / x) =
      cexp (-2 * π * I * a * c) * ↑(x ^ (1 / 2 : ℝ)) * lerchEvenKernel c (-a) x := by
  rcases le_or_gt x 0 with hx | hx
  · -- Both sides are junk values: the two series diverge.
    rw [lerchEvenKernel_undef a c (one_div_nonpos.mpr hx), lerchEvenKernel_undef c (-a) hx,
      mul_zero]
  obtain ⟨hz, hτ, hpow, hexp⟩ := lerch_modular_data a c hx
  rw [lerchEvenKernel_eq_jacobiTheta₂ a c (one_div_pos.mpr hx),
    lerchEvenKernel_eq_jacobiTheta₂ c (-a) hx,
    jacobiTheta₂_functional_equation (a + c * I * ↑(1 / x)) (I * ↑(1 / x)), hz, hτ, hpow]
  linear_combination ↑(x ^ (1 / 2 : ℝ)) * jacobiTheta₂ (c + ↑(-a) * I * x) (I * x) * hexp

/-- The functional equation of the odd Lerch theta kernel, an instance of twisted Poisson
summation for `x ↦ x e^{-π x²}`. It holds for every real `x`; for `x ≤ 0` both sides are `0`. -/
theorem lerchOddKernel_functional_equation (a c x : ℝ) :
    lerchOddKernel a c (1 / x) =
      -I * cexp (-2 * π * I * a * c) * ↑(x ^ (3 / 2 : ℝ)) * lerchOddKernel c (-a) x := by
  rcases le_or_gt x 0 with hx | hx
  · -- Both sides are junk values: the two series diverge.
    rw [lerchOddKernel_undef a c (one_div_nonpos.mpr hx), lerchOddKernel_undef c (-a) hx,
      mul_zero]
  obtain ⟨hz, hτ, hpow, hexp⟩ := lerch_modular_data a c hx
  rw [lerchOddKernel_eq_jacobiTheta₂ a c (one_div_pos.mpr hx),
    lerchOddKernel_eq_jacobiTheta₂ c (-a) hx,
    jacobiTheta₂'_functional_equation (a + c * I * ↑(1 / x)) (I * ↑(1 / x)),
    jacobiTheta₂_functional_equation (a + c * I * ↑(1 / x)) (I * ↑(1 / x)), hz, hτ, hpow]
  generalize cexp (-π * I * (a + c * I * ↑(1 / x)) ^ 2 / (I * ↑(1 / x))) = E at hexp ⊢
  have hX : ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) = ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) * x := by
    rw [← ofReal_mul, ← Real.rpow_add_one hx.ne']
    norm_num
  rw [hX]
  generalize ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) = X
  generalize jacobiTheta₂ (c + ↑(-a) * I * x) (I * x) = T
  generalize jacobiTheta₂' (c + ↑(-a) * I * x) (I * x) = T'
  generalize cexp (-π * c ^ 2 * ↑(1 / x)) = E₁ at hexp ⊢
  generalize cexp (-2 * π * I * a * c) = R at hexp ⊢
  generalize cexp (-π * ↑(-a) ^ 2 * x) = Q at hexp ⊢
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  push_cast
  field_simp
  linear_combination (X * x * T' - 2 * X * x * π * I * a * T) * hexp +
    (R * Q * X * x * T' - 2 * R * Q * X * x * π * I * a * T) * I_sq

/-! ### Symmetries of the kernels -/

/-- The even Lerch kernel is `1`-periodic in its phase `a`. -/
@[simp]
theorem lerchEvenKernel_add_intCast_left (a c x : ℝ) (k : ℤ) :
    lerchEvenKernel (a + k) c x = lerchEvenKernel a c x := by
  rw [lerchEvenKernel_def, lerchEvenKernel_def]
  refine tsum_congr fun n ↦ ?_
  rw [show 2 * π * I * n * ↑(a + k) = 2 * π * I * (n * a + ((n * k : ℤ) : ℂ)) by push_cast; ring,
    exp_two_pi_mul_I_mul_add_intCast, mul_assoc _ (n : ℂ)]

/-- The odd Lerch kernel is `1`-periodic in its phase `a`. -/
@[simp]
theorem lerchOddKernel_add_intCast_left (a c x : ℝ) (k : ℤ) :
    lerchOddKernel (a + k) c x = lerchOddKernel a c x := by
  rw [lerchOddKernel_def, lerchOddKernel_def]
  refine tsum_congr fun n ↦ ?_
  rw [show 2 * π * I * n * ↑(a + k) = 2 * π * I * (n * a + ((n * k : ℤ) : ℂ)) by push_cast; ring,
    exp_two_pi_mul_I_mul_add_intCast, mul_assoc _ (n : ℂ)]

/-- The even Lerch kernel is `1`-periodic in its phase `a`: `K₊(a + 1, c) = K₊(a, c)`. -/
@[simp]
theorem lerchEvenKernel_add_one_left (a c x : ℝ) :
    lerchEvenKernel (a + 1) c x = lerchEvenKernel a c x := by
  simpa using lerchEvenKernel_add_intCast_left a c x 1

/-- The odd Lerch kernel is `1`-periodic in its phase `a`: `K₋(a + 1, c) = K₋(a, c)`. -/
@[simp]
theorem lerchOddKernel_add_one_left (a c x : ℝ) :
    lerchOddKernel (a + 1) c x = lerchOddKernel a c x := by
  simpa using lerchOddKernel_add_intCast_left a c x 1

/-- The even Lerch kernel is invariant under `(a, c) ↦ (-a, -c)`. -/
@[simp]
theorem lerchEvenKernel_neg_neg (a c x : ℝ) :
    lerchEvenKernel (-a) (-c) x = lerchEvenKernel a c x := by
  rw [lerchEvenKernel_def, lerchEvenKernel_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply]
  congr 1
  · congr 1; push_cast; ring
  · congr 2; push_cast; ring

/-- The odd Lerch kernel changes sign under `(a, c) ↦ (-a, -c)`. -/
@[simp]
theorem lerchOddKernel_neg_neg (a c x : ℝ) :
    lerchOddKernel (-a) (-c) x = -lerchOddKernel a c x := by
  rw [lerchOddKernel_def, lerchOddKernel_def, ← (Equiv.neg ℤ).tsum_eq, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply]
  rw [show -π * (((-n : ℤ) : ℝ) + -c) ^ 2 * x = -π * (n + c) ^ 2 * x by push_cast; ring,
    show 2 * π * I * ((-n : ℤ) : ℂ) * ((-a : ℝ) : ℂ) = 2 * π * I * n * a by push_cast; ring]
  push_cast
  ring

/-- Shifting `c` by an integer `k` multiplies the even Lerch kernel by `e^{-2πika}`. -/
theorem lerchEvenKernel_add_intCast_middle (a c x : ℝ) (k : ℤ) :
    lerchEvenKernel a (c + k) x = cexp (-2 * π * I * k * a) * lerchEvenKernel a c x := by
  rw [lerchEvenKernel_def, lerchEvenKernel_def, ← (Equiv.subRight k).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.subRight_apply]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 1
  · congr 1; push_cast; ring
  · congr 2; push_cast; ring

/-- Shifting `c` by an integer `k` multiplies the odd Lerch kernel by `e^{-2πika}`. -/
theorem lerchOddKernel_add_intCast_middle (a c x : ℝ) (k : ℤ) :
    lerchOddKernel a (c + k) x = cexp (-2 * π * I * k * a) * lerchOddKernel a c x := by
  rw [lerchOddKernel_def, lerchOddKernel_def, ← (Equiv.subRight k).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.subRight_apply]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]
  congr 1
  · congr 1
    · congr 1; push_cast; ring
    · push_cast; ring
  · congr 2; push_cast; ring

/-! ### Continuity and decay of the kernels -/

/-- The even Lerch kernel is continuous on `(0, ∞)`. -/
theorem continuousOn_lerchEvenKernel (a c : ℝ) :
    ContinuousOn (lerchEvenKernel a c) (Ioi 0) := by
  refine fun x hx ↦ ContinuousAt.continuousWithinAt ?_
  have heq : (fun y : ℝ ↦ cexp (-π * c ^ 2 * y) * jacobiTheta₂ (a + c * I * y) (I * y)) =ᶠ[𝓝 x]
      lerchEvenKernel a c := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (lerchEvenKernel_eq_jacobiTheta₂ a c hy).symm
  refine ContinuousAt.congr ?_ heq
  have hθ := continuousAt_jacobiTheta₂ (a + c * I * x) (τ := I * x) (by simpa using hx)
  exact (by fun_prop : ContinuousAt (fun y : ℝ ↦ cexp (-π * c ^ 2 * y)) x).mul
    (hθ.comp (f := fun y : ℝ ↦ ((a : ℂ) + c * I * y, I * y)) (by fun_prop))

/-- The odd Lerch kernel is continuous on `(0, ∞)`. -/
theorem continuousOn_lerchOddKernel (a c : ℝ) :
    ContinuousOn (lerchOddKernel a c) (Ioi 0) := by
  refine fun x hx ↦ ContinuousAt.continuousWithinAt ?_
  have heq : (fun y : ℝ ↦ cexp (-π * c ^ 2 * y) *
      (jacobiTheta₂' (a + c * I * y) (I * y) / (2 * π * I) +
        c * jacobiTheta₂ (a + c * I * y) (I * y))) =ᶠ[𝓝 x] lerchOddKernel a c := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (lerchOddKernel_eq_jacobiTheta₂ a c hy).symm
  refine ContinuousAt.congr ?_ heq
  have hf : ContinuousAt (fun y : ℝ ↦ ((a : ℂ) + c * I * y, I * y)) x := by fun_prop
  have hθ := (continuousAt_jacobiTheta₂ (a + c * I * x) (τ := I * x) (by simpa using hx)).comp
    (f := fun y : ℝ ↦ ((a : ℂ) + c * I * y, I * y)) hf
  have hθ' := (continuousAt_jacobiTheta₂' (a + c * I * x) (τ := I * x) (by simpa using hx)).comp
    (f := fun y : ℝ ↦ ((a : ℂ) + c * I * y, I * y)) hf
  exact (by fun_prop : ContinuousAt (fun y : ℝ ↦ cexp (-π * c ^ 2 * y)) x).mul
    ((hθ'.div_const _).add (continuousAt_const.mul hθ))

/-- The even kernel is dominated by the Hurwitz kernel bound `∑ e^{-π(n+c)²x}`. -/
private theorem norm_lerchEvenKernel_le (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖lerchEvenKernel a c x‖ ≤ HurwitzKernelBounds.F_int 0 c x := by
  simp only [HurwitzKernelBounds.F_int, Function.Periodic.lift_coe]
  refine tsum_of_norm_bounded (HurwitzKernelBounds.summable_f_int 0 c hx).hasSum fun n ↦ ?_
  rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    HurwitzKernelBounds.f_int, pow_zero, one_mul]
  simp

/-- The odd kernel is dominated by the Hurwitz kernel bound `∑ |n+c| e^{-π(n+c)²x}`. -/
private theorem norm_lerchOddKernel_le (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖lerchOddKernel a c x‖ ≤ HurwitzKernelBounds.F_int 1 c x := by
  simp only [HurwitzKernelBounds.F_int, Function.Periodic.lift_coe]
  refine tsum_of_norm_bounded (HurwitzKernelBounds.summable_f_int 1 c hx).hasSum fun n ↦ ?_
  simp [-ofReal_exp, norm_exp, ← ofReal_intCast, ← ofReal_add, HurwitzKernelBounds.f_int]

/-- For `c ∉ ℤ` the even kernel decays faster than every power at infinity. -/
theorem isBigO_atTop_lerchEvenKernel (a : ℝ) {c : ℝ} (hc : ∀ n : ℤ, (n : ℝ) + c ≠ 0)
    (r : ℝ) : lerchEvenKernel a c =O[atTop] (· ^ r) := by
  have hc' : (c : UnitAddCircle) ≠ 0 := by
    rw [Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨n, hn⟩
    exact hc (-n) (by simp [← hn])
  obtain ⟨p, hp, h⟩ := HurwitzKernelBounds.isBigO_atTop_F_int_zero_sub c
  simp only [hc', ite_false, sub_zero] at h
  refine (IsBigO.of_bound 1 ?_).trans (h.trans (isLittleO_exp_neg_mul_rpow_atTop hp r).isBigO)
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (norm_lerchEvenKernel_le a c hx).trans (by rw [one_mul]; exact le_norm_self _)

/-- The odd kernel decays faster than every power at infinity. -/
theorem isBigO_atTop_lerchOddKernel (a c r : ℝ) :
    lerchOddKernel a c =O[atTop] (· ^ r) := by
  obtain ⟨p, hp, h⟩ := HurwitzKernelBounds.isBigO_atTop_F_int_one c
  refine (IsBigO.of_bound 1 ?_).trans (h.trans (isLittleO_exp_neg_mul_rpow_atTop hp r).isBigO)
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (norm_lerchOddKernel_le a c hx).trans (by rw [one_mul]; exact le_norm_self _)

/-! ### The Mellin functional-equation pairs -/

/-- The even kernel and its dual kernel form a strong FE-pair of weight `1 / 2` when neither `c`
nor `a` is an integer. -/
private noncomputable def lerchEvenFEPair {a c : ℝ} (ha : ∀ n : ℤ, (n : ℝ) + a ≠ 0)
    (hc : ∀ n : ℤ, (n : ℝ) + c ≠ 0) : WeakFEPair ℂ where
  f := lerchEvenKernel a c
  g := lerchEvenKernel c (-a)
  k := 1 / 2
  ε := cexp (-2 * π * I * a * c)
  f₀ := 0
  g₀ := 0
  hf_int := (continuousOn_lerchEvenKernel a c).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_lerchEvenKernel c (-a)).locallyIntegrableOn measurableSet_Ioi
  hk := one_half_pos
  hε := Complex.exp_ne_zero _
  h_feq x _ := by rw [lerchEvenKernel_functional_equation a c x, smul_eq_mul]
  hf_top r := by simpa only [sub_zero] using isBigO_atTop_lerchEvenKernel a hc r
  hg_top r := by
    simpa only [sub_zero] using
      isBigO_atTop_lerchEvenKernel c (fun n h ↦ ha (-n) (by push_cast; linarith)) r

private theorem isStrongFEPair_lerchEvenFEPair {a c : ℝ} (ha : ∀ n : ℤ, (n : ℝ) + a ≠ 0)
    (hc : ∀ n : ℤ, (n : ℝ) + c ≠ 0) : IsStrongFEPair (lerchEvenFEPair ha hc) :=
  ⟨rfl, rfl⟩

/-- The odd kernel and its dual kernel form a strong FE-pair of weight `3 / 2` for all `a, c`. -/
private noncomputable def lerchOddFEPair (a c : ℝ) : WeakFEPair ℂ where
  f := lerchOddKernel a c
  g := lerchOddKernel c (-a)
  k := 3 / 2
  ε := -I * cexp (-2 * π * I * a * c)
  f₀ := 0
  g₀ := 0
  hf_int := (continuousOn_lerchOddKernel a c).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_lerchOddKernel c (-a)).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.exp_ne_zero _)
  h_feq x _ := by rw [lerchOddKernel_functional_equation a c x, smul_eq_mul]
  hf_top r := by simpa only [sub_zero] using isBigO_atTop_lerchOddKernel a c r
  hg_top r := by simpa only [sub_zero] using isBigO_atTop_lerchOddKernel c (-a) r

private theorem isStrongFEPair_lerchOddFEPair (a c : ℝ) : IsStrongFEPair (lerchOddFEPair a c) :=
  ⟨rfl, rfl⟩

/-! ### The completed even and odd Lerch zeta functions -/

/-- The completed even Lerch zeta function `Λ₊(s, a, c)`, the Mellin transform of the even Lerch
kernel at `s / 2`. For `0 < c < 1` and `1 < re s` it equals
`π^{-s/2} Γ(s/2) (L(s, a, c) + e^{-2πia} L(s, 1 - a, 1 - c))`
(`completedLerchZetaEven_eq_Gammaℝ_mul`), and when `a` and `c` are not integers it is entire
(`differentiable_completedLerchZetaEven`).

If `a` or `c` is an integer, this is not the meromorphic continuation in `s`: the integral takes
the default value `0` where it diverges, so the function is `0` for `re s ≤ 1` when `a ∈ ℤ`, for
`0 ≤ re s` when `c ∈ ℤ`, and for every `s` when both are integers. If exactly one of `a` and `c` is
an integer, it agrees with the continuation on the remaining half-plane, `re s > 1` for `a ∈ ℤ` and
`re s < 0` for `c ∈ ℤ`. -/
noncomputable def completedLerchZetaEven (s : ℂ) (a c : ℝ) : ℂ :=
  mellin (lerchEvenKernel a c) (s / 2)

/-- The definition of `completedLerchZetaEven` as a Mellin transform. -/
theorem completedLerchZetaEven_def (s : ℂ) (a c : ℝ) :
    completedLerchZetaEven s a c = mellin (lerchEvenKernel a c) (s / 2) := (rfl)

/-- The completed odd Lerch zeta function `Λ₋(s, a, c)`, the Mellin transform of the odd Lerch
kernel at `(s + 1) / 2`. For `0 < c < 1` and `1 < re s` it equals
`π^{-(s+1)/2} Γ((s+1)/2) (L(s, a, c) - e^{-2πia} L(s, 1 - a, 1 - c))`
(`completedLerchZetaOdd_eq_Gammaℝ_mul`), and it is entire for all real `a, c`
(`differentiable_completedLerchZetaOdd`). -/
noncomputable def completedLerchZetaOdd (s : ℂ) (a c : ℝ) : ℂ :=
  mellin (lerchOddKernel a c) ((s + 1) / 2)

/-- The definition of `completedLerchZetaOdd` as a Mellin transform. -/
theorem completedLerchZetaOdd_def (s : ℂ) (a c : ℝ) :
    completedLerchZetaOdd s a c = mellin (lerchOddKernel a c) ((s + 1) / 2) := (rfl)

/-! ### Symmetries of the completed functions -/

/-- The completed even Lerch zeta function is `1`-periodic in `a`. -/
@[simp]
theorem completedLerchZetaEven_add_intCast_middle (s : ℂ) (a c : ℝ) (k : ℤ) :
    completedLerchZetaEven s (a + k) c = completedLerchZetaEven s a c := by
  simp only [completedLerchZetaEven_def, mellin, lerchEvenKernel_add_intCast_left]

/-- The completed odd Lerch zeta function is `1`-periodic in `a`. -/
@[simp]
theorem completedLerchZetaOdd_add_intCast_middle (s : ℂ) (a c : ℝ) (k : ℤ) :
    completedLerchZetaOdd s (a + k) c = completedLerchZetaOdd s a c := by
  simp only [completedLerchZetaOdd_def, mellin, lerchOddKernel_add_intCast_left]

/-- The completed even Lerch zeta function is `1`-periodic in `a`:
`Λ₊(s, a + 1, c) = Λ₊(s, a, c)`. -/
@[simp]
theorem completedLerchZetaEven_add_one_middle (s : ℂ) (a c : ℝ) :
    completedLerchZetaEven s (a + 1) c = completedLerchZetaEven s a c := by
  simpa using completedLerchZetaEven_add_intCast_middle s a c 1

/-- The completed odd Lerch zeta function is `1`-periodic in `a`:
`Λ₋(s, a + 1, c) = Λ₋(s, a, c)`. -/
@[simp]
theorem completedLerchZetaOdd_add_one_middle (s : ℂ) (a c : ℝ) :
    completedLerchZetaOdd s (a + 1) c = completedLerchZetaOdd s a c := by
  simpa using completedLerchZetaOdd_add_intCast_middle s a c 1

/-- The completed even Lerch zeta function is invariant under `(a, c) ↦ (-a, -c)`. -/
@[simp]
theorem completedLerchZetaEven_neg_neg (s : ℂ) (a c : ℝ) :
    completedLerchZetaEven s (-a) (-c) = completedLerchZetaEven s a c := by
  simp only [completedLerchZetaEven_def, mellin, lerchEvenKernel_neg_neg]

/-- The completed odd Lerch zeta function changes sign under `(a, c) ↦ (-a, -c)`. -/
@[simp]
theorem completedLerchZetaOdd_neg_neg (s : ℂ) (a c : ℝ) :
    completedLerchZetaOdd s (-a) (-c) = -completedLerchZetaOdd s a c := by
  simp only [completedLerchZetaOdd_def, mellin, lerchOddKernel_neg_neg, smul_neg,
    MeasureTheory.integral_neg]

/-- Shifting `c` by an integer `k` multiplies `Λ₊(s, a, c)` by `e^{-2πika}`. -/
theorem completedLerchZetaEven_add_intCast_right (s : ℂ) (a c : ℝ) (k : ℤ) :
    completedLerchZetaEven s a (c + k) =
      cexp (-2 * π * I * k * a) * completedLerchZetaEven s a c := by
  have h : lerchEvenKernel a (c + k) = fun x ↦ cexp (-2 * π * I * k * a) • lerchEvenKernel a c x :=
    funext fun x ↦ lerchEvenKernel_add_intCast_middle a c x k
  rw [completedLerchZetaEven_def, completedLerchZetaEven_def, h, mellin_const_smul, smul_eq_mul]

/-- Shifting `c` by an integer `k` multiplies `Λ₋(s, a, c)` by `e^{-2πika}`. -/
theorem completedLerchZetaOdd_add_intCast_right (s : ℂ) (a c : ℝ) (k : ℤ) :
    completedLerchZetaOdd s a (c + k) =
      cexp (-2 * π * I * k * a) * completedLerchZetaOdd s a c := by
  have h : lerchOddKernel a (c + k) = fun x ↦ cexp (-2 * π * I * k * a) • lerchOddKernel a c x :=
    funext fun x ↦ lerchOddKernel_add_intCast_middle a c x k
  rw [completedLerchZetaOdd_def, completedLerchZetaOdd_def, h, mellin_const_smul, smul_eq_mul]

/-- The phase picked up by the reflection `(a, c) ↦ (1 - a, 1 - c)`. -/
private theorem exp_neg_two_pi_I_mul_one_sub (a : ℝ) :
    cexp (-2 * π * I * ((1 : ℤ) : ℂ) * ((1 - a : ℝ) : ℂ)) = cexp (2 * π * I * a) := by
  rw [show -2 * π * I * ((1 : ℤ) : ℂ) * ((1 - a : ℝ) : ℂ) =
      2 * π * I * a + ((-1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- The reflection `(a, c) ↦ (1 - a, 1 - c)` multiplies `Λ₊(s, a, c)` by `e^{2πia}`. -/
theorem completedLerchZetaEven_one_sub_one_sub (s : ℂ) (a c : ℝ) :
    completedLerchZetaEven s (1 - a) (1 - c) =
      cexp (2 * π * I * a) * completedLerchZetaEven s a c := by
  have h := completedLerchZetaEven_add_intCast_right s (1 - a) (-c) 1
  have h' := completedLerchZetaEven_add_intCast_middle s (-a) (-c) 1
  rw [exp_neg_two_pi_I_mul_one_sub] at h
  rw [Int.cast_one, neg_add_eq_sub] at h h'
  rw [h, h', completedLerchZetaEven_neg_neg]

/-- The reflection `(a, c) ↦ (1 - a, 1 - c)` multiplies `Λ₋(s, a, c)` by `-e^{2πia}`. -/
theorem completedLerchZetaOdd_one_sub_one_sub (s : ℂ) (a c : ℝ) :
    completedLerchZetaOdd s (1 - a) (1 - c) =
      -cexp (2 * π * I * a) * completedLerchZetaOdd s a c := by
  have h := completedLerchZetaOdd_add_intCast_right s (1 - a) (-c) 1
  have h' := completedLerchZetaOdd_add_intCast_middle s (-a) (-c) 1
  rw [exp_neg_two_pi_I_mul_one_sub] at h
  rw [Int.cast_one, neg_add_eq_sub] at h h'
  rw [h, h', completedLerchZetaOdd_neg_neg, neg_mul, mul_neg]

/-! ### Entireness and the functional equations -/

/-- The even FE-pair's `Λ` is the completed even Lerch zeta function. -/
private theorem lerchEvenFEPair_Λ {a c : ℝ} (ha : ∀ n : ℤ, (n : ℝ) + a ≠ 0)
    (hc : ∀ n : ℤ, (n : ℝ) + c ≠ 0) (s : ℂ) :
    (lerchEvenFEPair ha hc).Λ (s / 2) = completedLerchZetaEven s a c := by
  rw [(isStrongFEPair_lerchEvenFEPair ha hc).Λ_eq, completedLerchZetaEven_def]
  -- The pair's `f` field is `lerchEvenKernel a c` by definition.
  rfl

/-- The odd FE-pair's `Λ` is the completed odd Lerch zeta function. -/
private theorem lerchOddFEPair_Λ (a c : ℝ) (s : ℂ) :
    (lerchOddFEPair a c).Λ ((s + 1) / 2) = completedLerchZetaOdd s a c := by
  rw [(isStrongFEPair_lerchOddFEPair a c).Λ_eq, completedLerchZetaOdd_def]
  -- The pair's `f` field is `lerchOddKernel a c` by definition.
  rfl

/-- The completed even Lerch zeta function is entire when `a` and `c` are not integers. -/
theorem differentiable_completedLerchZetaEven {a c : ℝ} (ha : ∀ n : ℤ, (n : ℝ) + a ≠ 0)
    (hc : ∀ n : ℤ, (n : ℝ) + c ≠ 0) : Differentiable ℂ (completedLerchZetaEven · a c) := by
  have h : (completedLerchZetaEven · a c) = (lerchEvenFEPair ha hc).Λ ∘ (· / 2) :=
    funext fun s ↦ (lerchEvenFEPair_Λ ha hc s).symm
  rw [h]
  exact (isStrongFEPair_lerchEvenFEPair ha hc).differentiable_Λ.comp
    (differentiable_id.div_const 2)

/-- The completed odd Lerch zeta function is entire. -/
theorem differentiable_completedLerchZetaOdd (a c : ℝ) :
    Differentiable ℂ (completedLerchZetaOdd · a c) := by
  have h : (completedLerchZetaOdd · a c) = (lerchOddFEPair a c).Λ ∘ (fun s ↦ (s + 1) / 2) :=
    funext fun s ↦ (lerchOddFEPair_Λ a c s).symm
  rw [h]
  exact (isStrongFEPair_lerchOddFEPair a c).differentiable_Λ.comp
    ((differentiable_id.add_const 1).div_const 2)

/-- The even Lerch functional equation in the form produced by the dual kernel:
`Λ₊(1 - s, a, c) = e^{-2πiac} Λ₊(s, c, -a)`, for all real `a` and `c`. When `a` or `c` is an
integer, `Λ₊` is not the meromorphic continuation and both sides can be the default value `0` of a
divergent integral; see `completedLerchZetaEven`. -/
theorem completedLerchZetaEven_one_sub (s : ℂ) (a c : ℝ) :
    completedLerchZetaEven (1 - s) a c =
      cexp (-2 * π * I * a * c) * completedLerchZetaEven s c (-a) := by
  -- Substitute `t ↦ 1 / t` in the Mellin integral and apply the kernel functional equation.
  rw [completedLerchZetaEven_def, completedLerchZetaEven_def,
    show (1 - s) / 2 = ((1 / 2 : ℝ) : ℂ) - s / 2 by push_cast; ring]
  exact mellin_sub_eq_of_one_div (fun t _ ↦ lerchEvenKernel_functional_equation a c t) _

/-- The odd Lerch functional equation in the form produced by the dual kernel:
`Λ₋(1 - s, a, c) = -i e^{-2πiac} Λ₋(s, c, -a)`. -/
theorem completedLerchZetaOdd_one_sub (s : ℂ) (a c : ℝ) :
    completedLerchZetaOdd (1 - s) a c =
      -I * cexp (-2 * π * I * a * c) * completedLerchZetaOdd s c (-a) := by
  -- Substitute `t ↦ 1 / t` in the Mellin integral and apply the kernel functional equation.
  rw [completedLerchZetaOdd_def, completedLerchZetaOdd_def,
    show (1 - s + 1) / 2 = ((3 / 2 : ℝ) : ℂ) - (s + 1) / 2 by push_cast; ring]
  exact mellin_sub_eq_of_one_div (fun t _ ↦ lerchOddKernel_functional_equation a c t) _

/-- **The even Lerch functional equation**:
`Λ₊(s, a, c) = e^{-2πiac} Λ₊(1 - s, 1 - c, a)` for all real `a` and `c`. When `a` and `c` are not
integers this is the classical equation between entire functions. When `a` or `c` is an integer,
`Λ₊` is not the meromorphic continuation and both sides can be the default value `0` of a divergent
integral; see `completedLerchZetaEven`. -/
theorem completedLerchZetaEven_functional_equation (s : ℂ) (a c : ℝ) :
    completedLerchZetaEven s a c =
      cexp (-2 * π * I * a * c) * completedLerchZetaEven (1 - s) (1 - c) a := by
  have h := completedLerchZetaEven_add_intCast_middle (1 - s) (-c) a 1
  have h' := completedLerchZetaEven_neg_neg (1 - s) c (-a)
  have hfe := completedLerchZetaEven_one_sub (1 - s) a c
  rw [Int.cast_one, neg_add_eq_sub] at h
  rw [neg_neg] at h'
  rw [sub_sub_cancel] at hfe
  rw [h, h', hfe]

/-- **The odd Lerch functional equation**:
`Λ₋(s, a, c) = i e^{-2πiac} Λ₋(1 - s, 1 - c, a)` for all real `a` and `c`. -/
theorem completedLerchZetaOdd_functional_equation (s : ℂ) (a c : ℝ) :
    completedLerchZetaOdd s a c =
      I * cexp (-2 * π * I * a * c) * completedLerchZetaOdd (1 - s) (1 - c) a := by
  have h := completedLerchZetaOdd_add_intCast_middle (1 - s) (-c) a 1
  have h' := completedLerchZetaOdd_neg_neg (1 - s) c (-a)
  have hfe := completedLerchZetaOdd_one_sub (1 - s) a c
  rw [Int.cast_one, neg_add_eq_sub] at h
  rw [neg_neg] at h'
  rw [sub_sub_cancel] at hfe
  rw [h, h', hfe]
  ring

/-! ### Dirichlet series in the half-plane of convergence -/

/-- The completed even Lerch zeta function as a Dirichlet series over `ℤ` for `1 < re s`, when
`c` is not an integer. -/
theorem hasSum_int_completedLerchZetaEven (a : ℝ) {c : ℝ} (hc : ∀ n : ℤ, (n : ℝ) + c ≠ 0)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℤ ↦ Gammaℝ s * cexp (2 * π * I * n * a) / (↑|(n : ℝ) + c| : ℂ) ^ s)
      (completedLerchZetaEven s a c) := by
  rw [completedLerchZetaEven_def]
  refine hasSum_mellin_pi_mul_sq (zero_lt_one.trans hs) (fun t ht ↦ ?_)
    (by simpa [norm_exp] using (Real.summable_one_div_int_add_rpow c s.re).mpr hs)
  refine (hasSum_lerchEvenKernel a c ht).congr_fun fun n ↦ ?_
  simp only [hc n, ite_false]

/-- The completed odd Lerch zeta function as a Dirichlet series over `ℤ` for `1 < re s`, for all
real `a` and `c`. -/
theorem hasSum_int_completedLerchZetaOdd (a c : ℝ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℤ ↦ Gammaℝ (s + 1) * cexp (2 * π * I * n * a) *
      SignType.sign ((n : ℝ) + c) / (↑|(n : ℝ) + c| : ℂ) ^ s)
      (completedLerchZetaOdd s a c) := by
  rw [completedLerchZetaOdd_def]
  refine hasSum_mellin_pi_mul_sq' (zero_lt_one.trans hs) (fun t ht ↦ ?_)
    (by simpa [norm_exp] using (Real.summable_one_div_int_add_rpow c s.re).mpr hs)
  refine (hasSum_lerchOddKernel a c ht).congr_fun fun n ↦ ?_
  push_cast
  ring

/-- A term `n = k ≥ 0` of the Dirichlet series over `ℤ` is the `k`-th term of `L(s, a, c)`. -/
private theorem lerch_term_natCast (a : ℝ) {c : ℝ} (hc : 0 < c) (s : ℂ) (k : ℕ) :
    cexp (2 * π * I * ((k : ℤ) : ℂ) * a) / (↑|((k : ℤ) : ℝ) + c| : ℂ) ^ s =
      cexp (2 * π * I * k * a) * cexp (-s * Complex.log (k + c)) ∧
    SignType.sign (((k : ℤ) : ℝ) + c) = 1 := by
  have hpos : 0 < (k : ℝ) + c := by positivity
  simp only [Int.cast_natCast, abs_of_pos hpos, sign_pos hpos, and_true]
  rw [div_eq_mul_inv, ← cpow_neg, cpow_def_of_ne_zero (by exact_mod_cast hpos.ne')]
  push_cast
  rw [mul_comm (Complex.log _)]

/-- A term `n = -(k + 1) < 0` of the Dirichlet series over `ℤ` is `e^{-2πia}` times the `k`-th
term of `L(s, 1 - a, 1 - c)`. -/
private theorem lerch_term_neg_natCast_add_one (a : ℝ) {c : ℝ} (hc : c < 1) (s : ℂ) (k : ℕ) :
    cexp (2 * π * I * ((-((k : ℤ) + 1) : ℤ) : ℂ) * a) /
        (↑|((-((k : ℤ) + 1) : ℤ) : ℝ) + c| : ℂ) ^ s =
      cexp (-2 * π * I * a) *
        (cexp (2 * π * I * k * (1 - a)) * cexp (-s * Complex.log (k + (1 - c)))) ∧
    SignType.sign (((-((k : ℤ) + 1) : ℤ) : ℝ) + c) = -1 := by
  have hneg : ((-((k : ℤ) + 1) : ℤ) : ℝ) + c < 0 := by
    push_cast
    linarith [k.cast_nonneg (α := ℝ)]
  have habs : |((-((k : ℤ) + 1) : ℤ) : ℝ) + c| = k + (1 - c) := by
    rw [abs_of_neg hneg]
    push_cast
    ring
  refine ⟨?_, sign_neg hneg⟩
  have hpos : (0 : ℝ) < k + (1 - c) := by linarith [k.cast_nonneg (α := ℝ)]
  have he : cexp (2 * π * I * ((-((k : ℤ) + 1) : ℤ) : ℂ) * a) =
      cexp (-2 * π * I * a) * cexp (2 * π * I * k * (1 - a)) := by
    rw [← Complex.exp_add, show -2 * π * I * a + 2 * π * I * k * (1 - a) =
      2 * π * I * ((-((k : ℤ) + 1) : ℤ) : ℂ) * a + k * (2 * π * I) by push_cast; ring,
      Complex.exp_add, exp_nat_mul_two_pi_mul_I, mul_one]
  rw [habs, div_eq_mul_inv, ← cpow_neg, cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), he]
  push_cast
  rw [mul_comm (Complex.log _)]
  ring

/-- For `0 < c < 1` and `1 < re s`,
`Λ₊(s, a, c) = π^{-s/2} Γ(s/2) (L(s, a, c) + e^{-2πia} L(s, 1 - a, 1 - c))`. -/
theorem completedLerchZetaEven_eq_Gammaℝ_mul (a : ℝ) {c : ℝ} (hc : c ∈ Ioo 0 1) {s : ℂ}
    (hs : 1 < s.re) :
    completedLerchZetaEven s a c =
      Gammaℝ s * (lerchZeta s a c + cexp (-2 * π * I * a) * lerchZeta s (1 - a) (1 - c)) := by
  have hc' (n : ℤ) : (n : ℝ) + c ≠ 0 := fun h ↦
    neg_ne_intCast_of_mem_Ioo_zero_one hc n (by linarith)
  refine (hasSum_int_completedLerchZetaEven a hc' hs).unique ?_
  rw [mul_add, ← mul_assoc]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · refine ((hasSum_lerchZeta_of_im_nonneg hs (by simp) c).mul_left (Gammaℝ s)).congr_fun
      fun k ↦ ?_
    rw [mul_div_assoc, (lerch_term_natCast a hc.1 s k).1]
  · refine ((hasSum_lerchZeta_of_im_nonneg hs (by simp) (1 - c)).mul_left
      (Gammaℝ s * cexp (-2 * π * I * a))).congr_fun fun k ↦ ?_
    rw [mul_div_assoc, (lerch_term_neg_natCast_add_one a hc.2 s k).1]
    ring

/-- For `0 < c < 1` and `1 < re s`,
`Λ₋(s, a, c) = π^{-(s+1)/2} Γ((s+1)/2) (L(s, a, c) - e^{-2πia} L(s, 1 - a, 1 - c))`. -/
theorem completedLerchZetaOdd_eq_Gammaℝ_mul (a : ℝ) {c : ℝ} (hc : c ∈ Ioo 0 1) {s : ℂ}
    (hs : 1 < s.re) :
    completedLerchZetaOdd s a c =
      Gammaℝ (s + 1) *
        (lerchZeta s a c - cexp (-2 * π * I * a) * lerchZeta s (1 - a) (1 - c)) := by
  refine (hasSum_int_completedLerchZetaOdd a c hs).unique ?_
  rw [sub_eq_add_neg, mul_add, ← neg_mul, ← mul_assoc]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · refine ((hasSum_lerchZeta_of_im_nonneg hs (by simp) c).mul_left (Gammaℝ (s + 1))).congr_fun
      fun k ↦ ?_
    obtain ⟨h, hsign⟩ := lerch_term_natCast a hc.1 s k
    rw [hsign, SignType.coe_one, mul_one, mul_div_assoc, h]
  · refine ((hasSum_lerchZeta_of_im_nonneg hs (by simp) (1 - c)).mul_left
      (Gammaℝ (s + 1) * -cexp (-2 * π * I * a))).congr_fun fun k ↦ ?_
    obtain ⟨h, hsign⟩ := lerch_term_neg_natCast_add_one a hc.2 s k
    rw [hsign, SignType.coe_neg_one, mul_neg_one, neg_div, mul_div_assoc, h]
    ring

end TauCeti
