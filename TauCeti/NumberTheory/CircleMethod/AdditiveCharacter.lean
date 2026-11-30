/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Normed.Group.AddCircle.Trigonometric
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The additive character `e(α) = exp(2πiα)` and geometric sums

This file sets up the additive toolkit of the Hardy–Littlewood circle method on `ℝ / ℤ`.

* `TauCeti.expTwoPiI α = e(α) = exp(2πiα)`, the additive character of `ℝ`, trivial on `ℤ`. It is
  the coercion of Mathlib's `Real.fourierChar` to `ℂ` (`TauCeti.expTwoPiI_eq_fourierChar`); the
  file records its algebraic API (additivity, inverses, conjugation, powers, periodicity, real and
  imaginary parts, constant phase shifts `TauCeti.sum_expTwoPiI_add_const` /
  `TauCeti.norm_sum_expTwoPiI_add_const`, the kernel `ℤ`, and
  `TauCeti.stdAddChar_intCast_eq_expTwoPiI` / `TauCeti.stdAddChar_eq_expTwoPiI` linking it to
  `ZMod.stdAddChar`) in the form used by exponential sums.
* `TauCeti.integral_expTwoPiI_intCast`: orthogonality, `∫₀¹ e(mα) dα = 1_{m = 0}` for `m : ℤ`.
  This is what turns a count of solutions of an additive equation into an integral over `[0, 1]`:
  `TauCeti.integral_sum_mul_expTwoPiI_pow_three_mul` writes the weighted count
  `∑_{n₁ + n₂ + n₃ = N} c(n₁) c(n₂) c(n₃)` over `n₁, n₂, n₃ ∈ s` as
  `∫₀¹ (∑_{n ∈ s} c(n) e(nα))³ e(-Nα) dα`.
* `TauCeti.distInt α = ‖α‖ = |α - round α|`, the distance from `α` to the nearest integer. It is
  the norm of `α` in `UnitAddCircle` (`TauCeti.distInt_eq_norm`), hence `1`-periodic, even and at
  most `1 / 2`, equal to `|α|` exactly when `|α| ≤ 1 / 2` (`TauCeti.distInt_eq_abs_iff`), and it
  controls the sine: `2‖α‖ ≤ |sin (πα)|`
  (`Real.two_mul_norm_unitAddCircle_le_abs_sin`).
* `TauCeti.sum_expTwoPiI_eq`: the geometric sum
  `∑_{n=1}^N e(nβ) = e(β) (e(Nβ) - 1) / (e(β) - 1)` off the integers,
  `TauCeti.norm_sum_Ioc_expTwoPiI_shift`, `TauCeti.norm_sum_Icc_expTwoPiI_eq`,
  `TauCeti.norm_sum_Ioc_expTwoPiI_eq`, and `TauCeti.norm_sum_Ioc_expTwoPiI_mul_div_eq` for
  shifting and exact-modulus formulas over `Icc 1 N` and shifted integer intervals
  `Ioc M (M + N)`, `TauCeti.norm_sum_expTwoPiI_le`, the bound
  `|∑_{n=1}^N e(nβ)| ≤ min(N, 1 / (2‖β‖))`, with its form `TauCeti.norm_sum_Ioc_expTwoPiI_le`
  over an interval `A < m ≤ B`, `TauCeti.sum_expTwoPiI_mul_neg` (an exponential sum at `-β` is the
  conjugate of the sum at `β`), and `ZMod.norm_sum_range_stdAddChar_mul_add_le_min`, the capped
  sine-denominator bound `min N (sin (π k.val / q))⁻¹` for nonzero frequencies `k : ZMod q`.

The bound `1 / (2‖β‖)` is stated with the value `N` when `‖β‖ = 0`, by an explicit `if`: with
Lean's convention `1 / 0 = 0` the minimum would be `0` there, while the sum has norm exactly `N`
at the integers (`TauCeti.sum_expTwoPiI_of_distInt_eq_zero`). The capped minimum
`if ‖x‖ = 0 then Y else min(Y, 1 / ‖x‖)` is monotone in the cap `Y`
(`TauCeti.ite_min_inv_distInt_le_of_le`).

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Chapter 25.
* R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics 125,
  1997, Chapter 2.
-/

public section

noncomputable section

open Complex
open scoped Real

namespace TauCeti

/-! ### The additive character -/

/-- The additive character `e(α) = exp(2πiα)` of `ℝ`, with kernel `ℤ`. It is the coercion of
`Real.fourierChar` to `ℂ` (`expTwoPiI_eq_fourierChar`). -/
def expTwoPiI (α : ℝ) : ℂ :=
  Complex.exp (2 * π * I * α)

theorem expTwoPiI_def (α : ℝ) : expTwoPiI α = Complex.exp (2 * π * I * α) := (rfl)

/-- `e(α)` is the value of Mathlib's Fourier character `Real.fourierChar` at `α`. -/
theorem expTwoPiI_eq_fourierChar (α : ℝ) : expTwoPiI α = (Real.fourierChar α : ℂ) := by
  rw [expTwoPiI_def, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

@[simp]
theorem expTwoPiI_zero : expTwoPiI 0 = 1 := by
  simp [expTwoPiI_def]

theorem expTwoPiI_add (α β : ℝ) : expTwoPiI (α + β) = expTwoPiI α * expTwoPiI β := by
  rw [expTwoPiI_def, expTwoPiI_def, expTwoPiI_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem expTwoPiI_neg (α : ℝ) : expTwoPiI (-α) = (expTwoPiI α)⁻¹ := by
  rw [expTwoPiI_def, expTwoPiI_def, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem expTwoPiI_sub (α β : ℝ) : expTwoPiI (α - β) = expTwoPiI α / expTwoPiI β := by
  rw [sub_eq_add_neg, expTwoPiI_add, expTwoPiI_neg, div_eq_mul_inv]

@[simp]
theorem norm_expTwoPiI (α : ℝ) : ‖expTwoPiI α‖ = 1 := by
  rw [expTwoPiI_eq_fourierChar, Circle.norm_coe]

theorem expTwoPiI_ne_zero (α : ℝ) : expTwoPiI α ≠ 0 :=
  Complex.exp_ne_zero _

@[simp]
theorem conj_expTwoPiI (α : ℝ) : (starRingEnd ℂ) (expTwoPiI α) = expTwoPiI (-α) := by
  rw [expTwoPiI_def, expTwoPiI_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

theorem expTwoPiI_natCast_mul (n : ℕ) (α : ℝ) : expTwoPiI (n * α) = expTwoPiI α ^ n := by
  rw [expTwoPiI_def, expTwoPiI_def, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem expTwoPiI_intCast_mul (m : ℤ) (α : ℝ) : expTwoPiI (m * α) = expTwoPiI α ^ m := by
  rw [expTwoPiI_def, expTwoPiI_def, ← Complex.exp_intCast_mul]
  congr 1
  push_cast
  ring

/-- `e(α) = 1` exactly when `α` is an integer. -/
theorem expTwoPiI_eq_one_iff {α : ℝ} : expTwoPiI α = 1 ↔ ∃ m : ℤ, α = m := by
  rw [expTwoPiI_def]
  exact Complex.exp_two_pi_mul_I_mul_ofReal_eq_one_iff α

@[simp]
theorem expTwoPiI_intCast (m : ℤ) : expTwoPiI m = 1 :=
  expTwoPiI_eq_one_iff.2 ⟨m, rfl⟩

@[simp]
theorem expTwoPiI_natCast (n : ℕ) : expTwoPiI n = 1 := by
  exact_mod_cast expTwoPiI_intCast n

@[simp]
theorem expTwoPiI_one : expTwoPiI 1 = 1 := by
  exact_mod_cast expTwoPiI_natCast 1

@[simp]
theorem expTwoPiI_ofNat (n : ℕ) [n.AtLeastTwo] : expTwoPiI (ofNat(n) : ℝ) = 1 :=
  expTwoPiI_natCast n

@[simp]
theorem expTwoPiI_add_intCast (α : ℝ) (m : ℤ) : expTwoPiI (α + m) = expTwoPiI α := by
  rw [expTwoPiI_add, expTwoPiI_intCast, mul_one]

/-- `e` is `1`-periodic. -/
theorem expTwoPiI_periodic : Function.Periodic expTwoPiI 1 := fun α ↦ by
  rw [expTwoPiI_add, expTwoPiI_one, mul_one]

/-- `e` is continuous. -/
@[continuity, fun_prop]
theorem continuous_expTwoPiI : Continuous expTwoPiI :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).congr
    fun α ↦ (expTwoPiI_def α).symm

/-- `‖e(α) - 1‖ = 2 |sin (πα)|`. -/
theorem norm_expTwoPiI_sub_one (α : ℝ) : ‖expTwoPiI α - 1‖ = 2 * |Real.sin (π * α)| := by
  rw [norm_sub_rev, expTwoPiI_def, UpperHalfPlane.norm_one_sub_exp_two_pi_I_mul, abs_mul,
    abs_two]

/-- Mathlib's `ZMod.stdAddChar` evaluated at an integer `k` is `e(k / q)`. -/
theorem stdAddChar_intCast_eq_expTwoPiI {q : ℕ} [NeZero q] (k : ℤ) :
    ZMod.stdAddChar (k : ZMod q) = expTwoPiI ((k : ℝ) / q) := by
  rw [ZMod.stdAddChar_coe, expTwoPiI_def]
  congr 1
  push_cast
  ring

/-- Mathlib's `ZMod.stdAddChar` evaluated at `k : ZMod q` is `e(k.val / q)`. -/
theorem stdAddChar_eq_expTwoPiI {q : ℕ} [NeZero q] (k : ZMod q) :
    ZMod.stdAddChar k = expTwoPiI ((k.val : ℝ) / q) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val k, ← Int.cast_natCast k.val]
  rw [stdAddChar_intCast_eq_expTwoPiI, Int.cast_natCast]

/-- Mathlib's `ZMod.stdAddChar` evaluated at `(n : ZMod q) * (b : ZMod q)` is `e(b * n / q)`. -/
theorem stdAddChar_intCast_mul_natCast {q : ℕ} [NeZero q] (n : ℤ) (b : ℕ) :
    ZMod.stdAddChar ((n : ZMod q) * (b : ZMod q)) = expTwoPiI ((b : ℝ) * n / q) := by
  rw [← Int.cast_natCast b, ← Int.cast_mul, stdAddChar_intCast_eq_expTwoPiI]
  congr 1
  push_cast
  ring

/-- Mathlib's `ZMod.stdAddChar` evaluated at `(n : ZMod q) * b` is `e(b.val * n / q)`. -/
theorem stdAddChar_intCast_mul {q : ℕ} [NeZero q] (n : ℤ) (b : ZMod q) :
    ZMod.stdAddChar ((n : ZMod q) * b) = expTwoPiI ((b.val : ℝ) * n / q) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val b]
  rw [stdAddChar_intCast_mul_natCast]

/-- Normalize the phase of `e(α)` to match Mathlib's `Complex.exp_ofReal_mul_I` API. -/
private lemma expTwoPiI_eq_exp_ofReal_mul_I (α : ℝ) :
    expTwoPiI α = Complex.exp (((2 * π * α : ℝ) : ℂ) * I) := by
  rw [expTwoPiI_def]
  congr 1
  push_cast
  ring

/-- The real part of `ZMod.stdAddChar ((n : ZMod q) * (b : ZMod q))` is
`cos (2 * π * b * n / q)`. -/
@[simp]
theorem re_stdAddChar_intCast_mul_natCast {q : ℕ} [NeZero q] (n : ℤ) (b : ℕ) :
    (ZMod.stdAddChar ((n : ZMod q) * (b : ZMod q))).re = Real.cos (2 * π * b * n / q) := by
  rw [stdAddChar_intCast_mul_natCast, expTwoPiI_eq_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_re]
  congr 1
  ring

/-- The imaginary part of `ZMod.stdAddChar ((n : ZMod q) * (b : ZMod q))` is
`sin (2 * π * b * n / q)`. -/
@[simp]
theorem im_stdAddChar_intCast_mul_natCast {q : ℕ} [NeZero q] (n : ℤ) (b : ℕ) :
    (ZMod.stdAddChar ((n : ZMod q) * (b : ZMod q))).im = Real.sin (2 * π * b * n / q) := by
  rw [stdAddChar_intCast_mul_natCast, expTwoPiI_eq_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_im]
  congr 1
  ring

/-- **Orthogonality** on `ℝ / ℤ`: `∫₀¹ e(mα) dα = 1` if `m = 0` and `0` otherwise. -/
theorem integral_expTwoPiI_intCast (m : ℤ) :
    ∫ α in (0 : ℝ)..1, expTwoPiI (m * α) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · simp [hm]
  have hc : (2 * π * I * m : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero, hm]
  have hexp : ∀ α : ℝ, expTwoPiI (m * α) = Complex.exp (2 * π * I * m * α) := fun α ↦ by
    rw [expTwoPiI_def]
    congr 1
    push_cast
    ring
  simp_rw [hexp, integral_exp_mul_complex hc]
  have h1 : Complex.exp (2 * π * I * m) = 1 := Complex.exp_eq_one_iff.2 ⟨m, by ring⟩
  simp [h1]

/-- **Orthogonality for three summands**: for a finite set `s` of naturals and weights `c`,
`∫₀¹ (∑_{n ∈ s} c(n) e(nα))³ e(-Nα) dα` is the sum of `c(n₁) c(n₂) c(n₃)` over the triples
`(n₁, n₂, n₃) ∈ s³` with `n₁ + n₂ + n₃ = N`. -/
theorem integral_sum_mul_expTwoPiI_pow_three_mul (s : Finset ℕ) (c : ℕ → ℂ) (N : ℕ) :
    ∫ α in (0 : ℝ)..1, (∑ n ∈ s, c n * expTwoPiI (n * α)) ^ 3 * expTwoPiI (-(N * α)) =
      ∑ x ∈ s ×ˢ s ×ˢ s with x.1 + x.2.1 + x.2.2 = N, c x.1 * c x.2.1 * c x.2.2 := by
  have hexp (α : ℝ) : (∑ n ∈ s, c n * expTwoPiI (n * α)) ^ 3 * expTwoPiI (-(N * α)) =
      ∑ x ∈ s ×ˢ s ×ˢ s, c x.1 * c x.2.1 * c x.2.2 *
        expTwoPiI (((((x.1 + x.2.1 + x.2.2 : ℕ) : ℤ) - N : ℤ) : ℝ) * α) := by
    simp only [pow_three, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    have : ((((i + j + k : ℕ) : ℤ) - N : ℤ) : ℝ) * α = i * α + j * α + k * α + -(N * α) := by
      push_cast
      ring
    rw [this, expTwoPiI_add, expTwoPiI_add, expTwoPiI_add]
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum fun x _ ↦
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [intervalIntegral.integral_const_mul, integral_expTwoPiI_intCast, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [sub_eq_zero, Nat.cast_inj]
  split_ifs <;> simp

/-! ### The distance to the nearest integer -/

/-- The distance `‖α‖ = |α - round α|` from `α` to the nearest integer. It is the norm of `α` in
`UnitAddCircle` (`distInt_eq_norm`). -/
def distInt (α : ℝ) : ℝ :=
  |α - round α|

theorem distInt_def (α : ℝ) : distInt α = |α - round α| := (rfl)

/-- `‖α‖` is the norm of the image of `α` in `ℝ / ℤ`. -/
theorem distInt_eq_norm (α : ℝ) : distInt α = ‖(α : UnitAddCircle)‖ :=
  UnitAddCircle.norm_eq.symm

theorem distInt_nonneg (α : ℝ) : 0 ≤ distInt α :=
  abs_nonneg _

theorem distInt_le_half (α : ℝ) : distInt α ≤ 1 / 2 :=
  abs_sub_round α

/-- `‖α‖ = |α|` exactly when `|α| ≤ 1 / 2`. -/
theorem distInt_eq_abs_iff {α : ℝ} : distInt α = |α| ↔ |α| ≤ 1 / 2 := by
  rw [distInt_eq_norm, AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero, abs_one]

/-- `‖α‖` is at most the distance from `α` to any integer. -/
theorem distInt_le_abs_sub_intCast (α : ℝ) (m : ℤ) : distInt α ≤ |α - m| :=
  round_le α m

/-- `‖α‖ = 0` exactly when `α` is an integer. -/
theorem distInt_eq_zero_iff {α : ℝ} : distInt α = 0 ↔ ∃ m : ℤ, α = m := by
  rw [distInt_def, abs_eq_zero, sub_eq_zero]
  refine ⟨fun h ↦ ⟨_, h⟩, ?_⟩
  rintro ⟨m, rfl⟩
  rw [round_intCast]

@[simp]
theorem distInt_intCast (m : ℤ) : distInt m = 0 :=
  distInt_eq_zero_iff.2 ⟨m, rfl⟩

@[simp]
theorem distInt_natCast (n : ℕ) : distInt n = 0 := by
  exact_mod_cast distInt_intCast n

@[simp]
theorem distInt_zero : distInt 0 = 0 := by
  exact_mod_cast distInt_natCast 0

@[simp]
theorem distInt_one : distInt 1 = 0 := by
  exact_mod_cast distInt_natCast 1

@[simp]
theorem distInt_ofNat (n : ℕ) [n.AtLeastTwo] : distInt (ofNat(n) : ℝ) = 0 :=
  distInt_natCast n

/-- `e(α) = 1` exactly when `‖α‖ = 0`. -/
theorem expTwoPiI_eq_one_iff_distInt_eq_zero {α : ℝ} : expTwoPiI α = 1 ↔ distInt α = 0 := by
  rw [expTwoPiI_eq_one_iff, distInt_eq_zero_iff]

@[simp]
theorem distInt_add_intCast (α : ℝ) (m : ℤ) : distInt (α + m) = distInt α := by
  rw [distInt_def, distInt_def, round_add_intCast, Int.cast_add, add_sub_add_right_eq_sub]

/-- `‖·‖` is `1`-periodic. -/
theorem distInt_periodic : Function.Periodic distInt 1 := fun α ↦ by
  simpa using distInt_add_intCast α 1

@[simp]
theorem distInt_neg (α : ℝ) : distInt (-α) = distInt α := by
  rw [distInt_eq_norm, distInt_eq_norm, AddCircle.coe_neg, norm_neg]

theorem distInt_le_abs (α : ℝ) : distInt α ≤ |α| := by
  simpa using distInt_le_abs_sub_intCast α 0

/-- `‖·‖` is subadditive: `‖α + β‖ ≤ ‖α‖ + ‖β‖`. -/
theorem distInt_add_le (α β : ℝ) : distInt (α + β) ≤ distInt α + distInt β := by
  simp only [distInt_eq_norm, AddCircle.coe_add]
  exact norm_add_le _ _

/-- A fraction `k / q` with `q ∤ k` is at distance at least `1 / q` from the integers. -/
theorem one_div_le_distInt_intCast_div {q : ℕ} {k : ℤ} (hk : ¬(q : ℤ) ∣ k) :
    1 / (q : ℝ) ≤ distInt (k / q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set r := round ((k : ℝ) / q)
  have hne : k - q * r ≠ 0 := fun h ↦ hk ⟨r, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((k - q * r : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  rw [distInt_def, show (k : ℝ) / q - r = ((k - q * r : ℤ) : ℝ) / q by
    push_cast; field_simp, abs_div, abs_of_pos hq']
  exact div_le_div_of_nonneg_right h1 hq'.le

/-! ### Geometric sums -/

/-- Adding a constant `c` to the phase of a finite exponential sum multiplies the sum by `e(c)`. -/
theorem sum_expTwoPiI_add_const {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    ∑ i ∈ s, expTwoPiI (f i + c) = expTwoPiI c * ∑ i ∈ s, expTwoPiI (f i) := by
  simp_rw [expTwoPiI_add, Finset.mul_sum, mul_comm]

/-- Adding a constant `c` to the phase does not change the norm of a finite exponential sum. -/
theorem norm_sum_expTwoPiI_add_const {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    ‖∑ i ∈ s, expTwoPiI (f i + c)‖ = ‖∑ i ∈ s, expTwoPiI (f i)‖ := by
  rw [sum_expTwoPiI_add_const, norm_mul, norm_expTwoPiI, one_mul]

/-- At an integer `β`, `∑_{n=1}^N e(nβ) = N`. -/
theorem sum_expTwoPiI_of_distInt_eq_zero (N : ℕ) {β : ℝ} (hβ : distInt β = 0) :
    ∑ n ∈ Finset.Icc 1 N, expTwoPiI (n * β) = N := by
  obtain ⟨m, rfl⟩ := distInt_eq_zero_iff.1 hβ
  simp [expTwoPiI_natCast_mul]

/-- The geometric sum `∑_{n=1}^N e(nβ) = e(β) (e(Nβ) - 1) / (e(β) - 1)` off the integers. -/
theorem sum_expTwoPiI_eq (N : ℕ) {β : ℝ} (hβ : distInt β ≠ 0) :
    ∑ n ∈ Finset.Icc 1 N, expTwoPiI (n * β) =
      expTwoPiI β * (expTwoPiI (N * β) - 1) / (expTwoPiI β - 1) := by
  have h1 : expTwoPiI β ≠ 1 := mt expTwoPiI_eq_one_iff_distInt_eq_zero.1 hβ
  simp_rw [expTwoPiI_natCast_mul]
  rw [← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico h1 (by omega)]
  ring

/-- An exponential sum at `-β` is the complex conjugate of the sum at `β`. -/
theorem sum_expTwoPiI_mul_neg (s : Finset ℕ) (β : ℝ) :
    ∑ n ∈ s, expTwoPiI (n * -β) = (starRingEnd ℂ) (∑ n ∈ s, expTwoPiI (n * β)) := by
  simp_rw [map_sum, conj_expTwoPiI, mul_neg]

/-- An exponential sum has the same norm at `-β` as at `β`. -/
theorem norm_sum_expTwoPiI_mul_neg (s : Finset ℕ) (β : ℝ) :
    ‖∑ n ∈ s, expTwoPiI (n * -β)‖ = ‖∑ n ∈ s, expTwoPiI (n * β)‖ := by
  rw [sum_expTwoPiI_mul_neg, Complex.norm_conj]

/-- The trivial bound `|∑_{n=1}^N e(nβ)| ≤ N`. -/
theorem norm_sum_expTwoPiI_le_natCast (N : ℕ) (β : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, expTwoPiI (n * β)‖ ≤ N :=
  (norm_sum_le _ _).trans (by simp)

/-- Exact modulus of the geometric sum `∑_{n=1}^N e(nβ)` off the integers:
`‖∑ n ∈ Icc 1 N, e(nβ)‖ = |sin (π N β)| / |sin (π β)|`. -/
theorem norm_sum_Icc_expTwoPiI_eq (N : ℕ) {β : ℝ} (hβ : distInt β ≠ 0) :
    ‖∑ n ∈ Finset.Icc 1 N, expTwoPiI (n * β)‖ =
      |Real.sin (π * N * β)| / |Real.sin (π * β)| := by
  rw [sum_expTwoPiI_eq N hβ]
  simp only [norm_div, norm_mul, norm_expTwoPiI, one_mul, norm_expTwoPiI_sub_one]
  rw [mul_div_mul_left _ _ two_ne_zero, mul_assoc]

/-- Off the integers, `|∑_{n=1}^N e(nβ)| ≤ 1 / (2‖β‖)`. -/
theorem norm_sum_expTwoPiI_le_one_div (N : ℕ) {β : ℝ} (hβ : distInt β ≠ 0) :
    ‖∑ n ∈ Finset.Icc 1 N, expTwoPiI (n * β)‖ ≤ 1 / (2 * distInt β) := by
  have hpos : 0 < 2 * distInt β := by
    have := distInt_nonneg β
    positivity
  have hsin : 2 * distInt β ≤ |Real.sin (π * β)| :=
    distInt_eq_norm β ▸ Real.two_mul_norm_unitAddCircle_le_abs_sin β
  rw [norm_sum_Icc_expTwoPiI_eq N hβ]
  exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) hpos hsin

/-- **The geometric-sum bound** `|∑_{n=1}^N e(nβ)| ≤ min(N, 1 / (2‖β‖))`, with the value `N`
when `‖β‖ = 0`. -/
theorem norm_sum_expTwoPiI_le (N : ℕ) (β : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, expTwoPiI (n * β)‖ ≤
      if distInt β = 0 then (N : ℝ) else min (N : ℝ) (1 / (2 * distInt β)) := by
  split_ifs with hβ
  · exact norm_sum_expTwoPiI_le_natCast N β
  · exact le_min (norm_sum_expTwoPiI_le_natCast N β)
      (norm_sum_expTwoPiI_le_one_div N hβ)

/-- Raising the cap `Y` raises the capped minimum `min(Y, 1 / ‖x‖)`, taken to be `Y` when
`‖x‖ = 0`. -/
theorem ite_min_inv_distInt_le_of_le {x Y Y' : ℝ} (h : Y ≤ Y') :
    (if distInt x = 0 then Y else min Y (distInt x)⁻¹) ≤
      if distInt x = 0 then Y' else min Y' (distInt x)⁻¹ := by
  split_ifs
  exacts [h, min_le_min_right _ h]

/-- Shifting the interval `Ioc M (M + N)` to `Icc 1 N` leaves the modulus of a geometric
exponential sum unchanged for every frequency `β : ℝ`. -/
theorem norm_sum_Ioc_expTwoPiI_shift (M : ℤ) (N : ℕ) (β : ℝ) :
    ‖∑ n ∈ Finset.Ioc M (M + N), expTwoPiI (n * β)‖ =
      ‖∑ k ∈ Finset.Icc 1 N, expTwoPiI (k * β)‖ := by
  rw [Finset.sum_Ioc_int_add_eq_sum_Icc]
  simpa only [Int.cast_add, Int.cast_natCast, add_mul, add_comm (M * β)] using
    norm_sum_expTwoPiI_add_const (Finset.Icc 1 N) (fun k ↦ (k : ℝ) * β) (M * β)

/-- The geometric-sum bound over an interval of naturals:
`|∑_{A < m ≤ B} e(mβ)| ≤ min(B - A, 1 / (2‖β‖))`, with the value `B - A` when `‖β‖ = 0`. -/
theorem norm_sum_Ioc_expTwoPiI_le (A B : ℕ) (β : ℝ) :
    ‖∑ m ∈ Finset.Ioc A B, expTwoPiI (m * β)‖ ≤
      if distInt β = 0 then ((B - A : ℕ) : ℝ)
      else min ((B - A : ℕ) : ℝ) (1 / (2 * distInt β)) := by
  have hshift : ‖∑ m ∈ Finset.Ioc A B, expTwoPiI (m * β)‖ =
      ‖∑ k ∈ Finset.Icc 1 (B - A), expTwoPiI (k * β)‖ := by
    have hIcc : Finset.Icc 1 (B - A) = Finset.Ioc 0 (B - A) := by
      rw [← Nat.zero_add 1, Finset.Icc_add_one_left_eq_Ioc]
    have hlhs : ∑ m ∈ Finset.Ioc A B, expTwoPiI (m * β) =
        ∑ i ∈ Finset.range (B - A), expTwoPiI (((1 + i : ℕ) : ℝ) * β + A * β) := by
      rw [Finset.sum_Ioc_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      push_cast
      ring
    have hrhs : ∑ k ∈ Finset.Icc 1 (B - A), expTwoPiI (k * β) =
        ∑ i ∈ Finset.range (B - A), expTwoPiI (((1 + i : ℕ) : ℝ) * β) := by
      rw [hIcc, Finset.sum_Ioc_eq_sum_range, Nat.sub_zero]
    rw [hlhs, hrhs, norm_sum_expTwoPiI_add_const]
  rw [hshift]
  exact norm_sum_expTwoPiI_le _ β

/-- Exact modulus of a shifted geometric sum off the integers: for `M : ℤ`, `N : ℕ`, and `β : ℝ`
with `distInt β ≠ 0`, `‖∑ n ∈ Ioc M (M + N), e(nβ)‖ = |sin (π N β)| / |sin (π β)|`. -/
theorem norm_sum_Ioc_expTwoPiI_eq (M : ℤ) (N : ℕ) {β : ℝ} (hβ : distInt β ≠ 0) :
    ‖∑ n ∈ Finset.Ioc M (M + N), expTwoPiI (n * β)‖ =
      |Real.sin (π * N * β)| / |Real.sin (π * β)| := by
  rw [norm_sum_Ioc_expTwoPiI_shift, norm_sum_Icc_expTwoPiI_eq N hβ]

/-- Exact modulus of a character-expansion geometric sum: for `1 ≤ b < q`, `M : ℤ`, and `N : ℕ`,
`‖∑ n ∈ Ioc M (M + N), e(b * n / q)‖ = |sin (π * b * N / q)| / sin (π * b / q)`. -/
theorem norm_sum_Ioc_expTwoPiI_mul_div_eq {b q : ℕ} (hb₀ : 1 ≤ b) (hbq : b < q)
    (M : ℤ) (N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + N), expTwoPiI ((b : ℝ) * n / q)‖ =
      |Real.sin (π * b * N / q)| / Real.sin (π * b / q) := by
  have hndvd : ¬(q : ℤ) ∣ (b : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hbq
  have hdist : distInt ((b : ℝ) / q) ≠ 0 := by
    have h := one_div_le_distInt_intCast_div hndvd
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    push_cast at h
    linarith [div_pos one_pos hqpos]
  have heq : ∑ n ∈ Finset.Ioc M (M + N), expTwoPiI ((b : ℝ) * n / q) =
      ∑ n ∈ Finset.Ioc M (M + N), expTwoPiI (n * ((b : ℝ) / q)) :=
    Finset.sum_congr rfl fun n _ ↦ by congr 2; ring
  have hsin_pos : 0 < Real.sin (π * b / q) := by
    simpa only [mul_comm π] using
      sin_mul_pi_div_pos (by exact_mod_cast (by omega : 0 < b)) (by exact_mod_cast hbq)
  have hargN : π * (N : ℝ) * ((b : ℝ) / q) = π * b * N / q := by ring
  have harg1 : π * ((b : ℝ) / q) = π * b / q := by ring
  rw [heq, norm_sum_Ioc_expTwoPiI_eq M N hdist, hargN, harg1, abs_of_pos hsin_pos]

/-! ### Checks -/

example : expTwoPiI (1 / 2) = -1 := by
  rw [expTwoPiI_def, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

example : expTwoPiI (1 / 4) = I := by
  rw [expTwoPiI_def, show 2 * π * I * ((1 / 4 : ℝ) : ℂ) = (π / 2 : ℝ) * I by push_cast; ring,
    Complex.exp_mul_I]
  push_cast
  simp

/-- Mathlib's `round` rounds half up, and `‖1 / 2‖ = 1 / 2`. -/
example : distInt (1 / 2) = 1 / 2 := by
  norm_num [distInt_def, round_eq]

example : distInt (-0.3) = 0.3 := by
  rw [distInt_neg]
  norm_num [distInt_def, round_eq]

example : distInt 7 = 0 := by
  simp

/-- The `if` in `norm_sum_expTwoPiI_le` is needed: at `β = 0` the sum has norm `N`. -/
example (N : ℕ) : ‖∑ n ∈ Finset.Icc 1 N, expTwoPiI (n * 0)‖ = N := by
  simp

end TauCeti

namespace ZMod

open scoped Real

/-- A geometric sum of standard additive-character values at a nonzero frequency `k : ZMod q`
is bounded by `min N (sin (π * k.val / q))⁻¹`. -/
theorem norm_sum_range_stdAddChar_mul_add_le_min {q : ℕ} [NeZero q] (a k : ZMod q)
    (N : ℕ) (hk : k ≠ 0) :
    ‖∑ j ∈ Finset.range N, stdAddChar (k * (a + (j : ZMod q)))‖ ≤
      min (N : ℝ) (Real.sin (π * k.val / q))⁻¹ := by
  have hval_pos : (0 : ℝ) < k.val := Nat.cast_pos.mpr (val_pos.mpr hk)
  have hval_lt : (k.val : ℝ) < q := by exact_mod_cast val_lt k
  have hsin_pos : 0 < Real.sin (π * k.val / q) := by
    simpa only [mul_comm π] using TauCeti.sin_mul_pi_div_pos hval_pos hval_lt
  have hnorm : ‖stdAddChar k - 1‖ = 2 * Real.sin (π * k.val / q) := by
    rw [TauCeti.stdAddChar_eq_expTwoPiI, TauCeti.norm_expTwoPiI_sub_one, ← mul_div_assoc,
      abs_of_pos hsin_pos]
  refine le_min ((norm_sum_le _ _).trans (by simp [stdAddChar_apply])) ?_
  calc
    ‖∑ j ∈ Finset.range N, stdAddChar (k * (a + (j : ZMod q)))‖
      ≤ 2 / ‖stdAddChar k - 1‖ := norm_sum_range_stdAddChar_mul_add_le a k N hk
    _ = (Real.sin (π * k.val / q))⁻¹ := by
        rw [hnorm, div_mul_eq_div_div, div_self two_ne_zero, one_div]

end ZMod
