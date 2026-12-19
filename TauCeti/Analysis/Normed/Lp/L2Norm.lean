/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Basic

/-!
# The `ℓ²` norm of a real function

For a real function `f` on a type, `TauCeti.l2Norm f = √(∑' x, f x ^ 2)` is its `ℓ²` norm. It is
`0` when `f` is not square summable, since the `tsum` is then `0`. For square-summable functions
it is the norm of `f` as an element of Mathlib's Hilbert space `lp (fun _ ↦ ℝ) 2`, which gives the
norm properties and the Cauchy–Schwarz inequality for the pairing `∑' x, f x * h x`.

## Main definitions

* `TauCeti.l2Norm f`: the `ℓ²` norm `√(∑' x, f x ^ 2)` of a real function.

## Main results

* `TauCeti.memℓp_two_iff_summable_sq`: `f` is in `ℓ²` exactly when its squares are summable.
* `TauCeti.l2Norm_eq_norm_lp`: for square-summable `f`, `l2Norm f` is the norm in `lp _ 2`.
* `TauCeti.l2Norm_neg`, `TauCeti.l2Norm_smul`: `‖-f‖₂ = ‖f‖₂` and `‖c • f‖₂ = |c| ‖f‖₂`.
* `TauCeti.l2Norm_eq_zero_iff`, `TauCeti.l2Norm_pos_iff`: for square-summable `f`, `‖f‖₂ = 0`
  exactly when `f = 0`.
* `TauCeti.l2Norm_finsupp_pos`: a nonzero finitely supported `f` has `0 < ‖f‖₂`.
* `TauCeti.summable_mul_of_summable_sq`: the pairing `∑' x, f x * h x` of square-summable
  functions is over a summable family.
* `TauCeti.abs_tsum_mul_le_l2Norm_mul_l2Norm`: the Cauchy–Schwarz inequality
  `|∑' x, f x * h x| ≤ ‖f‖₂ ‖h‖₂`.
* `TauCeti.l2Norm_add_le`: the triangle inequality `‖f + h‖₂ ≤ ‖f‖₂ + ‖h‖₂`.
* `TauCeti.abs_le_l2Norm`: each value of a square-summable `f` is at most `‖f‖₂` in absolute
  value.
* `TauCeti.l2Norm_le_l2Norm_of_abs_le`: `‖f‖₂ ≤ ‖h‖₂` when `|f| ≤ |h|` pointwise and `h` is square
  summable.
* `TauCeti.l2Norm_pi_single`: `‖Pi.single a c‖₂ = |c|`.
* `TauCeti.squareSum`: the extended nonnegative sum of coordinate squares, finite exactly for
  square-summable functions.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

namespace TauCeti

variable {α : Type*}

/-- The `ℓ²` norm `√(∑' x, f x ^ 2)` of a real function `f`. It is `0` if `f` is not square
summable. -/
def l2Norm (f : α → ℝ) : ℝ := √(∑' x, f x ^ 2)

/-- The defining formula of `l2Norm`. -/
theorem l2Norm_def (f : α → ℝ) : l2Norm f = √(∑' x, f x ^ 2) := (rfl)

/-- The `ℓ²` norm is nonnegative. -/
theorem l2Norm_nonneg (f : α → ℝ) : 0 ≤ l2Norm f := by
  rw [l2Norm_def]
  exact Real.sqrt_nonneg _

/-- The square of the `ℓ²` norm is the sum of the squares (both sides are `0` when the squares are
not summable). -/
theorem sq_l2Norm (f : α → ℝ) : l2Norm f ^ 2 = ∑' x, f x ^ 2 := by
  rw [l2Norm_def]
  exact Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- The `ℓ²` norm of the zero function is `0`. -/
@[simp]
theorem l2Norm_zero : l2Norm (0 : α → ℝ) = 0 := by
  simp [l2Norm_def]

/-- The `ℓ²` norm is invariant under negation. -/
@[simp]
theorem l2Norm_neg (f : α → ℝ) : l2Norm (-f) = l2Norm f := by
  simp [l2Norm_def]

/-- The `ℓ²` norm is absolutely homogeneous: `‖c • f‖₂ = |c| ‖f‖₂`. -/
theorem l2Norm_smul (c : ℝ) (f : α → ℝ) : l2Norm (c • f) = |c| * l2Norm f := by
  simp only [l2Norm_def, Pi.smul_apply, smul_eq_mul, mul_pow, tsum_mul_left,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- A real function is in `ℓ²` exactly when its squares are summable. -/
theorem memℓp_two_iff_summable_sq {f : α → ℝ} : Memℓp f 2 ↔ Summable fun x ↦ f x ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp [Real.norm_eq_abs, sq_abs]

/-- For a square-summable real function `f`, `l2Norm f` is the norm of `f` in `lp _ 2`. -/
theorem l2Norm_eq_norm_lp {f : α → ℝ} (hf : Summable fun x ↦ f x ^ 2) :
    l2Norm f = ‖(⟨f, memℓp_two_iff_summable_sq.2 hf⟩ : lp (fun _ : α ↦ ℝ) 2)‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num), l2Norm_def, Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs, sq_abs]

/-- For square-summable `f`, `‖f‖₂ = 0` exactly when `f = 0`. -/
theorem l2Norm_eq_zero_iff {f : α → ℝ} (hf : Summable fun x ↦ f x ^ 2) :
    l2Norm f = 0 ↔ f = 0 := by
  rw [l2Norm_eq_norm_lp hf, norm_eq_zero, lp.eq_zero_iff_coeFn_eq_zero, lp.coe_mk]

/-- For square-summable `f`, `‖f‖₂` is positive exactly when `f ≠ 0`. -/
theorem l2Norm_pos_iff {f : α → ℝ} (hf : Summable fun x ↦ f x ^ 2) :
    0 < l2Norm f ↔ f ≠ 0 := by
  rw [(l2Norm_nonneg f).lt_iff_ne', Ne, l2Norm_eq_zero_iff hf]

/-- A nonzero finitely supported real function has positive `ℓ²` norm. -/
theorem l2Norm_finsupp_pos {f : α →₀ ℝ} (hf : f ≠ 0) : 0 < l2Norm ⇑f :=
  (l2Norm_pos_iff (summable_of_ne_finset_zero (s := f.support) fun _ hx ↦ by
    simp [Finsupp.notMem_support_iff.1 hx])).2
    (FunLike.coe_zero_iff.not.2 hf)

/-- The pointwise product of two square-summable real functions is summable, since
`|f x * h x| ≤ f x ^ 2 + h x ^ 2`. -/
theorem summable_mul_of_summable_sq {f h : α → ℝ} (hf : Summable fun x ↦ f x ^ 2)
    (hh : Summable fun x ↦ h x ^ 2) : Summable fun x ↦ f x * h x :=
  (hf.add hh).of_norm_bounded fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f x| - |h x|), sq_abs (f x), sq_abs (h x)]

/-- **Cauchy–Schwarz inequality** for the `ℓ²` pairing of square-summable real functions:
`|∑' x, f x * h x| ≤ ‖f‖₂ ‖h‖₂`. -/
theorem abs_tsum_mul_le_l2Norm_mul_l2Norm {f h : α → ℝ} (hf : Summable fun x ↦ f x ^ 2)
    (hh : Summable fun x ↦ h x ^ 2) : |∑' x, f x * h x| ≤ l2Norm f * l2Norm h := by
  rw [l2Norm_eq_norm_lp hf, l2Norm_eq_norm_lp hh]
  refine le_of_eq_of_le ?_ (abs_real_inner_le_norm _ _)
  rw [lp.inner_eq_tsum]
  simp [mul_comm]

/-- The **triangle inequality** for the `ℓ²` norm of square-summable real functions. -/
theorem l2Norm_add_le {f h : α → ℝ} (hf : Summable fun x ↦ f x ^ 2)
    (hh : Summable fun x ↦ h x ^ 2) : l2Norm (f + h) ≤ l2Norm f + l2Norm h := by
  have hfh := (memℓp_two_iff_summable_sq.2 hf).add (memℓp_two_iff_summable_sq.2 hh)
  rw [l2Norm_eq_norm_lp hf, l2Norm_eq_norm_lp hh,
    l2Norm_eq_norm_lp (memℓp_two_iff_summable_sq.1 hfh)]
  refine le_of_eq_of_le ?_ (norm_add_le _ _)
  apply congrArg norm
  rw [lp.ext_iff, FunLike.coe_add, lp.coe_mk, lp.coe_mk, lp.coe_mk]

/-- Each value of a square-summable real function is bounded by its `ℓ²` norm:
`|f x| ≤ ‖f‖₂`. -/
theorem abs_le_l2Norm {f : α → ℝ} (hf : Summable fun x ↦ f x ^ 2) (x : α) : |f x| ≤ l2Norm f := by
  rw [l2Norm_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hf.le_tsum x fun _ _ ↦ sq_nonneg _)

/-- The `ℓ²` norm is monotone in the absolute values: if `|f x| ≤ |h x|` for every `x` and `h` is
square summable, then `‖f‖₂ ≤ ‖h‖₂`. -/
theorem l2Norm_le_l2Norm_of_abs_le {f h : α → ℝ} (hh : Summable fun x ↦ h x ^ 2)
    (hfh : ∀ x, |f x| ≤ |h x|) : l2Norm f ≤ l2Norm h := by
  have hle (x : α) : f x ^ 2 ≤ h x ^ 2 := sq_le_sq.2 (hfh x)
  rw [l2Norm_def, l2Norm_def]
  exact Real.sqrt_le_sqrt ((hh.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle).tsum_le_tsum hle hh)

/-- The `ℓ²` norm of `Pi.single a c`, the function with value `c` at `a` and `0` elsewhere, is
`|c|`. -/
@[simp]
theorem l2Norm_pi_single [DecidableEq α] (a : α) (c : ℝ) : l2Norm (Pi.single a c) = |c| := by
  have hsq : (fun x ↦ (Pi.single a c : α → ℝ) x ^ 2) = Pi.single a (c ^ 2) := by
    funext x
    by_cases hx : x = a <;> simp [hx]
  rw [l2Norm_def, hsq, tsum_pi_single, Real.sqrt_sq_eq_abs]

end TauCeti

open scoped ENNReal

/-- The square of the extended norm of a real number is its square embedded in `ENNReal`. -/
theorem Real.eNorm_sq_eq_ofReal_sq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg x)]

namespace TauCeti

variable {iota : Type*}

/-- The extended sum of the squares of a real function. -/
def squareSum (a : iota → ℝ) : ENNReal :=
  ∑' i, ENNReal.ofReal (a i ^ 2)

/-- The defining formula for the extended square sum. -/
theorem squareSum_def (a : iota → ℝ) : squareSum a = ∑' i, ENNReal.ofReal (a i ^ 2) :=
  (rfl)

end TauCeti

namespace TauCeti

variable {iota : Type*}

/-- The extended square sum of the coordinates of an `ℓ²` sequence is its squared norm. -/
@[simp]
theorem squareSum_coe (x : lp (fun _ : iota => ℝ) 2) :
    squareSum x = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [lp.norm_sq_eq_tsum_sq]
  simpa only [squareSum] using
    (ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg (x i))
      (memℓp_two_iff_summable_sq.mp (lp.memℓp x))).symm

/-- Finiteness of the extended square sum implies square summability. -/
theorem memℓp_two_of_squareSum_ne_top {a : iota → ℝ}
    (ha : squareSum a ≠ ∞) : Memℓp a 2 := by
  rw [squareSum_def] at ha
  apply memℓp_two_iff_summable_sq.mpr
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal ha

end TauCeti

namespace TauCeti

variable {iota : Type*}

/-- The extended squared norm of the assembled sequence is the extended square sum. -/
theorem ofReal_norm_ofCoeffs_sq {a : iota → ℝ} (ha : Memℓp a 2) :
    ENNReal.ofReal (‖lp.ofCoeffs 2 a‖ ^ 2) = squareSum a := by
  rw [← squareSum_coe]
  congr 1
  funext i
  exact lp.ofCoeffs_apply ha i

/-- Finiteness of the extended square sum is equivalent to square summability. -/
theorem squareSum_ne_top_iff {a : iota → ℝ} :
    squareSum a ≠ ∞ ↔ Memℓp a 2 := by
  refine ⟨memℓp_two_of_squareSum_ne_top, fun ha ↦ ?_⟩
  rw [← ofReal_norm_ofCoeffs_sq ha]
  exact ENNReal.ofReal_ne_top

end TauCeti
