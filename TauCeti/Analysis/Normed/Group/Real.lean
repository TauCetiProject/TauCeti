/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real

/-!
# Norms of real numbers

`Real.enorm_sq_eq_ofReal_sq` converts a squared extended norm into the nonnegative
real square embedded in `ℝ≥0∞`, for use in lower-integral energy identities, and
`Real.coe_nnNorm_sq` and `Real.nnNorm_sq` write a squared nonnegative norm as the square, in `ℝ`
and in `ℝ≥0`.
`Real.eNorm_ofNat` evaluates the extended norm of a numeral, as a simp lemma.
`Filter.Eventually.norm_inv_le_inv` bounds the reciprocal of a real function that is eventually
bounded below by a positive constant.
`TauCeti.mul_nnnorm_inv_le_of_le_mul`, `TauCeti.coe_mul_nnnorm_inv_mul_le_of_le_mul` and
`TauCeti.coe_mul_nnnorm_inv_eq_div` evaluate and bound the constant `X * ‖λ⁻¹‖₊` obtained by scaling
a bound `X` by `λ⁻¹`, as when a Hölder function is divided by `λ`.
-/

public section

open scoped ENNReal NNReal

namespace Real

/-- The extended norm of a numeral `n ≥ 2` in `ℝ` is that numeral in `ℝ≥0∞`. -/
@[simp 1100] theorem eNorm_ofNat (n : ℕ) [n.AtLeastTwo] : ‖(ofNat(n) : ℝ)‖ₑ = ofNat(n) :=
  eNorm_natCast n

/-- The squared extended norm of a real number is its square embedded in `ℝ≥0∞`. -/
theorem enorm_sq_eq_ofReal_sq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

/-- The squared nonnegative norm of a real number, cast to `ℝ`, is its square. -/
theorem coe_nnNorm_sq (x : ℝ) : ((‖x‖₊ ^ 2 : ℝ≥0) : ℝ) = x ^ 2 := by
  simp

/-- The squared nonnegative norm of a real number is its square, as an element of `ℝ≥0`. This is
the form in which `HasSubgaussianMGF.const_mul` scales a variance proxy. -/
theorem nnNorm_sq (x : ℝ) : ‖x‖₊ ^ 2 = ⟨x ^ 2, sq_nonneg x⟩ :=
  NNReal.eq (coe_nnNorm_sq x)

end Real

namespace Filter.Eventually

/-- If `λ ≤ a` eventually along a filter, with `λ > 0`, then `‖a⁻¹‖ ≤ λ⁻¹` eventually. -/
theorem norm_inv_le_inv {α : Type*} {l : Filter α} {a : α → ℝ} {lam : ℝ}
    (ha : ∀ᶠ t in l, lam ≤ a t) (hlam : 0 < lam) : ∀ᶠ t in l, ‖(a t)⁻¹‖ ≤ lam⁻¹ :=
  ha.mono fun t ht => by
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (hlam.trans_le ht)]
    exact inv_anti₀ hlam ht

end Filter.Eventually

namespace TauCeti

/-- For `λ > 0`, a bound `X s ≤ M λ` gives the bound `(X ‖λ⁻¹‖₊) s ≤ M`. This is the form needed
when a function with Hölder constant `X` is divided by `λ`, which multiplies the constant by
`‖λ⁻¹‖₊`. -/
theorem coe_mul_nnnorm_inv_mul_le_of_le_mul {X : ℝ≥0} {s M lam : ℝ} (hlam : 0 < lam)
    (h : X * s ≤ M * lam) : ((X * ‖lam⁻¹‖₊ : ℝ≥0) : ℝ) * s ≤ M := by
  simpa [abs_of_pos hlam, mul_right_comm _ lam⁻¹, mul_inv_le_iff₀ hlam] using h

/-- The `ℝ≥0` form of `TauCeti.coe_mul_nnnorm_inv_mul_le_of_le_mul`: a bound `X ≤ M λ` gives
`X ‖λ⁻¹‖₊ ≤ M`, with no sign assumption on `λ`. -/
theorem mul_nnnorm_inv_le_of_le_mul {X M : ℝ≥0} {lam : ℝ}
    (h : (X : ℝ) ≤ M * lam) : X * ‖lam⁻¹‖₊ ≤ M := by
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, abs_inv]
  exact mul_inv_le_of_le_mul₀ (abs_nonneg lam) M.coe_nonneg
    (h.trans (mul_le_mul_of_nonneg_left (le_abs_self lam) M.coe_nonneg))

/-- For `λ ≥ 0`, the constant `X ‖λ⁻¹‖₊` produced by dividing by `λ` is `X / λ` as a real number. -/
theorem coe_mul_nnnorm_inv_eq_div {lam : ℝ} (hlam : 0 ≤ lam) (X : ℝ≥0) :
    ((X * ‖lam⁻¹‖₊ : ℝ≥0) : ℝ) = X / lam := by
  simp [abs_of_nonneg hlam, div_eq_mul_inv]

end TauCeti
