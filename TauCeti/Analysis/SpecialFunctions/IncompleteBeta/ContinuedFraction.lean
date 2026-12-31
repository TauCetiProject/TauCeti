/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.Pincherle
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Algebra.ContinuedFractions.BackwardRecurrence
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.EulerTransformation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ParameterShift
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Data.Nat.Cast.Basic

/-!
# The continued fraction of the incomplete beta function

For `a, b > 0` and `0 ≤ x < 1` the regularized incomplete beta function has the continued fraction
(DLMF 8.17.22)

`I_x(a, b) = x^a (1 - x)^b / (a Β(a, b)) · 1/(1 + d₁/(1 + d₂/(1 + ⋯)))`,

with (DLMF 8.17.23)

`d_{2m} = m (b - m) x / ((a + 2m - 1) (a + 2m))`,
`d_{2m+1} = -(a + m) (a + b + m) x / ((a + 2m) (a + 2m + 1))`.

The value of the fraction itself is `₂F₁(a + b, 1; a + 1; x)`, for every real `b` and every real `a`
that is not a nonpositive integer. Put `g(n) = ₂F₁(a + b + ⌊n/2⌋, ⌈n/2⌉; a + n; x)`, so that
`g(0) = 1` and `g(1) = ₂F₁(a + b, 1; a + 1; x)`. Gauss's contiguous relation gives
`g(n) = g(n + 1) + d_{n+1} g(n + 2)`. For large `n` the numbers `d_n` are nonpositive and
`-d_{n+1} g(n + 2) ≤ r(n) g(n)` with `r(n) → x < 1`, so that
`(-1)ⁿ d₁ ⋯ d_{n-1} g(n)` is a minimal solution by `TauCeti.isMinimalSolution_of_backward`, and
Pincherle's theorem gives the value.

For `b = m + 1` a positive integer, `d_{2m+2} = 0`. If moreover `a` is not a nonpositive integer,
the denominator of index `2m + 2` is `(1 - x)^(m + 1)` for every real `x`, and for `|x| < 1` every
convergent from this index on with nonzero denominator is equal to the value of the fraction.

In the 1-indexed form `TauCeti.contFrac` the partial denominators are `1` and the partial
numerators are `1, d₁, d₂, …`; they are `Real.incompleteBetaContFracPartNum`.

## Main definitions

* `Real.incompleteBetaContFracPartNum a b x`: the partial numerators `1, d₁, d₂, …`.

## Main results

* `TauCeti.ordinaryHypergeometric_eq_add_incompleteBetaContFracPartNum_mul`: the contiguous
  relations `g(n) = g(n + 1) + d_{n+1} g(n + 2)`.
* `TauCeti.tendsto_convs_ordinaryHypergeometric_add_one`: the fraction converges to
  `₂F₁(a + b, 1; a + 1; x)`.
* `TauCeti.isMinimalSolution_incompleteBetaContFracPartNum`: the minimal solution
  `(-1)ⁿ d₁ ⋯ d_{n-1} g(n)` of the recurrence of its numerators and denominators.
* `TauCeti.tendsto_convs_incompleteBeta` and `TauCeti.tendsto_convs_regularizedIncompleteBeta`:
  DLMF 8.17.22 for `B_x(a, b)` and `I_x(a, b)`.
* `TauCeti.contFrac_convs_incompleteBetaContFracPartNum_natCast_add_one`: the finite identity for
  `b = m + 1`.

## References

* NIST Digital Library of Mathematical Functions, §8.17(v), <https://dlmf.nist.gov/8.17.v>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §11.3, equation (11.35), p. 289.
* A. Cuyt, V. B. Petersen, B. Verdonk, H. Waadeland, W. B. Jones, *Handbook of Continued Fractions
  for Special Functions*, Springer, 2008, equation (18.5.17), p. 385.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

variable {a b x : ℝ}

/-! ### The partial numerators -/

/-- The partial numerators of the continued fraction DLMF 8.17.22 of the incomplete beta function:
`a₁ = 1`, and `aₙ₊₁ = dₙ` for `n ≥ 1`, with `dₙ` as in DLMF 8.17.23. In terms of `m = ⌊n/2⌋`,
`aₙ = -(a + m - 1) (a + b + m - 1) x / ((a + 2m - 2) (a + 2m - 1))` for even `n` and
`aₙ = m (b - m) x / ((a + 2m - 1) (a + 2m))` for odd `n ≥ 3`. The partial denominators are `1`. -/
noncomputable def _root_.Real.incompleteBetaContFracPartNum (a b x : ℝ) (n : ℕ) : ℝ :=
  if n = 1 then 1
  else if Even n then
    -((a + (n / 2 : ℕ) - 1) * (a + b + (n / 2 : ℕ) - 1) * x /
      ((a + 2 * (n / 2 : ℕ) - 2) * (a + 2 * (n / 2 : ℕ) - 1)))
  else (n / 2 : ℕ) * (b - (n / 2 : ℕ)) * x /
    ((a + 2 * (n / 2 : ℕ) - 1) * (a + 2 * (n / 2 : ℕ)))

/-- Defining formula for `Real.incompleteBetaContFracPartNum`. -/
theorem _root_.Real.incompleteBetaContFracPartNum_def (a b x : ℝ) (n : ℕ) :
    Real.incompleteBetaContFracPartNum a b x n =
      if n = 1 then 1
      else if Even n then
        -((a + (n / 2 : ℕ) - 1) * (a + b + (n / 2 : ℕ) - 1) * x /
          ((a + 2 * (n / 2 : ℕ) - 2) * (a + 2 * (n / 2 : ℕ) - 1)))
      else (n / 2 : ℕ) * (b - (n / 2 : ℕ)) * x /
        ((a + 2 * (n / 2 : ℕ) - 1) * (a + 2 * (n / 2 : ℕ))) := (rfl)

/-- The first partial numerator is `1`. -/
@[simp]
theorem _root_.Real.incompleteBetaContFracPartNum_one (a b x : ℝ) :
    Real.incompleteBetaContFracPartNum a b x 1 = 1 := by
  simp [Real.incompleteBetaContFracPartNum]

/-- The partial numerator of index `2m + 2` is
`d_{2m+1} = -(a + m) (a + b + m) x / ((a + 2m) (a + 2m + 1))` (DLMF 8.17.23). -/
@[simp]
theorem _root_.Real.incompleteBetaContFracPartNum_two_mul_add_two (a b x : ℝ) (m : ℕ) :
    Real.incompleteBetaContFracPartNum a b x (2 * m + 2) =
      -((a + m) * (a + b + m) * x / ((a + 2 * m) * (a + 2 * m + 1))) := by
  rw [Real.incompleteBetaContFracPartNum, ite_eq_right (by omega), ite_eq_left ⟨m + 1, by ring⟩,
    show (2 * m + 2) / 2 = m + 1 by omega]
  push_cast
  ring_nf

/-- The partial numerator of index `2m + 3` is
`d_{2m+2} = (m + 1) (b - (m + 1)) x / ((a + 2m + 1) (a + 2m + 2))` (DLMF 8.17.23). -/
@[simp]
theorem _root_.Real.incompleteBetaContFracPartNum_two_mul_add_three (a b x : ℝ) (m : ℕ) :
    Real.incompleteBetaContFracPartNum a b x (2 * m + 3) =
      (m + 1) * (b - (m + 1)) * x / ((a + 2 * m + 1) * (a + 2 * m + 2)) := by
  rw [Real.incompleteBetaContFracPartNum, ite_eq_right (by omega),
    ite_eq_right (by simp [parity_simps]), show (2 * m + 3) / 2 = m + 1 by omega]
  push_cast
  ring_nf

/-- At `x = 0` every partial numerator after the first vanishes. -/
@[simp]
theorem _root_.Real.incompleteBetaContFracPartNum_zero_right (a b : ℝ) {n : ℕ} (hn : n ≠ 1) :
    Real.incompleteBetaContFracPartNum a b 0 n = 0 := by
  simp [Real.incompleteBetaContFracPartNum, hn]

/-! ### The backward recurrence -/

/-- The solution `g(n) = ₂F₁(a + b + ⌊n/2⌋, ⌈n/2⌉; a + n; x)` of the backward recurrence
`g(n) = g(n + 1) + d_{n+1} g(n + 2)`. -/
private noncomputable def contFracAux (a b x : ℝ) (n : ℕ) : ℝ :=
  ₂F₁ (a + b + (n / 2 : ℕ)) (((n + 1) / 2 : ℕ) : ℝ) (a + n) x

private theorem contFracAux_two_mul (a b x : ℝ) (m : ℕ) :
    contFracAux a b x (2 * m) = ₂F₁ (a + b + m) (m : ℝ) (a + 2 * m) x := by
  rw [contFracAux, show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega, Nat.cast_mul,
    Nat.cast_ofNat]

private theorem contFracAux_two_mul_add_one (a b x : ℝ) (m : ℕ) :
    contFracAux a b x (2 * m + 1) = ₂F₁ (a + b + m) (m + 1 : ℝ) (a + 2 * m + 1) x := by
  rw [contFracAux, show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  push_cast
  rw [← add_assoc a]

/-- `contFracAux` at `2m + 2`, with the parameters written as shifts of those at `2m`. -/
private theorem contFracAux_two_mul_add_two (a b x : ℝ) (m : ℕ) :
    contFracAux a b x (2 * m + 2) = ₂F₁ (a + b + m + 1) (m + 1 : ℝ) (a + 2 * m + 2) x := by
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, contFracAux_two_mul]
  push_cast
  ring_nf

/-- `contFracAux` at `2m + 3`, with the parameters written as shifts of those at `2m + 1`. -/
private theorem contFracAux_two_mul_add_three (a b x : ℝ) (m : ℕ) :
    contFracAux a b x (2 * m + 3) =
      ₂F₁ (a + b + m + 1) (m + 1 + 1 : ℝ) (a + 2 * m + 1 + 2) x := by
  rw [show 2 * m + 3 = 2 * (m + 1) + 1 by ring, contFracAux_two_mul_add_one]
  push_cast
  ring_nf

private theorem contFracAux_zero (a b x : ℝ) : contFracAux a b x 0 = 1 := by
  have h := contFracAux_two_mul a b x 0
  rw [mul_zero] at h
  rw [h, ordinaryHypergeometric_symm]
  simpa using ordinaryHypergeometric_neg_nat_eq_sum (𝔸 := ℝ) 0 (a + b + (0 : ℕ)) (a + 2 * (0 : ℕ)) x

private theorem contFracAux_one (a b x : ℝ) :
    contFracAux a b x 1 = ₂F₁ (a + b) 1 (a + 1) x := by
  simpa using contFracAux_two_mul_add_one a b x 0

/-- Gauss's contiguous relation for `contFracAux`. -/
private theorem contFracAux_eq (b : ℝ) {n : ℕ} (ha : ∀ k : ℕ, a + n ≠ -k) (hx : |x| < 1) :
    contFracAux a b x n = 1 * contFracAux a b x (n + 1) +
      Real.incompleteBetaContFracPartNum a b x (n + 2) * contFracAux a b x (n + 2) := by
  rw [← Real.norm_eq_abs] at hx
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · have h := ordinaryHypergeometric_add_one_add_one_sub (a + b + m) (m : ℝ) (c := a + 2 * m)
      (by simpa using ha) hx
    rw [Real.incompleteBetaContFracPartNum_two_mul_add_two, contFracAux_two_mul,
      contFracAux_two_mul_add_one, contFracAux_two_mul_add_two]
    rw [smul_eq_mul] at h
    linear_combination -h
  · have h := ordinaryHypergeometric_add_one_add_one_sub (m + 1 : ℝ) (a + b + m)
      (c := a + 2 * m + 1)
      (by simpa [add_assoc] using ha) hx
    rw [ordinaryHypergeometric_symm (m + 1 : ℝ), ordinaryHypergeometric_symm (m + 1 : ℝ),
      ordinaryHypergeometric_symm (m + 1 + 1 : ℝ), show a + 2 * m + 1 + 1 = a + 2 * m + 2 by ring,
      smul_eq_mul] at h
    rw [show 2 * m + 1 + 2 = 2 * m + 3 by ring, show 2 * m + 1 + 1 = 2 * m + 2 by ring,
      Real.incompleteBetaContFracPartNum_two_mul_add_three, contFracAux_two_mul_add_one,
      contFracAux_two_mul_add_two, contFracAux_two_mul_add_three]
    linear_combination -h

/-- **The contiguous relations behind DLMF 8.17.22.** With
`g(n) = ₂F₁(a + b + ⌊n/2⌋, ⌈n/2⌉; a + n; x)` and `dₙ` as in DLMF 8.17.23,
`g(n) = g(n + 1) + d_{n+1} g(n + 2)` for `|x| < 1`, real `b` and real `a` such that the lower
parameter `a + n` of `g(n)` is not a nonpositive integer. -/
theorem ordinaryHypergeometric_eq_add_incompleteBetaContFracPartNum_mul {n : ℕ}
    (ha : ∀ k : ℕ, a + n ≠ -k) (b : ℝ) (hx : |x| < 1) :
    ₂F₁ (a + b + (n / 2 : ℕ)) (((n + 1) / 2 : ℕ) : ℝ) (a + n) x =
      ₂F₁ (a + b + ((n + 1) / 2 : ℕ)) (((n + 2) / 2 : ℕ) : ℝ) (a + (n + 1)) x +
        Real.incompleteBetaContFracPartNum a b x (n + 2) *
          ₂F₁ (a + b + ((n + 2) / 2 : ℕ)) (((n + 3) / 2 : ℕ) : ℝ) (a + (n + 2)) x := by
  simpa only [contFracAux, one_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
    contFracAux_eq b ha hx

/-- The bound `TauCeti.mul_ordinaryHypergeometric_add_one_add_one_add_two_le` for two parameter
shifts, multiplied by the nonnegative factor `(C - B) x / (C (C + 1))` so that the coefficient of
Gauss's contiguous relation appears. -/
private theorem mul_contiguous_coeff_mul_le {A B C : ℝ} (hA : 0 ≤ A) (hAC : A ≤ C + 1) (hB : 0 ≤ B)
    (hBC : B ≤ C) (hC : 0 < C) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    B * (A * (C - B) * x / (C * (C + 1)) * ₂F₁ (A + 1) (B + 1) (C + 2) x) ≤
      (C - B) * x * ₂F₁ A B C x := by
  calc B * (A * (C - B) * x / (C * (C + 1)) * ₂F₁ (A + 1) (B + 1) (C + 2) x)
      = (C - B) * x / (C * (C + 1)) * (A * B * ₂F₁ (A + 1) (B + 1) (C + 2) x) := by ring
    _ ≤ (C - B) * x / (C * (C + 1)) * (C * (C + 1) * ₂F₁ A B C x) :=
        mul_le_mul_of_nonneg_left
          (mul_ordinaryHypergeometric_add_one_add_one_add_two_le hA hAC hB hBC hx0 hx1)
          (div_nonneg (mul_nonneg (sub_nonneg.2 hBC) hx0) (by positivity))
    _ = (C - B) * x * ₂F₁ A B C x := by field_simp

/-- The inequalities between `a`, `b`, `x` and `m` used below hold for large `m`. -/
private theorem largeIndex_bounds (hx0 : 0 ≤ x) (hx1 : x < 1) {m : ℝ} (hm : 0 ≤ m)
    (hn : |a| + 2 * |b| + 1 ≤ (1 - x) / 2 * m) :
    0 < m ∧ 0 < a + m ∧ b < m + 1 ∧ 0 < a + b + m ∧ (a + m) * x ≤ (1 + x) / 2 * m ∧
      (m + 1 - b) * x ≤ (1 + x) / 2 * (a + b + m) := by
  have hmul (t : ℝ) : |t * x| ≤ |t| := by
    rw [abs_mul, abs_of_nonneg hx0]
    exact mul_le_of_le_one_right (abs_nonneg t) hx1.le
  have ha := abs_le.1 (le_refl |a|)
  have hb := abs_le.1 (le_refl |b|)
  have hax := abs_le.1 (hmul a)
  have hbx := abs_le.1 (hmul b)
  have hxm := mul_nonneg hx0 hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- From `B u ≤ D x F` and `D x ≤ ρ B` with `B > 0` it follows that `u ≤ ρ F`. -/
private theorem le_mul_of_mul_le_mul {B D F u ρ : ℝ} (hB : 0 < B) (hF : 0 ≤ F)
    (h : B * u ≤ D * x * F) (hD : D * x ≤ ρ * B) : u ≤ ρ * F :=
  le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right hD hF]) hB

/-- The hypotheses of `TauCeti.isMinimalSolution_of_backward` at a large even index, with the
constant `ρ = (1 + x)/2`. -/
private theorem contFracAux_bounds_even (hx0 : 0 ≤ x) (hx1 : x < 1) {m : ℕ}
    (hn : |a| + 2 * |b| + 1 ≤ (1 - x) / 2 * m) :
    0 < contFracAux a b x (2 * m) ∧ Real.incompleteBetaContFracPartNum a b x (2 * m + 2) ≤ 0 ∧
      -Real.incompleteBetaContFracPartNum a b x (2 * m + 2) * contFracAux a b x (2 * m + 2) ≤
        (1 + x) / 2 * contFracAux a b x (2 * m) := by
  obtain ⟨hm, ham, hbm, habm, hD, -⟩ := largeIndex_bounds hx0 hx1 m.cast_nonneg hn
  have hpos : 0 < contFracAux a b x (2 * m) := by
    rw [contFracAux_two_mul]
    exact zero_lt_one.trans_le (one_le_ordinaryHypergeometric habm.le hm.le (by linarith) hx0 hx1)
  refine ⟨hpos, ?_, le_mul_of_mul_le_mul (x := x) hm hpos.le (D := a + 2 * m - m) ?_ (by linarith)⟩
  · rw [Real.incompleteBetaContFracPartNum_two_mul_add_two]
    exact neg_nonpos.2 (div_nonneg (mul_nonneg (mul_nonneg ham.le habm.le) hx0)
      (mul_nonneg (by linarith) (by linarith)))
  · have h := mul_contiguous_coeff_mul_le (A := a + b + m) (B := m) (C := a + 2 * m)
      habm.le (by linarith) hm.le (by linarith) (by linarith) hx0 hx1
    rw [Real.incompleteBetaContFracPartNum_two_mul_add_two, contFracAux_two_mul,
      contFracAux_two_mul_add_two]
    convert h using 2
    ring

/-- The hypotheses of `TauCeti.isMinimalSolution_of_backward` at a large odd index, with the
constant `ρ = (1 + x)/2`. -/
private theorem contFracAux_bounds_odd (hx0 : 0 ≤ x) (hx1 : x < 1) {m : ℕ}
    (hn : |a| + 2 * |b| + 1 ≤ (1 - x) / 2 * m) :
    0 < contFracAux a b x (2 * m + 1) ∧ Real.incompleteBetaContFracPartNum a b x (2 * m + 3) ≤ 0 ∧
      -Real.incompleteBetaContFracPartNum a b x (2 * m + 3) * contFracAux a b x (2 * m + 3) ≤
        (1 + x) / 2 * contFracAux a b x (2 * m + 1) := by
  obtain ⟨hm, ham, hbm, habm, -, hD⟩ := largeIndex_bounds hx0 hx1 m.cast_nonneg hn
  have hpos : 0 < contFracAux a b x (2 * m + 1) := by
    rw [contFracAux_two_mul_add_one]
    exact zero_lt_one.trans_le
      (one_le_ordinaryHypergeometric habm.le (by linarith) (by linarith) hx0 hx1)
  refine ⟨hpos, ?_, le_mul_of_mul_le_mul (x := x) habm hpos.le
    (D := a + 2 * m + 1 - (a + b + m)) ?_ (by linarith)⟩
  · rw [Real.incompleteBetaContFracPartNum_two_mul_add_three]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) hx0)
      (mul_nonneg (by linarith) (by linarith))
  · have h := mul_contiguous_coeff_mul_le (A := m + 1) (B := a + b + m) (C := a + 2 * m + 1)
      (by linarith) (by linarith) habm.le (by linarith) (by linarith) hx0 hx1
    rw [ordinaryHypergeometric_symm (m + 1 : ℝ), ordinaryHypergeometric_symm (m + 1 + 1 : ℝ)] at h
    rw [Real.incompleteBetaContFracPartNum_two_mul_add_three, contFracAux_two_mul_add_one,
      contFracAux_two_mul_add_three]
    convert h using 2
    ring

/-- The hypotheses of `TauCeti.isMinimalSolution_of_backward` hold for large `n`, with the
constant `ρ = (1 + x)/2`. -/
private theorem eventually_contFracAux_bounds (a b : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∀ᶠ n in atTop, 0 < contFracAux a b x n ∧ Real.incompleteBetaContFracPartNum a b x (n + 2) ≤ 0 ∧
      -Real.incompleteBetaContFracPartNum a b x (n + 2) * contFracAux a b x (n + 2) ≤
        (1 + x) / 2 * contFracAux a b x n := by
  have h : ∀ᶠ n : ℕ in atTop, |a| + 2 * |b| + 1 ≤ (1 - x) / 2 * (n / 2 : ℕ) :=
    (Nat.tendsto_div_const_atTop two_ne_zero).eventually
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)).eventually_ge_atTop _)
  filter_upwards [h] with n hn
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · rw [show 2 * m / 2 = m by omega] at hn
    exact contFracAux_bounds_even hx0 hx1 hn
  · rw [show (2 * m + 1) / 2 = m by omega] at hn
    exact contFracAux_bounds_odd hx0 hx1 hn

/-! ### Convergence -/

/-- **The minimal solution belonging to DLMF 8.17.22.** For `0 ≤ x < 1`, real `b` and real `a` not a
nonpositive integer, `f(n) = (-1)ⁿ d₁ ⋯ d_{n-1} ₂F₁(a + b + ⌊n/2⌋, ⌈n/2⌉; a + n; x)` is a minimal
solution of the recurrence `y(n + 1) = y(n) + d_{n-1} y(n - 1)` (`d₀ = 1`) of the numerators and
denominators of the fraction. -/
theorem isMinimalSolution_incompleteBetaContFracPartNum (ha : ∀ k : ℕ, a ≠ -k) (b : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    IsMinimalSolution (Real.incompleteBetaContFracPartNum a b x) (fun _ => 1) fun n =>
      (-1) ^ n * (∏ j ∈ Finset.Icc 1 n, Real.incompleteBetaContFracPartNum a b x j) *
        ₂F₁ (a + b + (n / 2 : ℕ)) (((n + 1) / 2 : ℕ) : ℝ) (a + n) x := by
  have hbounds := eventually_contFracAux_bounds a b hx0 hx1
  simpa only [contFracAux] using isMinimalSolution_of_backward (b := fun _ => 1) (ρ := (1 + x) / 2)
    (fun n => contFracAux_eq b (add_natCast_ne_neg_natCast ha n) (by rwa [abs_of_nonneg hx0]))
    (by simp [contFracAux_zero]) (hbounds.mono fun _ h => h.1)
    (by rw [← map_add_atTop_eq_nat 2, eventually_map]; exact hbounds.mono fun _ h => h.2.1)
    (by linarith) (hbounds.mono fun _ h => h.2.2)

/-- **The continued fraction DLMF 8.17.22**, as a statement about its value: for `0 ≤ x < 1`, real
`b` and real `a` not a nonpositive integer, the fraction `1/(1 + d₁/(1 + d₂/(1 + ⋯)))` converges to
`₂F₁(a + b, 1; a + 1; x)`, with eventually nonzero denominators. -/
theorem tendsto_convs_ordinaryHypergeometric_add_one (ha : ∀ k : ℕ, a ≠ -k) (b : ℝ) (hx0 : 0 ≤ x)
    (hx1 : x < 1) :
    (∀ᶠ n in atTop, (contFrac (Real.incompleteBetaContFracPartNum a b x) fun _ => 1).dens n ≠ 0) ∧
      Tendsto (contFrac (Real.incompleteBetaContFracPartNum a b x) fun _ => 1).convs atTop
        (𝓝 (₂F₁ (a + b) 1 (a + 1) x)) := by
  have h : IsMinimalSolution (Real.incompleteBetaContFracPartNum a b x) (fun _ => 1) fun n =>
      (-1) ^ n * (∏ j ∈ Finset.Icc 1 n, Real.incompleteBetaContFracPartNum a b x j) *
        contFracAux a b x n := by
    simpa only [contFracAux] using isMinimalSolution_incompleteBetaContFracPartNum ha b hx0 hx1
  simpa [contFracAux_zero, contFracAux_one] using
    tendsto_convs_of_isMinimalSolution h (by simp [contFracAux_zero])

/-- **The continued fraction of the incomplete beta function** (DLMF 8.17.22 without the factor
`1/Β(a, b)`): for `a > 0`, real `b` and `0 ≤ x < 1`, the denominators of the fraction are eventually
nonzero and `x^a (1 - x)^b / a` times its convergents tend to `B_x(a, b)`. -/
theorem tendsto_convs_incompleteBeta (ha : 0 < a) (b : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∀ᶠ n in atTop, (contFrac (Real.incompleteBetaContFracPartNum a b x) fun _ => 1).dens n ≠ 0) ∧
      Tendsto (fun n => x ^ a * (1 - x) ^ b / a *
          (contFrac (Real.incompleteBetaContFracPartNum a b x) fun _ => 1).convs n) atTop
        (𝓝 (incompleteBeta a b x)) := by
  have h := tendsto_convs_ordinaryHypergeometric_add_one (Real.ne_neg_natCast_of_pos ha) b hx0 hx1
  rw [incompleteBeta_eq_hypergeometric_euler ha.le b (by rwa [abs_of_nonneg hx0])]
  exact ⟨h.1, h.2.const_mul _⟩

/-- **The continued fraction of the regularized incomplete beta function** (DLMF 8.17.22): for
`a, b > 0` and `0 ≤ x < 1`, the denominators of the fraction are eventually nonzero and
`x^a (1 - x)^b / (a Β(a, b))` times its convergents tend to `I_x(a, b)`. -/
theorem tendsto_convs_regularizedIncompleteBeta (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x)
    (hx1 : x < 1) :
    (∀ᶠ n in atTop, (contFrac (Real.incompleteBetaContFracPartNum a b x) fun _ => 1).dens n ≠ 0) ∧
      Tendsto (fun n => x ^ a * (1 - x) ^ b / (a * ProbabilityTheory.beta a b) *
          (contFrac (Real.incompleteBetaContFracPartNum a b x) fun _ => 1).convs n) atTop
        (𝓝 (regularizedIncompleteBeta a b x)) := by
  have h := tendsto_convs_incompleteBeta ha b hx0 hx1
  rw [regularizedIncompleteBeta_eq_incompleteBeta_div_of_mem_Icc ha hb ⟨hx0, hx1.le⟩]
  refine ⟨h.1, (h.2.div_const (ProbabilityTheory.beta a b)).congr fun n => ?_⟩
  rw [← div_div]
  ring

/-! ### Terminating cases -/

/-- For `b = m + 1` the partial numerator of index `2m + 3`, which is `d_{2b}` of DLMF 8.17.23,
vanishes. -/
theorem _root_.Real.incompleteBetaContFracPartNum_natCast_add_one (a x : ℝ) (m : ℕ) :
    Real.incompleteBetaContFracPartNum a (m + 1) x (2 * m + 3) = 0 := by
  simp

/-- The denominators of the fraction DLMF 8.17.22 are polynomials in `x`. -/
private theorem exists_polynomial_contFrac_dens (a b : ℝ) (n : ℕ) :
    ∃ p : Polynomial ℝ, ∀ x : ℝ,
      (contFrac (Real.incompleteBetaContFracPartNum a b x) fun _ => 1).dens n = p.eval x := by
  have hd (x : ℝ) (n : ℕ) : Real.incompleteBetaContFracPartNum a b x (n + 2) =
      Real.incompleteBetaContFracPartNum a b 1 (n + 2) * x := by
    simp only [Real.incompleteBetaContFracPartNum]
    split_ifs <;> first | omega | ring
  have hrec (x : ℝ) := contFrac_contsAux_b_recurrence (Real.incompleteBetaContFracPartNum a b x)
    fun _ => 1
  simp only [contFrac_dens_eq]
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, fun x => by simp⟩
  | one => exact ⟨1, fun x => by simp [(hrec x).eq le_rfl]⟩
  | more n hp hq =>
    obtain ⟨p, hp⟩ := hp
    obtain ⟨q, hq⟩ := hq
    refine ⟨q + Polynomial.C (Real.incompleteBetaContFracPartNum a b 1 (n + 2)) *
      Polynomial.X * p, fun x => ?_⟩
    simp [(hrec x).eq (show 1 ≤ n + 2 by omega), hp, hq, hd x n]

/-- The case `|x| < 1` of `contFrac_dens_incompleteBetaContFracPartNum_natCast_add_one`, from the
value `(1 - x)^(-b)` of `₂F₁(a + 2b, b; a + 2b; x)`. -/
private theorem contFrac_dens_natCast_add_one_of_abs_lt_one (ha : ∀ k : ℕ, a ≠ -k) (m : ℕ)
    (hx : |x| < 1) :
    (contFrac (Real.incompleteBetaContFracPartNum a (m + 1) x) fun _ => 1).dens (2 * m + 2) =
      (1 - x) ^ (m + 1) := by
  have hx' : 0 < 1 - x := by linarith [(abs_lt.1 hx).2]
  have h := contFrac_dens_mul_eq_of_partNum_eq_zero (b := fun _ => 1)
    (fun n _ => contFracAux_eq (m + 1 : ℝ) (add_natCast_ne_neg_natCast ha n) hx)
    (Real.incompleteBetaContFracPartNum_natCast_add_one a x m)
  have hc : ∀ k : ℕ, a + 2 * (m + 1 : ℕ) ≠ -k := by
    exact_mod_cast add_natCast_ne_neg_natCast ha (2 * (m + 1))
  have hF : ₂F₁ (a + (m + 1) + (m + 1 : ℕ)) ((m + 1 : ℕ) : ℝ) (a + 2 * (m + 1 : ℕ)) x =
      ((1 - x) ^ (m + 1))⁻¹ := by
    have h0 : a + 2 * (m + 1 : ℕ) - (a + (m + 1) + (m + 1 : ℕ)) = -((0 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [Real.ordinaryHypergeometric_euler _ _ hc hx, h0,
      ordinaryHypergeometric_neg_nat_eq_sum, Nat.cast_zero, neg_zero, zero_sub,
      Real.rpow_neg hx'.le, Real.rpow_natCast]
    simp
  rw [contFracAux_zero, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, contFracAux_two_mul, hF] at h
  exact eq_of_mul_inv_eq_one h

/-- For `b = m + 1`, real `a` not a nonpositive integer and every real `x`, the denominator of index
`2b = 2m + 2` of the fraction DLMF 8.17.22 is `(1 - x)^b`. -/
theorem contFrac_dens_incompleteBetaContFracPartNum_natCast_add_one (ha : ∀ k : ℕ, a ≠ -k)
    (m : ℕ) (x : ℝ) :
    (contFrac (Real.incompleteBetaContFracPartNum a (m + 1) x) fun _ => 1).dens (2 * m + 2) =
      (1 - x) ^ (m + 1) := by
  obtain ⟨p, hp⟩ := exists_polynomial_contFrac_dens a (m + 1) (2 * m + 2)
  have h : p = (1 - Polynomial.X) ^ (m + 1) := by
    refine p.eq_of_infinite_eval_eq _ ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono
      fun y hy => ?_)
    simp [← hp, contFrac_dens_natCast_add_one_of_abs_lt_one ha m (abs_lt.2 hy)]
  simp [hp, h]

/-- **The finite identity for integral `b`** (DLMF 8.17.22 for `b = m + 1`): for real `a` not a
nonpositive integer and `|x| < 1`, the convergent of index `2b = 2m + 2` of the fraction is exactly
`₂F₁(a + b, 1; a + 1; x)`. -/
theorem contFrac_convs_incompleteBetaContFracPartNum_natCast_add_one (ha : ∀ k : ℕ, a ≠ -k)
    (m : ℕ) (hx : |x| < 1) :
    (contFrac (Real.incompleteBetaContFracPartNum a (m + 1) x) fun _ => 1).convs (2 * m + 2) =
      ₂F₁ (a + (m + 1)) 1 (a + 1) x := by
  rw [contFrac_convs_eq_of_partNum_eq_zero (b := fun _ => 1)
    (fun n _ => contFracAux_eq (m + 1 : ℝ) (add_natCast_ne_neg_natCast ha n) hx)
    (by simp [contFracAux_zero]) (Real.incompleteBetaContFracPartNum_natCast_add_one a x m)]
  simp [contFracAux_zero, contFracAux_one]

/-- For `b = m + 1`, real `a` not a nonpositive integer and `|x| < 1`, every convergent of index
`n ≥ 2b = 2m + 2` of the fraction DLMF 8.17.22 whose denominator is nonzero is exactly
`₂F₁(a + b, 1; a + 1; x)`. -/
theorem contFrac_convs_incompleteBetaContFracPartNum_natCast_add_one_of_le
    (ha : ∀ k : ℕ, a ≠ -k) (m : ℕ) (hx : |x| < 1) {n : ℕ} (hn : 2 * m + 2 ≤ n)
    (hBn : (contFrac (Real.incompleteBetaContFracPartNum a (m + 1) x) fun _ => 1).dens n ≠ 0) :
    (contFrac (Real.incompleteBetaContFracPartNum a (m + 1) x) fun _ => 1).convs n =
      ₂F₁ (a + (m + 1)) 1 (a + 1) x := by
  rw [contFrac_convs_stable_of_partNum_eq_zero (N := 2 * m + 3) (by omega)
    (Real.incompleteBetaContFracPartNum_natCast_add_one a x m) hn hBn]
  exact contFrac_convs_incompleteBetaContFracPartNum_natCast_add_one ha m hx

/-- At `x = 0` every convergent of positive index of the fraction DLMF 8.17.22 is `1`. -/
@[simp]
theorem _root_.Real.contFrac_convs_incompleteBetaContFracPartNum_zero_right (a b : ℝ) {n : ℕ}
    (hn : n ≠ 0) :
    (contFrac (Real.incompleteBetaContFracPartNum a b 0) fun _ => 1).convs n = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h0 (k : ℕ) : Real.incompleteBetaContFracPartNum a b 0 (k + 2) = 0 :=
    Real.incompleteBetaContFracPartNum_zero_right a b (by omega)
  simpa using contFrac_convs_eq_of_partNum_eq_zero (b := fun _ => 1) (g := fun _ => (1 : ℝ))
    (fun k _ => by simp [h0]) one_ne_zero (h0 n)

end TauCeti
