/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Dual
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Isometry
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Hermitian lines over `ℚ(i)`: `⟨1⟩ ≇ ⟨3⟩`

Over `E = ℚ(i)`, modelled as `QuadraticAlgebra ℚ (-1) 0` with its conjugation, let `⟨a⟩` be the
hermitian line `E` with the form `star x * a * y` (`TauCeti.SignedHermitianSpace.line`). Two lines
`⟨a⟩`, `⟨b⟩` are isometric exactly when `a / b` is a norm. Here:

* `3` is not a sum of two rational squares (`3` divides `3d²` to an odd power, and a positive
  integer is a sum of two squares only if every prime `≡ 3 mod 4` divides it to an even power,
  Mathlib's `Nat.eq_sq_add_sq_iff`), so `3` is not a norm from `ℚ(i)`;
* hence `⟨1⟩` and `⟨3⟩` are not isometric over `ℚ(i)`;
* and their trace forms `x² + y²` and `3x² + 3y²` are not equivalent over `ℚ`, since the second
  represents `3` and the first does not.

This is the negative half of the `ℚ(i)` Check of Jacobson's theorem.
-/

public section

open TauCeti SignedHermitianSpace

namespace TauCeti.GaussianJacobsonExamples

/-- The Gaussian rationals `ℚ(i)`. -/
abbrev E : Type := QuadraticAlgebra ℚ (-1) 0

/-- `ℚ(i)` is a field: `-1` is not a rational square. -/
instance instFactNegOneNotSqJacobson : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) :=
  ⟨fun r h ↦ by nlinarith [sq_nonneg r]⟩

/-- No integers satisfy `p² + q² = 3 d²` with `d ≠ 0`. -/
theorem sq_add_sq_ne_three_mul_sq (p q : ℤ) {d : ℕ} (hd : d ≠ 0) :
    p ^ 2 + q ^ 2 ≠ 3 * (d : ℤ) ^ 2 := by
  intro h
  have hn : 3 * d ^ 2 = p.natAbs ^ 2 + q.natAbs ^ 2 := by
    zify
    rw [sq_abs, sq_abs, h]
  have hpos : 3 * d ^ 2 ≠ 0 := by positivity
  have h3 : (3 : ℕ) ∈ (3 * d ^ 2).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, dvd_mul_right 3 _, hpos⟩
  have heven := Nat.eq_sq_add_sq_iff.mp ⟨_, _, hn⟩ 3 h3 rfl
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) (by positivity), Nat.multiplicity_pow,
    Nat.Prime.multiplicity_self] at heven
  exact Nat.not_even_iff_odd.mpr ⟨multiplicity 3 d, by ring⟩ heven

/-- `3` is not a sum of two rational squares. -/
theorem sq_add_sq_ne_three (a b : ℚ) : a ^ 2 + b ^ 2 ≠ 3 := by
  intro h
  refine sq_add_sq_ne_three_mul_sq (a.num * b.den) (b.num * a.den)
    (d := a.den * b.den) (by positivity) ?_
  have ha : (a.den : ℚ) ≠ 0 := by positivity
  have hb : (b.den : ℚ) ≠ 0 := by positivity
  have h' : ((a.num * b.den) ^ 2 + (b.num * a.den) ^ 2 : ℚ) =
      3 * ((a.den * b.den : ℕ) : ℚ) ^ 2 := by
    rw [← h, ← Rat.num_div_den a, ← Rat.num_div_den b]
    field_simp
    simp only [Rat.num_div_den]
    push_cast
    ring
  exact_mod_cast h'

/-- The norm `star x * x` of `x = a + bi` has real part `a² + b²`. -/
theorem re_star_mul_self (x : E) : (star x * x).re = x.re ^ 2 + x.im ^ 2 := by
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  ring

/-- `3` is not a norm from `ℚ(i)`. -/
theorem star_mul_self_ne_three (x : E) : star x * x ≠ 3 := by
  intro h
  have h' := congrArg QuadraticAlgebra.re h
  rw [re_star_mul_self] at h'
  exact sq_add_sq_ne_three _ _ (by rw [h', QuadraticAlgebra.re_ofNat])

/-- The hermitian line `⟨a⟩` over `ℚ(i)`, for a nonzero rational `a`. -/
noncomputable abbrev lineQ (a : ℚ) (ha : a ≠ 0) : SignedHermitianSpace E E (starRingEnd E) 1 :=
  line (a : E) (by simp) (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast ha))

/-- **`⟨1⟩` and `⟨3⟩` are not isometric over `ℚ(i)`**, since `3` is not a norm. -/
theorem not_equivalent_lineQ_one_three :
    ¬ Equivalent (lineQ 1 one_ne_zero) (lineQ 3 three_ne_zero) := by
  intro hequiv
  obtain ⟨e⟩ := hequiv.nonempty
  set c := e 1
  have he : ∀ x : E, e x = x * c := fun x ↦ by
    rw [show e x = e (x • 1) by rw [smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  have h := e.map_app 1 1
  rw [he, one_mul, line_form_apply, line_form_apply] at h
  have hs : star (3 : E) = 3 := by ext <;> simp
  have h3 : ((3 : ℚ) : E) = 3 := by norm_num
  rw [h3] at h
  simp only [star_one, mul_one, Rat.cast_one] at h
  apply star_mul_self_ne_three (3 * c)
  rw [star_mul', hs]
  linear_combination 3 * h

/-- **The trace forms `x² + y²` and `3x² + 3y²` are not equivalent over `ℚ`**: the second
represents `3` and the first does not. -/
theorem not_equivalent_weightedSumSquares_one_three :
    ¬ (QuadraticMap.weightedSumSquares ℚ ![(1 : ℚ), 1]).Equivalent
      (QuadraticMap.weightedSumSquares ℚ ![(3 : ℚ), 3]) := by
  rintro ⟨e⟩
  have h := e.symm.map_app ![1, 0]
  simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, one_mul] at h
  exact sq_add_sq_ne_three (e.symm ![1, 0] 0) (e.symm ![1, 0] 1) (by rw [sq, sq, h]; norm_num)

end TauCeti.GaussianJacobsonExamples
