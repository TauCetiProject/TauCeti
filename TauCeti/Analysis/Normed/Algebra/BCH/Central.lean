/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.RingTheory.DividedPowers.NormalOrdering
import TauCeti.Topology.Algebra.Field

/-!
# Baker–Campbell–Hausdorff for a central commutator

Let `A` be a complete normed algebra over a normed field `𝕂` which is itself a normed
algebra over `ℚ`. This includes real and complex Banach algebras. If `⁅x, y⁆ = x * y - y * x`
commutes with both `x` and `y`, the BCH formula is exact through degree two for all norms:

`exp x * exp y = exp (x + y + (2 : 𝕂)⁻¹ • ⁅x, y⁆)`.

* `Commute.exp_mul_exp_eq_exp_add_half_lie` combines the factors into a single exponential.
* `Commute.exp_add_eq_mul_exp_neg_half_lie` separates the exponential of the sum.
* `Commute.exp_mul_exp_eq_exp_lie_mul` exchanges the factors (the Weyl relation), and
  `Commute.exp_mul_exp_mul_exp_neg_mul_exp_neg` evaluates their group commutator.

If just `x` commutes with the bracket, moving `y` past each divided power in the exponential
series gives `exp x * y = (y + ⁅x, y⁆) * exp x` (`Commute.semiconjBy_exp_add_lie`).
This holds in any Hausdorff topological ring with a rational algebra structure. In a complete
normed rational algebra it gives the conjugation formula `Commute.exp_mul_mul_exp_neg_eq_add_lie`.
The Weyl relation and group commutator formula also use only rational scalars.

For a complete normed algebra over a nontrivially normed field with continuous rational
scalar multiplication, the same one-sided commutation gives the derivative of
`t ↦ exp (t • x) * exp (t • y)` in `Commute.hasDerivAt_exp_smul_mul_exp_smul`.

For the product formula we extend the rational scalars to real scalars and compare endpoints
of a curve with zero derivative. This avoids taking a logarithm or summing the general BCH series.

## References

* F. Hausdorff, *Die symbolische Exponentialformel in der Gruppentheorie* (1906),
  for the formal exponential formula.
* A. Kirillov Jr., *An Introduction to Lie Groups and Lie Algebras*, Theorem 3.34 in
  the author's online edition, for the local BCH formula.
-/

public section

open NormedSpace (invertibleExp invOf_exp exp_add_of_commute)
-- Avoid shadowing the algebra exponential with `Commute.exp`.
open NormedSpace renaming exp → expA

variable {A : Type*}

section TopologicalRing

open TauCeti.Associative

variable [Ring A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [Algebra ℚ A]
  {x y : A}

/-- Moving `exp x` past `y` translates `y` by the bracket when `x` commutes with it.
No summability assumption is needed, since both sides vanish if the series diverges. -/
theorem Commute.semiconjBy_exp_add_lie (hx : Commute x ⁅x, y⁆) :
    SemiconjBy (expA x) y (y + ⁅x, y⁆) := by
  simp only [NormedSpace.exp_eq_tsum_rat, ← dividedPower_def]
  by_cases h : Summable (fun n ↦ dividedPower n x)
  · rw [SemiconjBy, add_mul, ← sub_eq_iff_eq_add']
    refine ((h.hasSum.mul_right y).sub (h.hasSum.mul_left y)).unique ?_
    -- The constant term cancels, and the bracket lowers the divided power by one.
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, dividedPower_zero, one_mul, mul_one, sub_self, sub_zero]
    refine (h.hasSum.mul_left ⁅x, y⁆).congr_fun fun n ↦ ?_
    rw [mul_dividedPower_of_commutator_eq (x := y) (y := x)
        (by rw [Ring.lie_def, ← sub_eq_add_neg, sub_sub_cancel]) hx.neg_right,
      mul_neg, ← sub_eq_add_neg, sub_sub_cancel, (hx.symm.dividedPower_right n).eq]
  · simp only [tsum_eq_zero_of_not_summable h, SemiconjBy.zero_left]

end TopologicalRing

variable [NormedRing A] [CompleteSpace A] {x y : A}

section Rat

variable [NormedAlgebra ℚ A]

/-- If `x` commutes with `⁅x, y⁆`, conjugation by `exp x` adds the bracket to `y`. -/
theorem Commute.exp_mul_mul_exp_neg_eq_add_lie (hx : Commute x ⁅x, y⁆) :
    expA x * y * expA (-x) = y + ⁅x, y⁆ := by
  let := invertibleExp x
  rw [← invOf_exp, mul_invOf_eq_iff_eq_mul_right]
  exact hx.semiconjBy_exp_add_lie.eq

/-- The Weyl relation when the bracket commutes with both exponents. -/
theorem Commute.exp_mul_exp_eq_exp_lie_mul (hx : Commute x ⁅x, y⁆) (hy : Commute y ⁅x, y⁆) :
    expA x * expA y = expA ⁅x, y⁆ * (expA y * expA x) := by
  rw [hx.semiconjBy_exp_add_lie.exp_right.eq, exp_add_of_commute hy, hy.exp.eq, mul_assoc]

/-- The group commutator of the exponentials is the exponential of the bracket
when the bracket commutes with both exponents. -/
theorem Commute.exp_mul_exp_mul_exp_neg_mul_exp_neg (hx : Commute x ⁅x, y⁆)
    (hy : Commute y ⁅x, y⁆) :
    expA x * expA y * expA (-x) * expA (-y) = expA ⁅x, y⁆ := by
  let := invertibleExp x
  let := invertibleExp y
  rw [hx.exp_mul_exp_eq_exp_lie_mul hy, ← mul_assoc]
  simp only [← invOf_exp, mul_invOf_cancel_right]

end Rat

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [ContinuousSMul ℚ 𝕂] [NormedAlgebra 𝕂 A] in
attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The derivative of the product of two exponential curves when `x` commutes with
the bracket. The coefficient of the product is affine in time. -/
theorem Commute.hasDerivAt_exp_smul_mul_exp_smul (hx : Commute x ⁅x, y⁆) (t : 𝕂) :
    HasDerivAt (fun s : 𝕂 ↦ expA (s • x) * expA (s • y))
      ((x + y + t • ⁅x, y⁆) * (expA (t • x) * expA (t • y))) t := by
  let : CharZero 𝕂 := DivisionRing.charZero_of_continuousSMul_rat
  let : Algebra ℚ A := Algebra.restrictScalars ℚ 𝕂 A
  have ht : Commute (t • x) ⁅t • x, y⁆ := by
    simpa only [smul_lie] using (hx.smul_left t).smul_right t
  refine ((hasDerivAt_exp_smul_const_of_mem_ball' x t ?hxBall).fun_mul
    (hasDerivAt_exp_smul_const_of_mem_ball' y t ?hyBall)).congr_deriv ?_
  case hxBall | hyBall => simp [NormedSpace.expSeries_radius_eq_top]
  rw [← mul_assoc (expA (t • x)) y, ht.semiconjBy_exp_add_lie.eq, smul_lie]
  noncomm_ring

variable (𝕂 : Type*) [NormedField 𝕂] [NormedAlgebra ℚ 𝕂] [NormedAlgebra 𝕂 A]

/-- **Baker–Campbell–Hausdorff** when the bracket commutes with both exponents.
The formula holds for arbitrary norms. -/
theorem Commute.exp_mul_exp_eq_exp_add_half_lie (hx : Commute x ⁅x, y⁆) (hy : Commute y ⁅x, y⁆) :
    expA x * expA y = expA (x + y + (2 : 𝕂)⁻¹ • ⁅x, y⁆) := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  let : NormedAlgebra ℝ A := normedAlgebraReal A
  have half : (2 : 𝕂)⁻¹ • ⁅x, y⁆ = (2 : ℝ)⁻¹ • ⁅x, y⁆ := by
    simpa only [Nat.cast_ofNat] using inv_natCast_smul_eq 𝕂 ℝ 2 ⁅x, y⁆
  rw [half]
  have hc := hx.add_left hy
  -- For F(t) = exp(tx) exp(ty), the coefficient in F′(t) = (x + y + t⁅x, y⁆) F(t)
  -- is affine. The two factors on the left cancel its constant and linear parts.
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦
      expA ((1 - s) • (x + y)) * expA (((1 - s ^ 2) / 2) • ⁅x, y⁆) *
        (expA (s • x) * expA (s • y))) 0 t := by
    have hq : HasDerivAt (fun s ↦ (1 - s ^ 2) / 2) (-t) t := by
      refine (((hasDerivAt_pow 2 t).const_sub 1).div_const 2).congr_deriv ?_
      ring
    have ha := (hasDerivAt_exp_smul_const (x + y) (1 - t)).comp_const_sub 1 t
    have hb := (hasDerivAt_exp_smul_const ⁅x, y⁆ ((1 - t ^ 2) / 2)).scomp t hq
    rw [Function.comp_def] at hb
    refine ((ha.fun_mul hb).fun_mul (hx.hasDerivAt_exp_smul_mul_exp_smul t)).congr_deriv ?_
    rw [neg_mul, (hc.smul_right _).exp_right.right_comm, neg_smul, ← mul_smul_comm]
    noncomm_ring
  rw [exp_add_of_commute (hc.smul_right _)]
  simpa using TauCeti.is_const_of_hasDerivAt_zero hd 1 0

/-- **Disentangling formula** for the exponential of a sum when the bracket commutes
with both summands. The correction has the opposite sign from the BCH product. -/
theorem Commute.exp_add_eq_mul_exp_neg_half_lie (hx : Commute x ⁅x, y⁆) (hy : Commute y ⁅x, y⁆) :
    expA (x + y) = expA x * expA y * expA (-(2 : 𝕂)⁻¹ • ⁅x, y⁆) := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  let := invertibleExp ((2 : 𝕂)⁻¹ • ⁅x, y⁆)
  rw [hx.exp_mul_exp_eq_exp_add_half_lie 𝕂 hy, exp_add_of_commute ((hx.add_left hy).smul_right _),
    neg_smul, ← invOf_exp, mul_invOf_cancel_right]
