/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.AP.Three.PolynomialMethod
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Examples for the polynomial method bounds on progression-free sets

These examples exercise the Ellenberg–Gijswijt bound
`Finset.card_le_three_mul_monomialCount` and its cap set forms on small cases.

* The monomial counts `m(3, n, 2n/3)` of the cap set bound are `1, 1, 3, 10, 15, 51, 168` for
  `n = 0, …, 6`, computed with `TauCeti.Combinatorics.Additive.Polynomial.monomialCount_natCast`.
  The degree bound in each variable matters: `m(2, 1, 2) = 2`, while one variable has three
  monomials of total degree at most `2`.
* In `𝔽₃ⁿ` the bound `3 m(3, n, 2n/3)` is `3, 9, 30, 45` for `n = 1, 2, 3, 4`. Cap sets of
  sizes `2, 4, 9, 20` exist there, and for `n = 1, 2` exhaustive search shows these are largest.
  For `n = 6` the bound is `504`, below the `729` points of `𝔽₃⁶`.
* Over `𝔽₅` with `n = 1` the bound is `3 m(5, 1, 4/3) = 6`, above the five points of `𝔽₅`; with
  `n = 2` it is `18`, against a six-point set avoiding both `a₁ + a₂ + 3 a₃ = 0` and
  `a₁ + 2 a₂ + 2 a₃ = 0` off the diagonal.
* In characteristic `2` no two-point set is free of nontrivial three-term progressions, since
  `a + a = 0 = b + b`, so the progression-free bound only concerns sets of at most one point.
* At `x = (√33 − 1)/8` the exponential bound `3 (1 + x + x²)ⁿ / x^(2n/3)` in `𝔽₃ⁿ` is at most
  `3 · 2.7552ⁿ`.

## References

* J. S. Ellenberg and D. Gijswijt, *On large subsets of `𝔽_qⁿ` with no three-term arithmetic
  progression*, Ann. of Math. 185 (2017), 339–343; arXiv:1605.09223v1, Theorem 4 and Corollary 5.
* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023 (author's June 18, 2024 version), Lemma 6.5.7 and
  Remark 6.5.8, and p. 209 for the largest cap set in `𝔽₃⁴`.
-/

public section

open Finset TauCeti.Combinatorics.Additive.Polynomial

namespace TauCeti.Examples.PolynomialMethod

/-! ### Monomial counts -/

-- The monomial counts `m(3, n, 2n/3)` of the cap set bound for `n = 0, …, 6`.
example : (List.range 7).map (fun n : ℕ ↦ monomialCount 3 n (2 * n / 3)) =
    [1, 1, 3, 10, 15, 51, 168] := by
  have key (n : ℕ) : monomialCount 3 n (2 * n / 3) =
      #{e : Fin n → Fin 3 | ∑ i, (e i : ℕ) ≤ 2 * n / 3} := by
    rw [← monomialCount_natCast, ← Nat.floor_div_eq_div (K := ℝ),
      monomialCount_natFloor (by positivity)]
    norm_num
  simp only [key]
  decide +kernel

-- With one variable over `𝔽₂` only `1` and `x` are counted, not `x²`.
example : monomialCount 2 1 2 = 2 :=
  (monomialCount_eq_pow_of_sub_one_mul_le (by norm_num)).trans (by norm_num)

-- A cutoff of `(q - 1) n` counts all `q ^ n` monomials.
example : monomialCount 3 2 4 = 9 :=
  (monomialCount_eq_pow_of_sub_one_mul_le (by norm_num)).trans (by norm_num)

-- A noninteger cutoff counts the monomials up to its floor.
example : monomialCount 5 1 (4 / 3) = 2 := by
  rw [← monomialCount_natFloor (by norm_num),
    show ⌊(4 / 3 : ℝ)⌋₊ = 1 by norm_num [Nat.floor_eq_iff], monomialCount_natCast]
  decide

/-! ### Cap sets in `𝔽₃ⁿ` -/

-- In `𝔽₃ⁿ` the Ellenberg–Gijswijt bound reads `#A ≤ 3 m(3, n, 2n/3)`; by the counts above it is
-- `3, 9, 30, 45` for `n = 1, 2, 3, 4`.
example (n : ℕ) (A : Finset (Fin n → ZMod 3)) (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) :
    #A ≤ 3 * monomialCount 3 n (2 * n / 3) := by
  have h := A.card_le_three_mul_monomialCount_of_threeAPFree (F := ZMod 3) hA
  rw [Nat.card_zmod, Module.finrank_fin_fun] at h
  convert h using 3
  norm_num

-- In `𝔽₃` the largest cap sets have two points, against the bound `3`.
example : ThreeAPFree (({![0], ![1]} : Finset (Fin 1 → ZMod 3)) : Set (Fin 1 → ZMod 3)) := by
  decide

example : ∀ A : Finset (Fin 1 → ZMod 3), ThreeAPFree (A : Set (Fin 1 → ZMod 3)) → #A ≤ 2 := by
  decide

-- In `𝔽₃²` the largest cap sets have four points, against the bound `9`.
example : ThreeAPFree
    (({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)) : Set (Fin 2 → ZMod 3)) := by
  decide

example : ∀ A : Finset (Fin 2 → ZMod 3), ThreeAPFree (A : Set (Fin 2 → ZMod 3)) → #A ≤ 4 := by
  decide +kernel

/-- The graph of `(x, y) ↦ x² + y²`, a cap set of nine points in `𝔽₃³`. -/
def capSetThree : Finset (Fin 3 → ZMod 3) := {x | x 2 = x 0 ^ 2 + x 1 ^ 2}

-- It has nine points, against the bound `30`.
example : ThreeAPFree (capSetThree : Set (Fin 3 → ZMod 3)) ∧ #capSetThree = 9 := by
  decide +kernel

/-- A cap set of twenty points in `𝔽₃⁴`. -/
def capSetFour : Finset (Fin 4 → ZMod 3) :=
  {![0, 0, 0, 2], ![0, 0, 1, 2], ![0, 1, 0, 0], ![0, 1, 1, 1], ![0, 2, 0, 0], ![0, 2, 1, 1],
    ![1, 0, 0, 2], ![1, 0, 2, 2], ![1, 1, 0, 1], ![1, 1, 2, 0], ![1, 2, 0, 1], ![1, 2, 2, 0],
    ![2, 0, 0, 0], ![2, 0, 0, 1], ![2, 0, 1, 1], ![2, 0, 2, 0], ![2, 1, 1, 2], ![2, 1, 2, 2],
    ![2, 2, 1, 2], ![2, 2, 2, 2]}

-- It has twenty points, against the bound `45`.
example : ThreeAPFree (capSetFour : Set (Fin 4 → ZMod 3)) ∧ #capSetFour = 20 := by
  decide +kernel

-- In `𝔽₃⁶` the bound is `504`, below the `729` points of the space.
example (A : Finset (Fin 6 → ZMod 3)) (hA : ThreeAPFree (A : Set (Fin 6 → ZMod 3))) :
    #A ≤ 504 := by
  have h := A.card_le_three_mul_monomialCount_of_threeAPFree (F := ZMod 3) hA
  rw [Nat.card_zmod, Module.finrank_fin_fun] at h
  convert h using 1
  rw [show ((3 : ℕ) - 1 : ℝ) * (6 : ℕ) / 3 = (4 : ℕ) by norm_num, monomialCount_natCast]
  decide +kernel

/-! ### Other fields -/

-- Over `𝔽₅` in dimension one the bound is `6`, above the five points of `𝔽₅`.
example : 3 * monomialCount 5 1 ((5 - 1) * 1 / 3) = 6 := by
  rw [← monomialCount_natFloor (by norm_num),
    show ⌊((5 : ℝ) - 1) * 1 / 3⌋₊ = 1 by norm_num [Nat.floor_eq_iff], monomialCount_natCast]
  decide

-- Over `𝔽₅` in dimension two the bound is `18`.
example : 3 * monomialCount 5 2 ((5 - 1) * 2 / 3) = 18 := by
  rw [← monomialCount_natFloor (by norm_num),
    show ⌊((5 : ℝ) - 1) * 2 / 3⌋₊ = 2 by norm_num [Nat.floor_eq_iff], monomialCount_natCast]
  decide

/-- A six-point set in `𝔽₅²` on which the equations `a₁ + a₂ + 3 a₃ = 0` and
`a₁ + 2 a₂ + 2 a₃ = 0` have only the diagonal solutions. -/
def sixPointSet : Finset (Fin 2 → ZMod 5) := {![0, 0], ![0, 1], ![1, 0], ![1, 1], ![2, 3], ![4, 3]}

-- It has six points, against the bound `18`.
example : #sixPointSet = 6 := by decide

-- It satisfies the hypothesis of the Ellenberg–Gijswijt theorem for `(α, β, γ) = (1, 1, 3)`,
-- that is, it is free of nontrivial three-term progressions.
example : ∀ a₁ ∈ sixPointSet, ∀ a₂ ∈ sixPointSet, ∀ a₃ ∈ sixPointSet,
    a₁ + a₂ + (3 : ZMod 5) • a₃ = 0 → a₁ = a₂ ∧ a₂ = a₃ := by
  decide +kernel

-- It also satisfies it for `(α, β, γ) = (1, 2, 2)`.
example : ∀ a₁ ∈ sixPointSet, ∀ a₂ ∈ sixPointSet, ∀ a₃ ∈ sixPointSet,
    a₁ + (2 : ZMod 5) • a₂ + (2 : ZMod 5) • a₃ = 0 → a₁ = a₂ ∧ a₂ = a₃ := by
  decide +kernel

-- In characteristic `2`, as in `𝔽₄`, no two-point set is free of nontrivial three-term
-- progressions: `a + a = 0 = b + b`.
example {F V : Type*} [Semiring F] [CharP F 2] [AddCommMonoid V] [Module F V] {a b : V}
    (hab : a ≠ b) : ¬ThreeAPFree ({a, b} : Set V) := by
  have h2 (v : V) : v + v = 0 := by rw [← two_smul F v, CharTwo.two_eq_zero, zero_smul]
  exact fun h ↦ hab (h (a := a) (b := b) (c := a) (by simp) (by simp) (by simp) (by rw [h2, h2]))

/-! ### The exponential base -/

-- At `x = (√33 - 1) / 8` the base `(1 + x + x²) / x ^ (2 / 3)` of the exponential cap set bound
-- is below `2.7552`, so a cap set in an `n`-dimensional `𝔽₃`-vector space has at most
-- `3 · 2.7552 ^ n` points.
example {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Finite V] (A : Finset V)
    (hA : ThreeAPFree (A : Set V)) : (#A : ℝ) ≤ 3 * 2.7552 ^ Module.finrank (ZMod 3) V := by
  set n := Module.finrank (ZMod 3) V
  have hs33 : √33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hs3 : √33 ^ 3 = 33 * √33 := by rw [pow_succ, hs33]
  have hs : √33 ≤ 5.7446 := by nlinarith [Real.sqrt_nonneg 33]
  set x := (√33 - 1) / 8 with hx
  have hx0 : 0 < x := by nlinarith [Real.sqrt_nonneg 33]
  have hx2 : x ^ 2 = (17 - √33) / 32 := by rw [hx]; linear_combination hs33 / 64
  have hx1 : 1 + x + x ^ 2 = (45 + 3 * √33) / 32 := by rw [hx2, hx]; ring
  set y := x ^ ((2 : ℝ) / 3) with hy
  have hy0 : 0 < y := by positivity
  have hy3 : y ^ 3 = x ^ 2 := by
    rw [hy, ← Real.rpow_mul_natCast hx0.le]
    norm_num
  -- Cubing, with `√33 ^ 2 = 33` the comparison becomes linear in `√33`.
  have hbase : 1 + x + x ^ 2 ≤ 2.7552 * y := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) three_ne_zero).mp ?_
    rw [mul_pow, hy3, hx1, hx2]
    nlinarith
  have hpow : x ^ ((2 * n : ℝ) / 3) = y ^ n := by
    rw [hy, ← Real.rpow_mul_natCast hx0.le, mul_div_right_comm, mul_comm]
  calc (#A : ℝ) ≤ 3 * (1 + x + x ^ 2) ^ n / x ^ ((2 * n : ℝ) / 3) :=
        A.card_le_three_mul_one_add_add_sq_pow_div_of_threeAPFree hA hx0
    _ = 3 * ((1 + x + x ^ 2) / y) ^ n := by rw [hpow, mul_div_assoc, ← div_pow]
    _ ≤ 3 * 2.7552 ^ n := by
        gcongr
        exact (div_le_iff₀ hy0).mpr hbase

end TauCeti.Examples.PolynomialMethod
