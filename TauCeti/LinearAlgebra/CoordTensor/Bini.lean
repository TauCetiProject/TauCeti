/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.MatMulExponent.Basic
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecificLimits.NatPowLe

/-!
# Bini's theorem and the bound `ω ≤ 3 log₁₂ 10` of Bini, Capovani, Lotti and Romani

Over any commutative semiring, a degree-`h` approximation with `r` terms for multiplying an
`a × b` matrix by a `b × c` matrix bounds the tensor rank of square multiplication of side
`(a * b * c) ^ s` by `(3 * h * s + 2).choose 2 * r ^ (3 * s)` for every natural number `s`.

Combining the three cyclic rotations by Kronecker products gives a square approximation
of degree `3 * h` with `r ^ 3` terms. Taking powers before interpolation keeps the extra
factor quadratic in `s` for fixed positive `h` and equal to one for `h = 0`. This estimate
bounds the cost of square products in the proof of Bini's theorem below.

The approximation to which Bini, Capovani, Lotti and Romani apply it multiplies a `2 × 2`
matrix `(aᵢⱼ)` by a `2 × 3` matrix `(bⱼₖ)`. Five products, with linear polynomials in `X` as
coefficients, approximate three of the four entries of a `2 × 2` matrix product to first order
in `X`. Two copies of them, one on the rows `0, 1` and columns `0, 1` and one on the rows
`1, 0` and columns `2, 1`, cover the six entries of the product. Over every commutative ring
this gives an approximate decomposition of `⟨2, 2, 3⟩` of degree one with ten terms, so its
border rank is at most `10`.

Bini's theorem says that border rank bounds the exponent `ω` of matrix multiplication: over a
nontrivial commutative semiring, `(a * b * c) ^ (ω / 3)` is at most the border rank `r` of
`⟨a, b, c⟩`. Combined with the lower bound `N ^ ω ≤ R(⟨N, N, N⟩)` on the tensor rank, the finite
estimate gives `(a * b * c) ^ (ω * s) ≤ (3 * h * s + 2).choose 2 * r ^ (3 * s)` for every `s`,
and the binomial coefficient, polynomial in `s`, disappears on taking `3 * s`-th roots as `s`
grows. With the ten terms for `⟨2, 2, 3⟩` this gives `12 ^ (ω / 3) ≤ 10`, that is,
`ω ≤ 3 log₁₂ 10 < 2.78`.

## Main results

* `TauCeti.CoordTensor.HasBorderDecomposition.mmRect_mul_mul_pow` gives the square
  approximation of degree `3 * h * s` with `r ^ (3 * s)` terms.
* `TauCeti.CoordTensor.HasBorderDecomposition.tensorRank_mmRect_pow_le` bounds the exact
  tensor rank over any commutative semiring, including at zero sizes and exponent zero.
* `TauCeti.CoordTensor.hasBorderDecomposition_mmRect_two_two_three`: over every commutative
  ring, `⟨2, 2, 3⟩` has an approximate decomposition of degree one with ten terms.
* `TauCeti.CoordTensor.borderRank_mmRect_two_two_three_le`: over every commutative ring, the
  border rank of `⟨2, 2, 3⟩` is at most `10`.
* `TauCeti.CoordTensor.rpow_matMulExponent_div_three_le_borderRank_mmRect`: **Bini's theorem**,
  over every nontrivial commutative semiring `(a * b * c) ^ (ω / 3)` is at most the border rank
  of `⟨a, b, c⟩`.
* `TauCeti.CoordTensor.twelve_rpow_matMulExponent_div_three_le_ten`,
  `TauCeti.CoordTensor.matMulExponent_le_three_mul_logb_twelve_ten`: over every commutative
  ring, `12 ^ (ω / 3) ≤ 10`, that is, `ω ≤ 3 log₁₂ 10`.
* `TauCeti.CoordTensor.matMulExponent_lt_139_div_50`: over every commutative ring, including
  the trivial ring, the matrix multiplication exponent is less than `2.78`.

## References

* D. Bini, *Relations between exact and approximate bilinear algorithms. Applications*,
  Calcolo 17 (1980), 87–97.
* D. Bini, M. Capovani, F. Romani and G. Lotti, *O(n^2.7799) complexity for n × n approximate
  matrix multiplication*, Inform. Process. Lett. 8 (1979), 234–235.
* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys 5
  (2013), p. 24, p. 26, Theorem 6.6 and Corollary 6.7, p. 28.
-/

public section

namespace TauCeti.CoordTensor.HasBorderDecomposition

variable {F : Type*} [CommSemiring F] {a b c h r : ℕ}

/-- A degree-`h` approximation of rectangular multiplication with `r` terms gives one for
square multiplication of side `(a * b * c) ^ s` of degree `3 * h * s` with `r ^ (3 * s)` terms. -/
theorem mmRect_mul_mul_pow (ht : (mmRect F a b c).HasBorderDecomposition h r) (s : ℕ) :
    (mmRect F ((a * b * c) ^ s) ((a * b * c) ^ s) ((a * b * c) ^ s)).HasBorderDecomposition
      (3 * h * s) (r ^ (3 * s)) := by
  have hrot := ht.mmRect_rotate
  have hsquare := (ht.mmRect_mul hrot).mmRect_mul hrot.mmRect_rotate
  rw [pow_mul]
  convert hsquare.mmRect_pow s using 2 <;> ring

/-- The finite estimate in Bini's theorem. From a degree-`h` approximation with `r` terms
for `⟨a, b, c⟩`, the tensor rank of square multiplication of side `(a * b * c) ^ s` is at most
`(3 * h * s + 2).choose 2 * r ^ (3 * s)`. -/
theorem tensorRank_mmRect_pow_le (ht : (mmRect F a b c).HasBorderDecomposition h r) (s : ℕ) :
    (mmRect F ((a * b * c) ^ s) ((a * b * c) ^ s) ((a * b * c) ^ s)).tensorRank ≤
      (3 * h * s + 2).choose 2 * r ^ (3 * s) :=
  (ht.mmRect_mul_mul_pow s).tensorRank_le_choose_mul (Fintype.card_fin 3)

end TauCeti.CoordTensor.HasBorderDecomposition

namespace TauCeti.CoordTensor

open Polynomial

/-! ### The approximate decomposition of Bini, Capovani, Lotti and Romani

An index of `⟨2, 2, 3⟩` at the party `0` is `2 * i + j` for the entry `aᵢⱼ` of the left
`2 × 2` matrix, at the party `1` it is `3 * j + k` for the entry `bⱼₖ` of the right `2 × 3`
matrix, and at the party `2` it is `2 * k + i` for the entry `(i, k)` of the product. The ten
terms are given by integer arrays: term `l` has the factor `leftConst l + X • leftLin l` at the
party `0`, and likewise at the parties `1` and `2`. The first five terms are, writing `cₖᵢ` for
the coordinate at the party `2`,

* `(a₀₁ + X a₁₁) ⊗ b₁₀ ⊗ (c₀₁ + X c₀₀)`,
* `a₀₀ ⊗ (b₀₀ + X b₀₁) ⊗ (c₁₀ + X c₀₀)`,
* `-a₀₁ ⊗ (b₀₀ + b₁₀ + X b₁₁) ⊗ c₀₁`,
* `-(a₀₀ + a₀₁ + X a₁₀) ⊗ b₀₀ ⊗ c₁₀`,
* `(a₀₁ + X a₁₀) ⊗ (b₀₀ + X b₁₁) ⊗ (c₀₁ + c₁₀)`;

their sum is `X` times the part of `⟨2, 2, 2⟩` at the outputs `(0, 0)`, `(0, 1)`, `(1, 0)`,
plus multiples of `X ^ 2`. The last five terms are the same products with the rows `i ↦ 1 - i`
and the columns `0 ↦ 2`, `1 ↦ 1`, and give the outputs `(1, 2)`, `(1, 1)`, `(0, 2)`. -/

/-- The constant parts of the factors at the party `0`, one row per term. -/
private def leftConst : Fin 10 → Fin (2 * 2) → ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![-1, -1, 0, 0], ![0, 1, 0, 0],
    ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1], ![0, 0, -1, -1], ![0, 0, 0, 1]]

/-- The coefficients of `X` in the factors at the party `0`, one row per term. -/
private def leftLin : Fin 10 → Fin (2 * 2) → ℤ :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 1, 0],
    ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![-1, 0, 0, 0], ![1, 0, 0, 0]]

/-- The constant parts of the factors at the party `1`, one row per term. -/
private def midConst : Fin 10 → Fin (2 * 3) → ℤ :=
  ![![0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 1],
    ![0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0]]

/-- The coefficients of `X` in the factors at the party `1`, one row per term. -/
private def midLin : Fin 10 → Fin (2 * 3) → ℤ :=
  ![![0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0]]

/-- The constant parts of the factors at the party `2`, one row per term. -/
private def rightConst : Fin 10 → Fin (3 * 2) → ℤ :=
  ![![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 1, 0]]

/-- The coefficients of `X` in the factors at the party `2`, one row per term. -/
private def rightLin : Fin 10 → Fin (3 * 2) → ℤ :=
  ![![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]

/-- The constant coefficient of the approximation vanishes at every index. -/
private theorem sum_const_mul_const_mul_const :
    ∀ x y z, ∑ l, leftConst l x * midConst l y * rightConst l z = 0 := by
  decide +kernel

/-- The coefficient of `X` in the approximation is the coordinate of `⟨2, 2, 3⟩`, written out
because the body of `mmRectArray` is not exposed to `decide`. -/
private theorem sum_lin_mul_const_mul_const :
    ∀ x y z, ∑ l, (leftLin l x * midConst l y * rightConst l z +
        leftConst l x * midLin l y * rightConst l z +
        leftConst l x * midConst l y * rightLin l z) =
      if x.modNat = y.divNat ∧ y.modNat = z.divNat ∧ z.modNat = x.divNat then 1 else 0 := by
  decide +kernel

/-- **Bini, Capovani, Lotti and Romani.** Over every commutative ring, multiplying a `2 × 2` by a
`2 × 3` matrix has an approximate decomposition of degree one with ten terms. -/
theorem hasBorderDecomposition_mmRect_two_two_three (F : Type*) [CommRing F] :
    (mmRect F 2 2 3).HasBorderDecomposition 1 10 := by
  -- A product of three linear polynomials, up to multiples of `X ^ 2`.
  have hprod (a₀ a₁ b₀ b₁ c₀ c₁ : F) :
      (C a₀ + X * C a₁) * (C b₀ + X * C b₁) * (C c₀ + X * C c₁) =
        C (a₀ * b₀ * c₀) + X * C (a₁ * b₀ * c₀ + a₀ * b₁ * c₀ + a₀ * b₀ * c₁) +
          X ^ 2 * (C (a₁ * b₁ * c₀ + a₁ * b₀ * c₁ + a₀ * b₁ * c₁) + X * C (a₁ * b₁ * c₁)) := by
    simp only [map_add, map_mul]
    ring
  have hcoeff₀ (a b : F) (q : F[X]) : (C a + X * C b + X ^ 2 * q).coeff 0 = a := by
    simp
  have hcoeff₁ (a b : F) (q : F[X]) : (C a + X * C b + X ^ 2 * q).coeff 1 = b := by
    simp [coeff_X_pow_mul', coeff_C]
  let A : Matrix (Fin (2 * 2)) (Fin 10) F[X] := fun x l =>
    C (leftConst l x : F) + X * C (leftLin l x : F)
  let B : Matrix (Fin (2 * 3)) (Fin 10) F[X] := fun y l =>
    C (midConst l y : F) + X * C (midLin l y : F)
  let D : Matrix (Fin (3 * 2)) (Fin 10) F[X] := fun z l =>
    C (rightConst l z : F) + X * C (rightLin l z : F)
  rw [mmRect_eq_ofArray3, hasBorderDecomposition_ofArray3_iff]
  refine ⟨fun x y z => ∑ l, A x l * B y l * D z l,
    hasDecomposition_ofArray3_iff.2 ⟨A, B, D, fun _ _ _ => rfl⟩, fun x y z => ⟨?_, ?_⟩⟩
  · -- The coefficient of `X` is the integer identity, cast to `F`.
    simp only [finsetSum_coeff, A, B, D, hprod, hcoeff₁]
    have h := congrArg (Int.cast : ℤ → F) (sum_lin_mul_const_mul_const x y z)
    push_cast at h
    rw [mmRectArray_apply]
    exact h
  · -- The only lower coefficient is the constant one.
    intro d hd
    obtain rfl : d = 0 := Nat.lt_one_iff.mp hd
    simp only [finsetSum_coeff, A, B, D, hprod, hcoeff₀]
    have h := congrArg (Int.cast : ℤ → F) (sum_const_mul_const_mul_const x y z)
    push_cast at h
    exact h

/-- **Bini, Capovani, Lotti and Romani.** Over every commutative ring, the border rank of the
tensor `⟨2, 2, 3⟩` of multiplying a `2 × 2` by a `2 × 3` matrix is at most `10`. -/
theorem borderRank_mmRect_two_two_three_le (F : Type*) [CommRing F] :
    (mmRect F 2 2 3).borderRank ≤ 10 :=
  (hasBorderDecomposition_mmRect_two_two_three F).borderRank_le

/-! ### Bini's theorem -/

open Filter

/-- **Bini's theorem.** Over a nontrivial commutative semiring, `(a * b * c) ^ (ω / 3)` is at most
the border rank of `⟨a, b, c⟩`, where `ω` is the exponent of matrix multiplication. -/
theorem rpow_matMulExponent_div_three_le_borderRank_mmRect (F : Type*) [CommSemiring F]
    [Nontrivial F] (a b c : ℕ) :
    ((a * b * c : ℕ) : ℝ) ^ (matMulExponent F / 3) ≤ (mmRect F a b c).borderRank := by
  obtain ⟨h, ht⟩ := borderRank_le_iff.1 (le_refl (mmRect F a b c).borderRank)
  set r := (mmRect F a b c).borderRank
  set N := a * b * c
  -- For `s ≥ 1`, `(N ^ ω) ^ s ≤ R(⟨N ^ s, N ^ s, N ^ s⟩) ≤ (3 * h + 2) ^ 2 * s ^ 2 * (r ^ 3) ^ s`.
  have hcube : (N : ℝ) ^ matMulExponent F ≤ (r : ℝ) ^ 3 := by
    refine Real.le_of_eventually_pow_le_mul_pow_mul_pow (C := ((3 * h + 2) ^ 2 : ℕ)) (k := 2)
      (by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hchoose : (3 * h * s + 2).choose 2 ≤ (3 * h + 2) ^ 2 * s ^ 2 := by
      refine (Nat.choose_le_pow _ 2).trans ?_
      rw [← mul_pow]
      gcongr
      nlinarith
    have hR : (mmTensor F (N ^ s)).tensorRank ≤ (3 * h + 2) ^ 2 * s ^ 2 * (r ^ 3) ^ s := by
      rw [mmTensor_eq_mmRect, ← pow_mul]
      exact (ht.tensorRank_mmRect_pow_le s).trans (Nat.mul_le_mul_right _ hchoose)
    calc ((N : ℝ) ^ matMulExponent F) ^ s = ((N ^ s : ℕ) : ℝ) ^ matMulExponent F := by
          rw [Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg N)]
      _ ≤ (mmTensor F (N ^ s)).tensorRank := rpow_matMulExponent_le_tensorRank_mmTensor F _
      _ ≤ _ := by exact_mod_cast hR
  -- Take cube roots.
  refine le_of_pow_le_pow_left₀ three_ne_zero (Nat.cast_nonneg r) ?_
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N), Nat.cast_ofNat,
    div_mul_cancel₀ _ three_ne_zero]

/-- **Bini, Capovani, Lotti and Romani.** Over a commutative ring, `12 ^ (ω / 3) ≤ 10`, where `ω`
is the exponent of matrix multiplication. -/
theorem twelve_rpow_matMulExponent_div_three_le_ten (F : Type*) [CommRing F] :
    (12 : ℝ) ^ (matMulExponent F / 3) ≤ 10 := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · -- Over a trivial ring `ω = 0`.
    rw [matMulExponent_of_subsingleton]
    norm_num
  · have h := rpow_matMulExponent_div_three_le_borderRank_mmRect F 2 2 3
    rw [show ((2 * 2 * 3 : ℕ) : ℝ) = 12 by norm_num] at h
    exact h.trans (by exact_mod_cast borderRank_mmRect_two_two_three_le F)

/-- **Bini, Capovani, Lotti and Romani.** Over a commutative ring, the exponent of matrix
multiplication satisfies `ω ≤ 3 log₁₂ 10`. -/
theorem matMulExponent_le_three_mul_logb_twelve_ten (F : Type*) [CommRing F] :
    matMulExponent F ≤ 3 * Real.logb 12 10 := by
  have := (Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)).2
    (twelve_rpow_matMulExponent_div_three_le_ten F)
  linarith

/-- **Bini, Capovani, Lotti and Romani.** Over every commutative ring, the matrix
multiplication exponent is strictly less than `2.78`. -/
theorem matMulExponent_lt_139_div_50 (F : Type*) [CommRing F] :
    matMulExponent F < 139 / 50 := by
  simpa only [show (2.78 : ℝ) = 139 / 50 by norm_num] using
    (matMulExponent_le_three_mul_logb_twelve_ten F).trans_lt three_mul_logb_twelve_ten_lt

end TauCeti.CoordTensor
