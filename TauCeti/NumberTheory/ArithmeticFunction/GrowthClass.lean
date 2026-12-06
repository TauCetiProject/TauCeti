/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.ArithmeticFunction.Additive
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# The multiplicative growth class of the binary sieve

A real arithmetic function `f` belongs to the class `M(A, B, ε)`, for `A ≥ 1`, `B > 0` and
`ε > 0`, if it is multiplicative, nonnegative, and satisfies both `f(n) ≤ A ^ Ω(n)` and
`f(n) ≤ B n ^ ε` for every `n > 0`, where `Ω` counts prime factors with multiplicity. This is the
class of functions summed over the values of a binary polynomial in Khayutin's sieve; the first
bound controls `f` at numbers with few prime factors and the second its overall size.

## Main definitions

* `TauCeti.SieveGrowthClass A B ε f`: the predicate `f ∈ M(A, B, ε)`.

## Main results

* `TauCeti.sieveGrowthClass_iff`: membership in the class, as the conjunction of the defining
  conditions with the bound required at the arguments `n ≠ 0`.
* `TauCeti.SieveGrowthClass.le_min`, `TauCeti.SieveGrowthClass.apply_prime_pow_le`: the bound
  `f(n) ≤ min (A ^ Ω(n)) (B n ^ ε)`, and at prime powers `f(p ^ k) ≤ min (A ^ k) (B p ^ (k ε))`.
* `TauCeti.SieveGrowthClass.one_le_const`: `B ≥ 1` in a nonempty class, from the value at `1`.
* `TauCeti.SieveGrowthClass.mono`: the class grows with each of `A`, `B` and `ε`.
* `TauCeti.sieveGrowthClass_zeta`: `ζ ∈ M(1, 1, ε)` for every `ε > 0`.
* `TauCeti.sieveGrowthClass_of_le_pow_cardFactors`: for `A > 1`, a nonnegative multiplicative `f`
  with `f(n) ≤ A ^ Ω(n)` belongs to `M(A, 1, log₂ A)`, since `A ^ Ω(n) ≤ n ^ log₂ A` for `n ≠ 0`.

## References

* I. Khayutin, *Joint equidistribution of CM points*, Ann. of Math. 189 (2019), 145–276,
  Definition 9.6.
-/

public section

open ArithmeticFunction
open scoped ArithmeticFunction.Omega ArithmeticFunction.zeta

namespace TauCeti

variable {A A' B B' ε ε' : ℝ} {f : ArithmeticFunction ℝ}

/-- The multiplicative growth class `M(A, B, ε)`: a real arithmetic function `f` belongs to it if
`A ≥ 1`, `B > 0`, `ε > 0`, `f` is multiplicative and nonnegative, and
`f(n) ≤ min (A ^ Ω(n)) (B n ^ ε)` for every `n`. At `n = 0` the two bounds hold for every
arithmetic function, since `f(0) = 0`; `SieveGrowthClass.of_forall_ne_zero` builds the class from
the bounds at `n ≠ 0`. -/
structure SieveGrowthClass (A B ε : ℝ) (f : ArithmeticFunction ℝ) : Prop where
  /-- The base `A` of the bound in the number of prime factors is at least `1`. -/
  one_le_base : 1 ≤ A
  /-- The constant `B` of the power bound is positive. -/
  const_pos : 0 < B
  /-- The exponent `ε` of the power bound is positive. -/
  exponent_pos : 0 < ε
  /-- The function is multiplicative. -/
  isMultiplicative : f.IsMultiplicative
  /-- The function is nonnegative. -/
  nonneg : ∀ n, 0 ≤ f n
  /-- The bound `f(n) ≤ A ^ Ω(n)`. -/
  le_pow_cardFactors : ∀ n, f n ≤ A ^ Ω n
  /-- The bound `f(n) ≤ B n ^ ε`. -/
  le_mul_rpow : ∀ n, f n ≤ B * (n : ℝ) ^ ε

namespace SieveGrowthClass

/-- The class `M(A, B, ε)` from the two bounds at the nonzero arguments: at `n = 0` they hold
because `f(0) = 0`. Positivity of `B` is not assumed: it follows from `f(1) = 1 ≤ B`. -/
theorem of_forall_ne_zero (hA : 1 ≤ A) (hε : 0 < ε) (hf : f.IsMultiplicative)
    (hf0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, n ≠ 0 → f n ≤ A ^ Ω n)
    (h2 : ∀ n, n ≠ 0 → f n ≤ B * (n : ℝ) ^ ε) : SieveGrowthClass A B ε f where
  one_le_base := hA
  const_pos := by
    have h : 1 ≤ B := by simpa [hf.map_one] using h2 1 one_ne_zero
    exact zero_lt_one.trans_le h
  exponent_pos := hε
  isMultiplicative := hf
  nonneg := hf0
  le_pow_cardFactors n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact h1 n hn
  le_mul_rpow n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow hε.ne']
    · exact h2 n hn

/-- A function of the class `M(A, B, ε)` satisfies `f(n) ≤ min (A ^ Ω(n)) (B n ^ ε)` for every
`n`; at `n = 0` both sides are `0`. -/
theorem le_min (h : SieveGrowthClass A B ε f) (n : ℕ) :
    f n ≤ min (A ^ Ω n) (B * (n : ℝ) ^ ε) :=
  _root_.le_min (h.le_pow_cardFactors n) (h.le_mul_rpow n)

/-- If the class `M(A, B, ε)` is nonempty then `B ≥ 1`: a multiplicative function has value `1`
at `1`. -/
theorem one_le_const (h : SieveGrowthClass A B ε f) : 1 ≤ B := by
  simpa [h.isMultiplicative.map_one] using h.le_mul_rpow 1

/-- At a prime power, a function of the class `M(A, B, ε)` satisfies
`f(p ^ k) ≤ min (A ^ k) (B p ^ (k ε))`. -/
theorem apply_prime_pow_le (h : SieveGrowthClass A B ε f) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    f (p ^ k) ≤ min (A ^ k) (B * (p : ℝ) ^ ((k : ℝ) * ε)) := by
  have hle := h.le_min (p ^ k)
  rwa [cardFactors_apply_prime_pow hp, Nat.cast_pow, ← Real.rpow_natCast_mul p.cast_nonneg k ε]
    at hle

/-- The class `M(A, B, ε)` grows with each of its three parameters. -/
theorem mono (h : SieveGrowthClass A B ε f) (hA : A ≤ A') (hB : B ≤ B') (hε : ε ≤ ε') :
    SieveGrowthClass A' B' ε' f :=
  of_forall_ne_zero (h.one_le_base.trans hA)
    (h.exponent_pos.trans_le hε) h.isMultiplicative h.nonneg
    (fun n _ ↦ (h.le_pow_cardFactors n).trans
      (pow_le_pow_left₀ (zero_le_one.trans h.one_le_base) hA _))
    fun n hn ↦ (h.le_mul_rpow n).trans <| mul_le_mul hB
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hn)) hε)
      (Real.rpow_nonneg n.cast_nonneg _) (h.const_pos.le.trans hB)

end SieveGrowthClass

/-- Membership in the class `M(A, B, ε)`: `A ≥ 1`, `B > 0`, `ε > 0`, the function is
multiplicative and nonnegative, and `f(n) ≤ min (A ^ Ω(n)) (B n ^ ε)` for every `n ≠ 0`. -/
theorem sieveGrowthClass_iff :
    SieveGrowthClass A B ε f ↔ 1 ≤ A ∧ 0 < B ∧ 0 < ε ∧ f.IsMultiplicative ∧ (∀ n, 0 ≤ f n) ∧
      ∀ n, n ≠ 0 → f n ≤ min (A ^ Ω n) (B * (n : ℝ) ^ ε) :=
  ⟨fun h ↦ ⟨h.one_le_base, h.const_pos, h.exponent_pos, h.isMultiplicative, h.nonneg,
      fun n _ ↦ h.le_min n⟩,
    fun ⟨hA, _, hε, hf, hf0, h⟩ ↦ .of_forall_ne_zero hA hε hf hf0
      (fun n hn ↦ (h n hn).trans (min_le_left _ _)) fun n hn ↦ (h n hn).trans (min_le_right _ _)⟩

/-- The constant function `ζ` (equal to `1` at every `n ≠ 0`) belongs to `M(1, 1, ε)` for every
`ε > 0`. -/
theorem sieveGrowthClass_zeta (hε : 0 < ε) :
    SieveGrowthClass 1 1 ε ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) :=
  .of_forall_ne_zero le_rfl hε isMultiplicative_zeta.natCast
    (fun n ↦ by
      rw [natCoe_apply]
      exact Nat.cast_nonneg _)
    (fun n hn ↦ by simp [natCoe_apply, zeta_apply_ne hn])
    fun n hn ↦ by
      simpa [natCoe_apply, zeta_apply_ne hn] using
        Real.one_le_rpow (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hn)) hε.le

/-- For `A > 1`, a nonnegative multiplicative function with `f(n) ≤ A ^ Ω(n)` at every `n ≠ 0`
belongs to `M(A, 1, log₂ A)`: the power bound follows from `A ^ Ω(n) ≤ n ^ log₂ A`, which holds
for `n ≠ 0`. -/
theorem sieveGrowthClass_of_le_pow_cardFactors (hA : 1 < A) (hf : f.IsMultiplicative)
    (hf0 : ∀ n, 0 ≤ f n) (hle : ∀ n, n ≠ 0 → f n ≤ A ^ Ω n) :
    SieveGrowthClass A 1 (Real.logb 2 A) f :=
  .of_forall_ne_zero hA.le (Real.logb_pos one_lt_two hA) hf hf0 hle fun n hn ↦ by
    rw [one_mul]
    exact (hle n hn).trans (pow_cardFactors_le_rpow_logb hA.le hn)

/-! ### Examples -/

/-- `ζ` belongs to `M(1, 1, 1)`. -/
example : SieveGrowthClass 1 1 1 ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) :=
  sieveGrowthClass_zeta one_pos

/-- `-ζ` belongs to no class: it is negative at `1`. -/
example : ¬SieveGrowthClass A B ε (-((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)) :=
  fun h ↦ by
    have h1 := h.nonneg 1
    simp at h1
    linarith

/-- The arithmetic function that is `0` at `0` and `2 ^ Ω(n)` at every positive `n` belongs to
`M(2, 1, 1)`, and its value at `4` is `4`, not `2`: prime factors are counted with
multiplicity. -/
example : SieveGrowthClass 2 1 1 (powOfAdditive (2 : ℝ) Ω) ∧ powOfAdditive (2 : ℝ) Ω 4 = 4 := by
  refine ⟨?_, ?_⟩
  · have h := sieveGrowthClass_of_le_pow_cardFactors one_lt_two
      (isAdditive_cardFactors.isMultiplicative_powOfAdditive (2 : ℝ)) (fun n ↦ ?_)
      fun n hn ↦ (powOfAdditive_apply (2 : ℝ) Ω hn).le
    · rwa [Real.logb_self_eq_one one_lt_two] at h
    · rcases eq_or_ne n 0 with rfl | hn
      · exact (powOfAdditive_apply_zero (2 : ℝ) Ω).ge
      · rw [powOfAdditive_apply (2 : ℝ) Ω hn]
        positivity
  · have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [powOfAdditive_apply (2 : ℝ) Ω (by norm_num), h4,
      cardFactors_apply_prime_pow Nat.prime_two]
    norm_num

/-- The arithmetic function that is `0` at `0` and `2 ^ Ω(n)` at every positive `n` is not in
`M(1, 1, 1)`: at `n = 2` its value `2` exceeds `1 ^ Ω(2) = 1`. -/
example : ¬SieveGrowthClass 1 1 1 (powOfAdditive (2 : ℝ) Ω) := fun h ↦ by
  have h2 := h.le_pow_cardFactors 2
  rw [powOfAdditive_apply (2 : ℝ) Ω two_ne_zero, cardFactors_apply_prime Nat.prime_two] at h2
  norm_num at h2

end TauCeti
