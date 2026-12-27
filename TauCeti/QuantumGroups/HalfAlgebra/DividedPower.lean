/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Grading
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
import TauCeti.Algebra.Star.Free
import TauCeti.QuantumGroups.QuantumInteger.FreeAlgebra

/-!
# Skew derivatives of divided powers in the free algebra and in Lusztig's half algebra

Let `Lᵢ = halfRemove χ hχ i` and `Rᵢ = halfRemoveRight χ hχ i` be the two skew derivatives of
Lusztig's algebra `f` with generators `θᵢ`. When `χ i i = t²` and `[n + 1]_t! ≠ 0`, both lower the
divided power `θᵢ^(n + 1)` in the parameter `t`: `Lᵢ θᵢ^(n + 1) = Rᵢ θᵢ^(n + 1) = t^n θᵢ^(n)`. Both
kill the divided powers of `θⱼ` for `j ≠ i`. The formulas for `Lᵢ` and for the diagonal scalings are
first proved in the free algebra on the `θᵢ`.

## Main results

* `TauCeti.quantumDividedPower_halfGenerator_mem_halfGradedPiece`,
  `TauCeti.quantumDividedPower_halfGenerator_mul_mem_halfGradedPiece`: `θᵢ^(n)` has multidegree
  `n αᵢ`, and multiplication by it raises the multidegree by `n αᵢ`.
* `TauCeti.freeRemove_quantumDividedPower_succ`, `TauCeti.diagScale_quantumDividedPower_ι`: the
  left skew derivative and the diagonal scalings of the divided powers in the free algebra.
* `TauCeti.halfRemove_quantumDividedPower_succ`, `TauCeti.halfRemoveRight_quantumDividedPower_succ`:
  the values on the divided powers of `θᵢ`.
* `TauCeti.halfRemove_quantumDividedPower_of_ne`,
  `TauCeti.halfRemoveRight_quantumDividedPower_of_ne`: the values on those of `θⱼ`, `j ≠ i`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.13, §1.4.
-/

public section

open FreeAlgebra Finset

namespace TauCeti

/-! ### The free algebra -/

section Free

variable {I K : Type*} [Field K]

/-- A diagonal scaling `θₗ ↦ cₗ θₗ` multiplies the divided power `θᵢ^(r)` by `cᵢ^r`. -/
theorem diagScale_quantumDividedPower_ι (c : I → K) (t : K) (i : I) (r : ℕ) :
    diagScale c (quantumDividedPower t (ι K i) r) =
      c i ^ r • quantumDividedPower t (ι K i) r := by
  simp only [map_quantumDividedPower, diagScale_ι, quantumDividedPower_smul]

variable [DecidableEq I] (χ : I → I → K)

/-- In rank one, the left skew derivative lowers a divided power:
`Lᵢ θᵢ^(n + 1) = t^n θᵢ^(n)` when `χ i i = t²` and `[n + 1]_t! ≠ 0`. -/
theorem freeRemove_quantumDividedPower_succ {i : I} {t : K} (ht : χ i i = t ^ 2) {n : ℕ}
    (hn : quantumFactorial t (n + 1) ≠ 0) :
    freeRemove χ i (quantumDividedPower t (ι K i) (n + 1)) =
      t ^ n • quantumDividedPower t (ι K i) n := by
  have hsub := sub_inv_ne_zero_of_quantumFactorial_ne_zero n.succ_ne_zero hn
  rw [quantumFactorial_succ, mul_ne_zero_iff] at hn
  simp only [quantumDividedPower_def, map_smul, freeRemove_ι_pow_succ, ht, ← pow_mul,
    sum_range_pow_two_mul_eq_pow_mul_quantumInteger hsub, smul_smul, quantumFactorial_succ]
  congr 1
  field_simp [hn.1, hn.2]

end Free

/-! ### The half algebra -/

variable {I K : Type*} [DecidableEq I] [Field K] (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i)

/-- The divided power `θᵢ^(n)` has multidegree `n αᵢ`, for every parameter `t`. -/
theorem quantumDividedPower_halfGenerator_mem_halfGradedPiece (i : I) (t : K) (n : ℕ) :
    quantumDividedPower t (halfGenerator χ hχ i) n ∈ halfGradedPiece χ hχ (Finsupp.single i n) := by
  simpa using quantumDividedPower_mem_graded t (halfGenerator_mem_halfGradedPiece χ hχ i) n

variable {χ hχ} in
/-- Left multiplication by the divided power `θᵢ^(n)` raises the multidegree by `n αᵢ`. -/
theorem quantumDividedPower_halfGenerator_mul_mem_halfGradedPiece {ν : I →₀ ℕ} {x : Half χ hχ}
    (hx : x ∈ halfGradedPiece χ hχ ν) (i : I) (t : K) (n : ℕ) :
    quantumDividedPower t (halfGenerator χ hχ i) n * x ∈
      halfGradedPiece χ hχ (ν + Finsupp.single i n) := by
  rw [add_comm]
  exact SetLike.mul_mem_graded
    (quantumDividedPower_halfGenerator_mem_halfGradedPiece χ hχ i t n) hx

private theorem quantumDividedPower_halfGenerator (t : K) (i : I) (n : ℕ) :
    quantumDividedPower t (halfGenerator χ hχ i) n =
      halfMk χ hχ (quantumDividedPower t (ι K i) n) := by
  rw [map_quantumDividedPower, halfMk_ι]

/-- The right skew derivative of a divided power, from the left one by word reversal. -/
private theorem halfRemoveRight_quantumDividedPower (t : K) (i j : I) (n : ℕ) :
    halfRemoveRight χ hχ i (quantumDividedPower t (halfGenerator χ hχ j) n) =
      halfMk χ hχ (star (freeRemove χ i (quantumDividedPower t (ι K j) n))) := by
  rw [quantumDividedPower_halfGenerator, halfRemoveRight_halfMk, freeRemoveRight_eq_star,
    star_quantumDividedPower, star_ι]

variable {χ} in
/-- `Lᵢ θᵢ^(n + 1) = t^n θᵢ^(n)` when `χ i i = t²` and `[n + 1]_t! ≠ 0`. -/
@[simp]
theorem halfRemove_quantumDividedPower_succ {i : I} {t : K} (ht : χ i i = t ^ 2) {n : ℕ}
    (hn : quantumFactorial t (n + 1) ≠ 0) :
    halfRemove χ hχ i (quantumDividedPower t (halfGenerator χ hχ i) (n + 1)) =
      t ^ n • quantumDividedPower t (halfGenerator χ hχ i) n := by
  rw [quantumDividedPower_halfGenerator, halfRemove_halfMk,
    freeRemove_quantumDividedPower_succ χ ht hn, map_smul, quantumDividedPower_halfGenerator]

variable {χ} in
/-- `Rᵢ θᵢ^(n + 1) = t^n θᵢ^(n)` when `χ i i = t²` and `[n + 1]_t! ≠ 0`. -/
@[simp]
theorem halfRemoveRight_quantumDividedPower_succ {i : I} {t : K} (ht : χ i i = t ^ 2) {n : ℕ}
    (hn : quantumFactorial t (n + 1) ≠ 0) :
    halfRemoveRight χ hχ i (quantumDividedPower t (halfGenerator χ hχ i) (n + 1)) =
      t ^ n • quantumDividedPower t (halfGenerator χ hχ i) n := by
  rw [halfRemoveRight_quantumDividedPower, freeRemove_quantumDividedPower_succ χ ht hn,
    FreeAlgebra.star_smul, star_quantumDividedPower, star_ι, map_smul,
    quantumDividedPower_halfGenerator]

/-- `Lᵢ θⱼ^(n) = 0` for `i ≠ j`. -/
@[simp]
theorem halfRemove_quantumDividedPower_of_ne {i j : I} (hij : i ≠ j) (t : K) (n : ℕ) :
    halfRemove χ hχ i (quantumDividedPower t (halfGenerator χ hχ j) n) = 0 := by
  rw [quantumDividedPower_halfGenerator, halfRemove_halfMk, quantumDividedPower_def, map_smul,
    freeRemove_ι_pow_of_ne _ hij, smul_zero, map_zero]

/-- `Rᵢ θⱼ^(n) = 0` for `i ≠ j`. -/
@[simp]
theorem halfRemoveRight_quantumDividedPower_of_ne {i j : I} (hij : i ≠ j) (t : K) (n : ℕ) :
    halfRemoveRight χ hχ i (quantumDividedPower t (halfGenerator χ hχ j) n) = 0 := by
  rw [halfRemoveRight_quantumDividedPower, quantumDividedPower_def, map_smul,
    freeRemove_ι_pow_of_ne _ hij, smul_zero, star_zero, map_zero]

end TauCeti
