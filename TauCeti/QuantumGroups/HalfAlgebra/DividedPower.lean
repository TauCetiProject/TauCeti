/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
import TauCeti.Algebra.Star.Free
import TauCeti.QuantumGroups.HalfAlgebra.Serre

/-!
# Skew derivatives of divided powers in Lusztig's half algebra

Let `Lᵢ = halfRemove χ hχ i` and `Rᵢ = halfRemoveRight χ hχ i` be the two skew derivatives of
Lusztig's algebra `f` with generators `θᵢ`. When `χ i i = t²`, both lower the divided powers of `θᵢ`
in the parameter `t`: `Lᵢ θᵢ^(n + 1) = Rᵢ θᵢ^(n + 1) = t^n θᵢ^(n)`. Both kill the divided powers of
`θⱼ` for `j ≠ i`.

## Main results

* `TauCeti.halfRemove_quantumDividedPower_succ`, `TauCeti.halfRemoveRight_quantumDividedPower_succ`:
  the values on the divided powers of `θᵢ`.
* `TauCeti.halfRemove_quantumDividedPower_of_ne`,
  `TauCeti.halfRemoveRight_quantumDividedPower_of_ne`: the values on those of `θⱼ`, `j ≠ i`.
* `TauCeti.halfScale_quantumDividedPower`: the diagonal scalings of divided powers.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.13, §1.4.
-/

public section

open FreeAlgebra

namespace TauCeti

variable {I K : Type*} [DecidableEq I] [Field K] (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i)

private theorem quantumDividedPower_halfGenerator (t : K) (i : I) (n : ℕ) :
    quantumDividedPower t (halfGenerator χ hχ i) n =
      halfMk χ hχ (quantumDividedPower t (ι K i) n) := by
  rw [map_quantumDividedPower, halfMk_ι]

omit [DecidableEq I] in
private theorem star_quantumDividedPower_ι (t : K) (i : I) (n : ℕ) :
    star (quantumDividedPower t (ι K i) n) = quantumDividedPower t (ι K i) n := by
  simp [quantumDividedPower_def, Algebra.smul_def, Algebra.commutes]

/-- A diagonal scaling `θⱼ ↦ cⱼ θⱼ` multiplies `θᵢ^(n)` by `cᵢ^n`. -/
theorem halfScale_quantumDividedPower (c : I → K) (t : K) (i : I) (n : ℕ) :
    halfScale χ hχ c (quantumDividedPower t (halfGenerator χ hχ i) n) =
      c i ^ n • quantumDividedPower t (halfGenerator χ hχ i) n := by
  rw [map_quantumDividedPower, halfScale_generator, quantumDividedPower_smul]

variable {χ} in
/-- `Lᵢ θᵢ^(n + 1) = t^n θᵢ^(n)` when `χ i i = t²` and `[n + 1]_t! ≠ 0`. -/
theorem halfRemove_quantumDividedPower_succ {i : I} {t : K} (ht : χ i i = t ^ 2) {n : ℕ}
    (hn : quantumFactorial t (n + 1) ≠ 0) :
    halfRemove χ hχ i (quantumDividedPower t (halfGenerator χ hχ i) (n + 1)) =
      t ^ n • quantumDividedPower t (halfGenerator χ hχ i) n := by
  rw [quantumDividedPower_halfGenerator, halfRemove_halfMk,
    freeRemove_quantumDividedPower_succ χ ht hn, map_smul, quantumDividedPower_halfGenerator]

variable {χ} in
/-- `Rᵢ θᵢ^(n + 1) = t^n θᵢ^(n)` when `χ i i = t²` and `[n + 1]_t! ≠ 0`. -/
theorem halfRemoveRight_quantumDividedPower_succ {i : I} {t : K} (ht : χ i i = t ^ 2) {n : ℕ}
    (hn : quantumFactorial t (n + 1) ≠ 0) :
    halfRemoveRight χ hχ i (quantumDividedPower t (halfGenerator χ hχ i) (n + 1)) =
      t ^ n • quantumDividedPower t (halfGenerator χ hχ i) n := by
  rw [quantumDividedPower_halfGenerator, halfRemoveRight_halfMk, freeRemoveRight_eq_star,
    star_quantumDividedPower_ι, freeRemove_quantumDividedPower_succ χ ht hn, FreeAlgebra.star_smul,
    star_quantumDividedPower_ι, map_smul, quantumDividedPower_halfGenerator]

/-- `Lᵢ θⱼ^(n) = 0` for `i ≠ j`. -/
theorem halfRemove_quantumDividedPower_of_ne {i j : I} (hij : i ≠ j) (t : K) (n : ℕ) :
    halfRemove χ hχ i (quantumDividedPower t (halfGenerator χ hχ j) n) = 0 := by
  rw [quantumDividedPower_halfGenerator, halfRemove_halfMk, quantumDividedPower_def, map_smul,
    freeRemove_ι_pow_of_ne _ hij, smul_zero, map_zero]

/-- `Rᵢ θⱼ^(n) = 0` for `i ≠ j`. -/
theorem halfRemoveRight_quantumDividedPower_of_ne {i j : I} (hij : i ≠ j) (t : K) (n : ℕ) :
    halfRemoveRight χ hχ i (quantumDividedPower t (halfGenerator χ hχ j) n) = 0 := by
  rw [quantumDividedPower_halfGenerator, halfRemoveRight_halfMk, freeRemoveRight_eq_star,
    star_quantumDividedPower_ι, quantumDividedPower_def, map_smul, freeRemove_ι_pow_of_ne _ hij,
    smul_zero, star_zero, map_zero]

end TauCeti
