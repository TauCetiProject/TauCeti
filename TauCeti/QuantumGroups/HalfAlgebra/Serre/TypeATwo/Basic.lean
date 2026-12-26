/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre
public import TauCeti.QuantumGroups.QuantumInteger.Straightening

import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Symmetrizable

/-!
# Divided powers in the half quantum algebra for a pair of roots of type `A₂`

Let `D` be a Cartan datum and `i`, `j` indices with `aᵢⱼ = aⱼᵢ = -1`. Then `dᵢ = dⱼ`. If
`[2]_(qᵢ)! ≠ 0`, the quantum Serre relations say that `t = θⱼ θᵢ - qᵢ θᵢ θⱼ` satisfies
`t θᵢ = qᵢ⁻¹ θᵢ t` and `θⱼ t = qᵢ⁻¹ t θⱼ`. The first relation needs only `aᵢⱼ = -1`, and the second,
with `qⱼ` for `qᵢ`, needs only `aⱼᵢ = -1`. The straightening formula of
`TauCeti.QuantumGroups.QuantumInteger.Straightening` then applies to `θⱼ^(m) θᵢ^(n)`, if the
quantum factorial of `max m n` at `qᵢ` is also not zero. The equality

`θᵢ^(l) θⱼ^(l + n) θᵢ^(n) = θⱼ^(n) θᵢ^(l + n) θⱼ^(l)`

holds for all `q`, `l` and `n`, with no condition on quantum factorials. The other indices of `D`
are arbitrary.

## Main results

* `TauCeti.halfGenerator_sub_smul_mul`, `TauCeti.halfGenerator_mul_sub_smul`: the relations of `t`,
  if `[2]_(qᵢ)! ≠ 0`, respectively `[2]_(qⱼ)! ≠ 0`.
* `TauCeti.halfGenerator_mul_sub_smul_of_cartan_eq_neg_one`: the second relation if
  `[2]_(qᵢ)! ≠ 0`, for `aᵢⱼ = aⱼᵢ = -1`.
* `TauCeti.quantumDividedPower_halfGenerator_mul_mul`: the equality of the two products, for all
  parameters.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), Example 12.2.
-/

public section

namespace TauCeti

open QuantizedEnvelopingAlgebra

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] {D : CartanDatum I X Y}
  {q : K} {i j : I}

section Half

variable [DecidableEq I]

local notation "θ" => halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "qᵢ" => q ^ D.symmetrizer i
local notation "qⱼ" => q ^ D.symmetrizer j

/-- Suppose `aᵢⱼ = -1` and `[2]_(qᵢ)! ≠ 0`, and let `u + u⁻¹ = qᵢ + qᵢ⁻¹`, for example `u = qᵢ` or
`u = qᵢ⁻¹`. Then `t = θⱼ θᵢ - u θᵢ θⱼ` satisfies `t θᵢ = u⁻¹ θᵢ t`. -/
theorem halfGenerator_sub_smul_mul (hij : D.cartan i j = -1)
    (h2 : quantumFactorial qᵢ 2 ≠ 0) {u : K} (hu : u + u⁻¹ = qᵢ + qᵢ⁻¹) :
    (θ j * θ i - u • (θ i * θ j)) * θ i = u⁻¹ • (θ i * (θ j * θ i - u • (θ i * θ j))) := by
  rw [sub_smul_mul_eq_iff (ne_zero_of_add_inv_eq_of_quantumFactorial_two_ne_zero h2 hu), hu]
  exact (serreSum_eq_zero_iff_of_cartan_eq_neg_one hij h2).1 (serreSum_halfGenerator_eq_zero
    D q (D.toSymmetrizableDatum.ne_of_cartan_eq_neg_one (by simpa using hij))
    (by rwa [D.serreLength_def, hij]))

/-- Suppose `aⱼᵢ = -1` and `[2]_(qⱼ)! ≠ 0`, and let `u + u⁻¹ = qⱼ + qⱼ⁻¹`, for example `u = qⱼ` or
`u = qⱼ⁻¹`. Then `t = θⱼ θᵢ - u θᵢ θⱼ` satisfies `θⱼ t = u⁻¹ t θⱼ`. -/
theorem halfGenerator_mul_sub_smul (hji : D.cartan j i = -1)
    (h2 : quantumFactorial qⱼ 2 ≠ 0) {u : K} (hu : u + u⁻¹ = qⱼ + qⱼ⁻¹) :
    θ j * (θ j * θ i - u • (θ i * θ j)) = u⁻¹ • ((θ j * θ i - u • (θ i * θ j)) * θ j) := by
  rw [mul_sub_smul_eq_iff (ne_zero_of_add_inv_eq_of_quantumFactorial_two_ne_zero h2 hu), hu]
  exact (serreSum_eq_zero_iff_of_cartan_eq_neg_one hji h2).1 (serreSum_halfGenerator_eq_zero
    D q (D.toSymmetrizableDatum.ne_of_cartan_eq_neg_one (by simpa using hji))
    (by rwa [D.serreLength_def, hji]))

/-- If `aᵢⱼ = aⱼᵢ = -1`, `[2]_(qᵢ)! ≠ 0` and `u + u⁻¹ = qᵢ + qᵢ⁻¹`, then `t = θⱼ θᵢ - u θᵢ θⱼ`
satisfies `θⱼ t = u⁻¹ t θⱼ`. This is `halfGenerator_mul_sub_smul`, stated with `qᵢ`, which is equal
to `qⱼ` here. -/
theorem halfGenerator_mul_sub_smul_of_cartan_eq_neg_one (hij : D.cartan i j = -1)
    (hji : D.cartan j i = -1) (h2 : quantumFactorial qᵢ 2 ≠ 0) {u : K} (hu : u + u⁻¹ = qᵢ + qᵢ⁻¹) :
    θ j * (θ j * θ i - u • (θ i * θ j)) = u⁻¹ • ((θ j * θ i - u • (θ i * θ j)) * θ j) := by
  rw [D.symmetrizer_eq_of_cartan_eq (hij.trans hji.symm) (by simp [hij])] at h2 hu
  exact halfGenerator_mul_sub_smul hji h2 hu

/-- **The two families of monomials in type `A₂` agree on their boundary.** If `aᵢⱼ = aⱼᵢ = -1`,
then `θᵢ^(l) θⱼ^(l + n) θᵢ^(n) = θⱼ^(n) θᵢ^(l + n) θⱼ^(l)`, for all `q`, `l` and `n`. If the quantum
factorial of `l + n` at `qᵢ` is zero, both sides are zero. -/
theorem quantumDividedPower_halfGenerator_mul_mul (hij : D.cartan i j = -1)
    (hji : D.cartan j i = -1) (l n : ℕ) :
    quantumDividedPower qᵢ (θ i) l * quantumDividedPower qᵢ (θ j) (l + n) *
        quantumDividedPower qᵢ (θ i) n =
      quantumDividedPower qᵢ (θ j) n * quantumDividedPower qᵢ (θ i) (l + n) *
        quantumDividedPower qᵢ (θ j) l := by
  by_cases h : quantumFactorial qᵢ (l + n) = 0
  · simp [quantumDividedPower_def _ _ (l + n), h]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h2 : quantumFactorial qᵢ 2 ≠ 0 := quantumFactorial_ne_zero_of_le (by omega) h
  exact quantumDividedPower_mul_mul_quantumDividedPower_of_mul_eq_smul_mul_add
    (t := θ j * θ i - qᵢ • (θ i * θ j)) (by abel) (halfGenerator_sub_smul_mul hij h2 rfl)
    (halfGenerator_mul_sub_smul_of_cartan_eq_neg_one hij hji h2 rfl) l n

end Half

end TauCeti
