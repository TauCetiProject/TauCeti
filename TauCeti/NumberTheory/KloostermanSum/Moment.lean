/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.KloostermanSum.Basic

/-!
# The second moment of Kloosterman sums

Let `R` be a finite commutative ring and `ψ` a primitive additive character of `R` with values in
a domain. Summing a product of two Kloosterman sums `K(a, b) = K(1, ψ; a, b)` over their common
second frequency `b` imposes `y = -x` on their summation variables, so

  `∑_{b ∈ R} K(a, b) K(c, b) = #R · K(a - c, 0)`.

Over a finite field `F` with `q` elements, a nontrivial `ψ` is primitive and `K(0, 0) = q - 1`.
Removing the term `K(a, 0)² = 1` at `b = 0` gives the second moment over the nonzero frequencies,

  `∑_{b ∈ Fˣ} K(a, b)² = q (q - 1) - 1`

for every unit `a`. For `F = 𝔽_p` with the standard additive character this is the identity
`∑_{c ∈ 𝔽_p^×} K(1, c)² = p (p - 1) - 1` used to show that the Kloosterman angle never reaches
`0` or `π`.

## Main results

* `TauCeti.sum_kloostermanSum_one_mul`: for a primitive `ψ` with values in a domain,
  `∑_b K(a, b) K(c, b) = #R · K(a - c, 0)`.
* `TauCeti.sum_sq_kloostermanSum_one_units`: over a finite field, for `ψ ≠ 1` and a unit `a`,
  `∑_{b ∈ Fˣ} K(a, b)² = q (q - 1) - 1`.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004,
  §11.7.
-/

public section

open Finset

namespace TauCeti

variable {R R' : Type*} [CommRing R] [Fintype R] [CommRing R'] [IsDomain R']

/-- For a primitive `ψ`, the sum over `b` of the phases of two Kloosterman terms at units `x`
and `y` is `#R · ψ((a - c) x)` if `y = -x`, and zero otherwise. -/
private theorem sum_addChar_mul_addChar_eq_ite {ψ : AddChar R R'} (hψ : ψ.IsPrimitive)
    (a c : R) (x y : Rˣ) [Decidable (y = -x)] :
    ∑ b : R, ψ (a * x + b * ↑x⁻¹) * ψ (c * y + b * ↑y⁻¹) =
      if y = -x then (Nat.card R : R') * ψ ((a - c) * x) else 0 := by
  classical
  have hiff : (↑x⁻¹ : R) + ↑y⁻¹ = 0 ↔ y = -x := by
    rw [add_eq_zero_iff_neg_eq, ← Units.val_neg, Units.val_inj, ← inv_neg, inv_inj, eq_comm]
  calc ∑ b : R, ψ (a * x + b * ↑x⁻¹) * ψ (c * y + b * ↑y⁻¹)
      = ∑ b : R, ψ (a * x + c * y) * ψ (b * (↑x⁻¹ + ↑y⁻¹)) := by
        refine sum_congr rfl fun b _ ↦ ?_
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        ring_nf
    _ = _ := by
        rw [← mul_sum, AddChar.sum_mulShift _ hψ, Nat.card_eq_fintype_card]
        by_cases hy : y = -x
        · rw [ite_eq_left (hiff.mpr hy), ite_eq_left hy, hy, Units.val_neg, mul_neg, sub_mul,
            sub_eq_add_neg, mul_comm]
        · rw [ite_eq_right (mt hiff.mp hy), ite_eq_right hy, Nat.cast_zero, mul_zero]

/-- **Bilinear orthogonality in the second frequency.** For a primitive additive character `ψ`
with values in a domain, `∑_{b ∈ R} K(1, ψ; a, b) K(1, ψ; c, b) = #R · K(1, ψ; a - c, 0)`: after
summing over `b` only the pairs of opposite units survive. -/
theorem sum_kloostermanSum_one_mul {ψ : AddChar R R'} (hψ : ψ.IsPrimitive) (a c : R) :
    ∑ b : R, kloostermanSum 1 ψ a b * kloostermanSum 1 ψ c b =
      (Nat.card R : R') * kloostermanSum 1 ψ (a - c) 0 := by
  classical
  calc ∑ b : R, kloostermanSum 1 ψ a b * kloostermanSum 1 ψ c b
      = ∑ x : Rˣ, ∑ y : Rˣ, ∑ b : R, ψ (a * x + b * ↑x⁻¹) * ψ (c * y + b * ↑y⁻¹) := by
        simp only [kloostermanSum_def, MulChar.one_apply_coe, one_mul, sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun x _ ↦ sum_comm
    _ = _ := by
        simp_rw [sum_addChar_mul_addChar_eq_ite hψ]
        simp [kloostermanSum_def, mul_sum]

/-- **The second moment.** Over a finite field `F` with `q` elements, for a nontrivial additive
character `ψ` with values in a domain and a unit `a`,
`∑_{b ∈ Fˣ} K(1, ψ; a, b)² = q (q - 1) - 1`. -/
theorem sum_sq_kloostermanSum_one_units {F : Type*} [Field F] [Finite F] [Fintype Fˣ]
    {ψ : AddChar F R'} (hψ : ψ ≠ 1) (a : Fˣ) :
    ∑ b : Fˣ, kloostermanSum 1 ψ a b ^ 2 = (Nat.card F : R') * Nat.card Fˣ - 1 := by
  classical
  have := Fintype.ofFinite F
  have h := sum_kloostermanSum_one_mul (AddChar.IsPrimitive.of_ne_one hψ) (a : F) a
  simp only [← sq, sub_self, kloostermanSum_one_zero_zero] at h
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0,
    ← Fintype.sum_equiv unitsEquivNeZero (fun b : Fˣ ↦ kloostermanSum 1 ψ a b ^ 2) _
      (fun b ↦ by rw [unitsEquivNeZero_apply_coe]),
    kloostermanSum_one_zero_right hψ a.ne_zero] at h
  linear_combination h

end TauCeti
