/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HyperKloosterman.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.GroupWithZero.Units
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.Ring

/-!
# Even orthogonal exponential sums

For a finite commutative ring `R`, an additive character `ψ : AddChar R K`, `n ≥ 1` and a unit
`a` of `R`, the even orthogonal exponential sum is

  `U_n(ψ, a) = ∑_{x₁, …, x_{2n} ∈ Rˣ} ψ (x₁ + ⋯ + x_{2n} + a (x₁ + x₂) / (x₁ ⋯ x_{2n}))`.

Over a finite field `F` the shifted sums `U_n(ψ, a) - #F`, multiplied in odd characteristic by a
quadratic Gauss sum, are, up to normalization, the Frobenius traces of the standard
representation of the odd orthogonal Bessel F-isocrystal of Xu and Zhu. Their comparison with
the hyper-Kloosterman sums `Kl_k(ψ, r) = ∑_{x₁ ⋯ xₖ = r} ψ (x₁ + ⋯ + xₖ)` starts from an
elementary convolution identity. The two distinguished variables give the square of a classical
Kloosterman sum,

  `Kl₂(ψ, u)² = ∑_{x₁, x₂ ∈ Rˣ} ψ (x₁ + x₂ + u (x₁ + x₂) / (x₁ x₂))`,

and substituting `u = a / (x₃ ⋯ x_{2n})` gives

  `U_n(ψ, a) = ∑_{u ∈ Rˣ} Kl₂(ψ, u)² Kl_{2n-2}(ψ, u⁻¹ a)`.

In particular `U₁(ψ, a) = Kl₂(ψ, a)²`. Over a finite field `F` and for a nontrivial `ψ`, the
hyper-Kloosterman sums of rank `2n - 2` add up to `(-1) ^ (2n - 2) = 1`, which gives

  `U_n(ψ, a) - #F = ∑_{u ∈ Fˣ} (Kl₂(ψ, u)² - #F) Kl_{2n-2}(ψ, u⁻¹ a)`.

Together with the convolution `Kl_{2n+1} = Kl₃ * Kl_{2n-2}` of hyper-Kloosterman sums
(`TauCeti.hyperKloosterman_add`), this reduces the identity `U_n(ψ, a) - #F = Kl_{2n+1}(ψ, a)`,
which holds in characteristic two for the trace character, to its case `n = 1`, Carlitz's
identity `Kl₂(ψ, a)² - #F = Kl₃(ψ, a)`.

## Main definitions

* `TauCeti.orthogonalSum R n ψ a`: the even orthogonal exponential sum `U_n(ψ, a)`.

## Main statements

* `TauCeti.sq_hyperKloosterman_two`: the square of a classical Kloosterman sum as a sum over two
  units.
* `TauCeti.orthogonalSum_eq_sum_sq_mul_hyperKloosterman`: the convolution identity
  `U_n(ψ, a) = ∑_u Kl₂(ψ, u)² Kl_{2n-2}(ψ, u⁻¹ a)`.
* `TauCeti.orthogonalSum_one`: `U₁(ψ, a) = Kl₂(ψ, a)²`.
* `TauCeti.orthogonalSum_sub_card_eq_sum`: over a finite field, for a nontrivial `ψ`,
  `U_n(ψ, a) - #F = ∑_u (Kl₂(ψ, u)² - #F) Kl_{2n-2}(ψ, u⁻¹ a)`.
* `TauCeti.orthogonalSum_sub_card_eq_hyperKloosterman_of_one`: if
  `U₁(ψ, u) - #F = Kl₃(ψ, u)` for every unit `u`, then `U_n(ψ, a) - #F = Kl_{2n+1}(ψ, a)` for
  every `n ≥ 1`.
* `TauCeti.sq_hyperKloosterman_two_sub_card_eq_one_add_sum`: over a finite field, for a
  nontrivial `ψ`, `Kl₂(ψ, a)² - #F = 1 + ∑_{s ∈ Fˣ} ∑_{z ∈ F} ψ (s + a / (s z (1 - z)))`, the
  common first step of the comparisons of `Kl₂(ψ, a)² - #F` with sums of rank three.

## References

* D. Xu and X. Zhu, *Bessel F-isocrystals for reductive groups*, Invent. Math. 227 (2022),
  997–1092, §1.2.9 and Corollary 5.3.11.
* L. Carlitz, *A note on exponential sums*, Pacific J. Math. 30 (1969), 35–37, identity (4).
-/

public section

open Finset

namespace TauCeti

variable (R : Type*) [CommRing R] [Finite R] {K : Type*} [CommSemiring K]

/-- The even orthogonal exponential sum
`U_n(ψ, a) = ∑ ψ (x₁ + ⋯ + x_{2n} + a (x₁ + x₂) / (x₁ ⋯ x_{2n}))` over the `2n`-tuples of
units of `R`, written with the two distinguished variables `x₁, x₂` first and the `2n - 2`
others as a tuple `y`. It is meant for `n ≥ 1`; at `n = 0` the truncated subtraction leaves the
two distinguished variables, and the sum is `U₁(ψ, a)`. -/
noncomputable def orthogonalSum (n : ℕ) (ψ : AddChar R K) (a : Rˣ) : K := by
  classical
  letI := Fintype.ofFinite R
  exact ∑ x₁ : Rˣ, ∑ x₂ : Rˣ, ∑ y : Fin (2 * n - 2) → Rˣ,
    ψ (x₁ + x₂ + ∑ i, (y i : R) + a * (x₁ + x₂) * ((x₁ * x₂ * ∏ i, y i)⁻¹ : Rˣ))

variable {R}

/-- The defining sum of `orthogonalSum`, for any choice of the `Fintype` and decidability
instances. -/
theorem orthogonalSum_def [Fintype R] [DecidableEq R] (n : ℕ) (ψ : AddChar R K) (a : Rˣ) :
    orthogonalSum R n ψ a = ∑ x₁ : Rˣ, ∑ x₂ : Rˣ, ∑ y : Fin (2 * n - 2) → Rˣ,
      ψ (x₁ + x₂ + ∑ i, (y i : R) + a * (x₁ + x₂) * ((x₁ * x₂ * ∏ i, y i)⁻¹ : Rˣ)) := by
  unfold orthogonalSum
  congr!

/-- The square of the classical Kloosterman sum `Kl₂(ψ, u) = ∑_{x ∈ Rˣ} ψ (x + u x⁻¹)` is the
sum over pairs of units `∑_{x₁, x₂} ψ (x₁ + x₂ + u (x₁ + x₂) / (x₁ x₂))`. -/
theorem sq_hyperKloosterman_two [Fintype R] [DecidableEq R] (ψ : AddChar R K) (u : Rˣ) :
    hyperKloosterman R 2 ψ u ^ 2 =
      ∑ x₁ : Rˣ, ∑ x₂ : Rˣ, ψ (x₁ + x₂ + u * (x₁ + x₂) * ((x₁ * x₂)⁻¹ : Rˣ)) := by
  rw [hyperKloosterman_two, sq, sum_mul_sum]
  refine sum_congr rfl fun x₁ _ ↦ sum_congr rfl fun x₂ _ ↦ ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [Units.val_mul, mul_inv]
  linear_combination (-(u * ((x₂⁻¹ : Rˣ) : R))) * Units.mul_inv x₁ -
    (u * ((x₁⁻¹ : Rˣ) : R)) * Units.mul_inv x₂

/-- **The convolution identity.** The even orthogonal sum is the convolution over `Rˣ` of the
squared classical Kloosterman sums with the hyper-Kloosterman sums of rank `2n - 2`:
`U_n(ψ, a) = ∑_{u ∈ Rˣ} Kl₂(ψ, u)² Kl_{2n-2}(ψ, u⁻¹ a)`. Here `u = a / (x₃ ⋯ x_{2n})`. -/
theorem orthogonalSum_eq_sum_sq_mul_hyperKloosterman [Fintype R] [DecidableEq R] (n : ℕ)
    (ψ : AddChar R K) (a : Rˣ) :
    orthogonalSum R n ψ a =
      ∑ u : Rˣ, hyperKloosterman R 2 ψ u ^ 2 * hyperKloosterman R (2 * n - 2) ψ (u⁻¹ * a) := by
  -- index by `v = x₃ ⋯ x_{2n}`, the product of the tuple `y`, instead of `u = a v⁻¹`
  rw [← Fintype.sum_equiv ((Equiv.inv Rˣ).trans (Equiv.mulLeft a))
    (fun v ↦ hyperKloosterman R 2 ψ (a * v⁻¹) ^ 2 * hyperKloosterman R (2 * n - 2) ψ v) _
    fun v ↦ by simp, sum_mul_hyperKloosterman, orthogonalSum_def]
  -- move the sum over `y` inside and merge `ψ (∑ yᵢ)` into the summand
  symm
  simp_rw [sq_hyperKloosterman_two, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x₁ _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun x₂ _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [Units.val_mul, mul_inv]
  ring

/-- With no further variables, the even orthogonal sum `U₁(ψ, a)` is the square of the classical
Kloosterman sum `Kl₂(ψ, a)`. -/
@[simp]
theorem orthogonalSum_one (ψ : AddChar R K) (a : Rˣ) :
    orthogonalSum R 1 ψ a = hyperKloosterman R 2 ψ a ^ 2 := by
  classical
  have := Fintype.ofFinite R
  simp [orthogonalSum_eq_sum_sq_mul_hyperKloosterman, inv_mul_eq_one]

section Field

variable {F : Type*} [Field F] {K : Type*} [CommRing K] [IsDomain K] {ψ : AddChar F K}

/-- **The convolution identity, centered.** Over a finite field `F` and for a nontrivial `ψ`
with values in a domain,
`U_n(ψ, a) - #F = ∑_{u ∈ Fˣ} (Kl₂(ψ, u)² - #F) Kl_{2n-2}(ψ, u⁻¹ a)`: the hyper-Kloosterman sums
of the even rank `2n - 2` add up to `1`. -/
theorem orthogonalSum_sub_card_eq_sum [Fintype F] [DecidableEq F] (hψ : ψ ≠ 1) (n : ℕ)
    (a : Fˣ) :
    orthogonalSum F n ψ a - Nat.card F =
      ∑ u : Fˣ, (hyperKloosterman F 2 ψ u ^ 2 - Nat.card F) *
        hyperKloosterman F (2 * n - 2) ψ (u⁻¹ * a) := by
  have hsum : ∑ u : Fˣ, hyperKloosterman F (2 * n - 2) ψ (u⁻¹ * a) = 1 := by
    rw [Fintype.sum_equiv ((Equiv.inv Fˣ).trans (Equiv.mulRight a))
      (fun u ↦ hyperKloosterman F (2 * n - 2) ψ (u⁻¹ * a))
      (fun r ↦ hyperKloosterman F (2 * n - 2) ψ r) fun _ ↦ by simp,
      sum_hyperKloosterman_eq_neg_one_pow hψ, Even.neg_one_pow ⟨n - 1, by omega⟩]
  simp_rw [orthogonalSum_eq_sum_sq_mul_hyperKloosterman, sub_mul, sum_sub_distrib, ← mul_sum,
    hsum, mul_one]

/-- **Reduction to the first orthogonal sum.** Over a finite field `F` and for `ψ` with values in
a domain, if `U₁(ψ, u) - #F = Kl₃(ψ, u)` for every unit `u`, then
`U_n(ψ, a) - #F = Kl_{2n+1}(ψ, a)` for every `n ≥ 1` and every unit `a`. In characteristic two
the hypothesis is Carlitz's identity `Kl₂(ψ, u)² - #F = Kl₃(ψ, u)` for the trace character. -/
theorem orthogonalSum_sub_card_eq_hyperKloosterman_of_one [Finite F]
    (h : ∀ u : Fˣ, orthogonalSum F 1 ψ u - Nat.card F = hyperKloosterman F 3 ψ u) {n : ℕ}
    (hn : 1 ≤ n) (a : Fˣ) :
    orthogonalSum F n ψ a - Nat.card F = hyperKloosterman F (2 * n + 1) ψ a := by
  classical
  have := Fintype.ofFinite F
  rw [show 2 * n + 1 = 3 + (2 * n - 2) by omega, hyperKloosterman_add]
  rcases eq_or_ne ψ 1 with rfl | hψ
  · -- for the trivial character the hypothesis at `u = 1` says that `#F = 0` in `K`
    have hq : (Nat.card F : K) = 0 := by simpa using h 1
    rw [hq, sub_zero]
    simp [orthogonalSum_eq_sum_sq_mul_hyperKloosterman]
  rw [orthogonalSum_sub_card_eq_sum hψ]
  simp_rw [← orthogonalSum_one, h]

/-- The square of the classical Kloosterman sum, extended to all pairs of elements of `F` with
`0⁻¹ = 0`: the pairs with a zero entry contribute `-1`. -/
private theorem sum_sum_add_mul_add_mul_inv [Fintype F] (hψ : ψ ≠ 1) (a : Fˣ) :
    ∑ x : F, ∑ y : F, ψ (x + y + a * (x + y) * (x * y)⁻¹) =
      hyperKloosterman F 2 ψ a ^ 2 - 1 := by
  classical
  have hu : ∑ x : Fˣ, ψ x = -1 := by simpa using AddChar.sum_units_mul_eq_neg_one ψ hψ 1
  simp only [Fintype.sum_eq_add_sum_units, zero_add, add_zero, zero_mul, mul_zero, inv_zero,
    AddChar.map_zero_eq_one, sum_add_distrib, hu, sq_hyperKloosterman_two, Units.val_mul,
    Units.val_inv_eq_inv_val]
  ring

/-- **The squared Kloosterman sum by sum and ratio.** Over a finite field `F` with `q` elements,
for a nontrivial `ψ` with values in a domain and every unit `a`,
`Kl₂(ψ, a)² - q = 1 + ∑_{s ∈ Fˣ} ∑_{z ∈ F} ψ (s + a / (s z (1 - z)))`, with `0⁻¹ = 0`. The pair
`(x, y)` of `Kl₂(ψ, a)² = ∑_{x, y} ψ (x + y + a (x + y) / (x y))` is written as `(s z, s (1 - z))`
with `s = x + y`; the pairs with `x + y = 0` contribute `q - 1`. -/
theorem sq_hyperKloosterman_two_sub_card_eq_one_add_sum [Fintype F] [DecidableEq F]
    (hψ : ψ ≠ 1) (a : Fˣ) :
    hyperKloosterman F 2 ψ a ^ 2 - Nat.card F =
      1 + ∑ s : Fˣ, ∑ z : F, ψ (s + a * (s * (z * (1 - z)))⁻¹) := by
  -- substitute `y = s - x`, so that `x + y = s`
  have h₁ (x : F) : ∑ y : F, ψ (x + y + a * (x + y) * (x * y)⁻¹) =
      ∑ s : F, ψ (s + a * s * (x * (s - x))⁻¹) :=
    (Fintype.sum_equiv (Equiv.subRight x) _ _ fun s ↦ by
      rw [Equiv.subRight_apply, add_sub_cancel]).symm
  -- for `s ≠ 0`, substitute `x = s z`, so that `x (s - x) = s² z (1 - z)`
  have h₂ (s : Fˣ) : ∑ x : F, ψ (s + a * s * (x * (s - x))⁻¹) =
      ∑ z : F, ψ (s + a * (s * (z * (1 - z)))⁻¹) := by
    refine (Fintype.sum_equiv (Units.mulLeft s) (fun z ↦ ψ (s + a * (s * (z * (1 - z)))⁻¹))
      (fun x ↦ ψ (s + a * s * (x * (s - x))⁻¹)) fun z ↦ congrArg ψ ?_).symm
    rw [Units.mulLeft_apply, show (s : F) * z * (s - s * z) = s * (s * (z * (1 - z))) by ring]
    rw [mul_inv (s : F) (s * (z * (1 - z))), mul_assoc (a : F), mul_inv_cancel_left₀ s.ne_zero]
  have h := sum_sum_add_mul_add_mul_inv hψ a
  simp_rw [h₁] at h
  rw [sum_comm, Fintype.sum_eq_add_sum_units] at h
  simp only [h₂, zero_add, mul_zero, zero_mul, AddChar.map_zero_eq_one, sum_const, card_univ,
    nsmul_one] at h
  rw [Nat.card_eq_fintype_card]
  linear_combination -h

end Field

end TauCeti
