/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing

import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

/-!
# The norm on the finite adele ring is multiplicative

Mathlib's norm on the finite adele ring `𝔸_f` of a Dedekind domain `R` with finite quotients and
fraction field `K` is the product `‖x‖ = ∏_v ‖x_v‖` of the local norms when `x` is a unit, and `0`
otherwise (`NumberField.FiniteAdeleRing.norm_def`). A product of finite adeles is a unit exactly
when both factors are, and on units the product is a finite one, so the norm is multiplicative on
all of `𝔸_f` and sends `1` to `1`. Since `‖u‖ ‖u⁻¹‖ = ‖1‖ = 1` for a unit `u`, a finite adele is
a unit exactly when its norm is nonzero.

For a number field `K`, Mathlib computes the norm of the image of a nonzero `x ∈ K` as
`|N_{K/ℚ} x|⁻¹` (`NumberField.FiniteAdeleRing.coe_norm_eq_inv_abs_norm`). Both sides vanish at
`x = 0`, so this holds for every `x`; for a rational number `q`, it reads `|q|^{-[K : ℚ]}`.

## Main results

* `NumberField.FiniteAdeleRing.instNormMulClass`: `‖x * y‖ = ‖x‖ * ‖y‖` on `𝔸_f`.
* `NumberField.FiniteAdeleRing.instNormOneClass`: `‖1‖ = 1` on `𝔸_f`.
* `NumberField.FiniteAdeleRing.isUnit_iff_norm_ne_zero`,
  `NumberField.FiniteAdeleRing.norm_pos_iff`: a finite adele is a unit exactly when its norm is
  nonzero, equivalently positive.
* `NumberField.FiniteAdeleRing.finprod_norm_units_pos`: `0 < ∏ᶠ v, ‖t_v‖` for a finite idele `t`.
* `NumberField.FiniteAdeleRing.norm_zero`, `NumberField.FiniteAdeleRing.norm_neg`,
  `NumberField.FiniteAdeleRing.norm_pow`, `NumberField.FiniteAdeleRing.norm_prod`: the norm of `0`,
  of `-x`, of `x ^ n` and of a finite product. Mathlib's root lemmas of these names need a
  seminormed ring, which `𝔸_f` is not.
* `NumberField.FiniteAdeleRing.norm_algebraMap_eq_inv_abs_norm`: `‖x‖ = |N_{K/ℚ} x|⁻¹` for every
  `x ∈ K`.
* `NumberField.FiniteAdeleRing.norm_algebraMap_ratCast`,
  `NumberField.FiniteAdeleRing.norm_intCast`, `NumberField.FiniteAdeleRing.norm_natCast`,
  `NumberField.FiniteAdeleRing.norm_ofNat`: the norm of a rational number, an integer, a natural
  number or a numeral `q` is `|q|^{-[K : ℚ]}`.
-/

public section

namespace NumberField.FiniteAdeleRing

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped AdeleRing

section Dedekind

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- The norm on the finite adele ring is multiplicative. -/
instance instNormMulClass : NormMulClass 𝔸ᶠ[R, K] where
  norm_mul x y := by
    by_cases hx : IsUnit x
    · by_cases hy : IsUnit y
      · rw [norm_eq_finprod_of_isUnit (hx.mul hy), norm_eq_finprod_of_isUnit hx,
          norm_eq_finprod_of_isUnit hy,
          ← finprod_mul_distrib (by exact hasFiniteMulSupport_norm hx.unit)
            (by exact hasFiniteMulSupport_norm hy.unit)]
        exact finprod_congr fun v ↦ by rw [FiniteAdeleRing.mul_apply, norm_mul]
      · rw [norm_eq_zero_of_not_isUnit fun h ↦ hy (isUnit_of_mul_isUnit_right h),
          norm_eq_zero_of_not_isUnit hy, mul_zero]
    · rw [norm_eq_zero_of_not_isUnit fun h ↦ hx (isUnit_of_mul_isUnit_left h),
        norm_eq_zero_of_not_isUnit hx, zero_mul]

/-- The norm of `1` in the finite adele ring is `1`. -/
instance instNormOneClass : NormOneClass 𝔸ᶠ[R, K] where
  norm_one := by
    rw [norm_eq_finprod_of_isUnit isUnit_one]
    simp only [FiniteAdeleRing.one_apply, norm_one, finprod_one]

/-- The norm on the finite adele ring is nonnegative. -/
protected theorem norm_nonneg (x : 𝔸ᶠ[R, K]) : 0 ≤ ‖x‖ := by
  by_cases hx : IsUnit x
  · rw [norm_eq_finprod_of_isUnit hx]
    exact finprod_nonneg fun v ↦ norm_nonneg (x v)
  · rw [norm_eq_zero_of_not_isUnit hx]

/-- A finite adele is a unit exactly when its norm is nonzero. -/
theorem isUnit_iff_norm_ne_zero {x : 𝔸ᶠ[R, K]} : IsUnit x ↔ ‖x‖ ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ h ↦ ?_, fun h ↦ ?_⟩
  · have hu1 := congrArg norm u.mul_inv
    rw [norm_mul, hu, h, zero_mul, norm_one] at hu1
    exact zero_ne_one hu1
  · by_contra hx
    exact h (norm_eq_zero_of_not_isUnit hx)

/-- A finite adele is a unit exactly when its norm is positive. -/
protected theorem norm_pos_iff {x : 𝔸ᶠ[R, K]} : 0 < ‖x‖ ↔ IsUnit x := by
  rw [isUnit_iff_norm_ne_zero, (FiniteAdeleRing.norm_nonneg x).lt_iff_ne']

/-- The product of the norms of the components of a finite idele is positive. -/
theorem finprod_norm_units_pos (t : 𝔸ᶠ[R, K]ˣ) : 0 < ∏ᶠ v, ‖(t : 𝔸ᶠ[R, K]) v‖ := by
  rw [← norm_eq_finprod_of_unit]
  exact FiniteAdeleRing.norm_pos_iff.2 t.isUnit

/-- The norm of `0` in a nontrivial finite adele ring is `0`. -/
@[simp]
protected theorem norm_zero [Nontrivial 𝔸ᶠ[R, K]] : ‖(0 : 𝔸ᶠ[R, K])‖ = 0 :=
  norm_eq_zero_of_not_isUnit not_isUnit_zero

/-- The norm on the finite adele ring is invariant under negation. -/
@[simp]
protected theorem norm_neg (x : 𝔸ᶠ[R, K]) : ‖-x‖ = ‖x‖ := by
  by_cases hx : IsUnit x
  · rw [norm_eq_finprod_of_isUnit hx.neg, norm_eq_finprod_of_isUnit hx]
    exact finprod_congr fun v ↦ by rw [FiniteAdeleRing.neg_apply, norm_neg]
  · rw [norm_eq_zero_of_not_isUnit hx,
      norm_eq_zero_of_not_isUnit (by rwa [IsUnit.neg_iff])]

/-- The norm of a power of a finite adele is the power of its norm. -/
@[simp]
protected theorem norm_pow (x : 𝔸ᶠ[R, K]) (n : ℕ) : ‖x ^ n‖ = ‖x‖ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, norm_one]
  | succ n ih => rw [pow_succ, pow_succ, norm_mul, ih]

/-- The norm of a finite product of finite adeles is the product of their norms. -/
@[simp]
protected theorem norm_prod {ι : Type*} (s : Finset ι) (f : ι → 𝔸ᶠ[R, K]) :
    ‖∏ i ∈ s, f i‖ = ∏ i ∈ s, ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, norm_one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, norm_mul, ih]

end Dedekind

variable {K : Type*} [Field K] [NumberField K]

/-- The norm of the image of `x ∈ K` in the finite adeles is `|N_{K/ℚ} x|⁻¹`. Unlike
`NumberField.FiniteAdeleRing.coe_norm_eq_inv_abs_norm`, this includes `x = 0`, where both sides
are `0`. -/
theorem norm_algebraMap_eq_inv_abs_norm (x : K) :
    ‖algebraMap K 𝔸ᶠ[K] x‖ = |Algebra.norm ℚ x|⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · have : Nontrivial 𝔸ᶠ[K] :=
      (algebraMap_injective (R := 𝓞 K) K (RingOfIntegers.not_isField K)).nontrivial
    rw [map_zero, FiniteAdeleRing.norm_zero, Algebra.norm_zero, abs_zero, inv_zero,
      Rat.cast_zero]
  · exact coe_norm_eq_inv_abs_norm hx

/-- The norm of a rational number `q` in the finite adeles of `K` is `|q|^{-[K : ℚ]}`. -/
@[simp]
theorem norm_algebraMap_ratCast (q : ℚ) :
    ‖algebraMap K 𝔸ᶠ[K] q‖ = (|(q : ℝ)| ^ Module.finrank ℚ K)⁻¹ := by
  rw [norm_algebraMap_eq_inv_abs_norm, ← map_ratCast (algebraMap ℚ K), Algebra.norm_algebraMap]
  simp

/-- The norm of an integer `m` in the finite adeles of `K` is `|m|^{-[K : ℚ]}`. -/
@[simp]
protected theorem norm_intCast (m : ℤ) : ‖(m : 𝔸ᶠ[K])‖ = (|(m : ℝ)| ^ Module.finrank ℚ K)⁻¹ := by
  simpa using norm_algebraMap_ratCast (K := K) m

/-- The norm of a natural number `n` in the finite adeles of `K` is `n^{-[K : ℚ]}`. -/
@[simp]
protected theorem norm_natCast (n : ℕ) : ‖(n : 𝔸ᶠ[K])‖ = ((n : ℝ) ^ Module.finrank ℚ K)⁻¹ := by
  simpa using FiniteAdeleRing.norm_intCast (K := K) n

/-- The norm of a numeral `n` in the finite adeles of `K` is `n^{-[K : ℚ]}`. -/
@[simp]
protected theorem norm_ofNat (n : ℕ) [n.AtLeastTwo] :
    ‖(ofNat(n) : 𝔸ᶠ[K])‖ = ((ofNat(n) : ℝ) ^ Module.finrank ℚ K)⁻¹ := by
  simpa only [Nat.cast_ofNat] using FiniteAdeleRing.norm_natCast (K := K) ofNat(n)

end NumberField.FiniteAdeleRing
