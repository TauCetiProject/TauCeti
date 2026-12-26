/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.TensorProduct
public import TauCeti.NumberTheory.Padics.PadicVal.Rat
import Mathlib.Data.Nat.PrimeFin

/-!
# Infinite prime support in the multiplicative completion of the rationals

The valuation at each prime `q` extends to a `ℤ_[p]`-linear functional on the multiplicative
`p`-adic completion of `ℚˣ`. The valuations of an algebraic tensor have finite support, since
each rational factor contributes only finitely many primes. In the completion we can form
the product of distinct primes `q i` with exponents `p ^ i`. Its valuation at `q i` is
`p ^ i`, even though only the first `m` factors contribute modulo `p ^ m`.

This gives the obstruction to surjectivity of the algebraic tensor map in global Kummer
theory. The valuation uses `padicCompletionUnitsAdicEquiv` and `AdicCompletion.map` to
extend the ordinary integral valuation.
-/

public section

noncomputable section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- The `q`-adic valuation of a rational unit, extended to the multiplicative
`p`-adic completion with values in `ℤ_[p]`. The primes may coincide. -/
def padicCompletionUnitsValRat (q : Nat.Primes) :
    Additive (padicCompletionUnits p ℚ) →ₗ[ℤ_[p]] ℤ_[p] :=
  padicCompletionUnitsLiftInt p q.padicValRatHom

/-- The completed valuation is the linear extension of the valuation homomorphism. -/
theorem padicCompletionUnitsValRat_def (q : Nat.Primes) :
    padicCompletionUnitsValRat p q = padicCompletionUnitsLiftInt p q.padicValRatHom :=
  (rfl)

/-- On a rational unit the extended valuation is the usual integral valuation. -/
@[simp]
theorem padicCompletionUnitsValRat_of (q : Nat.Primes) (u : ℚˣ) :
    padicCompletionUnitsValRat p q (Additive.ofMul (padicCompletionUnitsOf p ℚ u)) =
      (padicValRat q u : ℤ_[p]) := by
  simp [padicCompletionUnitsValRat_def]

/-- For any sequence of distinct primes, the completed product with exponents
`p ^ i` has exactly the indicated valuation at each prime in the sequence. -/
@[simp]
theorem padicCompletionUnitsValRat_prodPow_primes (q : ℕ ↪ Nat.Primes) (i : ℕ) :
    padicCompletionUnitsValRat p (q i) (Additive.ofMul (padicCompletionUnitsProdPow p
      fun j ↦ Units.mk0 ((q j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (q j).prop.ne_zero))) =
      (p : ℤ_[p]) ^ i := by
  have : Fact (q i : ℕ).Prime := ⟨(q i).prop⟩
  refine PadicInt.ext_of_toZModPow.mp fun m ↦ ?_
  rw [padicCompletionUnitsValRat_def, toZModPow_padicCompletionUnitsLiftInt_prodPow, map_pow,
    map_natCast, Finset.sum_eq_single i]
  · simp [padicValRat.self (q i).prop.one_lt]
  · intro j _ hji
    have hne : (q i : ℕ) ≠ q j := fun h ↦ hji (q.injective (Subtype.ext h)).symm
    have hv := padicValRat.prime_pow_eq_zero (q j).prop hne 1
    simp only [pow_one] at hv
    simp [hv]
  · intro hi
    rw [Finset.mem_range, not_lt] at hi
    simp [ZMod.natCast_pow_eq_zero_of_le p hi]

/-- The algebraic tensor map misses the completed product of any sequence of distinct
primes with exponents `p ^ i`. -/
theorem padicCompletionUnitsProdPow_primes_notMem_range (q : ℕ ↪ Nat.Primes) :
    Additive.ofMul (padicCompletionUnitsProdPow p fun j ↦
      Units.mk0 ((q j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (q j).prop.ne_zero)) ∉
      LinearMap.range (padicCompletionUnitsOfTensorProduct p ℚ) := by
  rintro ⟨z, hz⟩
  apply Set.infinite_range_of_injective q.injective
  refine (finite_setOf_padicCompletionUnitsLiftInt_padicCompletionUnitsOfTensorProduct_ne_zero p ℚ
    Nat.Primes.padicValRatHom (fun u ↦ ?_) z).subset ?_
  · simpa using padicValRat.finite_setOf_ne_zero u.toMul
  rintro _ ⟨i, rfl⟩
  rw [Set.mem_ofPred_eq, hz, ← padicCompletionUnitsValRat_def,
    padicCompletionUnitsValRat_prodPow_primes]
  exact pow_ne_zero _ (NeZero.ne _)

/-- Over `ℚ` the algebraic tensor map to multiplicative completion is not surjective. -/
theorem padicCompletionUnitsOfTensorProduct_not_surjective_rat :
    ¬ Function.Surjective (padicCompletionUnitsOfTensorProduct p ℚ) :=
  fun h ↦ padicCompletionUnitsProdPow_primes_notMem_range p (Infinite.natEmbedding _) (h _)

end TauCeti
