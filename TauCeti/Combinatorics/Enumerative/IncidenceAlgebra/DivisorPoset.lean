/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.RingTheory.LaurentSeries.RamificationIndex
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Inversion
import TauCeti.NumberTheory.ArithmeticFunction.Moebius.Basic

/-!
# The divisor poset and its Möbius function

The positive integers ordered by divisibility are the type `TauCeti.RamificationIndex`. Its
Möbius function is `μ(m, n) = μ(n / m)` if `m ∣ n`, where the right side is the number-theoretic
Möbius function, and `μ(m, n) = 0` otherwise.

The proof applies Möbius inversion on the poset (`IncidenceAlgebra.sum_Iic_eq_iff`) to the identity
`∑_{m ∣ d ∣ n} μ(d / m) = [m = n]`.

## Main results

* `TauCeti.RamificationIndex.mu_apply`: the Möbius function of the divisor poset.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Example 3.8.4, pp. 267–268.
* B. Braams, `lean-COMB`, file `COMB/GeneratingFunctions/Mobius.lean`,
  <https://github.com/bjbraams/lean-COMB>, which treats its own type of positive integers ordered
  by divisibility.
-/

public section

open Finset

namespace TauCeti.RamificationIndex

/-- The Möbius function of the divisor poset is the number-theoretic Möbius function of the
quotient: `μ(m, n) = μ(n / m)` if `m ∣ n`, and `μ(m, n) = 0` otherwise. -/
theorem mu_apply {𝕜 : Type*} [AddCommGroupWithOne 𝕜] (m n : ℕ+) :
    IncidenceAlgebra.mu 𝕜 (⟨m⟩ : RamificationIndex) ⟨n⟩ =
      if (m : ℕ) ∣ n then (ArithmeticFunction.moebius ((n : ℕ) / m) : 𝕜) else 0 := by
  rw [← IncidenceAlgebra.map_mu (Int.castAddHom 𝕜) (by simp)]
  -- Invert `∑_{d ∣ x} [m ∣ d] μ(d / m) = [m = x]` over the divisor poset.
  have h := (IncidenceAlgebra.sum_Iic_eq_iff
    (fun x : RamificationIndex ↦ if (m : ℕ) ∣ x.toPNat then
      (ArithmeticFunction.moebius ((x.toPNat : ℕ) / m) : ℤ) else 0)
    fun x ↦ if ⟨m⟩ = x then 1 else 0).1 (fun x ↦ ?_) ⟨n⟩
  · rw [Int.coe_castAddHom, ← Int.cast_zero (R := 𝕜), ← apply_ite Int.cast, h]
    congr 1
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_Iic]
    split_ifs with hmn
    · rfl
    · exact IncidenceAlgebra.apply_eq_zero_of_not_le hmn _
  · rw [Iic_eq_divisors, sum_divisors x fun d ↦ if (m : ℕ) ∣ d then
      ArithmeticFunction.moebius (d / m) else 0]
    simpa [RamificationIndex.ext_iff] using
      (ArithmeticFunction.sum_divisors_ite_moebius (R := ℤ) m x.toPNat.pos).symm

end TauCeti.RamificationIndex
