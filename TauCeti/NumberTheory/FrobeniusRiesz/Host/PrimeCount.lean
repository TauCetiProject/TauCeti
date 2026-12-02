/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.CompositumPrimes
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.FrobeniusRiesz.AdmissiblePair

/-!
# Numbers of places supporting the quadratic steps over a dyadic tower

In the two successive adjunctions of `√(-q)` and `√(-d)`, the primes above `q` in the
initial compositum and the primes above `d` after the first adjunction are finite sets
with at most `2 * [M : ℚ]` and `8 * [M : ℚ]` elements, respectively. These are the place
counts for the dyadic rank estimate in Levent Alpöge's [formalization of Dirichlet GRH][grh].

[grh]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

open Ideal Module TauCeti
open scoped NumberField

namespace IntermediateField

/-- For primes in the classes `3 mod 8` and `7 mod 16`, bound the numbers of primes at the
bases of the two quadratic steps. The first count is over `q` in the compositum with `M`;
the second is over `d` after adjoining a square root of `-q`. The bounds do not require
that the square root generate a nontrivial extension. -/
theorem finite_ncard_primesOver_dyadic_auxiliary_pair {L : Type*} [Field L] [CharZero L]
    [∀ n : ℕ, HasEnoughRootsOfUnity L (2 ^ n)] (M : IntermediateField ℚ L)
    [FiniteDimensional ℚ M] {q d : ℕ} [Fact q.Prime] [Fact d.Prime]
    {x : L} (hx : x ^ 2 = -(q : L)) (hq : q % 8 = 3) (hd : d % 16 = 7) :
    let C := cyclotomicTower 2 ℚ L
    let Q := (span {(q : ℤ)}).primesOver (𝓞 ↥(C ⊔ M))
    let D := (span {(d : ℤ)}).primesOver (𝓞 ↥(C ⊔ (M ⊔ ℚ⟮x⟯)))
    (Q.Finite ∧ Q.ncard ≤ 2 * finrank ℚ M) ∧ (D.Finite ∧ D.ncard ≤ 8 * finrank ℚ M) := by
  have hx' : x ^ 2 = algebraMap ℚ L (-(q : ℚ)) := by simpa using hx
  have hxint : IsIntegral ℚ x :=
    IsIntegral.of_pow (by decide : 0 < 2) (hx'.symm ▸ isIntegral_algebraMap)
  have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hxint
  have : FiniteDimensional ℚ (M ⊔ ℚ⟮x⟯ : IntermediateField ℚ L) := finiteDimensional_sup _ _
  have hM := M.finrank_sup_adjoin_simple_le_mul_two (hx' ▸ M.algebraMap_mem (-(q : ℚ)))
  have hqv := multiplicity_two_add_one_eq_two_of_mod_eight hq
  have hdv : multiplicity 2 (d + 1) = 3 :=
    multiplicity_eq_of_dvd_of_not_dvd (by omega) (by omega)
  have hQ := M.finite_ncard_primesOver_sup_dyadicTower_le (q := q) (by omega)
  have hD := (M ⊔ ℚ⟮x⟯).finite_ncard_primesOver_sup_dyadicTower_le (q := d) (by omega)
  dsimp only at hQ hD ⊢
  refine ⟨by simpa only [hqv, Nat.reduceSub, pow_one] using hQ, hD.1, hD.2.trans ?_⟩
  rw [hdv]
  calc
    _ ≤ 4 * (finrank ℚ M * 2) := Nat.mul_le_mul_left _ hM
    _ = _ := by ring

end IntermediateField
