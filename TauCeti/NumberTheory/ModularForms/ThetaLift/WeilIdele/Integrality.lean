/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.WeilIdele.Basic

/-!
# Integrality away from the denominators of a Weil idele

The finite Weil idele is a local unit except at the primes containing both the selector
and the nonzero base-ring element being inverted. Dividing by it preserves and reflects
integrality at any collection of places outside that intersection. For diagonal elements this
compares the integrality of a vector's coordinates with that of their finite Weil coordinates.

The application to the cyclotomic denominator is `New.Parameters.isIntegralAbove_of_finiteImage_mem`
in `grh/src/New/Derivatives/Vacuum/Divisibility.lean` of lsernau/grh-lean (revision `72fead1`).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
open scoped FiniteAdeleRing

namespace TauCeti.GlobalNumberFields

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {β c : R} {S : Set (HeightOneSpectrum R)}

/-- The Weil idele is an `S`-integral unit precisely when `S` contains every prime at which
it inverts a nonunit. -/
@[simp high]
theorem finiteWeilIdele_mem_sIntegralUnits_iff (hc : c ≠ 0) :
    finiteWeilIdele K β hc ∈ sIntegralUnits R K S ↔ {w | β ∈ w.asIdeal ∧ c ∈ w.asIdeal} ⊆ S := by
  classical
  rw [mem_sIntegralUnits_iff_subset]
  suffices {w | Valued.v ((finiteWeilIdele K β hc : 𝔸ᶠ[R, K]) w) ≠ 1} =
      {w | β ∈ w.asIdeal ∧ c ∈ w.asIdeal} from by rw [this]
  ext w
  have hinv : Valued.v ((↑((finiteWeilIdele K β hc)⁻¹) : 𝔸ᶠ[R, K]) w) = 1 ↔
      ¬ (β ∈ w.asIdeal ∧ c ∈ w.asIdeal) := by
    rw [inv_finiteWeilIdele_apply]
    by_cases hβ : β ∈ w.asIdeal
    · simp only [hβ, ite_true, adicCompletion.valued_coe, valuation_eq_one_iff_notMem, true_and]
    · simp [hβ]
  rw [valued_coe_units_inv_apply, inv_eq_one] at hinv
  simpa only [Set.mem_ofPred_eq, not_not] using hinv.not

/-- Division by the Weil idele preserves and reflects `S`-integrality when each prime
containing both the selector and denominator lies in `S`. -/
@[simp high]
theorem inv_finiteWeilIdele_mul_mem_sIntegralAdeles_iff (hc : c ≠ 0)
    (hS : {w | β ∈ w.asIdeal ∧ c ∈ w.asIdeal} ⊆ S) (x : 𝔸ᶠ[R, K]) :
    (↑((finiteWeilIdele K β hc)⁻¹) : 𝔸ᶠ[R, K]) * x ∈ sIntegralAdeles R K S ↔
      x ∈ sIntegralAdeles R K S :=
  inv_mul_mem_sIntegralAdeles_iff ((finiteWeilIdele_mem_sIntegralUnits_iff hc).mpr hS) x

/-- At the places whose prime ideals contain `p`, dividing the diagonal image of `x` by the
Weil idele preserves and reflects integrality if the inverted element `c` is coprime to `p`.
For coprime natural numbers `p` and `q`, if `c` divides the image of `q` in the base ring,
this coprimality follows from `Nat.Coprime.cast` and `IsCoprime.of_isCoprime_of_dvd_right`. -/
theorem inv_finiteWeilIdele_mul_algebraMap_mem_sIntegralAdeles_iff (hc : c ≠ 0) {p : R}
    (hpc : IsCoprime p c) (x : K) :
    let S : Set (HeightOneSpectrum R) := {w | p ∉ w.asIdeal}
    (↑((finiteWeilIdele K β hc)⁻¹) : 𝔸ᶠ[R, K]) * algebraMap K 𝔸ᶠ[R, K] x ∈
      sIntegralAdeles R K S ↔ x ∈ S.integer K := by
  dsimp only
  rw [inv_finiteWeilIdele_mul_mem_sIntegralAdeles_iff hc, algebraMap_mem_sIntegralAdeles_iff]
  intro w hw hp
  exact w.isPrime.notMem_of_isCoprime_of_mem hpc hp hw.2

end TauCeti.GlobalNumberFields
