/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.WeilIdele.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup

/-!
# Integrality away from the denominators of a Weil idele

The finite Weil idele is a local unit except at the primes containing both the selector
and the integer being inverted. Thus dividing by it preserves and reflects integrality
at any collection of places outside that intersection. For diagonal elements this compares
the integrality of a vector's coordinates with that of their finite Weil coordinates.

The application to the cyclotomic denominator is `New.Parameters.isIntegralAbove_of_finiteImage_mem`
in `grh/src/New/Derivatives/Vacuum/Divisibility.lean` of lsernau/grh-lean (revision `72fead1`).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
open scoped FiniteAdeleRing NumberField

namespace TauCeti.GlobalNumberFields

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {β c : R} {S : Set (HeightOneSpectrum R)}

/-- The Weil idele is an `S`-integral unit precisely when `S` contains every prime at which
it inverts a nonunit. -/
theorem finiteWeilIdele_mem_sIntegralUnits_iff (hc : c ≠ 0) :
    finiteWeilIdele K β hc ∈ sIntegralUnits R K S ↔ {w | β ∈ w.asIdeal ∧ c ∈ w.asIdeal} ⊆ S := by
  classical
  rw [mem_sIntegralUnits_iff_subset]
  suffices {w | Valued.v ((finiteWeilIdele K β hc : 𝔸ᶠ[R, K]) w) ≠ 1} =
      {w | β ∈ w.asIdeal ∧ c ∈ w.asIdeal} from by rw [this]
  ext w
  by_cases hβ : β ∈ w.asIdeal
  · simp only [Set.mem_ofPred_eq, finiteWeilIdele_apply, hβ, ite_true, true_and,
      adicCompletion.valued_coe, map_inv₀]
    rw [ne_eq, inv_eq_iff_eq_inv, inv_one, valuation_eq_one_iff_notMem, not_not]
  · simp [hβ]

/-- Division by the Weil idele preserves and reflects `S`-integrality when each prime
containing both the selector and denominator lies in `S`. -/
theorem mem_sIntegralAdeles_inv_finiteWeilIdele_mul_iff (hc : c ≠ 0)
    (hS : {w | β ∈ w.asIdeal ∧ c ∈ w.asIdeal} ⊆ S) (x : 𝔸ᶠ[R, K]) :
    ((finiteWeilIdele K β hc)⁻¹ : 𝔸ᶠ[R, K]ˣ).val * x ∈ sIntegralAdeles R K S ↔
      x ∈ sIntegralAdeles R K S := by
  have h := mem_sIntegralUnits_iff_mem_sIntegralAdeles.mp
    ((finiteWeilIdele_mem_sIntegralUnits_iff (K := K) hc).2 hS)
  refine ⟨fun hx ↦ ?_, fun hx ↦ mul_mem h.2 hx⟩
  simpa only [← mul_assoc, Units.mul_inv, one_mul] using mul_mem h.1 hx

/-- At the places over a rational prime `p`, dividing the diagonal image of `x` by the Weil
idele does not change integrality if the inverted integer divides a rational integer `q`
prime to `p`. The set of exceptions consists of the places not containing `p`. -/
theorem mem_sIntegralAdeles_inv_finiteWeilIdele_mul_algebraMap_iff {E : Type*}
    [Field E] [NumberField E] {β c : 𝓞 E} (hc : c ≠ 0) {p q : ℕ}
    (hq : c ∣ (q : 𝓞 E)) (hpq : p.Coprime q) (x : E) :
    let S : Set (HeightOneSpectrum (𝓞 E)) := {w | (p : 𝓞 E) ∉ w.asIdeal}
    ((finiteWeilIdele E β hc)⁻¹ : 𝔸ᶠ[𝓞 E, E]ˣ).val * algebraMap E 𝔸ᶠ[𝓞 E, E] x ∈
      sIntegralAdeles (𝓞 E) E S ↔ x ∈ S.integer E := by
  dsimp only
  rw [mem_sIntegralAdeles_inv_finiteWeilIdele_mul_iff hc, algebraMap_mem_sIntegralAdeles_iff]
  intro w hw hp
  have hz : IsCoprime (p : ℤ) (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hpq)
  have hcop : IsCoprime (p : 𝓞 E) (q : 𝓞 E) := by
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using hz.map (Int.castRingHom (𝓞 E))
  exact (w.isPrime.notMem_of_isCoprime_of_mem hcop hp) (w.asIdeal.mem_of_dvd hq hw.2)

end TauCeti.GlobalNumberFields
