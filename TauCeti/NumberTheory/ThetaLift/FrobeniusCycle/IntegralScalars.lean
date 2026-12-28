/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.IntegralScalars
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Basic

/-!
# Frobenius cycles into integral scalars

Let `W` be a local ring and `j : K →+* F` a ring homomorphism from a field `K` to an ultrametric
normed field `F` over `ℚ_[p]`, with integral scalar subring `𝒪 = j.integralScalarSubring`.
For any Frobenius cycle `T : FrobeniusCycle W 𝒪 N`, the prime `p` is not a unit in `W`, equals
the cycle prime `T.p`, and is irreducible in `W`.

## Main results

* `TauCeti.FrobeniusCycle.not_isUnit_natCast_of_integralScalarSubring`: `(p : W)` is not a unit.
* `TauCeti.FrobeniusCycle.p_eq_of_integralScalarSubring`: `T.p = p`.
* `TauCeti.FrobeniusCycle.irreducible_natCast_of_integralScalarSubring`: `(p : W)` is irreducible
  in `W`.
-/

public section

open IsLocalRing

namespace TauCeti.FrobeniusCycle

variable {W K F : Type*} [CommRing W] [IsLocalRing W] [Field K]
  [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  (j : K →+* F) {N : ℕ}

private lemma not_isUnit_natCast_integralScalarSubring :
    ¬ IsUnit (p : j.integralScalarSubring) := fun hu ↦ by
  have hlt : ‖j (p : K)‖ < 1 := by
    rw [map_natCast]
    exact TauCeti.norm_natCast_p_lt_one (K := F) (p := p)
  have h1 : ‖j (p : K)‖ = 1 := by simpa using j.isUnit_integralScalarSubring_iff.mp hu
  linarith

/-- For a Frobenius cycle `T` from a local ring `W` into the `p`-adic integral scalars
`j.integralScalarSubring`, the prime `p` is not a unit in `W`. -/
theorem not_isUnit_natCast_of_integralScalarSubring
    (T : FrobeniusCycle W j.integralScalarSubring N) : ¬ IsUnit (p : W) := fun hu ↦
  not_isUnit_natCast_integralScalarSubring p j (by simpa only [map_natCast] using hu.map (T.ι 0))

/-- For a Frobenius cycle `T` from a local ring `W` into the `p`-adic integral scalars
`j.integralScalarSubring`, the cycle prime `T.p` equals `p`. -/
theorem p_eq_of_integralScalarSubring
    (T : FrobeniusCycle W j.integralScalarSubring N) : T.p = p :=
  T.p_eq_of_not_isUnit Fact.out (not_isUnit_natCast_of_integralScalarSubring p j T)

/-- For a Frobenius cycle `T` from a local ring `W` into the `p`-adic integral scalars
`j.integralScalarSubring`, the prime `p` is irreducible in `W`. -/
theorem irreducible_natCast_of_integralScalarSubring
    (T : FrobeniusCycle W j.integralScalarSubring N) : Irreducible (p : W) := by
  have hnu : ¬ IsUnit (p : W) := not_isUnit_natCast_of_integralScalarSubring p j T
  have hTp : T.p = p := p_eq_of_integralScalarSubring p j T
  refine ⟨hnu, fun a b hab ↦ ?_⟩
  by_contra! h
  obtain ⟨ha, hb⟩ := h
  have hda : (p : j.integralScalarSubring) ∣ T.ι 0 a := by
    simpa [hTp] using T.dvd_ι_of_mem_maximalIdeal ((mem_maximalIdeal _).mpr ha) 0
  have hdb : (p : j.integralScalarSubring) ∣ T.ι 0 b := by
    simpa [hTp] using T.dvd_ι_of_mem_maximalIdeal ((mem_maximalIdeal _).mpr hb) 0
  have hdvd : (p : j.integralScalarSubring) * (p : j.integralScalarSubring) ∣
      (p : j.integralScalarSubring) := by
    have hmul := mul_dvd_mul hda hdb
    rwa [← map_mul, ← hab, map_natCast] at hmul
  have hp_ne : (p : j.integralScalarSubring) ≠ 0 := fun h0 ↦ by
    have hF : (p : F) = 0 := by
      simpa [map_natCast] using congrArg (fun x : j.integralScalarSubring ↦ j (x : K)) h0
    have hnorm := TauCeti.norm_natCast_p (K := F) (p := p)
    rw [hF, norm_zero] at hnorm
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hnorm.symm
  exact not_isUnit_natCast_integralScalarSubring p j
    ((mul_dvd_left_iff_isUnit hp_ne).mp hdvd)

end TauCeti.FrobeniusCycle
