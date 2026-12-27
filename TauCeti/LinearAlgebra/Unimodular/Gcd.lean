/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.LinearAlgebra.Unimodular

/-!
# Unimodularity and the gcd of coordinates

Over a Bézout domain the coordinates of a finite vector generate the unit ideal exactly
when their normalized gcd is one. By `TauCeti.Module.isUnimodular_pi_iff`, this gives a
criterion for unimodularity. Over the integers it identifies unimodular vectors with
primitive lattice vectors.
-/

public section

open Module

/-- A finite coordinate vector over a Bézout domain is unimodular exactly when its
coordinates have normalized greatest common divisor one. -/
theorem TauCeti.Module.isUnimodular_pi_iff_gcd_eq_one {R ι : Type*} [CommRing R] [IsBezout R]
    [NormalizedGCDMonoid R] [Fintype ι] {v : ι → R} :
    IsUnimodular R v ↔ Finset.univ.gcd v = 1 := by
  rw [TauCeti.Module.isUnimodular_pi_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine dvd_antisymm_of_normalize_eq Finset.normalize_gcd normalize_one ?_ (one_dvd _)
    rw [← hc]
    exact Finset.dvd_sum fun i hi ↦ (Finset.gcd_dvd hi).mul_right _
  · intro h
    obtain ⟨c, hc⟩ := Finset.univ.gcd_eq_sum_mul v
    exact ⟨c, hc.symm.trans h⟩
