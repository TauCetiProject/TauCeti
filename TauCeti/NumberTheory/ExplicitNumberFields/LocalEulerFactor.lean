/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Local Euler factors of number fields

`TauCeti.NumberField.localEulerFactor` uses `finprod` and `Ideal.absNorm` to multiply the
Euler factors at `s = 1` for the height-one primes containing a given natural number.
`TauCeti.NumberField.localEulerFactor_eq_finprod` gives the product formula, and
`TauCeti.NumberField.localEulerFactor_one` gives the empty-product normalization.
-/

public section

open IsDedekindDomain
open scoped NumberField

namespace TauCeti.NumberField

/-- The product of `(1 - (N 𝔭)⁻¹)⁻¹` over the height-one primes `𝔭` of `𝓞 K`
containing the image of `p`, where `N 𝔭` is the absolute ideal norm. -/
noncomputable def localEulerFactor (K : Type*) [Field K] [NumberField K] (p : ℕ) : ℝ :=
  ∏ᶠ P ∈ {P : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ P.asIdeal},
    (1 - (Ideal.absNorm P.asIdeal : ℝ)⁻¹)⁻¹

/-- `localEulerFactor K p` is the restricted product of inverse norm factors over the
height-one primes containing the image of `p`. -/
theorem localEulerFactor_eq_finprod (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    localEulerFactor K p =
      ∏ᶠ P ∈ {P : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ P.asIdeal},
        (1 - (Ideal.absNorm P.asIdeal : ℝ)⁻¹)⁻¹ := by
  rfl

/-- `localEulerFactor K 1` is `1`, since no height-one prime contains `1`. -/
@[simp] theorem localEulerFactor_one (K : Type*) [Field K] [NumberField K] :
    localEulerFactor K 1 = 1 := by
  have hempty : {P : HeightOneSpectrum (𝓞 K) | (1 : 𝓞 K) ∈ P.asIdeal} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun P ↦ P.isPrime.one_notMem
  rw [localEulerFactor_eq_finprod, Nat.cast_one, hempty, finprod_mem_empty]

end TauCeti.NumberField
