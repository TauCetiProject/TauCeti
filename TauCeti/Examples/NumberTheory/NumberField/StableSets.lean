/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Examples.NumberTheory.Chebotarev.PrimesAbove
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import TauCeti.NumberTheory.NumberField.StableSets.Basic
import TauCeti.NumberTheory.NumberField.StableSets.Chebotarev

/-!
# Stability of the primes congruent to three modulo four

Let `𝓛 ⊆ ℂ` be an extension of `ℚ`, possibly infinite. The set of rational primes `p ≡ 3 mod 4` has
density `1/2`. If `i ∉ 𝓛` it keeps this density in all finite subextensions of `𝓛`, so it is
persistent with persisting field `ℚ`. If `i ∈ 𝓛` it has density zero over `ℚ(i)`, so it is not even
stable. The primes that split completely in `ℚ(i)` have the same density `1/2`, but they are
persistent for every `𝓛`.

This shows that stability of `S` for `𝓛 / K` is a condition on both `S` and `𝓛`, and that it cannot
be read off from the density of `S` over `K`.
-/

public section

open IntermediateField NumberField
open NumberField.Chebotarev

namespace TauCeti.StableSetsExample

variable {𝓛 : IntermediateField ℚ ℂ}

/-- If `i ∉ 𝓛`, then `ℚ` is a persisting field in `𝓛` for the primes `p ≡ 3 mod 4`. -/
theorem isPersisting_bot_of_I_notMem (h : Complex.I ∉ 𝓛) :
    NumberField.Set.IsPersisting {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod 4) = 3} 𝓛 ⊥ :=
  ⟨bot_le, .of_module_finite ℚ _, _, subset_rfl, 1 / 2, by norm_num, fun L _ hL _ ↦
    PrimesAboveExample.hasDirichletDensity_primesAbove_of_I_notMem L fun hI ↦ h (hL hI)⟩

/-- The primes `p ≡ 3 mod 4` are stable for `𝓛 / ℚ` if and only if `i ∉ 𝓛`. -/
theorem isStable_iff_I_notMem :
    NumberField.Set.IsStable {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod 4) = 3} 𝓛 ↔ Complex.I ∉ 𝓛 :=
  ⟨fun hS hI ↦ (hS.pos_of_hasDirichletDensity (adjoin_simple_le_iff.mpr hI)
    PrimesAboveExample.hasDirichletDensity_primesAbove_adjoin_I).false,
    fun h ↦ (isPersisting_bot_of_I_notMem h).isPersistent.isStable⟩

/-- The primes that split completely in `ℚ(i)` are persistent for every extension `𝓛 / ℚ`. -/
theorem isPersistent_frobeniusPrimeSet_one (𝓛 : IntermediateField ℚ ℂ) :
    (frobeniusPrimeSet ℚ ℚ⟮Complex.I⟯ 1).IsPersistent 𝓛 := by
  refine NumberField.Set.isPersistent_of_almostSubset_frobeniusPrimeSet_one
    (M := ℚ⟮Complex.I⟯) ?_ 𝓛
  rw [Set.sdiff_self]
  exact NumberField.Set.hasDirichletDensity_empty

end TauCeti.StableSetsExample
