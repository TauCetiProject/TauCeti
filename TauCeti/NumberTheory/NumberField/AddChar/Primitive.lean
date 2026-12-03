/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AddChar.Basic

import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Primitive trace characters on residue rings

The trace dual of a nonzero ideal `I` in the ring of integers of a number field contains a
parameter `y` such that `y I 𝔡` is integral and coprime to `I`, where `𝔡` is the different.
The resulting trace character is primitive, so its multiplication pairing can be used for
finite Fourier inversion over the entire residue ring, including at prime-power moduli.

The trace phase and coprimality condition are those used for Gauss sums in
Neukirch, *Algebraic Number Theory*, Chapter VII, §6, (6.3)–(6.4).
-/

public section

open FractionalIdeal NumberField
open scoped NumberField nonZeroDivisors

namespace Ideal

variable {K : Type*} [Field K] [NumberField K]

/-- For a nonzero ideal `I`, there is a parameter in its trace dual such that `y I 𝔡`
is integral and coprime to `I`, with `𝔡` the different. -/
theorem exists_traceAddChar_parameter_coprime (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ y : (dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K),
      spanSingleton (𝓞 K)⁰ (y : K) * I *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) + I = 1 := by
  let J : FractionalIdeal (𝓞 K)⁰ K :=
    (I : FractionalIdeal (𝓞 K)⁰ K) * (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)
  have hI₀ : (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := coeIdeal_ne_zero.mpr hI
  have hJ : J ≠ 0 := by
    dsimp only [J]
    rw [coeIdeal_differentIdeal ℤ ℚ]
    exact mul_ne_zero hI₀ (inv_ne_zero (dual_ne_zero ℤ ℚ one_ne_zero))
  -- Choose the scalar multiple of `I𝔡` that generates the unit ideal together with `I`.
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_add_spanSingleton_mul_eq (b := J)
    coeIdeal_le_one hI₀ hJ
  have hint : spanSingleton (𝓞 K)⁰ y * J ≤ 1 := by
    rw [← hy]
    exact le_sup_right
  have hdual : dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) = J⁻¹ := by
    dsimp only [J]
    rw [dual_eq_mul_inv, mul_inv, coeIdeal_differentIdeal ℤ ℚ, inv_inv, mul_comm]
  have hmem : y ∈ dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [hdual, mem_inv_iff hJ]
    exact spanSingleton_mul_le_iff.mp hint
  refine ⟨⟨y, hmem⟩, ?_⟩
  simpa only [J, ← mul_assoc, add_comm] using hy

/-- Every nonzero ideal of a number field's ring of integers admits a primitive trace
character on its residue ring. This includes non-squarefree ideals and the unit ideal. -/
theorem exists_isPrimitive_traceAddChar (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ y : (dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K),
      (I.traceAddChar y).IsPrimitive := by
  obtain ⟨y, hy⟩ := I.exists_traceAddChar_parameter_coprime hI
  exact ⟨y, isPrimitive_traceAddChar hy⟩

end Ideal
