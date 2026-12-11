/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
import TauCeti.LinearAlgebra.Trace.RestrictScalars

/-!
# Traces through the Gaussian subfield

The trace of a Gaussian integer is twice its real coordinate. By transitivity of trace,
half the absolute trace of an algebraic integer is still integral in any number field
containing a primitive fourth root of unity.
-/

public section

open IntermediateField NumberField

namespace IsPrimitiveRoot

/-- The trace of an algebraic integer in a characteristic-zero field containing a primitive
fourth root of unity is twice a rational integer. In infinite degree the trace is zero. -/
theorem exists_int_trace_eq_two_mul_of_four {K : Type*} [Field K] [CharZero K] {ζ x : K}
    (hζ : IsPrimitiveRoot ζ 4) (hx : IsIntegral ℤ x) :
    ∃ a : ℤ, Algebra.trace ℚ K x = 2 * (a : ℚ) := by
  by_cases hK : Module.Finite ℚ K
  swap
  · exact ⟨0, by simp [TauCeti.Algebra.trace_eq_zero_of_not_finite hK]⟩
  have : NumberField K := { to_finiteDimensional := hK }
  let F := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {4} ℚ F := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hη : IsPrimitiveRoot (IntermediateField.AdjoinSimple.gen ℚ ζ : F) 4 := by
    apply (IsPrimitiveRoot.map_iff_of_injective (f := F.val) F.val.injective).mp
    simpa only [IntermediateField.coe_val, IntermediateField.AdjoinSimple.coe_gen] using hζ
  let y : 𝓞 F := ⟨Algebra.trace F K x, Algebra.isIntegral_trace hx⟩
  obtain ⟨a, b, hab⟩ := hη.exists_intCast_add_intCast_mul_toInteger_eq (by decide) y
  have hy : Algebra.trace F K x = ((a : ℚ) : F) + ((b : ℚ) : F) * AdjoinSimple.gen ℚ ζ := by
    calc
      _ = algebraMap (𝓞 F) F y := (RingOfIntegers.map_mk _ _).symm
      _ = _ := by
        simpa only [map_add, map_mul, map_intCast, Rat.cast_intCast,
          ← RingOfIntegers.coe_eq_algebraMap, IsPrimitiveRoot.coe_toInteger] using
            congrArg (algebraMap (𝓞 F) F) hab.symm
  exact ⟨a, by rw [← Algebra.trace_trace (S := F), hy, hη.trace_ratCast_add_ratCast_mul_of_four]⟩

end IsPrimitiveRoot
