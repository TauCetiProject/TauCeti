/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic

/-!
# Traces through the Gaussian subfield

The trace of a Gaussian integer is twice its real coordinate. By transitivity of trace,
half the absolute trace of an algebraic integer is still integral in any number field
containing a primitive fourth root of unity.
-/

public section

open Algebra IntermediateField NumberField Polynomial

namespace IsPrimitiveRoot

/-- The trace of an algebraic integer in a number field containing a primitive fourth root
of unity is twice a rational integer. -/
theorem exists_int_trace_eq_two_mul {K : Type*} [Field K] [NumberField K] {ζ x : K}
    (hζ : IsPrimitiveRoot ζ 4) (hx : IsIntegral ℤ x) :
    ∃ a : ℤ, Algebra.trace ℚ K x = 2 * (a : ℚ) := by
  let F := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {4} ℚ F := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hη : IsPrimitiveRoot (IntermediateField.AdjoinSimple.gen ℚ ζ : F) 4 :=
    (IsPrimitiveRoot.map_iff_of_injective (f := F.val) F.val.injective).mp hζ
  let y : 𝓞 F := ⟨Algebra.trace F K x, Algebra.isIntegral_trace hx⟩
  obtain ⟨a, b, hab⟩ := hη.exists_intCast_add_intCast_mul_toInteger_eq (by decide) y
  have hmin : minpoly ℚ ζ = X ^ 2 + 1 := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hζ.isIntegral (by decide)),
      ← hζ.coe_toInteger, RingOfIntegers.minpoly_coe, hζ.minpoly_toInteger_eq_X_sq_add_one]
    simp
  have htr : Algebra.trace ℚ F (IntermediateField.AdjoinSimple.gen ℚ ζ) = 0 := by
    have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [trace_adjoinSimpleGen (IsIntegral.of_finite ℚ ζ), hmin,
      nextCoeff_of_natDegree_pos (by omega), hdeg]
    simp [coeff_one]
  refine ⟨a, ?_⟩
  rw [← Algebra.trace_trace (S := F)]
  have hy : Algebra.trace F K x = (a : F) + b * IntermediateField.AdjoinSimple.gen ℚ ζ := by
    calc
      _ = algebraMap (𝓞 F) F y := (rfl)
      _ = _ := by
        simpa only [map_add, map_mul, map_intCast, ← RingOfIntegers.coe_eq_algebraMap,
          IsPrimitiveRoot.coe_toInteger] using congrArg (algebraMap (𝓞 F) F) hab.symm
  rw [hy, map_add, ← zsmul_eq_mul, map_zsmul, htr, zsmul_zero, add_zero,
    ← map_intCast (algebraMap ℚ F), Algebra.trace_algebraMap,
    TauCeti.finrank_eq_two_of_isCyclotomicExtension_four]
  simp [mul_comm]

end IsPrimitiveRoot
