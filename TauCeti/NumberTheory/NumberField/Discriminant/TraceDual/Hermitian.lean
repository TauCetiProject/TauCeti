/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# Hermitian trace integrality for conjugate factors of the different

If `I * conj(I)` contains the relative different, the Hermitian trace pairing
`(x, y) ↦ Tr(x * conj(y))` on the inverse fractional ideal of `I` takes integral values.
This applies when pairing rational period vectors with members of a Weil lattice.

The integrality application is `New.Parameters.sum_mul_conj_mem_quadInt` in
`New/Derivatives/Vacuum/TightFrames.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
at `72fead1`. Here the trace dual is computed using Mathlib's fractional-ideal duality.
-/

public section

open Algebra NumberField NumberField.IsCMField FractionalIdeal
open scoped nonZeroDivisors

namespace Ideal

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
  [IsCMField E]

/-- The Hermitian trace of two elements of the inverse fractional ideal of `I` is integral
if the product of `I` and its conjugate contains the relative different. -/
theorem trace_mul_complexConj_mem_of_differentIdeal_le (I : Ideal (𝓞 E))
    (hI : differentIdeal (𝓞 K) (𝓞 E) ≤ I * I.map (ringOfIntegersComplexConj E).toRingHom)
    {x y : E} (hx : x ∈ (I : FractionalIdeal (𝓞 E)⁰ E)⁻¹)
    (hy : y ∈ (I : FractionalIdeal (𝓞 E)⁰ E)⁻¹) :
    trace K E (x * complexConj E y) ∈ (algebraMap (𝓞 K) K).range := by
  let J := I.map (ringOfIntegersComplexConj E).toRingHom
  have hprod : (differentIdeal (𝓞 K) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E) ≤
      (I : FractionalIdeal (𝓞 E)⁰ E) * (J : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [← coeIdeal_mul, coeIdeal_le_coeIdeal]
    exact hI
  rw [coeIdeal_differentIdeal (𝓞 K) K E (𝓞 E)] at hprod
  have hD : 0 < (dual (𝓞 K) K (1 : FractionalIdeal (𝓞 E)⁰ E))⁻¹ := by
    rw [pos_iff_ne_zero]
    simp
  have hp := hD.trans_le hprod
  have hi : (I : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := fun h ↦ by simp [h] at hp
  have hj : (J : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := fun h ↦ by simp [h] at hp
  have hconj : complexConj E y ∈ (J : FractionalIdeal (𝓞 E)⁰ E)⁻¹ := by
    rw [mem_inv_iff hj]
    intro z hz
    obtain ⟨b, hb, rfl⟩ := (mem_coeIdeal _).mp hz
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
      (ringOfIntegersComplexConj E).surjective).mp hb
    obtain ⟨r, hr⟩ := (mem_one_iff _).mp
      ((mem_inv_iff hi).mp hy a (mem_coeIdeal_of_mem _ ha))
    exact (mem_one_iff _).mpr ⟨ringOfIntegersComplexConj E r, by
      have h := congrArg (complexConj E) hr; rw [map_mul] at h; exact h⟩
  have hdual := (inv_le_inv₀ hp hD).mpr hprod
  rw [mul_inv, inv_inv] at hdual
  have hmem := hdual (FractionalIdeal.mul_mem_mul hx hconj)
  simpa only [traceForm_apply, mul_one] using (mem_dual one_ne_zero).mp hmem 1 (by simp)

end Ideal
