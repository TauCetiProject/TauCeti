/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.CoeffLocalization
import TauCeti.RingTheory.Localization.Int
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Injective

/-!
# Checks for localizing the coefficients of a cyclotomic completion

Let `H = ℤ[q]^{n > 0}`. For `Δ > 1` the comparison `H[1/Δ] → ℤ[1/Δ][q]^{n > 0}` is injective and not
surjective, and so is the comparison `M⁻¹H → ℚ[q]^{n > 0}` for `M` the nonzero integers. Over any
ring, inverting a submonoid of units gives a bijective comparison.
-/

public section

open Polynomial Algebra

namespace TauCeti.Examples

open CycloCompletion

/-- *test_localizationAway*: for `Δ > 1`, the comparison `H[1/Δ] → ℤ[1/Δ][q]^{n > 0}` is injective
and not surjective. -/
example {Δ : ℕ} (hΔ : 1 < Δ) :
    let f := coeffLocalizationMap (Submonoid.powers (Δ : ℤ)) (Localization.Away (Δ : ℤ))
      {n | 0 < n} (Localization (algebraMapSubmonoid (CycloCompletion ℤ {n | 0 < n})
        (Submonoid.powers (Δ : ℤ))))
    Function.Injective f ∧ ¬Function.Surjective f := by
  have hΔ' : (Δ : ℤ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hΔ).ne'
  have : IsDomain (Localization.Away (Δ : ℤ)) := Localization.Away.isDomain hΔ'
  exact ⟨coeffLocalizationMap_injective _ _ _ _
      (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hΔ')),
    coeffLocalizationMap_not_surjective _ _ (isUnit_natCast_localizationAway_self Δ) hΔ.ne' _⟩

/-- *test_rat*: the comparison `M⁻¹H → ℚ[q]^{n > 0}`, for `M` the nonzero integers, is injective and
not surjective. -/
example :
    let f := coeffLocalizationMap (nonZeroDivisors ℤ) ℚ {n | 0 < n}
      (Localization (algebraMapSubmonoid (CycloCompletion ℤ {n | 0 < n}) (nonZeroDivisors ℤ)))
    Function.Injective f ∧ ¬Function.Surjective f :=
  ⟨coeffLocalizationMap_injective _ _ _ _ (IsFractionRing.injective ℤ ℚ),
    coeffLocalizationMap_not_surjective _ _ (Δ := 2) (isUnit_iff_ne_zero.2 (by norm_num))
      (by norm_num) _⟩

/-- *test_trivial*: if `R` is its own localization at `M`, that is, if `M` consists of units, the
comparison is bijective. -/
example {R : Type*} [CommRing R] (M : Submonoid R) [IsLocalization M R] (S : Set ℕ) :
    Function.Bijective (coeffLocalizationMap M R S
      (Localization (algebraMapSubmonoid (CycloCompletion R S) M))) :=
  ⟨coeffLocalizationMap_injective _ _ _ _ (FaithfulSMul.algebraMap_injective R R),
    fun x ↦ (mem_range_coeffLocalizationMap_iff M R S _).2 ⟨1, M.one_mem, x, by
      rw [map_one, one_smul, algebraMap_self, map_id_apply]⟩⟩

end TauCeti.Examples
