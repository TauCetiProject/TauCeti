/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Fraction
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Injective
import TauCeti.RingTheory.Localization.AsSubring

/-!
# Checks for the cyclotomic fractions of the Habiro ring

These checks take the Habiro ring `H = ℤ[q]^{ℕ_{>0}}`, a domain, its fraction field `K`, and the
Mathlib `Localization` carriers of `H[Φ⁻¹]` and of `ℤ[q, q⁻¹][Φ⁻¹]`, both mapped to `K`.

* Both cyclotomic denominator monoids contain `Φ₁ = q - 1`.
* Both maps to `K` are injective. With denominator one they are the maps from `H` and from
  `ℤ[q, q⁻¹]`, and numerator zero gives zero even over the cyclotomic denominator `Φ₂ = q + 1`.
* `1 / Φ₂` lies in both images but not in `H`, since `Φ₂` is not a unit of `H`.
* The Laurent polynomial `q⁻¹` lies in `H` and in the image of `ℤ[q, q⁻¹][Φ⁻¹]`, while the pole
  `1 / (q - 1)` does not lie in their intersection, which consists of the Laurent polynomials.
* Clearing the denominator `q - 1` from `q² = (q + 1)(q - 1) + 1` gives the decomposition
  `q² / (q - 1) = (q + 1) + 1 / (q - 1)` of Proposition 7.2.
-/

public section

open LaurentPolynomial Polynomial TauCeti.CycloCompletion

namespace TauCeti.Examples.CycloFraction

/-- The Habiro ring `ℤ[q]^{ℕ_{>0}}`. -/
abbrev Hab := CycloCompletion ℤ {n | 0 < n}

/-- The fraction field of the Habiro ring. -/
abbrev Frac := FractionRing Hab

/-- The localization `H[Φ⁻¹]` of the Habiro ring at its cyclotomic denominators. -/
abbrev LocHab := Localization (cycloDenominators ℤ {n | 0 < n})

/-- The localization `ℤ[q, q⁻¹][Φ⁻¹]` of the Laurent polynomials at the cyclotomic denominators. -/
abbrev LocLaurent := Localization (laurentCycloDenominators ℤ {n | 0 < n})

private theorem algebraMap_fromPoly_cyclotomic_ne_zero {n : ℕ} (hn : 0 < n) :
    algebraMap Hab Frac (fromPoly ℤ _ (cyclotomic n ℤ)) ≠ 0 :=
  IsUnit.ne_zero (isUnit_algebraMap_fromPoly (cyclotomic_mem_cycloIndex hn))

/-- For a positive order `n`, the cyclotomic pole `1 / Φ_n` is not in the Habiro ring, as `Φ_n` is
not a unit there. -/
private theorem inv_cyclotomic_notMem_range {n : ℕ} (hn : 0 < n) :
    (algebraMap Hab Frac (fromPoly ℤ _ (cyclotomic n ℤ)))⁻¹ ∉ Set.range (algebraMap Hab Frac) := by
  rintro ⟨x, hx⟩
  refine not_isUnit_fromPoly_cyclotomic (R := ℤ) (S := {n | 0 < n}) hn hn
    (IsUnit.of_mul_eq_one x (IsFractionRing.injective Hab Frac ?_))
  rw [map_mul, map_one, hx, mul_inv_cancel₀ (algebraMap_fromPoly_cyclotomic_ne_zero hn)]

/-- Both cyclotomic denominator monoids contain `Φ₁ = q - 1`. -/
example : fromPoly ℤ {n | 0 < n} (cyclotomic 1 ℤ) ∈ cycloDenominators ℤ {n | 0 < n} ∧
    toLaurent (cyclotomic 1 ℤ) ∈ laurentCycloDenominators ℤ {n | 0 < n} :=
  ⟨fromPoly_mem_cycloDenominators (cyclotomic_mem_cycloIndex Nat.one_pos),
    toLaurent_mem_laurentCycloDenominators (cyclotomic_mem_cycloIndex Nat.one_pos)⟩

/-- Both maps to the fraction field are injective. -/
example : Function.Injective (Localization.mapToFractionRing Frac (cycloDenominators ℤ {n | 0 < n})
      LocHab cycloDenominators_le_nonZeroDivisors) ∧
    Function.Injective (laurentLocalizationToFractionRing ℤ {n | 0 < n} LocLaurent Frac) :=
  ⟨Localization.mapToFractionRing_injective Frac (cycloDenominators ℤ {n | 0 < n}) LocHab
      cycloDenominators_le_nonZeroDivisors,
    laurentLocalizationToFractionRing_injective_iff.2
      (fromLaurent_injective (n := 1) Nat.one_pos Nat.one_pos)⟩

/-- With denominator one, the maps to the fraction field are the maps from the Habiro ring and from
the Laurent polynomials, at an arbitrary element. -/
example (x : Hab) (g : ℤ[T;T⁻¹]) :
    Localization.mapToFractionRing Frac (cycloDenominators ℤ {n | 0 < n}) LocHab
        cycloDenominators_le_nonZeroDivisors
          (IsLocalization.mk' LocHab x (1 : cycloDenominators ℤ {n | 0 < n})) =
      algebraMap Hab Frac x ∧
    laurentLocalizationToFractionRing ℤ {n | 0 < n} LocLaurent Frac
        (IsLocalization.mk' LocLaurent g (1 : laurentCycloDenominators ℤ {n | 0 < n})) =
      algebraMap Hab Frac (fromLaurent ℤ _ g) :=
  ⟨by rw [IsLocalization.mk'_one, AlgHom.commutes],
    by rw [IsLocalization.mk'_one, laurentLocalizationToFractionRing_algebraMap]⟩

/-- Numerator zero gives zero in the fraction field, even over the cyclotomic denominator
`Φ₂ = q + 1`. -/
example :
    Localization.mapToFractionRing Frac (cycloDenominators ℤ {n | 0 < n}) LocHab
        cycloDenominators_le_nonZeroDivisors (IsLocalization.mk' LocHab 0
          (⟨_, fromPoly_mem_cycloDenominators (cyclotomic_mem_cycloIndex (n := 2)
            Nat.zero_lt_two)⟩ : cycloDenominators ℤ {n | 0 < n})) = 0 ∧
    laurentLocalizationToFractionRing ℤ {n | 0 < n} LocLaurent Frac
        (IsLocalization.mk' LocLaurent 0
          (⟨_, toLaurent_mem_laurentCycloDenominators (cyclotomic_mem_cycloIndex (n := 2)
            Nat.zero_lt_two)⟩ : laurentCycloDenominators ℤ {n | 0 < n})) = 0 := by
  simp only [IsLocalization.mk'_zero, map_zero, and_self]

/-- `1 / Φ₂` lies in the images of both localizations, but not in the Habiro ring, since
`Φ₂ = q + 1` is not a unit there. -/
example :
    (algebraMap Hab Frac (fromPoly ℤ _ (cyclotomic 2 ℤ)))⁻¹ ∈
        Set.range (Localization.mapToFractionRing Frac (cycloDenominators ℤ {n | 0 < n}) LocHab
          cycloDenominators_le_nonZeroDivisors) ∧
      (algebraMap Hab Frac (fromPoly ℤ _ (cyclotomic 2 ℤ)))⁻¹ ∈
        Set.range (laurentLocalizationToFractionRing ℤ {n | 0 < n} LocLaurent Frac) ∧
      (algebraMap Hab Frac (fromPoly ℤ _ (cyclotomic 2 ℤ)))⁻¹ ∉
        Set.range (algebraMap Hab Frac) := by
  have h0 := algebraMap_fromPoly_cyclotomic_ne_zero Nat.zero_lt_two
  have h2 := cyclotomic_mem_cycloIndex (R := ℤ) (S := {n | 0 < n}) (n := 2) Nat.zero_lt_two
  refine ⟨mem_range_mapToFractionRing_iff.2 ⟨1, _, h2, ?_⟩,
    mem_range_laurentLocalizationToFractionRing_iff.2 ⟨1, _, h2, ?_⟩,
    inv_cyclotomic_notMem_range Nat.zero_lt_two⟩
  · rw [mul_inv_cancel₀ h0, map_one]
  · rw [mul_inv_cancel₀ h0, map_one, map_one]

/-- The Laurent polynomial `q⁻¹` lies in the Habiro ring and in the image of `ℤ[q, q⁻¹][Φ⁻¹]`,
while the pole `1 / (q - 1)` does not lie in their intersection, which consists of the Laurent
polynomials. -/
example :
    algebraMap Hab Frac (fromLaurent ℤ _ (T (-1))) ∈ Set.range (algebraMap Hab Frac) ∩
        Set.range (laurentLocalizationToFractionRing ℤ {n | 0 < n} LocLaurent Frac) ∧
      (algebraMap Hab Frac (fromPoly ℤ _ (X - 1)))⁻¹ ∉ Set.range (algebraMap Hab Frac) ∩
        Set.range (laurentLocalizationToFractionRing ℤ {n | 0 < n} LocLaurent Frac) := by
  rw [range_algebraMap_inter_range_laurentLocalizationToFractionRing]
  refine ⟨⟨T (-1), rfl⟩, ?_⟩
  rintro ⟨p, hp⟩
  refine inv_cyclotomic_notMem_range Nat.one_pos ⟨fromLaurent ℤ _ p, ?_⟩
  rw [cyclotomic_one]
  exact hp

/-- Clearing the denominator `q - 1` from `q² = (q + 1)(q - 1) + 1` gives the decomposition
`q² / (q - 1) = (q + 1) + 1 / (q - 1)` of Proposition 7.2: an element of the Habiro ring plus the
image of a Laurent fraction. -/
example :
    algebraMap Hab Frac (fromPoly ℤ _ (X ^ 2)) /
        algebraMap Hab Frac (fromPoly ℤ _ (cyclotomic 1 ℤ)) =
      algebraMap Hab Frac (fromPoly ℤ _ (X + 1)) +
        laurentLocalizationToFractionRing ℤ {n | 0 < n} LocLaurent Frac
          (IsLocalization.mk' LocLaurent 1
            (⟨_, toLaurent_mem_laurentCycloDenominators (cyclotomic_mem_cycloIndex (n := 1)
              Nat.one_pos)⟩ : laurentCycloDenominators ℤ {n | 0 < n})) := by
  have h0 := algebraMap_fromPoly_cyclotomic_ne_zero Nat.one_pos
  have hw := laurentLocalizationToFractionRing_mk'_spec (B := LocLaurent) (K := Frac) 1
    (cyclotomic_mem_cycloIndex (R := ℤ) (S := {n | 0 < n}) (n := 1) Nat.one_pos)
  rw [map_one, map_one] at hw
  have hX : (X ^ 2 : ℤ[X]) = (X + 1) * cyclotomic 1 ℤ + 1 := by
    rw [cyclotomic_one]
    ring
  have hH : fromPoly ℤ {n | 0 < n} (X ^ 2) =
      fromPoly ℤ {n | 0 < n} (X + 1) * fromPoly ℤ {n | 0 < n} (cyclotomic 1 ℤ) + 1 := by
    rw [hX]
    simp only [map_add, map_mul, map_one]
  rw [eq_inv_of_mul_eq_one_right hw, hH, RingHom.map_add, RingHom.map_mul, RingHom.map_one,
    add_div, mul_div_cancel_right₀ _ h0, one_div]

end TauCeti.Examples.CycloFraction
