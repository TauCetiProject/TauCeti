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

* Both cyclotomic denominator monoids contain `Φ₁ = q - 1` and `Φ₂ Φ₃`, and neither contains `q`
  or the constant `2`.
* The rational functions `ℚ(q) = Frac(ℤ[q])` embed in `K`: `q` goes to the completed `q`, `q⁻¹` to
  the Laurent polynomial `q⁻¹`, which lies in `H`, `1 / (q - 1)` to the inverse of the completed
  `q - 1`, and the fraction `q / (q - 1)` to the quotient of the completed `q` by the completed
  `q - 1`.
* Both maps to `K` are injective. With denominator one they are the maps from `H` and from
  `ℤ[q, q⁻¹]`, and numerator zero gives zero even over the cyclotomic denominator `Φ₂ = q + 1`.
* `1 / Φ₂` lies in both images but not in `H`, since `Φ₂` is not a unit of `H`.
* The Laurent polynomial `q⁻¹` lies in `H` and in the image of `ℤ[q, q⁻¹][Φ⁻¹]`, while the pole
  `1 / (q - 1)` does not lie in their intersection, which consists of the Laurent polynomials.
* Clearing the denominator `q - 1` from `q² = (q + 1)(q - 1) + 1` gives the decomposition
  `q² / (q - 1) = (q + 1) + 1 / (q - 1)` of Proposition 7.2.
* In `K`, the localized Habiro fractions `q / Φ₁`, `F / Φ₂` and `q⁻¹ / Φ₃`, with Kontsevich's
  element `F`, and the localized Laurent fractions `q / Φ₁`, `1 / Φ₂` and `q⁻¹ / Φ₃` are the
  quotients of their numerators by their denominators; those without `F` are the images of the
  rational functions `q / Φ₁`, `1 / Φ₂` and `q⁻¹ / Φ₃`.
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

/-- The rational functions `ℚ(q)`, the fraction field of `ℤ[q]`. -/
abbrev RatFun := FractionRing ℤ[X]

/-- For a positive order `n`, the cyclotomic pole `1 / Φ_n` is not in the Habiro ring, as `Φ_n` is
not a unit there. -/
private theorem inv_cyclotomic_notMem_range {n : ℕ} (hn : 0 < n) :
    (algebraMap Hab Frac (fromPoly ℤ _ (cyclotomic n ℤ)))⁻¹ ∉ Set.range (algebraMap Hab Frac) := by
  rintro ⟨x, hx⟩
  refine not_isUnit_fromPoly_cyclotomic (R := ℤ) (S := {n | 0 < n}) hn hn
    (IsUnit.of_mul_eq_one x (IsFractionRing.injective Hab Frac ?_))
  rw [map_mul, map_one, hx, mul_inv_cancel₀
    (IsUnit.ne_zero (isUnit_algebraMap_fromPoly (cyclotomic_mem_cycloIndex hn)))]

/-- In the fraction field, the image of the Laurent polynomial `q⁻¹` is the inverse of the image of
`q`. -/
private theorem algebraMap_fromLaurent_T_neg_one :
    algebraMap Hab Frac (fromLaurent ℤ _ (T (-1))) = (algebraMap Hab Frac (fromPoly ℤ _ X))⁻¹ := by
  rw [fromLaurent_T, zpow_neg_one, map_units_inv, val_unitX]

/-- Both cyclotomic denominator monoids contain `Φ₁ = q - 1`. -/
example : fromPoly ℤ {n | 0 < n} (cyclotomic 1 ℤ) ∈ cycloDenominators ℤ {n | 0 < n} ∧
    toLaurent (cyclotomic 1 ℤ) ∈ laurentCycloDenominators ℤ {n | 0 < n} :=
  ⟨fromPoly_mem_cycloDenominators (cyclotomic_mem_cycloIndex Nat.one_pos),
    toLaurent_mem_laurentCycloDenominators (cyclotomic_mem_cycloIndex Nat.one_pos)⟩

/-- Both cyclotomic denominator monoids contain `Φ₂ Φ₃`. -/
example : fromPoly ℤ {n | 0 < n} (cyclotomic 2 ℤ * cyclotomic 3 ℤ) ∈
      cycloDenominators ℤ {n | 0 < n} ∧
    toLaurent (cyclotomic 2 ℤ * cyclotomic 3 ℤ) ∈ laurentCycloDenominators ℤ {n | 0 < n} := by
  have h : cyclotomic 2 ℤ * cyclotomic 3 ℤ ∈ cycloIndex ℤ {n | 0 < n} :=
    mul_mem (cyclotomic_mem_cycloIndex Nat.zero_lt_two) (cyclotomic_mem_cycloIndex (by norm_num))
  exact ⟨fromPoly_mem_cycloDenominators h, toLaurent_mem_laurentCycloDenominators h⟩

/-- Neither cyclotomic denominator monoid contains `q` or the constant `2`, as the indices have unit
constant coefficients. -/
example : fromPoly ℤ {n | 0 < n} X ∉ cycloDenominators ℤ {n | 0 < n} ∧
    (2 : Hab) ∉ cycloDenominators ℤ {n | 0 < n} ∧
    T 1 ∉ laurentCycloDenominators ℤ {n | 0 < n} ∧
    (2 : ℤ[T;T⁻¹]) ∉ laurentCycloDenominators ℤ {n | 0 < n} := by
  have hX : (X : ℤ[X]) ∉ cycloIndex ℤ {n | 0 < n} := fun h ↦ by
    simpa using isUnit_coeff_zero_of_mem_cycloIndex h
  have h2 : (2 : ℤ[X]) ∉ cycloIndex ℤ {n | 0 < n} := fun h ↦ by
    simpa [Int.isUnit_iff] using isUnit_coeff_zero_of_mem_cycloIndex h
  rw [← map_ofNat (fromPoly ℤ {n | 0 < n}) 2, ← toLaurent_X, ← map_ofNat (toLaurent (R := ℤ)) 2,
    fromPoly_mem_cycloDenominators_iff, fromPoly_mem_cycloDenominators_iff,
    toLaurent_mem_laurentCycloDenominators_iff, toLaurent_mem_laurentCycloDenominators_iff]
  exact ⟨hX, h2, hX, h2⟩

/-- The embedding of the rational functions `ℚ(q)` in the fraction field of the Habiro ring is
injective. It sends `q` to the image of the completed `q`, `q⁻¹` to the image of the Laurent
polynomial `q⁻¹`, which already lies in the Habiro ring, and `1 / (q - 1)` to the inverse of the
completed `q - 1`. -/
example : Function.Injective (ratFuncToFractionRing ℤ {n | 0 < n} RatFun Frac) ∧
    ratFuncToFractionRing ℤ {n | 0 < n} RatFun Frac (algebraMap ℤ[X] RatFun X) =
      algebraMap Hab Frac (fromPoly ℤ _ X) ∧
    ratFuncToFractionRing ℤ {n | 0 < n} RatFun Frac (algebraMap ℤ[X] RatFun X)⁻¹ =
      algebraMap Hab Frac (fromLaurent ℤ _ (T (-1))) ∧
    ratFuncToFractionRing ℤ {n | 0 < n} RatFun Frac (1 / algebraMap ℤ[X] RatFun (X - 1)) =
      (algebraMap Hab Frac (fromPoly ℤ _ (X - 1)))⁻¹ := by
  refine ⟨ratFuncToFractionRing_injective, ratFuncToFractionRing_algebraMap X, ?_, ?_⟩
  · rw [map_inv₀, ratFuncToFractionRing_algebraMap, algebraMap_fromLaurent_T_neg_one]
  · rw [map_div₀, map_one, ratFuncToFractionRing_algebraMap, one_div]

/-- The embedding sends the fraction `q / (q - 1)` of `ℚ(q)`, written with `IsLocalization.mk'`, to
the quotient of the completed `q` by the completed `q - 1`. -/
example : ratFuncToFractionRing ℤ {n | 0 < n} RatFun Frac (IsLocalization.mk' RatFun (X : ℤ[X])
      ⟨X - 1, mem_nonZeroDivisors_of_ne_zero (by simpa using X_sub_C_ne_zero (1 : ℤ))⟩) =
    algebraMap Hab Frac (fromPoly ℤ _ X) / algebraMap Hab Frac (fromPoly ℤ _ (X - 1)) := by
  rw [ratFuncToFractionRing_mk', IsFractionRing.mk'_eq_div]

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
  have h2 := cyclotomic_mem_cycloIndex (R := ℤ) (S := {n | 0 < n}) (n := 2) Nat.zero_lt_two
  have h0 : algebraMap Hab Frac (fromPoly ℤ _ (cyclotomic 2 ℤ)) ≠ 0 :=
    IsUnit.ne_zero (isUnit_algebraMap_fromPoly h2)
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
  have h1 := cyclotomic_mem_cycloIndex (R := ℤ) (S := {n | 0 < n}) (n := 1) Nat.one_pos
  have h0 : algebraMap Hab Frac (fromPoly ℤ _ (cyclotomic 1 ℤ)) ≠ 0 :=
    IsUnit.ne_zero (isUnit_algebraMap_fromPoly h1)
  have hw := laurentLocalizationToFractionRing_mk'_spec' (B := LocLaurent) (K := Frac) 1 h1
  rw [map_one, map_one] at hw
  have hX : (X ^ 2 : ℤ[X]) = (X + 1) * cyclotomic 1 ℤ + 1 := by
    rw [cyclotomic_one]
    ring
  have hH : fromPoly ℤ {n | 0 < n} (X ^ 2) =
      fromPoly ℤ {n | 0 < n} (X + 1) * fromPoly ℤ {n | 0 < n} (cyclotomic 1 ℤ) + 1 := by
    rw [hX]
    simp only [map_add, map_mul, map_one]
  rw [eq_inv_of_mul_eq_one_right hw, hH, RingHom.map_add, RingHom.map_mul, RingHom.map_one]
  field_simp

/-- In the fraction field, the localized Habiro fractions `q / Φ₁`, `F / Φ₂` and `q⁻¹ / Φ₃`, with
Kontsevich's element `F`, are the quotients of their numerators by their denominators; the first
and the last are the images of the rational functions `q / Φ₁` and `q⁻¹ / Φ₃`. -/
example :
    Localization.mapToFractionRing Frac (cycloDenominators ℤ {n | 0 < n}) LocHab
        cycloDenominators_le_nonZeroDivisors (IsLocalization.mk' LocHab (fromPoly ℤ _ X)
          (⟨_, fromPoly_mem_cycloDenominators (cyclotomic_mem_cycloIndex (n := 1)
            Nat.one_pos)⟩ : cycloDenominators ℤ {n | 0 < n})) =
      ratFuncToFractionRing ℤ {n | 0 < n} RatFun Frac
        (algebraMap ℤ[X] RatFun X / algebraMap ℤ[X] RatFun (cyclotomic 1 ℤ)) ∧
    Localization.mapToFractionRing Frac (cycloDenominators ℤ {n | 0 < n}) LocHab
        cycloDenominators_le_nonZeroDivisors (IsLocalization.mk' LocHab (kontsevich ℤ)
          (⟨_, fromPoly_mem_cycloDenominators (cyclotomic_mem_cycloIndex (n := 2)
            Nat.zero_lt_two)⟩ : cycloDenominators ℤ {n | 0 < n})) =
      algebraMap Hab Frac (kontsevich ℤ) / algebraMap Hab Frac (fromPoly ℤ _ (cyclotomic 2 ℤ)) ∧
    Localization.mapToFractionRing Frac (cycloDenominators ℤ {n | 0 < n}) LocHab
        cycloDenominators_le_nonZeroDivisors (IsLocalization.mk' LocHab (fromLaurent ℤ _ (T (-1)))
          (⟨_, fromPoly_mem_cycloDenominators (cyclotomic_mem_cycloIndex (n := 3)
            (by norm_num))⟩ : cycloDenominators ℤ {n | 0 < n})) =
      ratFuncToFractionRing ℤ {n | 0 < n} RatFun Frac
        ((algebraMap ℤ[X] RatFun X)⁻¹ / algebraMap ℤ[X] RatFun (cyclotomic 3 ℤ)) := by
  simp only [Localization.mapToFractionRing_mk', IsFractionRing.mk'_eq_div, map_div₀, map_inv₀,
    ratFuncToFractionRing_algebraMap, algebraMap_fromLaurent_T_neg_one, and_self]

/-- In the same field, the localized Laurent fractions `q / Φ₁`, `1 / Φ₂` and `q⁻¹ / Φ₃` are the
images of the rational functions `q / Φ₁`, `1 / Φ₂` and `q⁻¹ / Φ₃`. -/
example :
    laurentLocalizationToFractionRing ℤ {n | 0 < n} LocLaurent Frac
        (IsLocalization.mk' LocLaurent (T 1)
          (⟨_, toLaurent_mem_laurentCycloDenominators (cyclotomic_mem_cycloIndex (n := 1)
            Nat.one_pos)⟩ : laurentCycloDenominators ℤ {n | 0 < n})) =
      ratFuncToFractionRing ℤ {n | 0 < n} RatFun Frac
        (algebraMap ℤ[X] RatFun X / algebraMap ℤ[X] RatFun (cyclotomic 1 ℤ)) ∧
    laurentLocalizationToFractionRing ℤ {n | 0 < n} LocLaurent Frac
        (IsLocalization.mk' LocLaurent 1
          (⟨_, toLaurent_mem_laurentCycloDenominators (cyclotomic_mem_cycloIndex (n := 2)
            Nat.zero_lt_two)⟩ : laurentCycloDenominators ℤ {n | 0 < n})) =
      ratFuncToFractionRing ℤ {n | 0 < n} RatFun Frac
        (1 / algebraMap ℤ[X] RatFun (cyclotomic 2 ℤ)) ∧
    laurentLocalizationToFractionRing ℤ {n | 0 < n} LocLaurent Frac
        (IsLocalization.mk' LocLaurent (T (-1))
          (⟨_, toLaurent_mem_laurentCycloDenominators (cyclotomic_mem_cycloIndex (n := 3)
            (by norm_num))⟩ : laurentCycloDenominators ℤ {n | 0 < n})) =
      ratFuncToFractionRing ℤ {n | 0 < n} RatFun Frac
        ((algebraMap ℤ[X] RatFun X)⁻¹ / algebraMap ℤ[X] RatFun (cyclotomic 3 ℤ)) := by
  rw [laurentLocalizationToFractionRing_mk' _ (cyclotomic_mem_cycloIndex Nat.one_pos),
    laurentLocalizationToFractionRing_mk' _ (cyclotomic_mem_cycloIndex Nat.zero_lt_two),
    laurentLocalizationToFractionRing_mk' _ (cyclotomic_mem_cycloIndex (n := 3) (by norm_num))]
  simp only [IsFractionRing.mk'_eq_div, map_div₀, map_inv₀, map_one,
    ratFuncToFractionRing_algebraMap, algebraMap_fromLaurent_T_neg_one, ← toLaurent_X,
    fromLaurent_toLaurent, and_self]

end TauCeti.Examples.CycloFraction
