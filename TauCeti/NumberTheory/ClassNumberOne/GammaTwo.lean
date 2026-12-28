/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassNumberOne.ConjugateProduct
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.GammaTwo.Basic
import TauCeti.NumberTheory.ClassNumberOne.ThreeRamified
import TauCeti.NumberTheory.ModularForms.SiegelFunction.GammaTwo.FunctionField
import TauCeti.NumberTheory.NumberField.Quadratic.Units

/-!
# The singular value `γ₂(τ_D)`

Let `τ_D = TauCeti.BinaryQuadraticForm.cmPoint D` be the CM point of discriminant `D`, a root of
`X² + B X + C` with `B ∈ {0, -3}`. If `3 ∤ D` then `3 ∤ C`, so by Weber's theorem
`TauCeti.ModularForm.gammaTwo_mem_of_quadratic` the value `γ₂(τ_D)` of the cube root `γ₂` of `j`
lies in every subfield of `ℂ` containing `τ_D` and `j(τ_D)`
(`TauCeti.ModularForm.gammaTwo_cmPoint_mem`).

For an imaginary quadratic field `K` of discriminant `D` and class number one with `3 ∤ D`, the
value `γ₂(τ_D)` is therefore an algebraic integer of `K` whose cube `j(τ_D)` is a rational
integer. Since `D ≠ -3`, the field `K` contains no primitive cube root of unity, so `γ₂(τ_D)` is
itself a rational integer. When `3 ∣ D`, class number one forces `D = -3`
(`TauCeti.NumberTheory.ClassNumberOne.ThreeRamified`), where `γ₂(τ_D) = 0`. So `γ₂(τ_D)` is a
rational integer for every imaginary quadratic field of class number one
(`TauCeti.NumberField.exists_intCast_eq_gammaTwo_cmPoint_of_classNumber_eq_one`). This makes
`X³ - γ₂(τ_D) X - 16` a polynomial with integer coefficients, as needed for the cubic of
`TauCeti.NumberTheory.ClassNumberOne.CubicGenerator` in Heegner's and Stark's proof of the class
number one theorem when `2` is inert in `K`.

## Main results

* `TauCeti.ModularForm.gammaTwo_cmPoint_mem`: if `3 ∤ D`, then `γ₂(τ_D)` lies in every subfield of
  `ℂ` containing `τ_D` and `j(τ_D)`.
* `TauCeti.NumberField.exists_intCast_eq_gammaTwo_cmPoint_of_classNumber_eq_one`: if `K` has class
  number one, then `γ₂(τ_D)` is a rational integer.

## References

* H. Weber, *Lehrbuch der Algebra*, Band III, §125.
* D. A. Cox, *Primes of the Form x² + ny²*, Theorem 12.2.
* H. M. Stark, *On the “gap” in a theorem of Heegner*, J. Number Theory 1 (1969), 16–27.
-/

public section

open Module NumberField TauCeti.BinaryQuadraticForm

namespace TauCeti

/-- **`γ₂(τ_D)` lies in `K(j(τ_D))` when `3 ∤ D`** (Weber). Let `D < 0` be a discriminant not
divisible by `3`. Then `γ₂(τ_D)` lies in every subfield of `ℂ` containing the CM point `τ_D` and
`j(τ_D)`: the point `τ_D` is a root of `X² + B X + C` with `B ∈ {0, -3}` and `4 C = B² - D`, so
`3 ∣ B` and `3 ∤ C`. -/
theorem ModularForm.gammaTwo_cmPoint_mem {D : ℤ} (hD0 : D < 0) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (h3 : ¬ 3 ∣ D) {k : Subfield ℂ} (hτk : (cmPoint D hD0 : ℂ) ∈ k)
    (hjk : ModularForm.j (cmPoint D hD0) ∈ k) : gammaTwo (cmPoint D hD0) ∈ k := by
  obtain ⟨b, hb⟩ : 3 ∣ cmTraceCoeff D := by
    rcases cmTraceCoeff_eq_zero_or_neg_three D with hB | hB <;> simp [hB]
  refine gammaTwo_mem_of_quadratic (cmPoint_quadratic hD0 hD) ⟨b, hb⟩ (fun ⟨c, hc⟩ ↦ h3 ?_) hτk hjk
  have h4 := four_mul_cmNormCoeff hD
  rw [hb] at h4
  exact ⟨3 * b ^ 2 - 4 * c, by linear_combination h4 - 4 * hc⟩

/-- **`γ₂(τ_D)` is a rational integer when the class number is one.** Let `K` be an imaginary
quadratic field of discriminant `D` and class number one. If `3 ∣ D`, then `D = -3`
(`TauCeti.NumberField.discr_eq_neg_three_of_classNumber_eq_one_of_three_dvd_discr`) and
`γ₂(τ_D)³ = j(τ_D) = 0`. Otherwise `γ₂(τ_D)` is an algebraic integer lying in `K`
(`TauCeti.ModularForm.gammaTwo_cmPoint_mem`), with rational cube `j(τ_D)`; as `D ≠ -3`, an
element of `K` with rational cube is rational
(`TauCeti.NumberField.mem_range_algebraMap_of_pow_three_mem_range`), so `γ₂(τ_D)` is a rational
integer. -/
theorem NumberField.exists_intCast_eq_gammaTwo_cmPoint_of_classNumber_eq_one {K : Type*} [Field K]
    [NumberField K] [IsTotallyComplex K] (hK : finrank ℚ K = 2) (h : classNumber K = 1) :
    ∃ n : ℤ, ModularForm.gammaTwo (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) = n := by
  set τ := cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)
  have hD := discr_emod_four_eq_zero_or_one K
  obtain ⟨m, hm⟩ := exists_intCast_eq_j_cmPoint_of_classNumber_eq_one hK h
  have hcube : ModularForm.gammaTwo τ ^ 3 = m := (ModularForm.gammaTwo_pow_three τ).trans hm
  by_cases h3 : 3 ∣ discr K
  · -- At `D = -3`, `γ₂(τ_D)³ = j(τ_D) = 0`.
    refine ⟨0, (Int.cast_zero (R := ℂ)).symm ▸ (pow_eq_zero_iff three_ne_zero).mp ?_⟩
    rw [ModularForm.gammaTwo_pow_three, j_cmPoint_eq_zero_iff _ hD]
    exact discr_eq_neg_three_of_classNumber_eq_one_of_three_dvd_discr hK h h3
  -- `γ₂(τ_D)` is the image of an algebraic integer `x` of `K`, with `x³ = j(τ_D)` rational.
  obtain ⟨φ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  have hint : IsIntegral ℤ (ModularForm.gammaTwo τ) :=
    IsIntegral.of_pow three_pos (hcube ▸ isIntegral_algebraMap (R := ℤ) (x := m))
  obtain ⟨x, hx⟩ := exists_map_eq_of_classNumber_eq_one hK h φ
    (fun _ hτk hjk ↦ ModularForm.gammaTwo_cmPoint_mem _ hD h3 hτk hjk) hint
  have hx3 : (x : K) ^ 3 = algebraMap ℚ K m :=
    φ.injective (by rw [map_pow, hx, hcube, map_intCast, map_intCast])
  -- `x` is rational, hence a rational integer.
  obtain ⟨q, hq⟩ := mem_range_algebraMap_of_pow_three_mem_range hK (by omega) ⟨m, hx3.symm⟩
  have hqint : IsIntegral ℤ (algebraMap ℚ K q) := hq ▸ x.isIntegral_coe
  obtain ⟨n, hn⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp
    (isIntegral_algebraMap_iff.mp hqint)
  refine ⟨n, ?_⟩
  rw [← hx, ← hq, ← hn, algebraMap_int_eq, eq_intCast, map_intCast, map_intCast]

end TauCeti
