/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.TraceInversion
public import TauCeti.NumberTheory.EffectiveBounds.WorkedExamples
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.NumberTheory.NumberField.Index.PureCubic
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Examples of the trace inversion condition

* For `F = ℚ`, where `discr ℚ = 1`, the integer `6` is admissible while `1` is not, although
  `discr ℚ ∣ 1`: the factor `6` is a separate requirement. Positivity excludes `0` and `-6`, which
  satisfy both divisibility conditions. Over `ℤ[1/6]` the coefficient ring has rank one.
* For `F = ℚ(i)`, where `discr F = -4`, the integer `6` is not admissible but `12` is, although a
  localization of a ring away from `6` is also a localization away from `12`. The condition is on
  the chosen integer, not on the coefficient ring. The coefficient ring has rank two over
  `ℤ[1/12]`. Inverting `2` already makes `ℤ[i]` étale over `ℤ`, but `ℤ[i]` itself is not étale:
  its Kähler differentials over `ℤ` are nonzero.
* For `F = ℚ(∛2)`, where `𝓞 F = ℤ[∛2]` and `discr F = -108 = -2² · 3³`, the admissible integers
  are the positive multiples of `108`; neither `36` nor `54` is admissible. The integer `108`
  gives the coefficient ring `ℤ[∛2][1/6]`, of rank three over `ℤ[1/108]`.
-/

public section

open NumberField

namespace TauCeti

/-! ### The rational numbers -/

example : TraceInversion ℚ 6 := by
  norm_num

-- `discr ℚ = 1` divides `1`, but `6` does not.
example : ¬ TraceInversion ℚ 1 := by
  norm_num

-- `0` and `-6` satisfy both divisibility conditions but are not positive.
example : ¬ TraceInversion ℚ 0 ∧ ¬ TraceInversion ℚ (-6) := by
  norm_num

-- `2` and `3` are units in `ℤ[1/6]`.
example {R : Type*} [CommRing R] [IsLocalization.Away (6 : ℤ) R] :
    IsUnit (2 : R) ∧ IsUnit (3 : R) :=
  TraceInversion.isUnit_two_three (F := ℚ) (Δ := 6) (𝒪 := ℤ) (by norm_num)

-- The coefficient ring `𝒪_ℚ[1/6]` has rank one over `ℤ[1/6]`.
example {A R : Type*} [CommRing A] [Algebra ℤ A] [CommRing R] [Algebra (𝓞 ℚ) R] [Algebra A R]
    [IsLocalization.Away (6 : ℤ) A] [IsLocalization.Away (algebraMap ℤ (𝓞 ℚ) 6) R] :
    Module.finrank A R = 1 := by
  rw [finrank_localizationLocalization ℚ (𝓞 ℚ) (Δ := 6) (by norm_num), Module.finrank_self]

/-! ### The Gaussian rationals -/

example : ¬ TraceInversion (CyclotomicField 4 ℚ) 6 := by
  rw [traceInversion_iff, WorkedExamples.discr_cyclotomicField_four]
  norm_num

example : TraceInversion (CyclotomicField 4 ℚ) 12 := by
  rw [traceInversion_iff, WorkedExamples.discr_cyclotomicField_four]
  norm_num

-- Every localization of a ring away from `6` is also a localization away from `12`, so
-- `Δ = 6` and `Δ = 12` describe the same coefficient ring `ℤ[i][1/6]`.
example {𝒪 R : Type*} [CommRing 𝒪] [CommRing R] [Algebra 𝒪 R]
    [IsLocalization.Away (algebraMap ℤ 𝒪 6) R] : IsLocalization.Away (algebraMap ℤ 𝒪 12) R := by
  have h2 : IsUnit (algebraMap 𝒪 R (algebraMap ℤ 𝒪 2)) :=
    IsLocalization.Away.isUnit_of_dvd (algebraMap ℤ 𝒪 6) (map_dvd _ (by norm_num))
  rw [show (12 : ℤ) = 2 * 6 by norm_num, map_mul]
  exact IsLocalization.Away.mul_of_isUnit' _ _ h2

-- The coefficient ring `ℤ[i][1/12]` has rank two over `ℤ[1/12]`.
example {A R : Type*} [CommRing A] [Algebra ℤ A] [CommRing R]
    [Algebra (𝓞 (CyclotomicField 4 ℚ)) R] [Algebra A R] [IsLocalization.Away (12 : ℤ) A]
    [IsLocalization.Away (algebraMap ℤ (𝓞 (CyclotomicField 4 ℚ)) 12) R] :
    Module.finrank A R = 2 := by
  have := CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [finrank_localizationLocalization (CyclotomicField 4 ℚ) (𝓞 (CyclotomicField 4 ℚ)) (Δ := 12)
    (by norm_num)]
  -- `finrank ℚ K` uses the number-field `ℚ`-algebra, not `CyclotomicField.algebra`.
  convert IsCyclotomicExtension.finrank (n := 4) (CyclotomicField 4 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (by norm_num)) using 2
  · decide
  · convert this; exact Subsingleton.elim _ _

-- `ℤ[i][1/Δ]` is étale over `ℤ` exactly when `2 ∣ Δ`, as `2` is the only prime factor of
-- `discr ℚ(i) = -4`. So `Δ = 2` and `Δ = 6` already give étale rings, although they fail the trace
-- inversion condition, while `Δ = 1` does not.
example {R : Type*} [CommRing R] [Algebra (𝓞 (CyclotomicField 4 ℚ)) R] {Δ : ℤ}
    [IsLocalization.Away (algebraMap ℤ (𝓞 (CyclotomicField 4 ℚ)) Δ) R] :
    Algebra.Etale ℤ R ↔ 2 ∣ Δ := by
  rw [etale_localization_away_iff (CyclotomicField 4 ℚ) (𝓞 (CyclotomicField 4 ℚ)) (Δ := Δ),
    WorkedExamples.discr_cyclotomicField_four]
  refine ⟨fun h ↦ h 2 Int.prime_two (by norm_num), fun h p hp hp4 ↦ ?_⟩
  have : p ∣ 2 ^ 2 := by simpa using hp4
  exact (hp.dvd_of_dvd_pow this).trans h

-- Without inverting the discriminant, `ℤ[i]` has nonzero Kähler differentials over `ℤ`, so it is
-- not étale: the prime `2` ramifies.
example : Nontrivial Ω[𝓞 (CyclotomicField 4 ℚ)⁄ℤ] := by
  have : IsLocalization.Away (algebraMap ℤ (𝓞 (CyclotomicField 4 ℚ)) 1)
      (𝓞 (CyclotomicField 4 ℚ)) :=
    IsLocalization.away_of_isUnit_of_bijective _ (by rw [map_one]; exact isUnit_one)
      Function.bijective_id
  rw [← not_subsingleton_iff_nontrivial, ← Algebra.formallyUnramified_iff,
    formallyUnramified_localization_away_iff (CyclotomicField 4 ℚ) (𝓞 (CyclotomicField 4 ℚ))
      (Δ := 1), WorkedExamples.discr_cyclotomicField_four]
  exact fun h ↦ Int.prime_two.not_dvd_one (h 2 Int.prime_two (by norm_num))

/-! ### The cube root of two -/

section CubeRootTwo

open _root_.Polynomial

-- In any cubic field containing a cube root `θ` of `2`, the ring of integers is `ℤ[θ]` and the
-- discriminant is `-27 · 2² = -108`, since `2` is squarefree and `2² ≢ 1 (mod 9)`.
example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 3) {θ : 𝓞 K}
    (hθ : θ ^ 3 = 2) : Algebra.adjoin ℤ {θ} = ⊤ ∧ discr K = -108 := by
  have hθ' : θ ^ 3 = ((2 : ℤ) : 𝓞 K) := by rw [hθ, Int.cast_ofNat]
  refine ⟨(NumberField.adjoin_int_eq_top_iff_of_pow_three_eq hK hθ' Int.prime_two.squarefree
    Int.prime_two.not_isUnit).mpr (by decide), ?_⟩
  rw [NumberField.discr_eq_of_pow_three_eq_of_not_modEq hK hθ' Int.prime_two.squarefree
    (by decide)]
  norm_num

-- The admissible integers for such a field are the positive multiples of `108`.
example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 3) {θ : 𝓞 K}
    (hθ : θ ^ 3 = 2) {Δ : ℤ} : TraceInversion K Δ ↔ 0 < Δ ∧ 108 ∣ Δ := by
  have hθ' : θ ^ 3 = ((2 : ℤ) : 𝓞 K) := by rw [hθ, Int.cast_ofNat]
  rw [traceInversion_iff, NumberField.discr_eq_of_pow_three_eq_of_not_modEq hK hθ'
    Int.prime_two.squarefree (by decide)]
  norm_num
  omega

/-- `X³ - 2` is irreducible over `ℚ`. -/
local instance : Fact (Irreducible (X ^ 3 - C (2 : ℚ))) :=
  ⟨by simpa [C_ofNat] using irreducible_X_pow_three_sub_two⟩

/-- The cube root of two in `ℚ(∛2) = ℚ[X]/(X³ - 2)`, as an algebraic integer. -/
private noncomputable def cubeRootTwo : 𝓞 (AdjoinRoot (X ^ 3 - C (2 : ℚ))) :=
  ⟨AdjoinRoot.root _, X ^ 3 - C 2, monic_X_pow_sub_C _ (by norm_num), by
    simp [AdjoinRoot.root_X_pow_sub_C_pow]⟩

private theorem cubeRootTwo_pow_three :
    cubeRootTwo ^ 3 = ((2 : ℤ) : 𝓞 (AdjoinRoot (X ^ 3 - C (2 : ℚ)))) := by
  apply RingOfIntegers.ext
  push_cast [cubeRootTwo, RingOfIntegers.coe_mk]
  exact (AdjoinRoot.root_X_pow_sub_C_pow 3 (2 : ℚ)).trans (map_ofNat _ 2)

private theorem finrank_adjoinRoot_X_pow_three_sub_two :
    Module.finrank ℚ (AdjoinRoot (X ^ 3 - C (2 : ℚ))) = 3 := by
  rw [(AdjoinRoot.powerBasis (Fact.out : Irreducible (X ^ 3 - C (2 : ℚ))).ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]

-- `ℚ(∛2)` has discriminant `-108`, so `108` is admissible.
example : TraceInversion (AdjoinRoot (X ^ 3 - C (2 : ℚ))) 108 := by
  rw [traceInversion_iff, NumberField.discr_eq_of_pow_three_eq_of_not_modEq
    finrank_adjoinRoot_X_pow_three_sub_two cubeRootTwo_pow_three Int.prime_two.squarefree
    (by decide)]
  norm_num

-- Neither `36 = 2² · 3²` nor `54 = 2 · 3³` is admissible: `discr ℚ(∛2) = -2² · 3³`.
example : ¬ TraceInversion (AdjoinRoot (X ^ 3 - C (2 : ℚ))) 36 ∧
    ¬ TraceInversion (AdjoinRoot (X ^ 3 - C (2 : ℚ))) 54 := by
  rw [traceInversion_iff, traceInversion_iff, NumberField.discr_eq_of_pow_three_eq_of_not_modEq
    finrank_adjoinRoot_X_pow_three_sub_two cubeRootTwo_pow_three Int.prime_two.squarefree
    (by decide)]
  norm_num

-- Every localization of a ring away from `6` is also a localization away from `108`, so
-- `Δ = 108` gives the coefficient ring `ℤ[∛2][1/6]`.
example {𝒪 R : Type*} [CommRing 𝒪] [CommRing R] [Algebra 𝒪 R]
    [IsLocalization.Away (algebraMap ℤ 𝒪 6) R] : IsLocalization.Away (algebraMap ℤ 𝒪 108) R := by
  -- `108 ∣ 6³` and `6 ∣ 108`.
  exact IsLocalization.Away.of_dvd_pow_of_dvd_pow (x := algebraMap ℤ 𝒪 6) (m := 3) (n := 1)
    (by rw [← map_pow]; exact map_dvd _ (by norm_num))
    (by rw [← map_pow]; exact map_dvd _ (by norm_num))

-- The coefficient ring `ℤ[∛2][1/108]` has rank three over `ℤ[1/108]`.
example {A R : Type*} [CommRing A] [Algebra ℤ A] [CommRing R]
    [Algebra (𝓞 (AdjoinRoot (X ^ 3 - C (2 : ℚ)))) R] [Algebra A R]
    [IsLocalization.Away (108 : ℤ) A]
    [IsLocalization.Away (algebraMap ℤ (𝓞 (AdjoinRoot (X ^ 3 - C (2 : ℚ)))) 108) R] :
    Module.finrank A R = 3 := by
  rw [finrank_localizationLocalization (AdjoinRoot (X ^ 3 - C (2 : ℚ)))
    (𝓞 (AdjoinRoot (X ^ 3 - C (2 : ℚ)))) (Δ := 108) (by norm_num),
    finrank_adjoinRoot_X_pow_three_sub_two]

end CubeRootTwo

end TauCeti
