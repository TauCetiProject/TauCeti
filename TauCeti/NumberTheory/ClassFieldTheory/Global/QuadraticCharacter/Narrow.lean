/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Prime
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.NarrowNorm
/-! # The quadratic narrow class character

In the absence of finite ramification the quadratic character descends to the
narrow class group. Its kernel is the narrow norm image. The signs of prime ideal
classes distinguish split from inert primes. -/
public noncomputable section
open IsDedekindDomain NumberField
namespace TauCeti.ClassFieldTheory
open GlobalNumberFields Algebra.IsQuadraticExtension
variable (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L]
variable (h : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
/-- The quadratic character on narrow classes for an extension unramified at finite places. -/
def quadraticNarrowClassCharacter : NarrowClassGroup K →* ℤˣ :=
  haveI := NumberField.of_module_finite K L
  (quadraticCharacter K L).comp ((rayClassArtinMap (narrowModulus K)
    (isAdmissibleModulus_narrowModulus_iff.mpr h)).comp
      (narrowEquivNarrowClassGroup (K := K)).symm.toMonoidHom)
/-- On narrow classes the quadratic sign is evaluated on the ray class Artin symbol. -/
theorem quadraticNarrowClassCharacter_apply (c : NarrowClassGroup K) :
    haveI := NumberField.of_module_finite K L
    quadraticNarrowClassCharacter K L h c =
      quadraticCharacter K L (rayClassArtinMap (narrowModulus K)
        (isAdmissibleModulus_narrowModulus_iff.mpr h)
        ((narrowEquivNarrowClassGroup (K := K)).symm c)) := by
  rw [quadraticNarrowClassCharacter, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]
/-- The kernel on narrow classes is the image of the relative norm. -/
@[simp] theorem ker_quadraticNarrowClassCharacter :
    haveI := NumberField.of_module_finite K L
    (quadraticNarrowClassCharacter K L h).ker = (NarrowClassGroup.relNorm K (L := L)).range := by
  have := NumberField.of_module_finite K L
  rw [quadraticNarrowClassCharacter, MonoidHom.ker_comp_of_injective _ _
    (quadraticCharacter_injective K L),
    range_narrowClassGroup_relNorm_eq_ker_rayClassArtinMap
      (isAdmissibleModulus_narrowModulus_iff.mpr h)]
/-- A narrow class has sign 1 precisely when it is a norm. -/
@[simp] theorem quadraticNarrowClassCharacter_eq_one_iff {c : NarrowClassGroup K} :
    haveI := NumberField.of_module_finite K L
    quadraticNarrowClassCharacter K L h c = 1 ↔
      c ∈ (NarrowClassGroup.relNorm K (L := L)).range := by
  rw [← MonoidHom.mem_ker, ker_quadraticNarrowClassCharacter]
/-- A narrow class has sign −1 precisely when it is not a norm. -/
@[simp] theorem quadraticNarrowClassCharacter_eq_neg_one_iff {c : NarrowClassGroup K} :
    haveI := NumberField.of_module_finite K L
    quadraticNarrowClassCharacter K L h c = -1 ↔
      c ∉ (NarrowClassGroup.relNorm K (L := L)).range := by
  rw [← Int.units_ne_iff_eq_neg, Ne, quadraticNarrowClassCharacter_eq_one_iff]
/-- Evaluating the narrow class character on an idele class recovers the global sign. -/
@[simp] theorem quadraticNarrowClassCharacter_rayClassQuotient (c : IdeleClassGroup (𝓞 K) K) :
    quadraticNarrowClassCharacter K L h
      (narrowEquivNarrowClassGroup (K := K) (rayClassQuotient (narrowModulus K) c)) =
        quadraticIdeleClassCharacter K L c := by
  have := NumberField.of_module_finite K L
  rw [quadraticNarrowClassCharacter_apply, MulEquiv.symm_apply_apply,
    rayClassArtinMap_rayClassQuotient, quadraticIdeleClassCharacter_apply]

variable (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal]
/-- The prime idele class maps to the narrow class of its prime ideal. -/
theorem narrowEquivNarrowClassGroup_rayClassQuotient_primeIdeleClass :
    narrowEquivNarrowClassGroup (rayClassQuotient (narrowModulus K) (primeIdeleClass K v)) =
      NarrowClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ := by
  rw [← NarrowClassGroup.mk_mk0, ← MulEquiv.eq_symm_apply,
    narrowEquivNarrowClassGroup_symm_mk]
  apply rayClassQuotient_primeIdeleClass
  rw [idealsPrimeToEquiv_symm_apply, FractionalIdeal.coe_mk0]
/-- The narrow class sign is `1` precisely at split primes. -/
theorem quadraticNarrowClassCharacter_mk0_eq_one_iff_inertiaDeg_eq_one :
    quadraticNarrowClassCharacter K L h
      (NarrowClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩) = 1 ↔
        Q.inertiaDeg (𝓞 K) = 1 := by
  have : Algebra.IsUnramifiedAt (𝓞 K) Q :=
    h ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  rw [← narrowEquivNarrowClassGroup_rayClassQuotient_primeIdeleClass,
    quadraticNarrowClassCharacter_rayClassQuotient,
    quadraticIdeleClassCharacter_primeIdeleClass_eq_one_iff_inertiaDeg_eq_one L v Q]
/-- The narrow class sign is `-1` precisely at inert primes. -/
theorem quadraticNarrowClassCharacter_mk0_eq_neg_one_iff_inertiaDeg_eq_two :
    quadraticNarrowClassCharacter K L h
      (NarrowClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩) = -1 ↔
        Q.inertiaDeg (𝓞 K) = 2 := by
  have : Algebra.IsUnramifiedAt (𝓞 K) Q :=
    h ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  rw [← narrowEquivNarrowClassGroup_rayClassQuotient_primeIdeleClass,
    quadraticNarrowClassCharacter_rayClassQuotient,
    quadraticIdeleClassCharacter_primeIdeleClass_eq_neg_one_iff_inertiaDeg_eq_two L v Q]
end TauCeti.ClassFieldTheory
