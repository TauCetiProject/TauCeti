/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Ideal.ArtinMap.PNat
public import TauCeti.NumberTheory.NumberField.Unramified.LocalizationAway.Aut
public import TauCeti.RingTheory.LambdaRing.Arithmetic.Perfection
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.NumberTheory.NumberField.Unramified.LocalizationAway
import TauCeti.RingTheory.LambdaRing.Arithmetic.FrobeniusLift

/-!
# The `Λ`-structure on the ring of integers of an abelian number field away from its discriminant

Let `K` be an abelian number field, `Δ` an integer divisible by the discriminant of `K`, and
`R = (𝓞 K)[1/Δ]`. For a rational prime `p ∤ Δ` the Artin automorphism at `p` is a Frobenius at every
prime of `K` above `p`, so its action on `R` lifts the `p`-th power map of `R / p`
(`NumberField.localizationAut_sub_pow_mem_span`). The Artin automorphisms commute
(`NumberField.artinAut`). At a prime `p ∣ Δ` the ring `R / p` is zero and we take the identity. By
Wilkerson's theorem these Frobenius lifts are the Adams operations of a `Λ`-structure on `R`. It is
perfect, since the Adams operations are automorphisms.

## Main definitions

* `NumberField.abelianLambdaStructure R hΔ`: the `Λ`-structure on `R` with Adams operations
  `artinAut hΔ m`.

## Main results

* `NumberField.isPerfect_abelianLambdaStructure`: the `Λ`-structure is perfect.

## References

* C. Wilkerson, *Lambda rings, binomial domains, and vector bundles over CP(∞)*, Comm. Algebra 10
  (1982), 311–328.
-/

public section

open Ideal TauCeti

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] [IsAbelianGalois ℚ K] {Δ : ℤ}
  (R : Type*) [CommRing R] [Algebra (𝓞 K) R] [IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R]

/-- **The `Λ`-structure of an abelian number field.** For `K / ℚ` abelian and `discr K ∣ Δ`, the
`Λ`-structure on `R = (𝓞 K)[1/Δ]` whose Adams operation `ψ_m` is the action of `artinAut hΔ m`. -/
noncomputable def abelianLambdaStructure (hΔ : discr K ∣ Δ) : ArithmeticLambdaStructure R :=
  haveI := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
  haveI := Module.isTorsionFree_int_iff_hasUniqueDiv.mp (inferInstance : Module.IsTorsionFree ℤ R)
  .ofAdams
    { toFun m := (localizationAut Δ R (artinAut hΔ m)).toRingHom
      map_one' := by ext; simp
      map_mul' m n := by ext; simp } fun p hp a ↦ by
    by_cases h : ((p : ℕ) : ℤ) ∣ Δ
    · have hu : IsUnit ((p : ℕ) : R) := by
        simpa using isUnit_of_dvd_unit
          (map_dvd ((algebraMap (𝓞 K) R).comp (algebraMap ℤ (𝓞 K))) h)
          (IsLocalization.Away.algebraMap_isUnit (S := R) (algebraMap ℤ (𝓞 K) Δ))
      rw [span_singleton_eq_top.mpr hu]
      exact Submodule.mem_top
    · exact localizationAut_sub_pow_mem_span R hΔ hp
        (fun Q _ _ ↦ isArithFrobAt_artinAut hΔ (p := ⟨p, hp⟩) h Q) a

@[simp]
theorem adams_abelianLambdaStructure (hΔ : discr K ∣ Δ) (m : ℕ+) (a : R) :
    (abelianLambdaStructure R hΔ).adams m a = localizationAut Δ R (artinAut hΔ m) a := by
  simp [abelianLambdaStructure]

/-- The Adams operations of `abelianLambdaStructure` are bijective. -/
theorem isPerfect_abelianLambdaStructure (hΔ : discr K ∣ Δ) :
    (abelianLambdaStructure R hΔ).IsPerfect :=
  ArithmeticLambdaStructure.isPerfect_iff.mpr fun m ↦ by
    convert (localizationAut Δ R (artinAut hΔ m)).bijective
    exact funext fun a ↦ adams_abelianLambdaStructure R hΔ m a

/-- The inverse of the Adams operation `ψ_m` is the inverse of the action of `artinAut hΔ m`. -/
@[simp]
theorem adamsEquiv_symm_abelianLambdaStructure (hΔ : discr K ∣ Δ) (m : ℕ+) (a : R) :
    ((isPerfect_abelianLambdaStructure R hΔ).adamsEquiv m).symm a =
      (localizationAut Δ R (artinAut hΔ m)).symm a := by
  rw [RingEquiv.symm_apply_eq]
  simp

end NumberField
