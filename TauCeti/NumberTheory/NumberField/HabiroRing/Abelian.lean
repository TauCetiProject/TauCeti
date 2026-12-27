/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HabiroRing
public import TauCeti.NumberTheory.NumberField.Unramified.AbelianLambdaStructure
public import TauCeti.RingTheory.Etale.HabiroRing.ScalarMap

/-!
# The Habiro ring of an abelian number field as an algebra over its coefficients

Let `K` be an abelian number field, `Δ` an integer divisible by the discriminant of `K`, and
`R = (𝓞 K)[1/Δ]`. For a prime `p ∤ Δ` let `φ_p` be the Artin automorphism of `K` at `p`, and for
`m ≥ 1` put `φ_m = ∏ p ∤ Δ, φ_p ^ v_p(m)` (`NumberField.artinAut`). Then

`a ↦ (φ_m⁻¹ a)_m`

is an injective ring homomorphism from `R` to the Habiro ring of `K`. The constants are twisted by
the inverses because the gluing equation at `p` for a family of constants `(c_m)` reads
`c_m = φ_p (c_{pm})`. The untwisted constant families do not define such an embedding unless
`K = ℚ`, see `NumberField.algebraMap_mem_habiroRing_iff`.

With this `R`-algebra structure the Habiro ring of `K` is the base change `R ⊗[ℤ] H_A` of the Habiro
ring `H_A` of `A = ℤ[1/Δ]`.

## Main definitions

* `NumberField.abelianScalarMap R hΔ`: the embedding of `R` in the Habiro ring of `K`.
* `NumberField.abelianScalarAlgebra R hΔ`: the resulting `R`-algebra structure on the Habiro ring.
* `NumberField.abelianBaseChangeEquiv R A hΔ`: the isomorphism of `R`-algebras from `R ⊗[ℤ] H_A` to
  the Habiro ring of `K`.

## Main results

* `NumberField.coe_abelianScalarMap_apply`, `NumberField.coord_abelianScalarMap_mul`: the components
  of the embedding, and its effect on coordinates.
* `NumberField.abelianScalarMap_injective`: it is injective.
* `NumberField.coe_abelianBaseChangeEquiv_tmul_apply`: the components of the isomorphism.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), §1.4, footnote 1, p. 6, and (13), p. 7.
-/

public section

open Ideal Polynomial TauCeti TensorProduct

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] [IsAbelianGalois ℚ K] {Δ : ℤ} (R : Type*)
  [CommRing R] [Algebra (𝓞 K) R] [IsLocalization.Away (algebraMap ℤ (𝓞 K) Δ) R]

/-- **The scalar embedding of an abelian number field.** For `K / ℚ` abelian and `R = (𝓞 K)[1/Δ]`,
the ring homomorphism from `R` to the Habiro ring of `K` that sends `a` to the family of the
constants `φ_m⁻¹ a`, where `φ_m = artinAut hΔ m` is the product of the Artin automorphisms at the
primes `p ∤ Δ` with exponents `v_p(m)`. -/
noncomputable def abelianScalarMap (hΔ : discr K ∣ Δ) : R →+* habiroRing R hΔ :=
  haveI := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
  (RingEquiv.subringCongr (habiroRing_eq_arithmeticHabiroRing R hΔ).symm : _ →+* _).comp
    (arithmeticHabiroRing.scalarMap (isPerfect_abelianLambdaStructure R hΔ))

variable {R}

/-- The image of `a` under the scalar embedding is the family of the constants `φ_m⁻¹ a`. -/
@[simp]
theorem coe_abelianScalarMap (hΔ : discr K ∣ Δ) (a : R) :
    (abelianScalarMap R hΔ a : TaylorProduct R) =
      TaylorProduct.constants R fun m ↦ localizationAut Δ R (artinAut hΔ m)⁻¹ a := by
  have := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
  simp [abelianScalarMap, RingEquiv.coe_subringCongr_apply]

/-- The component of order `m` of the image of `a` is the constant `φ_m⁻¹ a`. -/
theorem coe_abelianScalarMap_apply (hΔ : discr K ∣ Δ) (a : R) (m : ℕ+) :
    (abelianScalarMap R hΔ a : TaylorProduct R) m =
      algebraMap R _ (localizationAut Δ R (artinAut hΔ m)⁻¹ a) := by
  rw [coe_abelianScalarMap, TaylorProduct.constants_apply]

/-- On the image of a ring `A` that is epi over `ℤ`, for instance `A = ℤ[1/Δ]`, the scalar embedding
is given by the constant families. -/
theorem coe_abelianScalarMap_algebraMap {A : Type*} [CommRing A] [Algebra A R] [Algebra.IsEpi ℤ A]
    (hΔ : discr K ∣ Δ) (a : A) :
    (abelianScalarMap R hΔ (algebraMap A R a) : TaylorProduct R) =
      algebraMap R _ (algebraMap A R a) := by
  simp only [coe_abelianScalarMap, localizationAut_algebraMap_of_isEpi]
  exact TaylorProduct.constants_const _

/-- Multiplication by the image of `a` multiplies the coordinates of order `m` by `φ_m⁻¹ a`. -/
theorem coord_abelianScalarMap_mul (hΔ : discr K ∣ Δ) (a : R) (f : habiroRing R hΔ) (m : ℕ+)
    (k j : ℕ) :
    TaylorProduct.coord m k j (abelianScalarMap R hΔ a * f : habiroRing R hΔ) =
      localizationAut Δ R (artinAut hΔ m)⁻¹ a *
        TaylorProduct.coord m k j (f : TaylorProduct R) := by
  rw [Subring.coe_mul, coe_abelianScalarMap, TaylorProduct.coord_constants_mul]

variable (R) in
/-- The scalar embedding is injective. -/
theorem abelianScalarMap_injective (hΔ : discr K ∣ Δ) :
    Function.Injective (abelianScalarMap R hΔ) :=
  haveI := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
  (RingEquiv.subringCongr (habiroRing_eq_arithmeticHabiroRing R hΔ).symm).injective.comp (arithmeticHabiroRing.scalarMap_injective _)

variable (R) in
/-- The `R`-algebra structure on the Habiro ring of an abelian number field given by the scalar
embedding. The constant families do not define an `R`-algebra structure unless `K = ℚ`. -/
@[implicit_reducible]
noncomputable def abelianScalarAlgebra (hΔ : discr K ∣ Δ) : Algebra R (habiroRing R hΔ) :=
  (abelianScalarMap R hΔ).toAlgebra

@[simp]
theorem algebraMap_abelianScalarAlgebra (hΔ : discr K ∣ Δ) (a : R) :
    letI := abelianScalarAlgebra R hΔ
    algebraMap R (habiroRing R hΔ) a = abelianScalarMap R hΔ a :=
  (rfl)

section BaseChange

variable (A : Type*) [CommRing A] [IsLocalization.Away Δ A] [Algebra A R]

variable (R) in
/-- **The Habiro ring of an abelian number field is a base change.** For `K / ℚ` abelian,
`R = (𝓞 K)[1/Δ]` and `A = ℤ[1/Δ]`, the Habiro ring of `K` is isomorphic to `R ⊗[ℤ] H_A` as an
algebra over `R`, which acts through the scalar embedding `abelianScalarMap`. -/
noncomputable def abelianBaseChangeEquiv (hΔ : discr K ∣ Δ) :
    haveI := Algebra.Etale.of_isLocalizationAway (A := A) Δ
    letI := abelianScalarAlgebra R hΔ
    R ⊗[ℤ] arithmeticHabiroRing A ≃ₐ[R] habiroRing R hΔ :=
  haveI := Algebra.Etale.of_isLocalizationAway (A := A) Δ
  haveI := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
  haveI : Algebra.IsEpi ℤ A := IsLocalization.isEpi (.powers Δ) A
  haveI := finite_localizationLocalization K (𝓞 K) Δ (A := A) (R := R)
  letI := abelianScalarAlgebra R hΔ
  letI := arithmeticHabiroRing.scalarAlgebra (isPerfect_abelianLambdaStructure R hΔ)
  (arithmeticHabiroRing.baseChangeEquiv (isPerfect_abelianLambdaStructure R hΔ) A).trans
    (.ofCommutes (.subringCongr (habiroRing_eq_arithmeticHabiroRing R hΔ).symm) fun a ↦ by
      rw [arithmeticHabiroRing.algebraMap_scalarAlgebra, algebraMap_abelianScalarAlgebra,
        abelianScalarMap, RingHom.comp_apply, RingHom.coe_coe])

/-- The isomorphism `abelianBaseChangeEquiv` sends `a ⊗ₜ f` to the product of the image of `a` under
the scalar embedding and the family `f`, with coefficients extended to `R`. -/
@[simp]
theorem coe_abelianBaseChangeEquiv_tmul (hΔ : discr K ∣ Δ) (a : R) :
    haveI := Algebra.Etale.of_isLocalizationAway (A := A) Δ
    letI := abelianScalarAlgebra R hΔ
    ∀ f : arithmeticHabiroRing A,
      (abelianBaseChangeEquiv R A hΔ (a ⊗ₜ f) : TaylorProduct R) =
        abelianScalarMap R hΔ a * TaylorProduct.map (algebraMap A R) f := by
  have := Algebra.Etale.of_isLocalizationAway (A := A) Δ
  have := etale_localization_away_of_discr_dvd K (𝓞 K) hΔ (R := R)
  have : Algebra.IsEpi ℤ A := IsLocalization.isEpi (.powers Δ) A
  have := finite_localizationLocalization K (𝓞 K) Δ (A := A) (R := R)
  intro f
  simp [abelianBaseChangeEquiv, abelianScalarMap, RingEquiv.coe_subringCongr_apply]

/-- The component of order `m` of the image of `a ⊗ₜ f` is the component of `f`, with coefficients
extended to `R`, times the constant `φ_m⁻¹ a`. -/
theorem coe_abelianBaseChangeEquiv_tmul_apply (hΔ : discr K ∣ Δ) (a : R) (m : ℕ+) :
    haveI := Algebra.Etale.of_isLocalizationAway (A := A) Δ
    letI := abelianScalarAlgebra R hΔ
    ∀ f : arithmeticHabiroRing A,
      (abelianBaseChangeEquiv R A hΔ (a ⊗ₜ f) : TaylorProduct R) m =
        algebraMap R _ (localizationAut Δ R (artinAut hΔ m)⁻¹ a) *
          TaylorProduct.map (algebraMap A R) f m := fun f ↦ by
  rw [coe_abelianBaseChangeEquiv_tmul, Pi.mul_apply, coe_abelianScalarMap_apply]

end BaseChange

end NumberField
