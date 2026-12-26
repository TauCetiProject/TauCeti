/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Conductor

/-!
# The quadratic character on ray class groups and the narrow class group

Let `E/F` be a quadratic extension of number fields with quadratic idele character
`η_{E/F} = ∏_v η_v`, the product of the norm characters `η_v` of the local algebras
`F_v ⊗[F] E` (`TauCeti.ClassFieldTheory.quadraticIdeleCharacter`). By
`TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.QuadraticCharacter`, `η_v` is trivial on
the positive elements at a real place `v`, and on the units at a finite place unramified in `E`.
This file describes `η_{E/F}` on ray class groups, for any quadratic extension `E/F`. The sign
lemmas for CM extensions, where `η_v` is the sign at every real place, are in that module
(`coe_normCharacter_completion_eq_sign_of_isTotallyComplex`).

**The narrow class group.** Hence, when no finite prime of `F` ramifies in `E`, the character
`η_{E/F}` is trivial on the ray subgroup of the narrow modulus `narrowModulus F` (the modulus of
all real places), and factors through the narrow class group `Cl⁺(F)`, the ray class group of
`narrowModulus F`. More generally, for every modulus `𝔪` admissible for `E/F`, the quadratic ray
class character `quadraticRayClassCharacter h : Cl_𝔪 →* {±1}` is the sign of the ray-class Artin
symbol, and composed with the ray class map `C_F → Cl_𝔪` it is the quadratic idele class character
(`quadraticRayClassCharacter_rayClassQuotient`). Its value at the ray class of a prime ideal prime
to `𝔪` is `1` if the prime splits in `E` and `-1` if it is inert
(`quadraticRayClassCharacter_idealClass`). The conductor of the quadratic Hecke character divides
`𝔪` exactly when `𝔪` is admissible (`conductor_quadraticHeckeCharacter_dvd_iff`); for the narrow
modulus this says that `η_{E/F}` factors through `Cl⁺(F)` exactly when no finite prime of `F`
ramifies in `E` (`conductor_quadraticHeckeCharacter_dvd_narrowModulus_iff`).

The quadratic ray class character of `𝔪` is the ray-class Artin isomorphism of the ray class field
of `𝔪` followed by restriction to `E` and the sign of `Gal(E/F)`
(`quadraticRayClassCharacter_eq_quadraticCharacter_restrictNormalHom`). On the narrow class group it
is the character `Cl⁺(F) ≃ Gal(H⁺/F) → Gal(E/F) ≅ {±1}` of the narrow Hilbert class field `H⁺`,
through which the image of the norm map `Cl(E) → Cl⁺(F)` is described in
`TauCeti.NumberTheory.ClassFieldTheory.ClassFields.NarrowNorm`
(`quadraticRayClassCharacter_narrowModulus_eq_quadraticCharacter_restrictNormalHom`).

## Main definitions

* `TauCeti.ClassFieldTheory.quadraticRayClassCharacter`: the sign of the ray-class Artin symbol
  of `E/F` for an admissible modulus.

## Main results

* `TauCeti.ClassFieldTheory.quadraticRayClassCharacter_rayClassQuotient`: the quadratic idele
  class character factors through the ray class group of an admissible modulus.
* `TauCeti.ClassFieldTheory.quadraticRayClassCharacter_idealClass`: its values at primes.
* `TauCeti.ClassFieldTheory.quadraticRayClassCharacter_eq_quadraticCharacter_restrictNormalHom`:
  it is the character of `E` as a subextension of the ray class field.
* `TauCeti.ClassFieldTheory.conductor_quadraticHeckeCharacter_dvd_narrowModulus_iff`: the
  quadratic character factors through the narrow class group exactly when no finite prime
  ramifies.

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Theorem 5.3 and Chapter III, §3.
* F. Andreatta, E. Z. Goren, B. Howard and K. Madapusi Pera, *Faltings heights of abelian
  varieties with complex multiplication*, Lemma 9.5.4.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField
open Algebra.IsQuadraticExtension GlobalNumberFields

variable (F : Type) [Field F] [NumberField F] (E : Type) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

/-! ### The quadratic ray class character -/

section RayClass

variable {F E} [NumberField E] {𝔪 : Modulus F}

/-- **The quadratic ray class character** of a quadratic extension `E/F` of number fields and a
modulus `𝔪` admissible for `E/F`: the ray-class Artin symbol `Cl_𝔪 → Gal(E/F)` followed by the sign
`Gal(E/F) ≅ {±1}`. Composed with the ray class map `C_F → Cl_𝔪` it is the quadratic idele class
character (`quadraticRayClassCharacter_rayClassQuotient`). For `𝔪 = narrowModulus F`, admissible
exactly when no finite prime of `F` ramifies in `E`, it is a character of the narrow class group. -/
def quadraticRayClassCharacter (h : IsAdmissibleModulus F E 𝔪) : RayClassGroup 𝔪 →* ℤˣ :=
  (quadraticCharacter F E).comp (rayClassArtinMap 𝔪 h)

variable (h : IsAdmissibleModulus F E 𝔪)

/-- The quadratic ray class character is the sign of the ray-class Artin symbol. -/
theorem quadraticRayClassCharacter_apply (c : RayClassGroup 𝔪) :
    quadraticRayClassCharacter h c = quadraticCharacter F E (rayClassArtinMap 𝔪 h c) :=
  (rfl)

/-- **The quadratic idele class character factors through the ray class group** of an admissible
modulus: the quadratic ray class character of the ray class of `c ∈ C_F` is the quadratic idele
class character of `c`. -/
@[simp]
theorem quadraticRayClassCharacter_rayClassQuotient (c : IdeleClassGroup (𝓞 F) F) :
    quadraticRayClassCharacter h (rayClassQuotient 𝔪 c) = quadraticIdeleClassCharacter F E c := by
  rw [quadraticRayClassCharacter_apply, rayClassArtinMap_rayClassQuotient,
    quadraticIdeleClassCharacter_apply]

/-- **The quadratic idele class character factors through the ray class group** of an admissible
modulus, as homomorphisms. -/
theorem quadraticRayClassCharacter_comp_rayClassQuotient :
    (quadraticRayClassCharacter h).comp (rayClassQuotient 𝔪) =
      (quadraticIdeleClassCharacter F E : IdeleClassGroup (𝓞 F) F →* ℤˣ) :=
  MonoidHom.ext (quadraticRayClassCharacter_rayClassQuotient h)

/-- The quadratic ray class character takes both signs. -/
theorem quadraticRayClassCharacter_surjective :
    Function.Surjective (quadraticRayClassCharacter h) :=
  (quadraticCharacter_bijective F E).surjective.comp (rayClassArtinMap_surjective h)

/-- **The kernel of the quadratic ray class character** is the image in the ray class group of the
idele-class norm group `N_{E/F}(C_E)`. -/
theorem ker_quadraticRayClassCharacter :
    (quadraticRayClassCharacter h).ker =
      (ideleClassNormMap F E : IdeleClassGroup (𝓞 E) E →* IdeleClassGroup (𝓞 F) F).range.map
        (rayClassQuotient 𝔪) := by
  rw [quadraticRayClassCharacter,
    MonoidHom.ker_comp_of_injective _ _ (quadraticCharacter_injective F E), ker_rayClassArtinMap]

/-- **The quadratic ray class character at a prime**: at the ray class of a prime ideal `𝔭` of `F`
prime to `𝔪`, the quadratic ray class character is `1` if `𝔭` splits in `E`, that is, has two
primes above it, and `-1` otherwise, when `𝔭` is inert (it is unramified, being prime to `𝔪`). -/
theorem quadraticRayClassCharacter_idealClass (I : integralIdealsPrimeTo 𝔪)
    [(I : Ideal (𝓞 F)).IsMaximal] :
    quadraticRayClassCharacter h (idealClass 𝔪 I) =
      if ((I : Ideal (𝓞 F)).primesOver (𝓞 E)).ncard = 2 then 1 else -1 := by
  have he := ncard_primesOver_eq_finrank_iff_rayClassArtinMap_idealClass_eq_one h I
  rw [finrank_eq_two F E] at he
  rw [quadraticRayClassCharacter_apply]
  split_ifs with hs
  · exact (quadraticCharacter_eq_one_iff F E).mpr (he.mp hs)
  · exact (quadraticCharacter_eq_neg_one_iff F E).mpr (he.not.mp hs)

/-- **The quadratic Hecke character is the Hecke character of the quadratic ray class
character**, read in `ℂˣ`, for every modulus admissible for `E/F`. -/
theorem quadraticHeckeCharacter_eq_ofRayClassCharacter :
    quadraticHeckeCharacter F E = HeckeCharacter.ofRayClassCharacter 𝔪
      ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp (quadraticRayClassCharacter h)) :=
  ContinuousMonoidHom.ext fun c ↦ by
    rw [quadraticHeckeCharacter_apply, HeckeCharacter.ofRayClassCharacter_apply,
      MonoidHom.comp_apply, quadraticRayClassCharacter_rayClassQuotient]

end RayClass

variable {F E} [NumberField E] in
/-- **The conductor of the quadratic Hecke character divides exactly the admissible moduli**: the
quadratic Hecke character of `E/F` is the pullback of a ray class character of `𝔪` exactly when
`𝔪` is admissible for `E/F`. -/
theorem conductor_quadraticHeckeCharacter_dvd_iff {𝔪 : Modulus F} :
    (quadraticHeckeCharacter F E).conductor (isFiniteOrder_quadraticHeckeCharacter F E) ∣ 𝔪 ↔
      IsAdmissibleModulus F E 𝔪 := by
  rw [HeckeCharacter.conductor_dvd_iff, HeckeCharacter.mem_range_ofRayClassCharacter_iff,
    ker_quadraticHeckeCharacter, isAdmissibleModulus_iff]

/-- **The quadratic character factors through the narrow class group exactly when no finite
prime ramifies**: the conductor of the quadratic Hecke character of `E/F` divides the narrow
modulus of `F` exactly when `E/F` is unramified at every finite prime. -/
theorem conductor_quadraticHeckeCharacter_dvd_narrowModulus_iff :
    (quadraticHeckeCharacter F E).conductor (isFiniteOrder_quadraticHeckeCharacter F E) ∣
        narrowModulus F ↔
      ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := by
  have := NumberField.of_module_finite F E
  rw [conductor_quadraticHeckeCharacter_dvd_iff, isAdmissibleModulus_narrowModulus_iff]

section ClassField

variable {F E} [NumberField E]

/-- **The quadratic ray class character is the character of the ray class field.** If `𝔪` is
admissible for `E/F`, so that `E` embeds in the ray class field of `𝔪` by `j`, the quadratic ray
class character of `𝔪` is the ray-class Artin isomorphism `Cl_𝔪 ≃ Gal(rayClassField 𝔪 / F)`
followed by restriction to `E` and the sign of `Gal(E/F)`. -/
theorem quadraticRayClassCharacter_eq_quadraticCharacter_restrictNormalHom {𝔪 : Modulus F}
    (h : IsAdmissibleModulus F E 𝔪) (j : E →ₐ[F] rayClassField 𝔪) (c : RayClassGroup 𝔪) :
    quadraticRayClassCharacter h c =
      quadraticCharacter F E (j.restrictNormalHom (rayClassArtinEquiv 𝔪 c)) := by
  rw [j.restrictNormalHom_rayClassArtinEquiv h, quadraticRayClassCharacter_apply]

/-- **On the narrow class group, the quadratic ray class character is the character of the narrow
Hilbert class field.** If `E/F` is unramified at every finite prime, so that `E` embeds in the
narrow Hilbert class field `H⁺` of `F` by `j`, the quadratic ray class character of the narrow
modulus is the narrow Artin isomorphism `Cl⁺(F) ≃ Gal(H⁺/F)` followed by restriction to `E` and the
sign of `Gal(E/F)`. -/
theorem quadraticRayClassCharacter_narrowModulus_eq_quadraticCharacter_restrictNormalHom
    (h : IsAdmissibleModulus F E (narrowModulus F)) (j : E →ₐ[F] narrowHilbertClassField F)
    (c : RayClassGroup (narrowModulus F)) :
    quadraticRayClassCharacter h c = quadraticCharacter F E
      (j.restrictNormalHom (narrowHilbertClassArtinEquiv F (narrowEquivNarrowClassGroup c))) := by
  rw [narrowHilbertClassArtinEquiv_narrowEquivNarrowClassGroup]
  exact quadraticRayClassCharacter_eq_quadraticCharacter_restrictNormalHom h j c

/-- The quadratic character of the restricted narrow Artin symbol takes value one at
split primes and minus one at inert primes. -/
theorem _root_.AlgHom.quadraticCharacter_restrictNormalHom_narrowHilbertClassArtinEquiv_idealClass
    (j : E →ₐ[F] narrowHilbertClassField F)
    (I : integralIdealsPrimeTo (narrowModulus F)) [(I : Ideal (𝓞 F)).IsMaximal] :
    quadraticCharacter F E (j.restrictNormalHom
      (narrowHilbertClassArtinEquiv F (narrowEquivNarrowClassGroup (idealClass _ I)))) =
      if ((I : Ideal (𝓞 F)).primesOver (𝓞 E)).ncard = 2 then 1 else -1 := by
  have h : IsAdmissibleModulus F E (narrowModulus F) :=
    (isAdmissibleModulus_iff_le_rayClassField _ ((narrowHilbertClassField F).val.comp j)).mpr
      (fun _ ⟨x, hx⟩ ↦ hx ▸ (j x).property)
  rw [← quadraticRayClassCharacter_narrowModulus_eq_quadraticCharacter_restrictNormalHom h j,
    quadraticRayClassCharacter_idealClass]

end ClassField

end TauCeti.ClassFieldTheory
