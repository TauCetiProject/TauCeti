/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.QuadraticCharacter
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Conductor

/-!
# The quadratic character of a CM extension and the narrow class group

Let `E/F` be a quadratic extension of number fields with quadratic idele character
`η_{E/F} = ∏_v η_v`, the product of the norm characters `η_v` of the local algebras
`F_v ⊗[F] E` (`TauCeti.ClassFieldTheory.quadraticIdeleCharacter`).

**Real places.** At a real place `v` of `F` the local character `η_v` is trivial on the positive
elements of `F_v ≅ ℝ` (`normCharacter_completion_eq_one_of_pos`). If `v` ramifies in `E`, that is,
a place of `E` above `v` is complex, then `η_v` is `-1` on the negative elements
(`normCharacter_completion_eq_neg_one_of_neg`), so `η_v` is the sign
(`coe_normCharacter_completion_eq_sign`). In particular, when `E` is totally imaginary, `η_v` is
the sign at every real place of `F` (`coe_normCharacter_completion_eq_sign_of_isTotallyComplex`).

**Finite places.** At a finite place `v` unramified in `E` the local character `η_v` is trivial on
the units of `F_v` (`normCharacter_adicCompletion_eq_one_of_normalizedValuation_eq_one`).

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

On the narrow class group, the quadratic ray class character is the character
`Cl⁺(F) ≃ Gal(H⁺/F) → Gal(E/F) ≅ {±1}` of the narrow Hilbert class field `H⁺`, through which the
image of the norm map `Cl(E) → Cl⁺(F)` is described in
`TauCeti.NumberTheory.ClassFieldTheory.ClassFields.NarrowNorm`
(`quadraticRayClassCharacter_narrowModulus_eq_quadraticCharacter_restrictNormalHom`).

## Main definitions

* `TauCeti.ClassFieldTheory.quadraticRayClassCharacter`: the sign of the ray-class Artin symbol
  of `E/F` for an admissible modulus.

## Main results

* `TauCeti.ClassFieldTheory.coe_normCharacter_completion_eq_sign_of_isTotallyComplex`: for `E`
  totally imaginary, `η_v` is the sign at every real place `v` of `F`.
* `TauCeti.ClassFieldTheory.normCharacter_adicCompletion_eq_one_of_normalizedValuation_eq_one`:
  `η_v` is trivial on the units at a finite place unramified in `E`.
* `TauCeti.ClassFieldTheory.quadraticRayClassCharacter_rayClassQuotient`: the quadratic idele
  class character factors through the ray class group of an admissible modulus.
* `TauCeti.ClassFieldTheory.quadraticRayClassCharacter_idealClass`: its values at primes.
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

open IsDedekindDomain _root_.NumberField _root_.NumberField.InfinitePlace
open Algebra.IsQuadraticExtension GlobalNumberFields
open scoped TensorProduct

variable (F : Type) [Field F] [NumberField F] (E : Type) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

/-! ### The local characters at the real places -/

section Real

variable {F} {v : InfinitePlace F}

/-- **The local character at a real place is trivial on the positive elements.** At a real place
`v` of `F`, the norm character of `F_v ⊗[F] E` takes the value `1` at every element of `F_v ≅ ℝ`
that is positive. -/
theorem normCharacter_completion_eq_one_of_pos (hv : v.IsReal) {x : v.Completionˣ}
    (hx : 0 < Completion.extensionEmbeddingOfIsReal hv (x : v.Completion)) :
    normCharacter v.Completion (v.Completion ⊗[F] E) x = 1 := by
  have := NumberField.of_module_finite F E
  rw [normCharacter_completion_eq_comp_infiniteLocalArtinAt, MonoidHom.comp_apply,
    infiniteLocalArtinAt_eq_one_of_pos hv hx, map_one]

variable {E} in
/-- **The local character at a ramified real place is `-1` on the negative elements.** If a place
`w` of `E` above the real place `v` of `F` is complex, then the norm character of `F_v ⊗[F] E`
takes the value `-1` at every element of `F_v ≅ ℝ` that is negative: its local Artin symbol is the
complex conjugation at `w`, the nontrivial automorphism of `E/F`. -/
theorem normCharacter_completion_eq_neg_one_of_neg (w : InfinitePlace E) [w.LiesOver v]
    (hw : w.IsRamified F) {x : v.Completionˣ}
    (hx : Completion.extensionEmbeddingOfIsReal (hw.liesOver_isReal_under w v)
      (x : v.Completion) < 0) :
    normCharacter v.Completion (v.Completion ⊗[F] E) x = -1 := by
  have := NumberField.of_module_finite F E
  rw [normCharacter_completion_eq_comp_infiniteLocalArtinAt, MonoidHom.comp_apply,
    infiniteLocalArtinAt_eq_complexConjugationAt v w hw hx, Group.Abelianization.lift_apply_of,
    quadraticCharacter_eq_neg_one_iff]
  exact NumberField.complexConjugationAt_ne_one F w hw

variable {E} in
/-- **The local character at a ramified real place is the sign.** If a place `w` of `E` above the
real place `v` of `F` is complex, then the norm character of `F_v ⊗[F] E`, read in `ℤ`, is the sign
of its argument in `F_v ≅ ℝ`. -/
theorem coe_normCharacter_completion_eq_sign (w : InfinitePlace E) [w.LiesOver v]
    (hw : w.IsRamified F) (x : v.Completionˣ) :
    (normCharacter v.Completion (v.Completion ⊗[F] E) x : ℤ) =
      SignType.sign (Completion.extensionEmbeddingOfIsReal (hw.liesOver_isReal_under w v)
        (x : v.Completion)) := by
  rcases ((map_ne_zero (Completion.extensionEmbeddingOfIsReal
      (hw.liesOver_isReal_under w v))).2 x.ne_zero).lt_or_gt with hneg | hpos
  · rw [normCharacter_completion_eq_neg_one_of_neg w hw hneg, sign_neg hneg]
    rfl
  · rw [normCharacter_completion_eq_one_of_pos E _ hpos, sign_pos hpos]
    rfl

/-- **For a totally imaginary `E`, the local character at every real place is the sign.** If `E`
is totally imaginary, then at every real place `v` of `F` the norm character of `F_v ⊗[F] E`, read
in `ℤ`, is the sign of its argument in `F_v ≅ ℝ`. This holds in particular for a CM extension of a
totally real field. -/
theorem coe_normCharacter_completion_eq_sign_of_isTotallyComplex [IsTotallyComplex E]
    (hv : v.IsReal) (x : v.Completionˣ) :
    (normCharacter v.Completion (v.Completion ⊗[F] E) x : ℤ) =
      SignType.sign (Completion.extensionEmbeddingOfIsReal hv (x : v.Completion)) := by
  obtain ⟨w, rfl⟩ := comap_surjective (K := E) v
  exact coe_normCharacter_completion_eq_sign w
    (isRamified_iff.mpr ⟨IsTotallyComplex.isComplex w, hv⟩) x

end Real

/-! ### The local characters at the unramified finite places -/

/-- **The local character at an unramified finite place is trivial on the units.** If a finite
place `v` of `F` is unramified at a prime `w` of `E` above it, then the norm character of
`F_v ⊗[F] E` takes the value `1` at every unit of the valuation ring of `F_v`. -/
theorem normCharacter_adicCompletion_eq_one_of_normalizedValuation_eq_one
    {v : HeightOneSpectrum (𝓞 F)} (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver v.asIdeal]
    [Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal] {u : (v.adicCompletion F)ˣ}
    (hu : normalizedValuation (v.adicCompletion F) u = 1) :
    normCharacter (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) u = 1 := by
  have := NumberField.of_module_finite F E
  rw [normCharacter_adicCompletion_eq_comp_localArtinAt, MonoidHom.comp_apply,
    localArtinAt_eq_one_of_normalizedValuation_eq_one v w hu, map_one]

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

variable {F E} [NumberField E] in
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
  rw [narrowHilbertClassArtinEquiv_narrowEquivNarrowClassGroup, rayClassArtinEquiv_apply,
    algHom_restrictNormalHom_rayClassArtinMap (Modulus.dvd_refl _) h
      (isAdmissibleModulus_rayClassField _) j, classMap_refl, MonoidHom.id_apply,
    quadraticRayClassCharacter_apply]

end TauCeti.ClassFieldTheory
