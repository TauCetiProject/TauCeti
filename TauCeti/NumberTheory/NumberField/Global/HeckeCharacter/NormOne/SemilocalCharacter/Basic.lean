/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition

/-!
# The semilocal character of a character of the norm-one ideles

Let `E` be a CM field, `ν` a continuous character of the norm-one ideles of `E` over its maximal
real subfield, with values in the circle, and `S` a finite set of finite places of `E`. The
**semilocal character** of `ν` at `S`
(`TauCeti.GlobalNumberFields.HeckeCharacter.semilocalCharacter`) is the multiplicative character

  `χ(t) = ν(t / conj t)`

of `E_S = ∏_{v ∈ S} E_v` on its invertible elements, where `t` is read as the idele with components
`t_v` at the places of `S` and `1` elsewhere
(`IsDedekindDomain.FiniteAdeleRing.extendByOneUnits`), and `χ(t) = 0` on the elements that are not
invertible. For a split tame character `ν` ramified at `S` (`TauCeti.CMType.IsSplitTame`) it is the
local character `χ_𝔠` of the theta integrals with finite data at `S`.

Its **integral character**
(`TauCeti.GlobalNumberFields.HeckeCharacter.semilocalIntegerCharacter`) is the multiplicative
character of the integers `𝒪_S = ∏_{v ∈ S} 𝒪_v` that is `χ` on the units of `𝒪_S` and `0` on the
other elements of `𝒪_S`.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.semilocalCharacter`: the character `χ` of `E_S`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.semilocalIntegerCharacter`: the character of `𝒪_S`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.semilocalCharacter_apply_units`:
  `χ(t) = ν(t / conj t)` on units.
* `TauCeti.GlobalNumberFields.HeckeCharacter.semilocalCharacter_apply_of_not_isUnit`: `χ` vanishes
  on non-units.
* `TauCeti.GlobalNumberFields.HeckeCharacter.norm_semilocalCharacter_apply_units`: `χ` has modulus
  one on units.
* `TauCeti.GlobalNumberFields.HeckeCharacter.semilocalCharacter_inv`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.semilocalCharacter_mul`: the semilocal character of
  `ν⁻¹` is the inverse of that of `ν`, and that of `ν ν'` is the product.
* `HeckeCharacter.semilocalIntegerCharacter_eq_semilocalCharacter_of_val_eq`: at the restriction
  to `S` of an integral unit, the integral character is the semilocal character.

## References

Adapted from `New.Exchange.localChar` and `New.Exchange.SplitTameChar.semilocalChar` in
`src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
at `bc0e48a9c6` (Apache 2.0), which descends from lsernau/grh-lean. There the character is read
through the base change `x ↦ ν(x / conj x)` of `ν` to a Hecke character of `E`, as the product
over `S` of its local components, and is attached to the bundled split tame character; here it is
defined for any character `ν` and any finite set `S`, through a single idele supported on `S`.
The integral character is adapted from `New.Exchange.SplitTameChar.localChar_apply_of_isUnit` in
the same file, where the local character is evaluated on the integral elements of `E_S` directly;
here it is a character of the subring `𝒪_S`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite)
  (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle)

/-- The **semilocal character** of a character `ν` of the norm-one ideles at a finite set `S` of
finite places: the multiplicative character `χ(t) = ν(t / conj t)` of `∏_{v ∈ S} E_v` on units,
`t` read as the idele with components `t_v` at the places of `S` and `1` elsewhere, and `0` on
non-units. -/
def semilocalCharacter : MulChar (∀ v : S, v.val.adicCompletion E) ℂ :=
  MulChar.ofUnitHom <| Circle.toUnits.comp <| ν.toMonoidHom.comp <|
    (ideleDivConj (E := E)).toMonoidHom.comp <|
      (IdeleGroup.ofFiniteIdele (𝓞 E) E).comp (extendByOneUnits hS)

/-- On a unit `t` of `∏_{v ∈ S} E_v`, the semilocal character is `ν(t / conj t)`, for `t` read as
the idele with components `t_v` at the places of `S` and `1` elsewhere. -/
theorem semilocalCharacter_apply_units (t : (∀ v : S, v.val.adicCompletion E)ˣ) :
    semilocalCharacter hS ν t =
      ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E (extendByOneUnits hS t))) := by
  simp [semilocalCharacter]

/-- The semilocal character vanishes on the elements of `∏_{v ∈ S} E_v` that are not
invertible. -/
theorem semilocalCharacter_apply_of_not_isUnit {t : ∀ v : S, v.val.adicCompletion E}
    (ht : ¬IsUnit t) : semilocalCharacter hS ν t = 0 :=
  MulChar.map_nonunit _ ht

/-- The semilocal character has modulus one on the units of `∏_{v ∈ S} E_v`. -/
@[simp]
theorem norm_semilocalCharacter_apply_units (t : (∀ v : S, v.val.adicCompletion E)ˣ) :
    ‖semilocalCharacter hS ν t‖ = 1 := by
  rw [semilocalCharacter_apply_units, Circle.norm_coe]

/-- The semilocal character of `ν⁻¹` is the inverse of the semilocal character of `ν`. -/
theorem semilocalCharacter_inv : semilocalCharacter hS ν⁻¹ = (semilocalCharacter hS ν)⁻¹ := by
  ext t
  rw [MulChar.inv_apply_eq_inv', semilocalCharacter_apply_units, semilocalCharacter_apply_units]
  simp

/-- The semilocal character of a product of characters is the product of their semilocal
characters. -/
theorem semilocalCharacter_mul (ν' : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) :
    semilocalCharacter hS (ν * ν') = semilocalCharacter hS ν * semilocalCharacter hS ν' := by
  ext t
  rw [MulChar.coeToFun_mul, Pi.mul_apply, semilocalCharacter_apply_units,
    semilocalCharacter_apply_units, semilocalCharacter_apply_units]
  simp

/-- The **integral character** of the semilocal character at `S`: the multiplicative character of
the integers `∏_{v ∈ S} 𝒪_v` that is `t ↦ ν(t / conj t)` on their units and `0` on their other
elements. -/
def semilocalIntegerCharacter : MulChar (piIntegers E S) ℂ :=
  (semilocalCharacter hS ν).domRestrict (piIntegers E S)

/-- The integral character is the restriction of the semilocal character to
`∏_{v ∈ S} 𝒪_v`. -/
theorem semilocalIntegerCharacter_def :
    semilocalIntegerCharacter hS ν = (semilocalCharacter hS ν).domRestrict (piIntegers E S) :=
  (rfl)

/-- On a unit of `∏_{v ∈ S} 𝒪_v`, the integral character is the semilocal character. -/
theorem semilocalIntegerCharacter_apply_units (t : (piIntegers E S)ˣ) :
    semilocalIntegerCharacter hS ν t = semilocalCharacter hS ν (t : piIntegers E S).val := by
  simp [semilocalIntegerCharacter_def, MulChar.domRestrict_apply]

/-- **The integral character at a restricted unit.** If `x ∈ ∏_{v ∈ S} 𝒪_v` is the restriction
`ζ_S` of an integral unit `ζ` of `𝔸_f`, then the integral character at `x` is the semilocal
character at `ζ_S`. -/
theorem semilocalIntegerCharacter_eq_semilocalCharacter_of_val_eq {ζ : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (hζ : ζ ∈ integralUnits (𝓞 E) E) {x : piIntegers E S}
    (hx : (x : ∀ v : S, v.val.adicCompletion E) = restrictAt E S (ζ : FiniteAdeleRing (𝓞 E) E)) :
    semilocalIntegerCharacter hS ν x =
      semilocalCharacter hS ν (restrictAt E S (ζ : FiniteAdeleRing (𝓞 E) E)) := by
  have hmem : restrictAt E S ((ζ⁻¹ : (FiniteAdeleRing (𝓞 E) E)ˣ) : FiniteAdeleRing (𝓞 E) E) ∈
      piIntegers E S := mem_piIntegers.2 fun v ↦ by
    rw [restrictAt_apply]
    exact mem_integralAdeles.1 (mem_integralUnits_iff_val_mem_and_inv_mem.1 hζ).2 v.val
  have hu : IsUnit x := IsUnit.of_mul_eq_one (b := ⟨_, hmem⟩) (Subtype.ext (by
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one, hx]
    rw [← map_mul, Units.mul_inv, map_one]))
  rw [← hu.unit_spec, semilocalIntegerCharacter_apply_units, hu.unit_spec, hx]

end TauCeti.GlobalNumberFields.HeckeCharacter
