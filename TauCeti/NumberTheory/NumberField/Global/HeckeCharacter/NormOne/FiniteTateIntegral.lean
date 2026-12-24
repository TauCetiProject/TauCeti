/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.PartialLValue
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteTateIntegral
public import TauCeti.NumberTheory.ThetaLift.StandardData.Frame
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers

/-!
# Tate's integral of the line factor at the finite places

Let `E` be a CM field, `ν` a circle-valued character of the norm-one ideles of `E` that is trivial
on the principal ones, and `S` a finite set of finite places of `E` containing no place together
with its conjugate. Write `conj S` for the set of conjugate places, `χ = χ_S` for the semilocal
character `t ↦ ν(t / conj t)` of `E_S = ∏_{v ∈ S} E_v`
(`TauCeti.GlobalNumberFields.HeckeCharacter.semilocalCharacter`), and `ν_E : y ↦ ν(y / conj y)`
for the base change of `ν` to a Hecke character of `E`. The **line factor**
(`TauCeti.GlobalNumberFields.HeckeCharacter.lineFiniteFactor`) at a finite idele `a` is

  `λ_fin(a) = χ((conj a)_S) / χ(a_S)`

if `a` is integral outside `S ∪ conj S` and its components at the places of `S ∪ conj S` are
units of the local integers (that is, `a_S` and `(conj a)_S` are units of `∏_{v ∈ S} 𝒪_v`), and
`0` otherwise.

If `ν_E` is unramified at every finite place outside `S ∪ conj S`, then on everywhere-integral
finite ideles `λ_fin` is the inverse of the finite part of `ν_E`. This holds when `ν` has a weight
and a tame part on `S` (`TauCeti.CMType.HasWeightTamePart.conductorExponent_ofNormOneHom_eq_zero`).
Tate's computation at the finite places
(`TauCeti.integral_mul_distribHaarChar_cpow_eq_primeEulerProduct_mul`) then gives, for every
measure `ρ` on the finite ideles that is left invariant and finite on compact sets (for instance a
Haar measure) and every `s` with `Re s > 1`,

  `∫ λ_fin(a) ν_E(a) |a|^s dρ(a) = L^S(s, ν) · ρ(Ô^×)`,

where `L^S(s, ν)` is the Euler product of `ν_E` with the factors at `S ∪ conj S` removed
(`TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialEulerProduct`), and the integrand is
integrable.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.lineFiniteFactor`: the line factor `λ_fin`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.lineFiniteFactor_ne_zero_iff`: `λ_fin(a) ≠ 0` exactly
  when `a` is integral outside `S ∪ conj S` with unit components at the places of `S ∪ conj S`
  (`IsDedekindDomain.FiniteAdeleRing.IsIntegralWithUnitsOn`).
* `TauCeti.GlobalNumberFields.HeckeCharacter.lineFiniteFactor_mul_apply_ideleDivConj_eq_one`:
  `λ_fin(u) ν(u / conj u) = 1` on the everywhere-integral finite ideles, if `ν` is trivial at
  `x / conj x` for the everywhere-integral `x` with components `1` at `S ∪ conj S`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.lineFiniteFactor_eq_of_apply_eq`: `λ_fin` depends
  only on the components at `S ∪ conj S` and on integrality outside `S ∪ conj S`.
* `integrable_and_integral_lineFiniteFactor_mul_finitePart_mul_distribHaarChar_cpow` (in
  `TauCeti.GlobalNumberFields.HeckeCharacter`): Tate's integral of the line factor converges and
  equals `L^S(s, ν) · ρ(Ô^×)`; for real `s > 1` the Euler product is the partial L-value
  `normOnePartialLValue`
  (`TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialLValue_of_one_lt`).

## References

Adapted from `New.Exchange.lineFinFactor`, `New.Exchange.finTateIntegrand` and
`New.Exchange.integral_finTateIntegrand` (with the auxiliary
`New.Exchange.lineFinFactor_mul_finPart`, `New.Exchange.valuation_of_lineFinFactor_ne_zero` and
`New.Exchange.lineFinFactor_congr`) in
`src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis) at `bc0e48a9c6` (Apache 2.0), which
descends from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean). There the factor carries a shift by an
element of `E_S`, the character is a bundled split tame character, and the integral is stated for
real exponents and Haar measures; here there is no shift, `ν_E` is only assumed to be unramified
outside `S ∪ conj S`, and the exponent is complex.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
  NumberField NumberField.IsCMField MeasureTheory

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {S : Finset (HeightOneSpectrum (𝓞 E))} (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle)

open scoped Classical in
variable (S) in
/-- The **line factor** `λ_fin(a) = χ((conj a)_S) / χ(a_S)` at a finite idele `a`, where `χ` is the
semilocal character `t ↦ ν(t / conj t)` of `∏_{v ∈ S} E_v`: its value when `a` is integral outside
`S ∪ conj S` and its components at the places of `S ∪ conj S` are units of the local integers
(that is, `a_S` and `(conj a)_S` are units of `∏_{v ∈ S} 𝒪_v`), and `0` otherwise. -/
def lineFiniteFactor (a : (FiniteAdeleRing (𝓞 E) E)ˣ) : ℂ :=
  if IsIntegralWithUnitsOn (conjClosure S) a then
    semilocalCharacter S.finite_toSet ν
        (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star (a : FiniteAdeleRing (𝓞 E) E))) /
      semilocalCharacter S.finite_toSet ν
        (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (a : FiniteAdeleRing (𝓞 E) E))
  else 0

variable {ν}

/-- The value of the line factor at a finite idele that is integral outside `S ∪ conj S` with unit
components at the places of `S ∪ conj S`. -/
theorem lineFiniteFactor_of_isIntegralWithUnitsOn {a : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (ha : IsIntegralWithUnitsOn (conjClosure S) a) :
    lineFiniteFactor S ν a =
      semilocalCharacter S.finite_toSet ν
          (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star (a : FiniteAdeleRing (𝓞 E) E))) /
        semilocalCharacter S.finite_toSet ν
          (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (a : FiniteAdeleRing (𝓞 E) E)) := by
  rw [lineFiniteFactor, ite_eq_left ha]

/-- The line factor vanishes at a finite idele that is not integral outside `S ∪ conj S` or has a
non-unit component at some place of `S ∪ conj S`. -/
theorem lineFiniteFactor_of_not_isIntegralWithUnitsOn
    {a : (FiniteAdeleRing (𝓞 E) E)ˣ} (ha : ¬IsIntegralWithUnitsOn (conjClosure S) a) :
    lineFiniteFactor S ν a = 0 := by
  rw [lineFiniteFactor, ite_eq_right ha]

/-- **The support of the line factor.** The line factor is nonzero exactly at the finite ideles
that are integral outside `S ∪ conj S` with unit components at the places of `S ∪ conj S`. -/
@[simp]
theorem lineFiniteFactor_ne_zero_iff {a : (FiniteAdeleRing (𝓞 E) E)ˣ} :
    lineFiniteFactor S ν a ≠ 0 ↔ IsIntegralWithUnitsOn (conjClosure S) a := by
  refine ⟨fun ha ↦ by_contra fun h ↦
    ha (lineFiniteFactor_of_not_isIntegralWithUnitsOn h), fun ha ↦ ?_⟩
  rw [lineFiniteFactor_of_isIntegralWithUnitsOn ha]
  exact div_ne_zero (MulChar.apply_ne_zero_iff.2 ((star a).isUnit.map _))
    (MulChar.apply_ne_zero_iff.2 (a.isUnit.map _))

/-- **The line factor inverts the base change on integral ideles.** Let `S` contain no place
together with its conjugate, and let `ν` be trivial at `x / conj x` for every everywhere-integral
finite idele `x` with components `1` at the places of `S ∪ conj S`. Then on every
everywhere-integral finite idele `u` the line factor is the inverse of `ν(u / conj u)`. -/
theorem lineFiniteFactor_mul_apply_ideleDivConj_eq_one (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (hν : ∀ x ∈ integralUnits (𝓞 E) E, (∀ v ∈ conjClosure S, unitsProj E v x = 1) →
      ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E x)) = 1)
    {u : (FiniteAdeleRing (𝓞 E) E)ˣ} (hu : u ∈ integralUnits (𝓞 E) E) :
    lineFiniteFactor S ν u * (ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E u)) : ℂ) = 1 := by
  have hSf : (S : Set (HeightOneSpectrum (𝓞 E))).Finite := S.finite_toSet
  -- `a y` has the components of `y` at the places of `S` and `1` elsewhere
  let a (y : (FiniteAdeleRing (𝓞 E) E)ˣ) : (FiniteAdeleRing (𝓞 E) E)ˣ :=
    extendByOneUnits hSf (Units.map (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) :
      FiniteAdeleRing (𝓞 E) E →* ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))),
        v.val.adicCompletion E) y)
  have ha (y) (hy : y ∈ integralUnits (𝓞 E) E) : a y ∈ integralUnits (𝓞 E) E :=
    extendByOneUnits_mem_integralUnits hSf fun v ↦ by
      rw [Units.coe_map, MonoidHom.coe_ofClass, restrictAt_apply]
      exact mem_integralUnits_iff.1 hy v
  -- `χ(y_S) = ν(a y / conj (a y))`
  have hχ (y : (FiniteAdeleRing (𝓞 E) E)ˣ) :
      semilocalCharacter hSf ν (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) y) =
        ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E (a y))) := by
    rw [← semilocalCharacter_apply_units, Units.coe_map, MonoidHom.coe_ofClass]
  -- `y · (a y)⁻¹ · (conj a (conj y))⁻¹` has components `1` at the places of `S`
  have h₁ (y) (v) (hv : v ∈ S) : unitsProj E v (y * (a y)⁻¹ * (star (a (star y)))⁻¹) = 1 := by
    have hy : unitsProj E v (a y) = unitsProj E v y := Units.ext <| by
      rw [unitsProj_extendByOneUnits_of_mem hSf _ (Finset.mem_coe.2 hv), Units.coe_map,
        Units.coe_map, coe_unitsProj_apply, MonoidHom.coe_ofClass, Pi.evalMonoidHom_apply,
        restrictAt_apply]
    have hsy : unitsProj E v (star (a (star y))) = 1 :=
      unitsProj_star_eq_one_iff.2 (unitsProj_extendByOneUnits_of_notMem hSf _
        (Finset.mem_coe.not.2 (hS v hv)))
    simp [hy, hsy]
  -- `u = x · a u · conj a (conj u)`, where `x` has components `1` at the places of `S ∪ conj S`
  set x := u * (a u)⁻¹ * (star (a (star u)))⁻¹ with hx_def
  have hxS : ∀ v ∈ conjClosure S, unitsProj E v x = 1 := by
    rintro v (hv | hv)
    · exact h₁ u v hv
    · have hstar : star x = star u * (a (star u))⁻¹ * (star (a (star (star u))))⁻¹ := by
        simp only [hx_def, star_mul', star_inv, star_star]
        exact mul_right_comm _ _ _
      have h := h₁ (star u) _ hv
      rwa [← hstar, unitsProj_star_eq_one_iff, conjPlace_conjPlace] at h
  have hxν : ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E x)) = 1 :=
    hν x (mul_mem (mul_mem hu (inv_mem (ha u hu)))
      (inv_mem (star_mem_integralUnits_iff.2 (ha _ (star_mem_integralUnits_iff.2 hu))))) hxS
  have hu_eq : u = x * a u * star (a (star u)) := by
    rw [hx_def, mul_right_comm _ _ (a u), inv_mul_cancel_right, inv_mul_cancel_right]
  have hνu : ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E u)) =
      ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E (a u))) *
        (ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E (a (star u)))))⁻¹ := by
    conv_lhs => rw [hu_eq]
    simp only [map_mul, ofFiniteIdele_star, IdeleGroup.ideleDivConj_complexConj_smul, map_inv, hxν,
      one_mul]
  rw [lineFiniteFactor_of_isIntegralWithUnitsOn (isIntegralWithUnitsOn_of_mem_integralUnits hu),
    ← Units.coe_star, hχ, hχ, hνu, Circle.coe_mul, Circle.coe_inv, ← mul_assoc,
    div_mul_cancel₀ _ (Circle.coe_ne_zero _), mul_inv_cancel₀ (Circle.coe_ne_zero _)]

/-- The line factor depends only on the components at the places of `S ∪ conj S` and on
integrality at the places outside `S ∪ conj S`. -/
theorem lineFiniteFactor_eq_of_apply_eq {a b : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (hint : (a : FiniteAdeleRing (𝓞 E) E) ∈ sIntegralAdeles (𝓞 E) E (conjClosure S) ↔
      (b : FiniteAdeleRing (𝓞 E) E) ∈ sIntegralAdeles (𝓞 E) E (conjClosure S))
    (h : ∀ v ∈ conjClosure S,
      (a : FiniteAdeleRing (𝓞 E) E) v = (b : FiniteAdeleRing (𝓞 E) E) v) :
    lineFiniteFactor S ν a = lineFiniteFactor S ν b := by
  have hab : IsIntegralWithUnitsOn (conjClosure S) a ↔ IsIntegralWithUnitsOn (conjClosure S) b := by
    simp only [isIntegralWithUnitsOn_iff]
    exact and_congr hint (forall₂_congr fun v hv ↦ by rw [h v hv])
  have hr : restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (a : FiniteAdeleRing (𝓞 E) E) =
      restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (b : FiniteAdeleRing (𝓞 E) E) :=
    funext fun v ↦ by simp only [restrictAt_apply, h v (Or.inl v.property)]
  -- the component of `conj a` at `v ∈ S` is the conjugate of the component of `a` at `conj v`
  have hrs : restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star (a : FiniteAdeleRing (𝓞 E) E)) =
      restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star (b : FiniteAdeleRing (𝓞 E) E)) :=
    funext fun v ↦ by
      simp only [restrictAt_apply, star_apply_eq_adicCompletionCongr (valuation_complexConj v.val),
        h _ (conjPlace_mem_conjClosure (Or.inl v.property))]
  by_cases hc : IsIntegralWithUnitsOn (conjClosure S) a
  · rw [lineFiniteFactor_of_isIntegralWithUnitsOn hc,
      lineFiniteFactor_of_isIntegralWithUnitsOn (hab.1 hc), hr, hrs]
  · rw [lineFiniteFactor_of_not_isIntegralWithUnitsOn hc,
      lineFiniteFactor_of_not_isIntegralWithUnitsOn (mt hab.2 hc)]

/-- **Tate's integral of the line factor.** Let `S` contain no place together with its conjugate,
let `ν` be trivial on the principal norm-one ideles, and let its base change `ν_E` be unramified at
every finite place outside `S ∪ conj S` (for instance, if `ν` has a weight and a tame part on `S`,
by `TauCeti.CMType.HasWeightTamePart.conductorExponent_ofNormOneHom_eq_zero`). For uniformizers
`ϖ`, every `s` with `Re s > 1` and every measure `ρ` on the finite ideles that is left invariant and
finite on compact sets, the function `a ↦ λ_fin(a) ν_E(a) |a|^s` is `ρ`-integrable and its
integral is `L^S(s, ν) · ρ(Ô^×)`. -/
theorem integrable_and_integral_lineFiniteFactor_mul_finitePart_mul_distribHaarChar_cpow
    (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (hprin : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (hν : ∀ v ∉ conjClosure S,
      (ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)).conductorExponent v = 0)
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion E) = WithZero.exp (-1))
    (ρ : Measure (FiniteAdeleRing (𝓞 E) E)ˣ) [ρ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ρ]
    {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun a ↦ lineFiniteFactor S ν a *
        ((ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)).finitePart a : ℂ) *
        ((distribHaarChar (FiniteAdeleRing (𝓞 E) E) a : ℝ) : ℂ) ^ s) ρ ∧
      ∫ a, lineFiniteFactor S ν a *
          ((ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)).finitePart a : ℂ) *
          ((distribHaarChar (FiniteAdeleRing (𝓞 E) E) a : ℝ) : ℂ) ^ s ∂ρ =
        normOnePartialEulerProduct (circleNormOneAutomorphicCharacter ν hprin) ϖ S s *
          ρ.real (integralUnits (𝓞 E) E) := by
  have hψ (v) (_ : v ∉ conjClosure S) :
      ‖((ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)).finitePart :
        (FiniteAdeleRing (𝓞 E) E)ˣ →* ℂˣ).heckeCoeff ϖ v‖ ≤ 1 :=
    le_of_eq (by
      rw [heckeCoeff_finitePart, norm_finiteComponent_eq_one_of_shift_eq_zero
        (by rw [ofNormOneHom_apply]; exact shift_ofNormOne _)])
  -- `ν_E` unramified outside `S ∪ conj S` is trivial at `x / conj x` for the integral `x` with
  -- components `1` at `S ∪ conj S`
  have hνx (x) (hx : x ∈ integralUnits (𝓞 E) E) (h₁ : ∀ v ∈ conjClosure S, unitsProj E v x = 1) :
      ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E x)) = 1 := by
    have h := congrArg Units.val (finitePart_eq_one_of_conductorExponent_eq_zero _ hν hx h₁)
    rw [finitePart_apply, ofNormOneHom_apply_mk, coe_circleNormOneAutomorphicCharacter_apply,
      Units.val_one] at h
    exact Circle.ext (h.trans Circle.coe_one.symm)
  have hf₁ (u) (hu : u ∈ integralUnits (𝓞 E) E) :
      lineFiniteFactor S ν u *
        (((ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)).finitePart :
          (FiniteAdeleRing (𝓞 E) E)ˣ →* ℂˣ) u : ℂ) =
        (Set.univ : Set (FiniteAdeleRing (𝓞 E) E)ˣ).indicator 1 u := by
    rw [Set.indicator_univ, Pi.one_apply, MonoidHom.coe_ofClass, finitePart_apply,
      ofNormOneHom_apply_mk, coe_circleNormOneAutomorphicCharacter_apply]
    exact lineFiniteFactor_mul_apply_ideleDivConj_eq_one hS hνx hu
  have hf₂ (x : (FiniteAdeleRing (𝓞 E) E)ˣ)
      (hx : (x : FiniteAdeleRing (𝓞 E) E) ∈ integralAdeles (𝓞 E) E)
      (u) (hu : u ∈ integralUnits (𝓞 E) E)
      (h : ∀ v ∈ conjClosure S,
        (x : FiniteAdeleRing (𝓞 E) E) v = (u : FiniteAdeleRing (𝓞 E) E) v) :
      lineFiniteFactor S ν x = lineFiniteFactor S ν u :=
    lineFiniteFactor_eq_of_apply_eq (iff_of_true
      (mem_sIntegralAdeles.2 fun v _ ↦ mem_integralAdeles.1 hx v)
      (mem_sIntegralAdeles.2 fun v _ ↦
        mem_integralAdeles.1 (mem_integralUnits_iff_val_mem_and_inv_mem.1 hu).1 v)) h
  have hL : normOnePartialEulerProduct (circleNormOneAutomorphicCharacter ν hprin) ϖ S s =
      primeEulerProduct ((conjClosure S)ᶜ.indicator
        (((ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)).finitePart :
          (FiniteAdeleRing (𝓞 E) E)ˣ →* ℂˣ).heckeCoeff ϖ)) s := by
    rw [normOnePartialEulerProduct_def]
    exact congrArg (fun g ↦ primeEulerProduct ((conjClosure S)ᶜ.indicator g) s)
      (funext fun v ↦ (heckeCoeff_finitePart _ ϖ v).symm)
  rw [hL, ← Set.inter_univ (integralUnits (𝓞 E) E : Set (FiniteAdeleRing (𝓞 E) E)ˣ)]
  have hf₀ (x) (hx : lineFiniteFactor S ν x ≠ 0) :=
    (isIntegralWithUnitsOn_iff.1 (lineFiniteFactor_ne_zero_iff.1 hx)).imp_left
      mem_sIntegralAdeles.1
  exact ⟨integrable_mul_distribHaarChar_cpow hϖ hψ MeasurableSet.univ hf₀ hf₁ hf₂ hs,
    integral_mul_distribHaarChar_cpow_eq_primeEulerProduct_mul hϖ hψ MeasurableSet.univ hf₀ hf₁ hf₂
      hs⟩

section Uniformizer

open WithZero
open scoped NumberField.AdeleRing

variable {ϖ : (∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E)ˣ}

/-- If `S` contains no place together with its conjugate and `c` is `ϖ` extended by `1` off `S`,
then `conj c` is `1` at every place whose conjugate is not in `S`. -/
theorem star_extendByOneUnits_apply_of_conjPlace_notMem {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ∉ S) :
    (star (extendByOneUnits S.finite_toSet ϖ : 𝔸ᶠ[E])) w = 1 := by
  rw [star_apply_eq_adicCompletionCongr (valuation_complexConj w),
    extendByOneUnits_apply_of_notMem _ _ (Finset.mem_coe.not.2 hw), map_one]

/-- If `S` contains no place together with its conjugate and `c` is `ϖ` extended by `1` off `S`,
the components at `S` of `a · conj c` are those of `a`, and those of `conj (a · conj c)` are
`ϖ (conj a)_S`. -/
theorem restrictAt_mul_star_extendByOneUnits (hS : ∀ v ∈ S, v.conjPlace ∉ S) (a : 𝔸ᶠ[E]) :
    restrictAt E (S : Set (HeightOneSpectrum (𝓞 E)))
        (a * star (extendByOneUnits S.finite_toSet ϖ : 𝔸ᶠ[E])) =
        restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) a ∧
      restrictAt E (S : Set (HeightOneSpectrum (𝓞 E)))
          (star (a * star (extendByOneUnits S.finite_toSet ϖ : 𝔸ᶠ[E]))) =
        (ϖ : ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) *
          restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star a) :=
  ⟨funext fun v ↦ by
    rw [restrictAt_apply, restrictAt_apply, FiniteAdeleRing.mul_apply,
      star_extendByOneUnits_apply_of_conjPlace_notMem (hS _ v.property), mul_one],
  funext fun v ↦ by
    rw [star_mul, star_star, restrictAt_apply, Pi.mul_apply, restrictAt_apply,
      FiniteAdeleRing.mul_apply, extendByOneUnits_apply_of_mem _ _ v.property, mul_comm]⟩

/-- Let `S` contain no place together with its conjugate, `ϖ` have components of valuation
`exp (-1)` and `c` be `ϖ` extended by `1` off `S`. Then `a · conj c` is integral outside
`S ∪ conj S` with unit components on `S ∪ conj S` exactly when `a` is integral outside
`S ∪ conj S`, `a` has valuation `1` at the places of `S` and `conj a` has valuation `exp 1` at the
places of `S`. -/
theorem isIntegralWithUnitsOn_mul_star_extendByOneUnits_iff (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (hϖ : ∀ v, Valued.v ((ϖ : ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))),
      v.val.adicCompletion E) v) = exp (-1))
    (a : (𝔸ᶠ[E])ˣ) :
    IsIntegralWithUnitsOn (conjClosure S) (a * star (extendByOneUnits S.finite_toSet ϖ)) ↔
      (a : 𝔸ᶠ[E]) ∈ sIntegralAdeles (𝓞 E) E (conjClosure S) ∧
        (∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), Valued.v ((a : 𝔸ᶠ[E]) v.val) = 1) ∧
        ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), Valued.v ((star (a : 𝔸ᶠ[E])) v.val) = exp 1 := by
  have hsc (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ∉ S) :=
    star_extendByOneUnits_apply_of_conjPlace_notMem (ϖ := ϖ) hw
  have hvsc (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ∈ S) :
      Valued.v ((star (extendByOneUnits S.finite_toSet ϖ : 𝔸ᶠ[E])) w) = exp (-1) := by
    rw [valued_star_apply, extendByOneUnits_apply_of_mem _ _ (Finset.mem_coe.2 hw)]
    exact hϖ ⟨_, hw⟩
  rw [isIntegralWithUnitsOn_iff, Units.val_mul, Units.coe_star]
  refine and_congr ?_ ⟨fun h ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩, fun h w hw ↦ ?_⟩
  · rw [mem_sIntegralAdeles, mem_sIntegralAdeles]
    refine forall₂_congr fun w hw ↦ ?_
    rw [FiniteAdeleRing.mul_apply, hsc w fun h ↦ hw (Or.inr h), mul_one]
  · have := h v.val (Or.inl v.property)
    rwa [FiniteAdeleRing.mul_apply, map_mul, hsc _ (hS _ v.property), map_one, mul_one] at this
  · have hv' : v.val.conjPlace.conjPlace ∈ S := by
      rw [conjPlace_conjPlace]
      exact v.property
    have := h v.val.conjPlace (Or.inr hv')
    rw [FiniteAdeleRing.mul_apply, map_mul, hvsc _ hv'] at this
    rw [valued_star_apply]
    calc _ = Valued.v ((a : 𝔸ᶠ[E]) v.val.conjPlace) * exp (-1) * exp 1 := by
          rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      _ = exp 1 := by rw [this, one_mul]
  · rcases hw with hw | hw
    · rw [FiniteAdeleRing.mul_apply, map_mul, hsc _ (hS _ hw), map_one, mul_one]
      exact h.1 ⟨w, hw⟩
    · rw [FiniteAdeleRing.mul_apply, map_mul, hvsc _ hw]
      have := h.2 ⟨_, hw⟩
      rw [valued_star_apply, conjPlace_conjPlace] at this
      rw [this, ← exp_add, add_neg_cancel, exp_zero]

variable (ν) in
open scoped Classical in
/-- **The line factor shifted by a uniformizer.** Let `S` contain no place together with its
conjugate, `ϖ` have components of valuation `exp (-1)` at the places of `S`, and `c` be `ϖ`
extended by `1` off `S`. At a finite idele `a`, the line factor of `a · conj c` is `0` unless `a`
is integral outside `S ∪ conj S`, and then it is `χ(a_S)⁻¹ χ(ϖ (conj a)_S)` for the integral
character `χ` of `ν` at `S`, read as `0` unless `a_S` and `ϖ (conj a)_S` are units of
`∏_{v ∈ S} 𝒪_v`. -/
theorem lineFiniteFactor_mul_star_extendByOneUnits (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (hϖ : ∀ v, Valued.v ((ϖ : ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))),
      v.val.adicCompletion E) v) = exp (-1))
    (a : (𝔸ᶠ[E])ˣ) :
    lineFiniteFactor S ν (a * star (extendByOneUnits S.finite_toSet ϖ)) =
      (if (a : 𝔸ᶠ[E]) ∈ sIntegralAdeles (𝓞 E) E (conjClosure S) then 1 else 0) *
        ((piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).invExtend
            (semilocalIntegerCharacter S.finite_toSet ν)
            (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) a) *
          if hu : (ϖ : ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) *
                restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star (a : 𝔸ᶠ[E])) ∈
                piIntegers E (S : Set (HeightOneSpectrum (𝓞 E))) then
            semilocalIntegerCharacter S.finite_toSet ν ⟨_, hu⟩ else 0) := by
  obtain ⟨hrb, hrsb⟩ := restrictAt_mul_star_extendByOneUnits (ϖ := ϖ) hS (a : 𝔸ᶠ[E])
  have hb := isIntegralWithUnitsOn_mul_star_extendByOneUnits_iff hS hϖ a
  set ϖ' : ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E := ↑ϖ
  set χ := semilocalIntegerCharacter S.finite_toSet ν
  set P₁ := (a : 𝔸ᶠ[E]) ∈ sIntegralAdeles (𝓞 E) E (conjClosure S)
  set P₂ := ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), Valued.v ((a : 𝔸ᶠ[E]) v.val) = 1
  set P₃ := ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), Valued.v ((star (a : 𝔸ᶠ[E])) v.val) = exp 1
  by_cases hP : P₁ ∧ P₂ ∧ P₃
  · obtain ⟨h₁, h₂, h₃⟩ := hP
    have hra : restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (a : 𝔸ᶠ[E]) ∈ piIntegers E _ :=
      mem_piIntegers.2 fun v ↦ by rw [mem_adicCompletionIntegers, restrictAt_apply, h₂ v]
    have hrs : ϖ' * restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star (a : 𝔸ᶠ[E])) ∈
        piIntegers E _ := mem_piIntegers.2 fun v ↦ by
        rw [mem_adicCompletionIntegers, Pi.mul_apply, map_mul, restrictAt_apply, hϖ v, h₃ v,
          ← exp_add, neg_add_cancel, exp_zero]
    have hua : IsUnit (⟨_, hra⟩ : piIntegers E _) := isUnit_piIntegers_iff.2 fun v ↦ by
      dsimp only
      rw [restrictAt_apply]
      exact h₂ v
    have hus : IsUnit (⟨_, hrs⟩ : piIntegers E _) := isUnit_piIntegers_iff.2 fun v ↦ by
      dsimp only
      rw [Pi.mul_apply, restrictAt_apply, map_mul, hϖ v, h₃ v, ← exp_add, neg_add_cancel,
        exp_zero]
    rw [lineFiniteFactor_of_isIntegralWithUnitsOn (hb.2 ⟨h₁, h₂, h₃⟩), ite_eq_left h₁, one_mul,
      Subring.invExtend_of_mem _ _ hra, dite_eq_left hrs, Units.val_mul, Units.coe_star, hrb, hrsb]
    simp only [χ, semilocalIntegerCharacter_def, MulChar.domRestrict_apply, ite_eq_left hua,
      ite_eq_left hus]
    rw [div_eq_inv_mul]
  · rw [lineFiniteFactor_of_not_isIntegralWithUnitsOn (mt hb.1 hP)]
    by_cases h₁ : P₁
    · rw [ite_eq_left h₁, one_mul]
      by_cases h₂ : P₂
      · have h₃ : ¬P₃ := fun h₃ ↦ hP ⟨h₁, h₂, h₃⟩
        rw [dite_eq_right_iff.2 fun hu ↦ ?_, mul_zero]
        refine χ.map_nonunit fun hu' ↦ h₃ fun v ↦ ?_
        have := isUnit_piIntegers_iff.1 hu' v
        dsimp only at this
        rw [Pi.mul_apply, restrictAt_apply, map_mul, hϖ v] at this
        calc _ = exp 1 * (exp (-1) * Valued.v ((star (a : 𝔸ᶠ[E])) v.val)) := by
              rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
          _ = exp 1 := by rw [this, mul_one]
      · rw [show (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).invExtend χ
            (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (a : 𝔸ᶠ[E])) = 0 from ?_, zero_mul]
        by_contra hne
        obtain ⟨u, hu, hunit⟩ := (Subring.invExtend_ne_zero_iff _ _).1 hne
        refine h₂ fun v ↦ ?_
        have := isUnit_piIntegers_iff.1 hunit v
        rwa [hu, restrictAt_apply] at this
    · rw [ite_eq_right h₁, zero_mul]

end Uniformizer

end TauCeti.GlobalNumberFields.HeckeCharacter
