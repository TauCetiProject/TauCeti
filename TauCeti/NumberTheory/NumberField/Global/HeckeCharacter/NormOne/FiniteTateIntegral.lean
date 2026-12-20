/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.PartialLValue
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteTateIntegral
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue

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

if `a` is integral outside `S ∪ conj S` and a unit at the places of `S ∪ conj S` (that is, `a_S`
and `(conj a)_S` are units), and `0` otherwise.

If `ν` has a weight and a tame part on `S` (`TauCeti.CMType.HasWeightTamePart`), so that it is
unramified outside `S`, then on everywhere-integral finite ideles `λ_fin` is the inverse of the
finite part of `ν_E`. Tate's computation at the finite places
(`TauCeti.integral_mul_distribHaarChar_cpow_eq_primeEulerProduct_mul`) then gives, for every
measure `ρ` on the finite ideles that is left invariant and finite on compact sets (for instance a
Haar measure) and every `s` with `Re s > 1`,

  `∫ λ_fin(a) ν_E(a) |a|^s dρ(a) = L^S(s, ν) · ρ(Ô^×)`,

where `L^S(s, ν)` is the Euler product of `ν_E` with the factors at `S ∪ conj S` removed
(`TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialEulerProduct`), and the integrand is
integrable.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.circleNormOneAutomorphicCharacter`: a circle-valued
  character of `U(1)` trivial on the principal ideles, as an automorphic character of `U(1)`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.lineFiniteFactor`: the line factor `λ_fin`.

## Main results

* `TauCeti.CMType.HasWeightTamePart.apply_ideleDivConj_ofFiniteIdele_eq_one`: a character with a
  weight and a tame part on `S` is trivial at `x / conj x` for every integral finite idele `x` with
  components `1` at `S ∪ conj S`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.lineFiniteFactor_mul_finitePart`: `λ_fin(u) ν_E(u) = 1`
  on the everywhere-integral finite ideles.
* `TauCeti.GlobalNumberFields.HeckeCharacter.lineFiniteFactor_eq_of_apply_eq`: on integral finite
  ideles `λ_fin` depends only on the components at `S ∪ conj S`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.integrable_and_integral_lineFiniteFactor`: Tate's
  integral of the line factor converges and equals `L^S(s, ν) · ρ(Ô^×)`; for real `s > 1` the Euler
  product is the partial L-value `normOnePartialLValue`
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
real exponents and Haar measures; here there is no shift, `ν` is only assumed to have a weight and
a tame part on `S`, and the exponent is complex.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
  NumberField MeasureTheory

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- A circle-valued character of the norm-one ideles that is trivial on the principal norm-one
ideles, read as an automorphic character of `U(1)` with values in `ℂˣ`. -/
def circleNormOneAutomorphicCharacter (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle)
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1) :
    normOneAutomorphicCharacters E :=
  ⟨{ toMonoidHom := Circle.toUnits.comp ν.toMonoidHom
     continuous_toFun := Circle.continuous_toUnits.comp ν.continuous },
    mem_normOneAutomorphicCharacters_iff.2 fun x hx ↦ by simp [hν x hx]⟩

omit [IsCMField E] in
/-- The automorphic character `circleNormOneAutomorphicCharacter ν hν` takes the values of `ν`. -/
@[simp]
theorem coe_circleNormOneAutomorphicCharacter_apply
    (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) (hν)
    (x : normOneIdeles (maximalRealSubfield E) E) :
    ((circleNormOneAutomorphicCharacter ν hν).val x : ℂ) = ν x :=
  (rfl)

variable {S : Finset (HeightOneSpectrum (𝓞 E))}
  (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle)

open scoped Classical in
variable (S) in
/-- The **line factor** `λ_fin(a) = χ((conj a)_S) / χ(a_S)` at a finite idele `a`, where `χ` is the
semilocal character `t ↦ ν(t / conj t)` of `∏_{v ∈ S} E_v`: its value when `a` is integral outside
`S ∪ conj S` and a unit at the places of `S ∪ conj S` (that is, `a_S` and `(conj a)_S` are
units), and `0` otherwise. -/
def lineFiniteFactor (a : (FiniteAdeleRing (𝓞 E) E)ˣ) : ℂ :=
  if (∀ v ∉ (S : Set _) ∪ conjPlace ⁻¹' S,
        (a : FiniteAdeleRing (𝓞 E) E) v ∈ v.adicCompletionIntegers E) ∧
      ∀ v ∈ (S : Set _) ∪ conjPlace ⁻¹' S, Valued.v ((a : FiniteAdeleRing (𝓞 E) E) v) = 1 then
    semilocalCharacter S.finite_toSet ν
        (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star (a : FiniteAdeleRing (𝓞 E) E))) /
      semilocalCharacter S.finite_toSet ν
        (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (a : FiniteAdeleRing (𝓞 E) E))
  else 0

variable {ν}

omit [IsCMField E] in
/-- Away from `S` the finite idele with the components of `y` at `S` and `1` elsewhere has
component `1`. -/
theorem unitsProj_extendByOneUnits_restrictAt_of_notMem (y : (FiniteAdeleRing (𝓞 E) E)ˣ)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ S) :
    unitsProj E w (extendByOneUnits S.finite_toSet
      (Units.map (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E)))).toMonoidHom y)) = 1 :=
  Units.ext (by rw [coe_unitsProj_apply, extendByOneUnits_apply_of_notMem _ _ hw, Units.val_one])

omit [IsCMField E] in
/-- At a place `w ∈ S` the finite idele with the components of `y` at `S` and `1` elsewhere has
the component of `y`. -/
theorem unitsProj_extendByOneUnits_restrictAt_of_mem (y : (FiniteAdeleRing (𝓞 E) E)ˣ)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ S) :
    unitsProj E w (extendByOneUnits S.finite_toSet
      (Units.map (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E)))).toMonoidHom y)) =
      unitsProj E w y :=
  Units.ext (by
    rw [coe_unitsProj_apply, extendByOneUnits_apply_of_mem _ _ (Finset.mem_coe.2 hw),
      Units.coe_map, coe_unitsProj_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      restrictAt_apply])

omit [IsCMField E] in
/-- If the components of a finite idele `y` at the places of `S` are units, the finite idele with
these components at `S` and `1` elsewhere is everywhere integral. -/
theorem extendByOneUnits_restrictAt_mem_integralUnits {y : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (hy : ∀ v ∈ S, Valued.v ((y : FiniteAdeleRing (𝓞 E) E) v) = 1) :
    extendByOneUnits S.finite_toSet
      (Units.map (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E)))).toMonoidHom y) ∈
      integralUnits (𝓞 E) E := by
  refine mem_integralUnits_iff.2 fun w ↦ ?_
  by_cases hw : w ∈ S
  · rw [← coe_unitsProj_apply, unitsProj_extendByOneUnits_restrictAt_of_mem y hw,
      coe_unitsProj_apply]
    exact hy w hw
  · rw [← coe_unitsProj_apply, unitsProj_extendByOneUnits_restrictAt_of_notMem y hw,
      Units.val_one, map_one]

end TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.CMType

open TauCeti.GlobalNumberFields

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  {e : InfinitePlace E → ℤ} {S : Finset (HeightOneSpectrum (𝓞 E))}
  {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}

/-- A character `ν` with a weight and a tame part on `S` is unramified away from `S`: it is trivial
at `x / conj x` for every everywhere-integral finite idele `x` whose components at the places of
`S` and at their conjugates are `1`. -/
theorem HasWeightTamePart.apply_ideleDivConj_ofFiniteIdele_eq_one
    (hν : Φ.HasWeightTamePart e ψ ν) {x : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (hx : x ∈ integralUnits (𝓞 E) E) (h₁ : ∀ v ∈ S, unitsProj E v x = 1)
    (h₂ : ∀ v ∈ S, unitsProj E v.conjPlace x = 1) :
    ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E x)) = 1 := by
  have hval : (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E x)).val =
      IdeleGroup.ofFiniteIdele (𝓞 E) E (x / star x) := by
    rw [coe_ideleDivConj_apply, map_div, ofFiniteIdele_star]
  have hfin : IdeleGroup.toFiniteIdele (𝓞 E) E
      (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E x)).val ∈ integralUnits (𝓞 E) E := by
    rw [hval, IdeleGroup.toFiniteIdele_ofFiniteIdele]
    exact div_mem hx (star_mem_integralUnits_iff.2 hx)
  rw [hν.apply_of_integralUnitsReduction_eq_one _ hfin fun v ↦ ?_]
  · rw [normOneWeightCharacter_def, normOneWeightCharacter_apply]
    refine Finset.prod_eq_one fun w _ ↦ ?_
    have hw : InfinitePlace.normOneCircleCoord w
        (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E x)) = 1 := Circle.ext (by
      rw [InfinitePlace.coe_normOneCircleCoord, hval,
        InfinitePlace.ideleInfiniteCoord_ofFiniteIdele]
      simp)
    rw [hw, one_zpow]
  · have h : unitsProj E v.val (IdeleGroup.toFiniteIdele (𝓞 E) E
        (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E x)).val) = 1 := by
      rw [hval, IdeleGroup.toFiniteIdele_ofFiniteIdele, map_div, h₁ v v.property,
        unitsProj_star_eq_one_iff.2 (h₂ v v.property), div_one]
    -- the integral unit `⟨y, hfin⟩` has underlying finite idele `y`
    exact v.val.integralUnitsReduction_eq_one_of_unitsProj_eq_one _ h

end TauCeti.CMType

namespace TauCeti.GlobalNumberFields.HeckeCharacter

open TauCeti.CMType

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  {e : InfinitePlace E → ℤ} {S : Finset (HeightOneSpectrum (𝓞 E))}
  {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}

/-- **The line factor inverts the base change on integral ideles.** If `ν` has a weight and a tame
part on `S`, which contains no place together with its conjugate, then on every everywhere-integral
finite idele `u` the line factor is the inverse of the base change `ν_E(u) = ν(u / conj u)`. -/
theorem lineFiniteFactor_mul_finitePart (hν : Φ.HasWeightTamePart e ψ ν)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S) (hprin : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    {u : (FiniteAdeleRing (𝓞 E) E)ˣ} (hu : u ∈ integralUnits (𝓞 E) E) :
    lineFiniteFactor S ν u *
      ((ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)).finitePart u : ℂ) = 1 := by
  set r := Units.map (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E)))).toMonoidHom
  set ext := extendByOneUnits (R := 𝓞 E) (K := E) S.finite_toSet
  have hcond : (∀ v ∉ (S : Set _) ∪ conjPlace ⁻¹' S,
        (u : FiniteAdeleRing (𝓞 E) E) v ∈ v.adicCompletionIntegers E) ∧
      ∀ v ∈ (S : Set _) ∪ conjPlace ⁻¹' S, Valued.v ((u : FiniteAdeleRing (𝓞 E) E) v) = 1 :=
    ⟨fun v _ ↦ (mem_adicCompletionIntegers _ _ v).2 (mem_integralUnits_iff.1 hu v).le,
      fun v _ ↦ mem_integralUnits_iff.1 hu v⟩
  -- `u = x · ext(u_S) · conj ext((conj u)_S)` for an idele `x` with components `1` at
  -- `S ∪ conj S`, where `ext` extends by `1` outside `S`.
  set x := u * (ext (r u))⁻¹ * (star (ext (r (star u))))⁻¹ with hx_def
  have hx : x ∈ integralUnits (𝓞 E) E :=
    mul_mem (mul_mem hu (inv_mem (extendByOneUnits_restrictAt_mem_integralUnits fun v _ ↦
      mem_integralUnits_iff.1 hu v))) (inv_mem (star_mem_integralUnits_iff.2
        (extendByOneUnits_restrictAt_mem_integralUnits fun v _ ↦
          mem_integralUnits_iff.1 (star_mem_integralUnits_iff.2 hu) v)))
  have h₁ (v) (hv : v ∈ S) : unitsProj E v x = 1 := by
    rw [hx_def, map_mul, map_mul, map_inv, map_inv,
      unitsProj_extendByOneUnits_restrictAt_of_mem u hv,
      unitsProj_star_eq_one_iff.2 (unitsProj_extendByOneUnits_restrictAt_of_notMem _ (hS v hv)),
      mul_inv_cancel, inv_one, mul_one]
  have h₂ (v) (hv : v ∈ S) : unitsProj E v.conjPlace x = 1 := by
    have hx' : x = star (star u * (ext (r (star u)))⁻¹) * (ext (r u))⁻¹ := by
      rw [hx_def, star_mul', star_star, star_inv, mul_right_comm]
    rw [hx', map_mul, map_inv, unitsProj_extendByOneUnits_restrictAt_of_notMem u (hS v hv),
      inv_one, mul_one, unitsProj_star_eq_one_iff, conjPlace_conjPlace, map_mul, map_inv,
      unitsProj_extendByOneUnits_restrictAt_of_mem _ hv, mul_inv_cancel]
  have hdiv (y : (FiniteAdeleRing (𝓞 E) E)ˣ) : ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E
      (star y))) = (ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E y)))⁻¹ := by
    rw [ofFiniteIdele_star, IdeleGroup.ideleDivConj_complexConj_smul, map_inv]
  have hu_eq : u = x * ext (r u) * star (ext (r (star u))) := by
    rw [hx_def, mul_right_comm _ _ (ext (r u)), inv_mul_cancel_right, inv_mul_cancel_right]
  have hν_u : ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E u)) =
      ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E (ext (r u)))) *
        (ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E (ext (r (star u))))))⁻¹ := by
    conv_lhs => rw [hu_eq]
    simp only [map_mul]
    rw [hdiv, hν.apply_ideleDivConj_ofFiniteIdele_eq_one hx h₁ h₂, one_mul]
  rw [lineFiniteFactor, ite_eq_left hcond, finitePart_apply, ofNormOneHom_apply, ofNormOne_apply_mk,
    coe_circleNormOneAutomorphicCharacter_apply, hν_u]
  -- the restrictions to `S` are the units `r (star u)` and `r u`
  have hr (y : (FiniteAdeleRing (𝓞 E) E)ˣ) : restrictAt E (S : Set (HeightOneSpectrum (𝓞 E)))
      (y : FiniteAdeleRing (𝓞 E) E) = (r y : ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))),
        v.val.adicCompletion E) := by
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  rw [← Units.coe_star, hr, hr, semilocalCharacter_apply_units, semilocalCharacter_apply_units,
    Circle.coe_mul, Circle.coe_inv]
  have h0 (c : Circle) : (c : ℂ) ≠ 0 := Circle.coe_ne_zero c
  field_simp [h0]
  -- `ext` abbreviates `extendByOneUnits S.finite_toSet`
  exact mul_comm _ _

/-- The line factor vanishes unless its argument is integral outside `S ∪ conj S` and a unit at the
places of `S ∪ conj S`. -/
theorem mem_and_valued_eq_one_of_lineFiniteFactor_ne_zero {a : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (ha : lineFiniteFactor S ν a ≠ 0) :
    (∀ v ∉ (S : Set _) ∪ conjPlace ⁻¹' S,
        (a : FiniteAdeleRing (𝓞 E) E) v ∈ v.adicCompletionIntegers E) ∧
      ∀ v ∈ (S : Set _) ∪ conjPlace ⁻¹' S, Valued.v ((a : FiniteAdeleRing (𝓞 E) E) v) = 1 := by
  by_contra h
  exact ha (by rw [lineFiniteFactor, ite_eq_right h])

/-- On integral finite ideles the line factor depends only on the components at the places of
`S ∪ conj S`. -/
theorem lineFiniteFactor_eq_of_apply_eq {a b : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (ha : (a : FiniteAdeleRing (𝓞 E) E) ∈ integralAdeles (𝓞 E) E)
    (hb : (b : FiniteAdeleRing (𝓞 E) E) ∈ integralAdeles (𝓞 E) E)
    (h : ∀ v ∈ (S : Set _) ∪ conjPlace ⁻¹' S,
      (a : FiniteAdeleRing (𝓞 E) E) v = (b : FiniteAdeleRing (𝓞 E) E) v) :
    lineFiniteFactor S ν a = lineFiniteFactor S ν b := by
  have hc : ((∀ v ∉ (S : Set _) ∪ conjPlace ⁻¹' S,
        (a : FiniteAdeleRing (𝓞 E) E) v ∈ v.adicCompletionIntegers E) ∧
      ∀ v ∈ (S : Set _) ∪ conjPlace ⁻¹' S, Valued.v ((a : FiniteAdeleRing (𝓞 E) E) v) = 1) ↔
      ((∀ v ∉ (S : Set _) ∪ conjPlace ⁻¹' S,
        (b : FiniteAdeleRing (𝓞 E) E) v ∈ v.adicCompletionIntegers E) ∧
      ∀ v ∈ (S : Set _) ∪ conjPlace ⁻¹' S, Valued.v ((b : FiniteAdeleRing (𝓞 E) E) v) = 1) :=
    ⟨fun hc ↦ ⟨fun v _ ↦ mem_integralAdeles.1 hb v, fun v hv ↦ h v hv ▸ hc.2 v hv⟩,
      fun hc ↦ ⟨fun v _ ↦ mem_integralAdeles.1 ha v, fun v hv ↦ (h v hv).symm ▸ hc.2 v hv⟩⟩
  have hr : restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (a : FiniteAdeleRing (𝓞 E) E) =
      restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (b : FiniteAdeleRing (𝓞 E) E) :=
    funext fun v ↦ by rw [restrictAt_apply, restrictAt_apply, h v (Or.inl v.property)]
  -- the components of `conj a` at `S` are read off the components of `a` at `conj S`
  have hrs : restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star (a : FiniteAdeleRing (𝓞 E) E)) =
      restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star (b : FiniteAdeleRing (𝓞 E) E)) := by
    refine funext fun v ↦ ?_
    have hv : v.val.conjPlace ∈ (S : Set _) ∪ conjPlace ⁻¹' S :=
      Or.inr (by rw [Set.mem_preimage, conjPlace_conjPlace]; exact v.property)
    rw [restrictAt_apply, restrictAt_apply, ← sub_eq_zero, ← FiniteAdeleRing.sub_apply, ← star_sub,
      ← (Valued.v : Valuation (v.val.adicCompletion E) _).zero_iff, valued_star_apply,
      FiniteAdeleRing.sub_apply,
      h _ hv, sub_self, map_zero]
  simp only [lineFiniteFactor, hr, hrs]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (hc.1 h₁) h₂
  · exact absurd (hc.2 h₂) h₁
  · rfl

variable {Φ : CMType E} {e : InfinitePlace E → ℤ}
  {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}

/-- **Tate's integral of the line factor.** Let `ν` have a weight and a tame part on `S`, which
contains no place together with its conjugate, and let `ν` be trivial on the principal norm-one
ideles, with base change `ν_E`. For uniformizers `ϖ`, every `s` with `Re s > 1` and every measure
`ρ` on the finite ideles that is left invariant and finite on compact sets, the function
`a ↦ λ_fin(a) ν_E(a) |a|^s` is `ρ`-integrable and its integral is `L^S(s, ν) · ρ(Ô^×)`. -/
theorem integrable_and_integral_lineFiniteFactor
    (hν : Φ.HasWeightTamePart e ψ ν) (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (hprin : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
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
  set χ := ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin) with hχ
  have hψ (v) (_ : v ∉ (S : Set _) ∪ conjPlace ⁻¹' S) :
      ‖(χ.finitePart : (FiniteAdeleRing (𝓞 E) E)ˣ →* ℂˣ).heckeCoeff ϖ v‖ ≤ 1 := by
    have hshift : χ.shift = 0 := by
      rw [hχ, ofNormOneHom_apply]
      exact shift_ofNormOne _
    have h := norm_finitePart_apply χ (unitsOfAdicCompletion E v (ϖ v))
    rw [hshift, neg_zero, Real.rpow_zero] at h
    rw [MonoidHom.heckeCoeff_def]
    -- the Euler coefficient is the value of the finite part at the uniformizer at `v`
    exact h.le
  have hf₁ (u) (hu : u ∈ integralUnits (𝓞 E) E) :
      lineFiniteFactor S ν u * ((χ.finitePart : (FiniteAdeleRing (𝓞 E) E)ˣ →* ℂˣ) u : ℂ) =
        (Set.univ : Set (FiniteAdeleRing (𝓞 E) E)ˣ).indicator 1 u := by
    rw [Set.indicator_univ, Pi.one_apply]
    -- the finite part of `χ` read as a monoid homomorphism has the same values
    exact lineFiniteFactor_mul_finitePart hν hS hprin hu
  have hf₂ (x : (FiniteAdeleRing (𝓞 E) E)ˣ)
      (hx : (x : FiniteAdeleRing (𝓞 E) E) ∈ integralAdeles (𝓞 E) E)
      (u) (hu : u ∈ integralUnits (𝓞 E) E)
      (h : ∀ v ∈ (S : Set _) ∪ conjPlace ⁻¹' S,
        (x : FiniteAdeleRing (𝓞 E) E) v = (u : FiniteAdeleRing (𝓞 E) E) v) :
      lineFiniteFactor S ν x = lineFiniteFactor S ν u :=
    lineFiniteFactor_eq_of_apply_eq hx (mem_integralAdeles.2 fun v ↦
      (mem_adicCompletionIntegers _ _ v).2 (mem_integralUnits_iff.1 hu v).le) h
  have hL : normOnePartialEulerProduct (circleNormOneAutomorphicCharacter ν hprin) ϖ S s =
      primeEulerProduct (((S : Set _) ∪ conjPlace ⁻¹' S)ᶜ.indicator
        ((χ.finitePart : (FiniteAdeleRing (𝓞 E) E)ˣ →* ℂˣ).heckeCoeff ϖ)) s := by
    rw [normOnePartialEulerProduct_def, ← hχ]
    exact congrArg (fun g ↦ primeEulerProduct (((S : Set _) ∪ conjPlace ⁻¹' S)ᶜ.indicator g) s)
      (funext fun v ↦ (heckeCoeff_finitePart χ ϖ v).symm)
  rw [hL, ← Set.inter_univ (integralUnits (𝓞 E) E : Set (FiniteAdeleRing (𝓞 E) E)ˣ)]
  exact ⟨integrable_mul_distribHaarChar_cpow hϖ hψ MeasurableSet.univ
      (fun _ ↦ mem_and_valued_eq_one_of_lineFiniteFactor_ne_zero) hf₁ hf₂ hs,
    integral_mul_distribHaarChar_cpow_eq_primeEulerProduct_mul hϖ hψ MeasurableSet.univ
      (fun _ ↦ mem_and_valued_eq_one_of_lineFiniteFactor_ne_zero) hf₁ hf₂ hs⟩

end TauCeti.GlobalNumberFields.HeckeCharacter
