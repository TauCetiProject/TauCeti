/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.PartialLValue
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteTateIntegral
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM
import TauCeti.NumberTheory.NumberField.CMField.FinitePlace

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

* `TauCeti.GlobalNumberFields.HeckeCharacter.IsUnitOnConjClosure`: the finite idele `a` is
  integral outside `S ∪ conj S` and a unit at the places of `S ∪ conj S`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.lineFiniteFactor`: the line factor `λ_fin`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.lineFiniteFactor_mul_finitePart_eq_one`:
  `λ_fin(u) ν_E(u) = 1` on the everywhere-integral finite ideles.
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
  NumberField MeasureTheory TauCeti.CMType

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

variable (S : Finset (HeightOneSpectrum (𝓞 E))) in
/-- The finite idele `a` is integral at the places outside `S ∪ conj S` and a unit of the local
integers at the places of `S ∪ conj S`. -/
def IsUnitOnConjClosure (a : (FiniteAdeleRing (𝓞 E) E)ˣ) : Prop :=
  (∀ v ∉ (S : Set _) ∪ conjPlace ⁻¹' S,
      (a : FiniteAdeleRing (𝓞 E) E) v ∈ v.adicCompletionIntegers E) ∧
    ∀ v ∈ (S : Set _) ∪ conjPlace ⁻¹' S, Valued.v ((a : FiniteAdeleRing (𝓞 E) E) v) = 1

variable {S : Finset (HeightOneSpectrum (𝓞 E))}
  (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle)

/-- An everywhere-integral finite idele is a unit at the places of `S ∪ conj S` and integral
elsewhere. -/
theorem isUnitOnConjClosure_of_mem_integralUnits {u : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (hu : u ∈ integralUnits (𝓞 E) E) : IsUnitOnConjClosure S u :=
  ⟨fun v _ ↦ (mem_adicCompletionIntegers _ _ v).2 (mem_integralUnits_iff.1 hu v).le,
    fun v _ ↦ mem_integralUnits_iff.1 hu v⟩

open scoped Classical in
variable (S) in
/-- The **line factor** `λ_fin(a) = χ((conj a)_S) / χ(a_S)` at a finite idele `a`, where `χ` is the
semilocal character `t ↦ ν(t / conj t)` of `∏_{v ∈ S} E_v`: its value when `a` is integral outside
`S ∪ conj S` and a unit at the places of `S ∪ conj S` (that is, `a_S` and `(conj a)_S` are
units), and `0` otherwise. -/
def lineFiniteFactor (a : (FiniteAdeleRing (𝓞 E) E)ˣ) : ℂ :=
  if IsUnitOnConjClosure S a then
    semilocalCharacter S.finite_toSet ν
        (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star (a : FiniteAdeleRing (𝓞 E) E))) /
      semilocalCharacter S.finite_toSet ν
        (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (a : FiniteAdeleRing (𝓞 E) E))
  else 0

variable {ν}

/-- The value of the line factor at a finite idele that is integral outside `S ∪ conj S` and a unit
at the places of `S ∪ conj S`. -/
theorem lineFiniteFactor_of_isUnitOnConjClosure {a : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (ha : IsUnitOnConjClosure S a) :
    lineFiniteFactor S ν a =
      semilocalCharacter S.finite_toSet ν
          (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star (a : FiniteAdeleRing (𝓞 E) E))) /
        semilocalCharacter S.finite_toSet ν
          (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (a : FiniteAdeleRing (𝓞 E) E)) := by
  rw [lineFiniteFactor, ite_eq_left ha]

/-- The line factor vanishes at a finite idele that is not integral outside `S ∪ conj S` or not a
unit at some place of `S ∪ conj S`. -/
theorem lineFiniteFactor_of_not_isUnitOnConjClosure {a : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (ha : ¬IsUnitOnConjClosure S a) : lineFiniteFactor S ν a = 0 := by
  rw [lineFiniteFactor, ite_eq_right ha]

/-- The line factor vanishes unless its argument is integral outside `S ∪ conj S` and a unit at the
places of `S ∪ conj S`. -/
theorem isUnitOnConjClosure_of_lineFiniteFactor_ne_zero {a : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (ha : lineFiniteFactor S ν a ≠ 0) : IsUnitOnConjClosure S a := by
  by_contra h
  exact ha (lineFiniteFactor_of_not_isUnitOnConjClosure h)

/-- `ν(y / conj y)` at the conjugate of a finite idele `y` is the inverse of its value at `y`. -/
theorem apply_ideleDivConj_ofFiniteIdele_star (y : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E (star y))) =
      (ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E y)))⁻¹ := by
  rw [ofFiniteIdele_star, IdeleGroup.ideleDivConj_complexConj_smul, map_inv]

variable {Φ : CMType E} {e : InfinitePlace E → ℤ}
  {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}

/-- **The line factor inverts the base change on integral ideles.** If `ν` has a weight and a tame
part on `S`, which contains no place together with its conjugate, then on every everywhere-integral
finite idele `u` the line factor is the inverse of the base change `ν_E(u) = ν(u / conj u)`. -/
theorem lineFiniteFactor_mul_finitePart_eq_one (hν : Φ.HasWeightTamePart e ψ ν)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S) (hprin : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    {u : (FiniteAdeleRing (𝓞 E) E)ˣ} (hu : u ∈ integralUnits (𝓞 E) E) :
    lineFiniteFactor S ν u *
      ((ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)).finitePart u : ℂ) = 1 := by
  have hSf : (S : Set (HeightOneSpectrum (𝓞 E))).Finite := S.finite_toSet
  obtain ⟨a, ha⟩ : ∃ a, extendByOneUnits hSf
      (Units.map (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E)))).toMonoidHom u) = a :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, extendByOneUnits hSf
      (Units.map (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E)))).toMonoidHom (star u)) = b :=
    ⟨_, rfl⟩
  -- `u = x · a · conj b` for an idele `x` with components `1` at `S ∪ conj S`, where `a` and `b`
  -- have the components of `u` and `conj u` at `S` and `1` elsewhere
  have hx : u * a⁻¹ * (star b)⁻¹ ∈ integralUnits (𝓞 E) E := by
    rw [← ha, ← hb]
    exact mul_mem (mul_mem hu (inv_mem (extendByOneUnits_map_restrictAt_mem_integralUnits hSf hu)))
      (inv_mem (star_mem_integralUnits_iff.2 (extendByOneUnits_map_restrictAt_mem_integralUnits hSf
        (star_mem_integralUnits_iff.2 hu))))
  have h₁ (v) (hv : v ∈ S) : unitsProj E v (u * a⁻¹ * (star b)⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, map_inv, ← ha, ← hb,
      unitsProj_extendByOneUnits_map_restrictAt_of_mem hSf u (Finset.mem_coe.2 hv),
      unitsProj_star_eq_one_iff.2 (unitsProj_extendByOneUnits_of_notMem hSf _
        (Finset.mem_coe.not.2 (hS v hv))), mul_inv_cancel, inv_one, mul_one]
  have h₂ (v) (hv : v ∈ S) : unitsProj E v.conjPlace (u * a⁻¹ * (star b)⁻¹) = 1 := by
    have hx' : u * a⁻¹ * (star b)⁻¹ = star (star u * b⁻¹) * a⁻¹ := by
      rw [star_mul', star_star, star_inv, mul_right_comm]
    rw [hx', map_mul, map_inv, ← ha, unitsProj_extendByOneUnits_of_notMem hSf _
      (Finset.mem_coe.not.2 (hS v hv)), inv_one, mul_one, unitsProj_star_eq_one_iff,
      conjPlace_conjPlace, map_mul, map_inv, ← hb,
      unitsProj_extendByOneUnits_map_restrictAt_of_mem hSf _ (Finset.mem_coe.2 hv), mul_inv_cancel]
  have hu_eq : u = u * a⁻¹ * (star b)⁻¹ * a * star b := by
    rw [mul_right_comm _ _ a, inv_mul_cancel_right, inv_mul_cancel_right]
  generalize u * a⁻¹ * (star b)⁻¹ = x at hx h₁ h₂ hu_eq
  have hν_u : ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E u)) =
      ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E a)) *
        (ν (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E b)))⁻¹ := by
    conv_lhs => rw [hu_eq]
    simp only [map_mul]
    rw [apply_ideleDivConj_ofFiniteIdele_star, hν.apply_ideleDivConj_ofFiniteIdele_eq_one hx h₁ h₂,
      one_mul]
  rw [lineFiniteFactor_of_isUnitOnConjClosure (isUnitOnConjClosure_of_mem_integralUnits hu),
    finitePart_apply, ofNormOneHom_apply, ofNormOne_apply_mk,
    coe_circleNormOneAutomorphicCharacter_apply, hν_u, ← Units.coe_star, ← coe_map_restrictAt,
    ← coe_map_restrictAt,
    semilocalCharacter_apply_units, semilocalCharacter_apply_units, ha, hb, Circle.coe_mul,
    Circle.coe_inv]
  have key (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) : z / w * (w * z⁻¹) = 1 := by
    field_simp
  exact key _ _ (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)

/-- On integral finite ideles the line factor depends only on the components at the places of
`S ∪ conj S`. -/
theorem lineFiniteFactor_eq_of_apply_eq {a b : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (ha : (a : FiniteAdeleRing (𝓞 E) E) ∈ integralAdeles (𝓞 E) E)
    (hb : (b : FiniteAdeleRing (𝓞 E) E) ∈ integralAdeles (𝓞 E) E)
    (h : ∀ v ∈ (S : Set _) ∪ conjPlace ⁻¹' S,
      (a : FiniteAdeleRing (𝓞 E) E) v = (b : FiniteAdeleRing (𝓞 E) E) v) :
    lineFiniteFactor S ν a = lineFiniteFactor S ν b := by
  have hab : IsUnitOnConjClosure S a → IsUnitOnConjClosure S b := fun hc ↦
    ⟨fun v _ ↦ mem_integralAdeles.1 hb v, fun v hv ↦ by rw [← h v hv]; exact hc.2 v hv⟩
  have hba : IsUnitOnConjClosure S b → IsUnitOnConjClosure S a := fun hc ↦
    ⟨fun v _ ↦ mem_integralAdeles.1 ha v, fun v hv ↦ by rw [h v hv]; exact hc.2 v hv⟩
  have hr : restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (a : FiniteAdeleRing (𝓞 E) E) =
      restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (b : FiniteAdeleRing (𝓞 E) E) :=
    funext fun v ↦ by rw [restrictAt_apply, restrictAt_apply, h v (Or.inl v.property)]
  -- the component of `conj a` at `v ∈ S` is the conjugate of the component of `a` at `conj v`
  have hrs : restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star (a : FiniteAdeleRing (𝓞 E) E)) =
      restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (star (b : FiniteAdeleRing (𝓞 E) E)) := by
    refine funext fun v ↦ ?_
    have hv : v.val.conjPlace ∈ (S : Set _) ∪ conjPlace ⁻¹' S :=
      Or.inr (by rw [Set.mem_preimage, conjPlace_conjPlace]; exact v.property)
    rw [restrictAt_apply, restrictAt_apply,
      star_apply_eq_adicCompletionCongr (valuation_complexConj v.val),
      star_apply_eq_adicCompletionCongr (valuation_complexConj v.val), h _ hv]
  by_cases hc : IsUnitOnConjClosure S a
  · rw [lineFiniteFactor_of_isUnitOnConjClosure hc,
      lineFiniteFactor_of_isUnitOnConjClosure (hab hc), hr, hrs]
  · rw [lineFiniteFactor_of_not_isUnitOnConjClosure hc,
      lineFiniteFactor_of_not_isUnitOnConjClosure (mt hba hc)]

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
  have hψ (v) (_ : v ∉ (S : Set _) ∪ conjPlace ⁻¹' S) :
      ‖((ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)).finitePart :
        (FiniteAdeleRing (𝓞 E) E)ˣ →* ℂˣ).heckeCoeff ϖ v‖ ≤ 1 :=
    le_of_eq (by
      rw [heckeCoeff_finitePart, norm_finiteComponent_eq_one_of_shift_eq_zero
        (by rw [ofNormOneHom_apply]; exact shift_ofNormOne _)])
  have hf₁ (u) (hu : u ∈ integralUnits (𝓞 E) E) :
      lineFiniteFactor S ν u *
        (((ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)).finitePart :
          (FiniteAdeleRing (𝓞 E) E)ˣ →* ℂˣ) u : ℂ) =
        (Set.univ : Set (FiniteAdeleRing (𝓞 E) E)ˣ).indicator 1 u := by
    rw [Set.indicator_univ, Pi.one_apply, MonoidHom.coe_ofClass]
    exact lineFiniteFactor_mul_finitePart_eq_one hν hS hprin hu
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
        (((ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)).finitePart :
          (FiniteAdeleRing (𝓞 E) E)ˣ →* ℂˣ).heckeCoeff ϖ)) s := by
    rw [normOnePartialEulerProduct_def]
    exact congrArg (fun g ↦ primeEulerProduct (((S : Set _) ∪ conjPlace ⁻¹' S)ᶜ.indicator g) s)
      (funext fun v ↦ (heckeCoeff_finitePart _ ϖ v).symm)
  rw [hL, ← Set.inter_univ (integralUnits (𝓞 E) E : Set (FiniteAdeleRing (𝓞 E) E)ˣ)]
  exact ⟨integrable_mul_distribHaarChar_cpow hϖ hψ MeasurableSet.univ
      (fun _ ↦ isUnitOnConjClosure_of_lineFiniteFactor_ne_zero) hf₁ hf₂ hs,
    integral_mul_distribHaarChar_cpow_eq_primeEulerProduct_mul hϖ hψ MeasurableSet.univ
      (fun _ ↦ isUnitOnConjClosure_of_lineFiniteFactor_ne_zero) hf₁ hf₂ hs⟩

end TauCeti.GlobalNumberFields.HeckeCharacter
