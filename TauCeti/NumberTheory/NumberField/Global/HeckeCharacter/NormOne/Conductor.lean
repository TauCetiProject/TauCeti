/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM

/-!
# Tame local components of a norm-one pullback

Suppose a character of a CM norm-one torus is given on integral finite ideles, with trivial
infinite component, by a product of residue characters. Its pullback along `x ↦ x / conj x`
takes the quotient of the two residue evaluations on local units. The pullback is tame even
under the weaker assumption that the character kills ideles with trivial reduction at all the
selected places. At a selected place whose conjugate is not selected, its conductor exponent
is one exactly when the specified residue character is nontrivial.
In particular the base change of a circle-valued character with a weight and a tame part on `Q`
is unramified at every finite place outside `Q ∪ conj Q`
(`TauCeti.CMType.HasWeightTamePart.conductorExponent_ofNormOneHom_eq_zero`).

If a circle-valued character is the weight character of `e` on the norm-one ideles with trivial
finite part, its automorphic character there is a product of powers of the infinite coordinates
read through the default embeddings, with the exponents `TauCeti.CMType.weightToDefault`
(`TauCeti.CMType.coe_circleNormOneAutomorphicCharacter_apply_of_toFiniteIdele_eq_one`). This is the
form of the weight that the results on partial L-values, such as
`TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialLValue_ne_zero`, ask for. Read through
`Φ`, the base change of such a character at an idele with infinite part `a` and finite part `1` is
`∏_w (Φ_w(a_w) / |Φ_w(a_w)|)^{2 e_w}`
(`TauCeti.CMType.HasWeightTamePart.coe_ofNormOneHom_ofInfiniteIdele`).

The pullback is the one used for characters of theta lifts in
`New.Data.charUnramifiedAt_rankTwist_of_N_mem` in `New/UpperBound/Objects/CharactersAtLevel.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
The values on ideles with trivial finite part are adapted from the first step of
`New.Exchange.SplitTameChar.L_ne_zero` in `src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0).
The values of the base change at infinite ideles are adapted from a step of the proof of
`New.Exchange.isPeriodIdentity` in `src/New/Determinant/Exchange/RealVectors.lean` of the same
repository and commit.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField FiniteAdeleRing
open scoped BigOperators WithZero

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- On local units, the finite component of a norm-one pullback is the quotient of the
residue evaluations at the supported local idele and its conjugate. The residue formula
for the character is only needed on ideles trivial at infinity. -/
theorem finiteComponent_ofNormOne_apply_unit
    (χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ) (hχ)
    {Q : Finset (HeightOneSpectrum (𝓞 E))}
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* ℂˣ)
    (hψ : ∀ (x : normOneIdeles (maximalRealSubfield E) E) (z : integralUnits (𝓞 E) E),
      x.val = IdeleGroup.ofFiniteIdele (𝓞 E) E z →
      χ x = ∏ w : Q, ψ w (w.val.integralUnitsReduction z))
    (v : HeightOneSpectrum (𝓞 E)) (u : (v.adicCompletionIntegers E).unitGroup) :
    (ofNormOne χ hχ).finiteComponent v u.val =
      (∏ w : Q, ψ w (w.val.integralUnitsReduction (integralUnitsOfAdicCompletion E v u))) /
        (∏ w : Q, ψ w (w.val.integralUnitsReduction
          (star (integralUnitsOfAdicCompletion E v u)))) := by
  let a := integralUnitsOfAdicCompletion E v u
  rw [finiteComponent_ofNormOne_apply,
    hψ _ (a / star a) (coe_ideleDivConj_of_integralUnit v u)]
  simp only [map_div, Finset.prod_div_distrib, a]

/-- Suppose a norm-one character is trivial on integral finite ideles that have infinite
component `1` and reduce to `1` at the places of `Q`. Its pullback is then trivial on all
principal local units, including at a conjugation-fixed place. -/
theorem conductorExponent_ofNormOne_le_one
    (χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ) (hχ)
    {Q : Finset (HeightOneSpectrum (𝓞 E))}
    (htame : ∀ (x : normOneIdeles (maximalRealSubfield E) E) (a : integralUnits (𝓞 E) E),
      x.val = IdeleGroup.ofFiniteIdele (𝓞 E) E a →
      (∀ w ∈ Q, w.integralUnitsReduction a = 1) → χ x = 1)
    (v : HeightOneSpectrum (𝓞 E)) : (ofNormOne χ hχ).conductorExponent v ≤ 1 := by
  rw [conductorExponent_le_iff]
  intro u hu
  have hu₁ := (v.mem_unitFiltration_adicCompletion_iff.mp hu).2
  let t := v.unitGroupOfMemUnitFiltration hu
  let a := integralUnitsOfAdicCompletion E v t
  have hred (w : HeightOneSpectrum (𝓞 E)) : w.integralUnitsReduction a = 1 := by
    obtain rfl | hw := eq_or_ne w v
    · rw [HeightOneSpectrum.integralUnitsReduction_eq_one_iff, coe_integralUnitsOfAdicCompletion,
        unitsProj_unitsOfAdicCompletion, HeightOneSpectrum.coe_unitGroupOfMemUnitFiltration]
      simpa only [Nat.cast_one] using hu₁
    · exact w.integralUnitsReduction_integralUnitsOfAdicCompletion_of_ne hw t
  rw [← v.coe_unitGroupOfMemUnitFiltration hu, finiteComponent_ofNormOne_apply]
  refine htame _ (a / star a) (coe_ideleDivConj_of_integralUnit v t) fun w _ ↦ ?_
  rw [map_div, hred w, (w.integralUnitsReduction_star_eq_one_iff a).mpr (hred w.conjPlace),
    div_one]

/-- At a selected place whose conjugate is not selected, the local component of the
pullback on units is precisely the specified residue character. -/
theorem finiteComponent_ofNormOne_apply_of_mem
    (χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ) (hχ)
    {Q : Finset (HeightOneSpectrum (𝓞 E))}
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* ℂˣ)
    (hψ : ∀ (x : normOneIdeles (maximalRealSubfield E) E) (z : integralUnits (𝓞 E) E),
      x.val = IdeleGroup.ofFiniteIdele (𝓞 E) E z →
      χ x = ∏ w : Q, ψ w (w.val.integralUnitsReduction z))
    (v : Q) (hvc : v.val.conjPlace ∉ Q) (u : (v.val.adicCompletionIntegers E).unitGroup) :
    (ofNormOne χ hχ).finiteComponent v.val u.val =
      ψ v ((v.val.adicCompletionIntegers E).unitGroupToResidueFieldUnits u) := by
  classical
  rw [finiteComponent_ofNormOne_apply_unit χ hχ ψ hψ v.val u,
    Finset.prod_eq_single v (fun w _ hw ↦ by
      rw [w.val.integralUnitsReduction_integralUnitsOfAdicCompletion_of_ne (mt Subtype.ext hw) u,
        map_one]) (by simp), v.val.integralUnitsReduction_integralUnitsOfAdicCompletion]
  rw [Finset.prod_eq_one (fun w _ ↦ by
    rw [w.val.integralUnitsReduction_star_integralUnitsOfAdicCompletion_of_ne
      (ne_of_mem_of_not_mem w.property hvc) u, map_one]), div_one]

/-- At a selected place whose conjugate is not selected, the norm-one pullback has conductor
exponent one precisely when that residue character is nontrivial. -/
theorem conductorExponent_ofNormOne_eq_one_iff
    (χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ) (hχ)
    {Q : Finset (HeightOneSpectrum (𝓞 E))}
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* ℂˣ)
    (hψ : ∀ (x : normOneIdeles (maximalRealSubfield E) E) (z : integralUnits (𝓞 E) E),
      x.val = IdeleGroup.ofFiniteIdele (𝓞 E) E z →
      χ x = ∏ w : Q, ψ w (w.val.integralUnitsReduction z))
    (v : Q) (hvc : v.val.conjPlace ∉ Q) :
    (ofNormOne χ hχ).conductorExponent v.val = 1 ↔ ψ v ≠ 1 := by
  have hz : (ofNormOne χ hχ).conductorExponent v.val = 0 ↔ ψ v = 1 := by
    rw [conductorExponent_eq_zero_iff]
    refine ⟨fun h ↦ MonoidHom.ext fun r ↦ ?_, fun h u hu ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := (v.val.adicCompletionIntegers E).surjective_unitGroupToResidueFieldUnits r
      have hu := v.val.mem_unitFiltration_zero_adicCompletion_iff.mpr
        ((Valuation.mem_unitGroup_iff _ Valued.v _).mp u.property)
      rw [← finiteComponent_ofNormOne_apply_of_mem χ hχ ψ hψ v hvc u]
      exact h _ hu
    · simpa only [h, _root_.one_apply, HeightOneSpectrum.coe_unitGroupOfMemUnitFiltration] using
        finiteComponent_ofNormOne_apply_of_mem χ hχ ψ hψ v hvc
          (v.val.unitGroupOfMemUnitFiltration hu)
  have hle := conductorExponent_ofNormOne_le_one χ hχ (Q := Q) (fun x z hx hz ↦ by
    rw [hψ x z hx, Finset.prod_eq_one (fun w _ ↦ by rw [hz w.val w.property, map_one])]) v.val
  rw [ne_eq, ← hz]
  omega

end TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.CMType

open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- **Unramifiedness of a character with a weight and a tame part.** If a circle-valued character
`ν` of the norm-one ideles, trivial on the principal ones, has a weight and a tame part on `Q`, its
base change is unramified at every finite place `v` such that neither `v` nor its conjugate is in
`Q`. -/
theorem HasWeightTamePart.conductorExponent_ofNormOneHom_eq_zero
    {Q : Finset (HeightOneSpectrum (𝓞 E))} {Φ : CMType E} {e : InfinitePlace E → ℤ}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ ν)
    (hprin : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    {v : HeightOneSpectrum (𝓞 E)} (hv : v ∉ Q) (hvc : v.conjPlace ∉ Q) :
    (ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)).conductorExponent v = 0 := by
  rw [ofNormOneHom_apply]
  refine conductorExponent_ofNormOne_eq_zero _ _ hv hvc fun x a hx hred ↦ ?_
  rw [circleNormOneAutomorphicCharacter_apply,
    h.apply_eq_one_of_integralUnitsReduction_eq_one x a hx hred, map_one]

/-- On a norm-one idele `x` with trivial finite part, a circle-valued character `ν` of the norm-one
ideles that is trivial on the principal ones and is the weight character of `e` on the ideles with
trivial finite part is, read as an automorphic character of `U(1)`, the product over the infinite
places `w` of the powers of the coordinates of `x`, read through the default embeddings, with
exponent `e w` if the default embedding of `w` is in `Φ` and `-e w` if not. -/
theorem coe_circleNormOneAutomorphicCharacter_apply_of_toFiniteIdele_eq_one {Φ : CMType E}
    {e : InfinitePlace E → ℤ} {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
    (hw : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 → ν x = Φ.normOneWeightCharacter e x)
    (hprin : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (x : normOneIdeles (maximalRealSubfield E) E)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1) :
    ((circleNormOneAutomorphicCharacter ν hprin).val x : ℂ) =
      ∏ w, InfinitePlace.Completion.extensionEmbedding w
        (w.ideleInfiniteCoord x.val : w.Completion) ^ Φ.weightToDefault e w := by
  rw [coe_circleNormOneAutomorphicCharacter_apply, hw x hx, normOneWeightCharacter_def,
    GlobalNumberFields.normOneWeightCharacter_apply]
  exact (map_prod Circle.coeHom _ _).trans (Finset.prod_congr rfl fun w _ ↦
    (Circle.coe_zpow _ _).trans (congrArg (· ^ _) (InfinitePlace.coe_normOneCircleCoord w x)))

/-- Division by conjugation, read through the embedding of `Φ` above `w`, squares the
unit-modulus part of the coordinate at `w`. -/
theorem completionEmbedding_ideleInfiniteCoord_ideleDivConj (Φ : CMType E) (w : InfinitePlace E)
    (y : IdeleGroup (𝓞 E) E) :
    Φ.completionEmbedding w (w.ideleInfiniteCoord (ideleDivConj y).val : w.Completion) =
      (Φ.completionEmbedding w (w.ideleInfiniteCoord y : w.Completion) /
        ‖Φ.completionEmbedding w (w.ideleInfiniteCoord y : w.Completion)‖) ^ 2 := by
  classical
  rw [Φ.completionEmbedding_def]
  split_ifs
  · exact w.extensionEmbedding_ideleInfiniteCoord_ideleDivConj y
  · rw [RingHom.comp_apply, RingHom.comp_apply,
      w.extensionEmbedding_ideleInfiniteCoord_ideleDivConj, Complex.norm_conj, map_pow,
      map_div₀, Complex.conj_ofReal]

/-- **The base change of a character with a weight at an infinite idele.** Let `χ` be a character
of the norm-one ideles, trivial on the principal ones, with weight `e`. At the idele with infinite
part `a` and finite part `1`, its base change `y ↦ χ(y / conj y)` is
`∏_w (Φ_w(a_w) / |Φ_w(a_w)|)^{2 e_w}`. -/
theorem HasWeightTamePart.coe_ofNormOneHom_ofInfiniteIdele {Φ : CMType E}
    {Q : Finset (HeightOneSpectrum (𝓞 E))} {e : InfinitePlace E → ℤ}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {χ : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1)
    (h : Φ.HasWeightTamePart e ψ χ) (a : (InfiniteAdeleRing E)ˣ) :
    (ofNormOneHom (circleNormOneAutomorphicCharacter χ hχ)
        (IdeleGroup.ofInfiniteIdele (𝓞 E) E a) : ℂ) =
      ∏ w, (Φ.completionEmbedding w (a.val w) / ‖Φ.completionEmbedding w (a.val w)‖) ^
        (2 * e w) := by
  have hfin : IdeleGroup.toFiniteIdele (𝓞 E) E
      (ideleDivConj (IdeleGroup.ofInfiniteIdele (𝓞 E) E a)).val = 1 := by
    simp
  rw [ofNormOneHom_apply_mk, coe_circleNormOneAutomorphicCharacter_apply,
    h.apply_of_toFiniteIdele_eq_one _ hfin, coe_normOneWeightCharacter_apply]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [completionEmbedding_ideleInfiniteCoord_ideleDivConj, mul_comm, _root_.zpow_mul, zpow_two]
  simp [sq, mul_zpow]

end TauCeti.CMType
