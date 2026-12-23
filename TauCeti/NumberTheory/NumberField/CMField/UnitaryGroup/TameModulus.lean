/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.TamePart
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.TameModulus
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant.Weight
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level

/-!
# Characters of the CM norm-one torus on determinants of `K₀`

Let `E` be a CM field with CM type `Φ`, `U` the ideles of `E` of norm one to the maximal real
subfield, and `K₀ = G_f ∩ GL_n(Ô)` the integral points of the finite adelic unitary group. The
determinant of `g ∈ G_f`, with infinite components `1`, is a point of `U`
(`TauCeti.finiteAdelicUnitaryGroup.detNormOne`).

If `ν : U → S¹` has weight `e` and tame part `ψ` on a finite set `Q` of places, then for `k ∈ K₀`,
`ν(det k) = ∏_{v ∈ Q} ψ_v(det(k mod v))`. If `ν` is tame for an ideal `𝔪` with character `χ`
(`TauCeti.CMType.IsTameFor`), then `ν(det k) = χ(det(k mod 𝔪))`.

If `Q` contains no place together with its conjugate, then also `ν(det k) = χ_Q(det k_Q)`, where
`χ_Q(t) = ν(t / conj t)` is the semilocal character of `ν` on `∏_{v ∈ Q} E_v`
(`TauCeti.GlobalNumberFields.HeckeCharacter.semilocalCharacter`) and `k_Q` is the matrix of the
components of `k` at `Q`. The restriction `υ_1` of a splitting character `υ` to `U` is `1` at
`det k`, since `υ` is trivial on the finite ideles that are units of `Ô`.

## Main results

* `TauCeti.CMType.HasWeightTamePart.apply_detNormOne_eq_semilocalCharacter`:
  `ν(det k) = χ_Q(det k_Q)`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.normOneAutomorphicRestriction_detNormOne`:
  `υ_1(det k) = 1`.
* `TauCeti.CMType.HasWeightTamePart.apply_detNormOne`: `ν(det k) = ∏_{v ∈ Q} ψ_v(det(k mod v))`.
* `TauCeti.CMType.IsTameFor.apply_detNormOne`: `ν(det k) = χ(det(k mod 𝔪))`, and
  `TauCeti.CMType.IsTameFor.apply_det_ofFinite`: the same for `k` as a point of the adelic group.
* `TauCeti.CMType.HasWeightTamePart.apply_detNormOne_eq_one_of_mem_principalUnitaryLevel`,
  `TauCeti.CMType.HasWeightTamePart.apply_det_ofFinite_eq_one_of_mem_principalUnitaryLevel`:
  `ν(det k) = 1` for `k` in the principal level `K(N)`, if `ψ` is trivial at the places not dividing
  `N`.

## References

* Ported from `New.AutChar.HasWeight.apply_det_eq_charOfTamePart`,
  `New.Exchange.IsTameFor.apply_det`,
  `New.Exchange.SplitTameChar.character_detFin_eq_of_mem_stdLevel` and
  `New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel` in
  `src/Lib/ClassField/HeckeCharacter/TameModulus.lean`,
  with the determinant formula of `New.AutChar.HasWeight.apply_det_eq_prod` in
  `src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean`, of
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at `bc0e48a9c6` (Apache 2.0), which descends from lsernau/grh-lean.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open IsDedekindDomain.FiniteAdeleRing (integralUnits)
open TauCeti.GlobalNumberFields

namespace TauCeti.CMType

open integralAdelicUnitaryGroup finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {Φ : CMType E}

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

/-- **Characters on determinants of `K₀`.** If `ν` has weight `e` and tame part `ψ` on `Q`, then
for `k ∈ K₀`, `ν(det k) = ∏_{v ∈ Q} ψ_v(det(k mod v))`. -/
theorem HasWeightTamePart.apply_detNormOne {Q : Finset (HeightOneSpectrum (𝓞 E))}
    {e : InfinitePlace E → ℤ}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ ν) (k : integralAdelicUnitaryGroup E ι) :
    ν (detNormOne E ι k) = ∏ v : Q, ψ v (GeneralLinearGroup.det (residueProj E ι v.val k)) := by
  have hk : IdeleGroup.toFiniteIdele (𝓞 E) E (detNormOne E ι k : IdeleGroup (𝓞 E) E) ∈
      integralUnits (𝓞 E) E := by
    rw [coe_detNormOne, IdeleGroup.toFiniteIdele_ofFiniteIdele]
    exact det_mem_integralUnits k
  rw [h.apply _ hk, normOneWeightCharacter_detNormOne, one_mul]
  refine Finset.prod_congr rfl fun v _ ↦ congrArg (ψ v) ?_
  rw [← integralUnitsReduction_det]
  congr 1
  exact Subtype.ext <| (congrArg (IdeleGroup.toFiniteIdele (𝓞 E) E) (coe_detNormOne _)).trans
    (IdeleGroup.toFiniteIdele_ofFiniteIdele (𝓞 E) E _)

/-- **Characters on determinants of a principal level.** If `ν` has weight `e` and a tame part `ψ`
that is trivial at the places not dividing `N`, then `ν(det k) = 1` for `k` in the principal level
`K(N)`: such a `k` reduces to `1` at every place dividing `N`. -/
theorem HasWeightTamePart.apply_detNormOne_eq_one_of_mem_principalUnitaryLevel
    {Q : Finset (HeightOneSpectrum (𝓞 E))} {e : InfinitePlace E → ℤ}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : U →ₜ* Circle}
    (h : Φ.HasWeightTamePart e ψ ν) {N : Ideal (𝓞 E)}
    (hQ : ∀ v : Q, ψ v ≠ 1 → N ≤ v.val.asIdeal) {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ principalUnitaryLevel E ι N) : ν (detNormOne E ι k) = 1 := by
  have hk₀ := principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι N hk
  refine (h.apply_detNormOne ⟨k, hk₀⟩).trans (Finset.prod_eq_one fun v _ ↦ ?_)
  by_cases hv : ψ v = 1
  · rw [hv, _root_.one_apply]
  rw [residueProj_eq_one_of_mem_principalUnitaryLevel (hQ v hv) hk, map_one, map_one]

/-- If `ν` has weight `e` and a tame part `ψ` that is trivial at the places not dividing `N`, then
`ν(det (1, k)) = 1` for the point `(1, k)` of the adelic unitary group of any signs with finite
part `k ∈ K(N)`. -/
theorem HasWeightTamePart.apply_det_ofFinite_eq_one_of_mem_principalUnitaryLevel
    {Q : Finset (HeightOneSpectrum (𝓞 E))} {e : InfinitePlace E → ℤ}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : U →ₜ* Circle}
    (h : Φ.HasWeightTamePart e ψ ν) (s : ι → ℤˣ) {N : Ideal (𝓞 E)}
    (hQ : ∀ v : Q, ψ v ≠ 1 → N ≤ v.val.asIdeal) {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ principalUnitaryLevel E ι N) :
    ν (adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s k)) = 1 := by
  rw [← h.apply_detNormOne_eq_one_of_mem_principalUnitaryLevel hQ hk]
  exact congrArg ν (Subtype.ext (adelicUnitaryGroup.coe_det_ofFinite _))

namespace IsTameFor

variable {𝔪 : Ideal (𝓞 E)}
  {ν : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E)) →ₜ*
    Circle} {d : InfinitePlace E → ℤ}
  {χ : (𝓞 E ⧸ 𝔪)ˣ →* Circle}

/-- **Tame characters on determinants of `K₀`.** If `ν` is tame for `𝔪` with character `χ`, then
`ν(det k) = χ(det(k mod 𝔪))` for `k ∈ K₀`, where `k mod 𝔪` is read in `GL_n(𝓞_E ⧸ 𝔪)` through
`𝓞_E ⧸ 𝔪 ≃ Ô ⧸ 𝔪Ô`. -/
theorem apply_detNormOne (h : Φ.IsTameFor 𝔪 ν d χ) (k : integralAdelicUnitaryGroup E ι) :
    ν (detNormOne E ι k) =
      χ (Units.map (FiniteAdeleRing.quotientEquivQuotientCompletedIdeal E h.ne_bot).symm.toMonoidHom
        (GeneralLinearGroup.det (integralAdelicUnitaryReduction E ι 𝔪 k))) := by
  obtain ⟨-, Q, hQ, ψ, hν, -, rfl⟩ := isTameFor_iff.1 h
  rw [hν.apply_detNormOne, tamePartCharacter_apply]
  refine Finset.prod_congr rfl fun v _ ↦ congrArg (ψ v) (Units.ext ?_)
  obtain ⟨a, rfl⟩ := (integralAdelicUnitaryGroupEquiv E ι).surjective k
  rw [residueProj_apply, integralProj_integralAdelicUnitaryGroupEquiv,
    integralAdelicUnitaryReduction_apply, MulEquiv.symm_apply_apply,
    GeneralLinearGroup.map_det, GeneralLinearGroup.map_det, GeneralLinearGroup.map_det]
  simp

/-- If `ν` is tame for `𝔪` with character `χ`, then `ν(det (1, k)) = χ(det(k mod 𝔪))` for the point
`(1, k)` of the adelic unitary group of any signs with finite part `k ∈ K₀`. -/
theorem apply_det_ofFinite (h : Φ.IsTameFor 𝔪 ν d χ) (s : ι → ℤˣ)
    (k : integralAdelicUnitaryGroup E ι) :
    ν (adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s k)) =
      χ (Units.map (FiniteAdeleRing.quotientEquivQuotientCompletedIdeal E h.ne_bot).symm.toMonoidHom
        (GeneralLinearGroup.det (integralAdelicUnitaryReduction E ι 𝔪 k))) := by
  rw [← h.apply_detNormOne]
  exact congrArg ν (Subtype.ext (adelicUnitaryGroup.coe_det_ofFinite _))

end IsTameFor

end TauCeti.CMType

/-! ### Determinants of `K₀` and the places of the tame part -/

section Semilocal

open TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : TauCeti.CMType E}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace TauCeti.CMType.HasWeightTamePart

variable {e : InfinitePlace E → ℤ} {S : Finset (HeightOneSpectrum (𝓞 E))}
  {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}

/-- **Characters on determinants of `K₀`, read at the ramified places.** Let `ν` have weight `e`
and tame part `ψ` on `S`, where `S` contains no place together with its conjugate. Then
`ν(det k) = χ_S(det k_S)` for `k ∈ K₀`, where `χ_S(t) = ν(t / conj t)` is the semilocal character
of `ν` at `S` and `k_S` is the matrix of the components of `k` at the places of `S`. -/
theorem apply_detNormOne_eq_semilocalCharacter (h : Φ.HasWeightTamePart e ψ ν)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S) {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ integralAdelicUnitaryGroup E ι) :
    (ν (finiteAdelicUnitaryGroup.detNormOne E ι k) : ℂ) =
      semilocalCharacter S.finite_toSet ν
        ((k : GL ι (FiniteAdeleRing (𝓞 E) E)).val.map
          (FiniteAdeleRing.restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))))).det := by
  have hfin : IdeleGroup.toFiniteIdele (𝓞 E) E
      (finiteAdelicUnitaryGroup.detNormOne E ι k : IdeleGroup (𝓞 E) E) =
        GeneralLinearGroup.det (k : GL ι (FiniteAdeleRing (𝓞 E) E)) := by
    rw [finiteAdelicUnitaryGroup.coe_detNormOne, IdeleGroup.toFiniteIdele_ofFiniteIdele]
  refine (h.apply_eq_mul_semilocalCharacter hS _ ?_).trans ?_
  · rw [hfin]
    exact integralAdelicUnitaryGroup.det_mem_integralUnits ⟨k, hk⟩
  rw [normOneWeightCharacter_detNormOne, Circle.coe_one, one_mul, hfin,
    GeneralLinearGroup.val_det_apply, RingHom.map_det, RingHom.mapMatrix_apply]

end TauCeti.CMType.HasWeightTamePart

namespace TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting

/-- The restriction `υ_1` of a splitting character `υ` to the norm-one ideles is `1` at the
determinants of the integral points `K₀`, since `υ` is trivial on the finite ideles that are units
of `Ô`. -/
theorem normOneAutomorphicRestriction_detNormOne {υ : HeckeCharacter E} (hυ : υ.IsSplitting Φ)
    {k : finiteAdelicUnitaryGroup E ι} (hk : k ∈ integralAdelicUnitaryGroup E ι) :
    (normOneAutomorphicRestriction υ).val (finiteAdelicUnitaryGroup.detNormOne E ι k) = 1 := by
  rw [normOneAutomorphicRestriction_apply, finiteAdelicUnitaryGroup.coe_detNormOne]
  exact hυ.apply_ofFiniteIdele (integralAdelicUnitaryGroup.det_mem_integralUnits ⟨k, hk⟩)

end TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting

end Semilocal

section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing NNReal

namespace TauCeti

section FiniteBaseChange

open GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  {e : InfinitePlace E → ℤ} {S : Finset (HeightOneSpectrum (𝓞 E))}
  {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}

/-- **The base change at a finite unit idele.** If `ν` has a weight and tame part `ψ` on `S`, with
`S` disjoint from its conjugate, then at a unit `ζ` of `Ô` the base change `ν_E` is
`χ_S(ζ_S) / χ_S(conj ζ_S)`, for the semilocal character `χ_S` of `ν` at `S`. -/
theorem CMType.HasWeightTamePart.coe_ofNormOneHom_ofFiniteIdele
    (h : Φ.HasWeightTamePart e ψ ν) (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    {ζ : (𝔸ᶠ[E])ˣ} (hζ : ζ ∈ integralUnits (𝓞 E) E) :
    (ofNormOneHom (circleNormOneAutomorphicCharacter ν hν)
        (IdeleGroup.ofFiniteIdele (𝓞 E) E ζ) : ℂ) *
      semilocalCharacter S.finite_toSet ν
        (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) ((star ζ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E])) =
      semilocalCharacter S.finite_toSet ν
        (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (ζ : 𝔸ᶠ[E])) := by
  have hx : IdeleGroup.toFiniteIdele (𝓞 E) E
      (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E ζ)).val ∈ integralUnits (𝓞 E) E := by
    rw [coe_ideleDivConj_ofFiniteIdele, IdeleGroup.toFiniteIdele_ofFiniteIdele]
    exact div_mem hζ (star_mem_integralUnits_iff.2 hζ)
  rw [ofNormOneHom_apply_mk, coe_circleNormOneAutomorphicCharacter_apply,
    h.apply_eq_mul_semilocalCharacter hS _ hx,
    Φ.normOneWeightCharacter_apply_of_ideleInfiniteCoord_eq_one e fun w ↦ by
      rw [coe_ideleDivConj_ofFiniteIdele, InfinitePlace.ideleInfiniteCoord_ofFiniteIdele],
    Circle.coe_one, one_mul, coe_ideleDivConj_ofFiniteIdele,
    IdeleGroup.toFiniteIdele_ofFiniteIdele, ← map_mul, ← map_mul, ← Units.val_mul,
    div_mul_cancel]

end FiniteBaseChange

end TauCeti

end
