/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.TamePart
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.TameModulus
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant.SupportedOn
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
* `TauCeti.CMType.HasWeightTamePart.apply_detNormOne_eq_semilocalCharacter_of_mem_integralOn`:
  `ν(det g) = χ_Q(det g_Q)` for every `g ∈ G_f` integral outside `Q ∪ conj Q`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.normOneAutomorphicRestriction_detNormOne`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.normOneAutomorphicRestriction_det_ofFinite`:
  `υ_1(det k) = 1` and `υ_1(det (1, k)) = 1`.
* `TauCeti.CMType.HasWeightTamePart.apply_detNormOne`: `ν(det k) = ∏_{v ∈ Q} ψ_v(det(k mod v))`,
  and `TauCeti.CMType.HasWeightTamePart.apply_det_ofFinite`: the same for `k` as a point of the
  adelic group.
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

/-- If `ν` has weight `e` and tame part `ψ` on `Q`, then
`ν(det (1, k)) = ∏_{v ∈ Q} ψ_v(det(k mod v))` for the point `(1, k)` of the adelic unitary group
of any signs with finite part `k ∈ K₀`. -/
theorem HasWeightTamePart.apply_det_ofFinite {Q : Finset (HeightOneSpectrum (𝓞 E))}
    {e : InfinitePlace E → ℤ}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ ν) (s : ι → ℤˣ)
    (k : integralAdelicUnitaryGroup E ι) :
    ν (adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s k)) =
      ∏ v : Q, ψ v (GeneralLinearGroup.det (residueProj E ι v.val k)) := by
  rw [← h.apply_detNormOne]
  exact congrArg ν (Subtype.ext (adelicUnitaryGroup.coe_det_ofFinite _))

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
  rw [residueProj_eq_map_integralAdelicUnitaryReduction ((hQ v.val).1 v.property),
    GeneralLinearGroup.map_det]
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

open IsDedekindDomain.HeightOneSpectrum in
/-- For `g ∈ G_f` supported on `S ∪ conj S`, where `S` contains no place together with its
conjugate, `ν(det g) = χ_S(det g_S)` for the semilocal character `χ_S` of `ν` at `S`. -/
private theorem apply_detNormOne_eq_semilocalCharacter_of_mem_supportedOn
    (hS : ∀ v ∈ S, v.conjPlace ∉ S) {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ finiteAdelicUnitaryGroup.supportedOn E ι
      ((S : Set (HeightOneSpectrum (𝓞 E))) ∪ conjPlace ⁻¹' S)) :
    (ν (finiteAdelicUnitaryGroup.detNormOne E ι g) : ℂ) =
      semilocalCharacter S.finite_toSet ν
        ((g : GL ι (FiniteAdeleRing (𝓞 E) E)).val.map
          (FiniteAdeleRing.restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))))).det := by
  have hdet : finiteAdelicUnitaryGroup.detNormOne E ι g = ideleDivConj
      (IdeleGroup.ofFiniteIdele (𝓞 E) E (FiniteAdeleRing.extendByOneUnits S.finite_toSet
        (GeneralLinearGroup.det (GeneralLinearGroup.map
          (FiniteAdeleRing.restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))))
          (g : GL ι (FiniteAdeleRing (𝓞 E) E)))))) := by
    rw [← FiniteAdeleRing.det_cutGL_indicatorOne S.finite_toSet,
      ← adelicUnitaryGroup.det_ofFinite_eq_ideleDivConj_of_mem_supportedOn (s := 1)
        (FiniteAdeleRing.indicatorOne_mul_star_eq_zero_iff.2 hS) hg]
    exact Subtype.ext (adelicUnitaryGroup.coe_det_ofFinite g).symm
  rw [hdet, ← semilocalCharacter_apply_units, GeneralLinearGroup.val_det_apply,
    GeneralLinearGroup.val_map_apply]

open IsDedekindDomain.HeightOneSpectrum in
/-- **Characters on determinants of points integral away from the ramified places.** Let `ν` have
weight `e` and tame part `ψ` on `S`, where `S` contains no place together with its conjugate. Then
`ν(det g) = χ_S(det g_S)` for every `g ∈ G_f` integral at the places outside `S ∪ conj S`, where
`χ_S(t) = ν(t / conj t)` is the semilocal character of `ν` at `S` and `g_S` is the matrix of the
components of `g` at the places of `S`. -/
theorem apply_detNormOne_eq_semilocalCharacter_of_mem_integralOn (h : Φ.HasWeightTamePart e ψ ν)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S) {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E ι
      ((S : Set (HeightOneSpectrum (𝓞 E))) ∪ conjPlace ⁻¹' S)ᶜ) :
    (ν (finiteAdelicUnitaryGroup.detNormOne E ι g) : ℂ) =
      semilocalCharacter S.finite_toSet ν
        ((g : GL ι (FiniteAdeleRing (𝓞 E) E)).val.map
          (FiniteAdeleRing.restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))))).det := by
  set T := (S : Set (HeightOneSpectrum (𝓞 E))) ∪ conjPlace ⁻¹' S
  have hT : conjPlace ⁻¹' T = T := Function.Involutive.preimage_union_preimage conjPlace_conjPlace
    (S : Set (HeightOneSpectrum (𝓞 E)))
  have hTc : conjPlace ⁻¹' Tᶜ = Tᶜ := by rw [Set.preimage_compl, hT]
  -- `g` is its cut along `T` times its cut along `Tᶜ`, an integral point trivial at `S`.
  set k := finiteAdelicUnitaryGroup.cut E ι Tᶜ hTc g
  have hk : k ∈ integralAdelicUnitaryGroup E ι :=
    (finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup_iff_mem_integralOn hTc).2 hg
  have hkS : GeneralLinearGroup.map
      (FiniteAdeleRing.restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))))
      (k : GL ι (FiniteAdeleRing (𝓞 E) E)) = 1 :=
    FiniteAdeleRing.map_restrictAt_eq_one fun v hv ↦ by
      rw [← finiteAdelicUnitaryGroup.proj_eq_map,
        finiteAdelicUnitaryGroup.proj_cut_of_notMem hTc g (fun hv' ↦ hv' (Or.inl hv))]
  have hνk : (ν (finiteAdelicUnitaryGroup.detNormOne E ι k) : ℂ) = 1 := by
    rw [h.apply_detNormOne_eq_semilocalCharacter hS hk, ← GeneralLinearGroup.val_map_apply, hkS,
      Units.val_one, det_one, MulChar.map_one]
  -- The cut along `T` is supported on `S ∪ conj S` and has the components of `g` at `S`.
  set g₀ := finiteAdelicUnitaryGroup.cut E ι T hT g
  have hg₀ : GeneralLinearGroup.map
      (FiniteAdeleRing.restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))))
        (g₀ : GL ι (FiniteAdeleRing (𝓞 E) E)) =
      GeneralLinearGroup.map (FiniteAdeleRing.restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))))
        (g : GL ι (FiniteAdeleRing (𝓞 E) E)) := by
    conv_rhs => rw [← finiteAdelicUnitaryGroup.cut_mul_cut_compl hT g, Subgroup.coe_mul, map_mul,
      hkS, mul_one]
  conv_lhs => rw [← finiteAdelicUnitaryGroup.cut_mul_cut_compl hT g]
  rw [map_mul, map_mul, Circle.coe_mul, hνk, mul_one,
    apply_detNormOne_eq_semilocalCharacter_of_mem_supportedOn hS
      (finiteAdelicUnitaryGroup.cut_mem_supportedOn hT g), ← GeneralLinearGroup.val_map_apply, hg₀,
    GeneralLinearGroup.val_map_apply]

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

/-- The restriction `υ_1` of a splitting character `υ` to the norm-one ideles is `1` at the
determinant of `(1, k)` in the adelic unitary group of any signs, for `k ∈ K₀`. -/
theorem normOneAutomorphicRestriction_det_ofFinite {υ : HeckeCharacter E} (hυ : υ.IsSplitting Φ)
    (s : ι → ℤˣ) {k : finiteAdelicUnitaryGroup E ι} (hk : k ∈ integralAdelicUnitaryGroup E ι) :
    (normOneAutomorphicRestriction υ).val
        (adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s k)) = 1 := by
  rw [← hυ.normOneAutomorphicRestriction_detNormOne hk]
  exact congrArg (normOneAutomorphicRestriction υ).val
    (Subtype.ext (adelicUnitaryGroup.coe_det_ofFinite k))

end TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting

end Semilocal
