/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MulChar.Prod
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Residue.Basic

/-!
# The integral character of a character with a tame part

Let `E` be a CM field, `ν` a continuous character of the norm-one ideles of `E` with values in the
circle and `S` a finite set of finite places. The integral character of `ν` at `S`
(`TauCeti.GlobalNumberFields.HeckeCharacter.semilocalIntegerCharacter`) is the multiplicative
character of the integers `𝒪_S = ∏_{v ∈ S} 𝒪_v` that is `t ↦ ν(t / conj t)` on the units of `𝒪_S`
and `0` on the other elements of `𝒪_S`.

If `ν` has weight `e` and tame part `ψ` on `S` (`TauCeti.CMType.HasWeightTamePart`) and `S`
contains no place together with its conjugate, then on `𝒪_S` the integral character is the
character `x ↦ ∏_{v ∈ S} ψ_v(x mod v)` (`MulChar.piCoprod`) of the reductions of `x`. In
particular it is locally constant. Both hypotheses hold for a split tame character
(`TauCeti.CMType.IsSplitTame.hasWeightTamePart` and `TauCeti.CMType.IsSplitTame.conjPlace_notMem`).

## Main results

* `TauCeti.CMType.HasWeightTamePart.semilocalIntegerCharacter_apply_units`,
  `TauCeti.CMType.HasWeightTamePart.semilocalIntegerCharacter_apply`: for a character with tame
  part `ψ` on `S`, where `S` contains no place together with its conjugate (so in particular no
  place equal to its own conjugate), the integral character is the character `∏_{v ∈ S} ψ_v` of
  the reduction.
* `TauCeti.CMType.HasWeightTamePart.inv_piCoprod_piIntegersResidue`: the inverse of the integral
  character is the inverse of `∏_{v ∈ S} ψ_v` at the reduction.
* `TauCeti.CMType.HasWeightTamePart.isLocallyConstant_semilocalIntegerCharacter`: the integral
  character is locally constant.
* `CMType.HasWeightTamePart.exists_ker_piIntegersResidue_eq_span_and_inv_piCoprod_primitive`:
  for a tame part nontrivial at every place of `S`, uniformizers at `S` generate the kernel of
  the reduction and the inverse of `∏_{v ∈ S} ψ_v` is primitive.
* `TauCeti.CMType.HasWeightTamePart.apply_eq_mul_semilocalCharacter`: at a norm-one idele `x` with
  integral finite part, `ν(x)` is the value of the weight character times the semilocal character
  at the components of `x` at `S`.
* `TauCeti.CMType.HasWeightTamePart.coe_ofNormOneHom_ofFiniteIdele_mul_semilocalCharacter_star`: at
  an integral unit `ζ`, the base change of `ν` times `χ_S(conj ζ_S)` is `χ_S(ζ_S)`.

## References

Adapted from `New.Exchange.SplitTameChar.localChar_apply_of_isUnit` and
`New.Exchange.SplitTameChar.semilocalChar` in
`src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
it descends from https://github.com/lsernau/grh-lean). There the local character is evaluated on
the integral elements of `E_S` directly, one place at a time, and the character is bundled with
its tame part; here the integral character is a character of the subring `𝒪_S`, and it is
identified with the character `∏_{v ∈ S} ψ_v` of the reduction for every character with a tame
part on `S`, provided `S` contains no place together with its conjugate.

`TauCeti.CMType.HasWeightTamePart.apply_eq_mul_semilocalCharacter` is adapted from
`New.Exchange.SplitTameChar.character_detFin_eq_of_mem_stdLevel` in
`src/Lib/ClassField/HeckeCharacter/TameModulus.lean` of the same repository and commit, where the
character is split tame and the idele is the determinant of an integral unitary matrix.

`TauCeti.CMType.HasWeightTamePart.exists_ker_piIntegersResidue_eq_span_and_inv_piCoprod_primitive`
collects the tame data used in the proof of
`New.Exchange.exists_lineValue_eq` in `src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of the
same repository and commit.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField

namespace TauCeti

namespace CMType

open GlobalNumberFields GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  {e : InfinitePlace E → ℤ} {S : Finset (HeightOneSpectrum (𝓞 E))}

namespace HasWeightTamePart

variable {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}

/-- On a unit `t` of `∏_{v ∈ S} 𝒪_v`, the integral character of a character `ν` with tame part
`ψ` on `S`, where `S` contains no place together with its conjugate, is
`∏_{v ∈ S} ψ_v(t_v mod v)`. -/
theorem semilocalIntegerCharacter_apply_units (h : Φ.HasWeightTamePart e ψ ν)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (t : (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E))))ˣ) :
    semilocalIntegerCharacter S.finite_toSet ν t = ∏ v : S,
      (ψ v (Units.map (IsLocalRing.residue _).toMonoidHom
        (Units.map (piIntegersEval E (S : Set (HeightOneSpectrum (𝓞 E))) v).toMonoidHom t)) :
          ℂ) := by
  -- the idele `a` with components `t` at `S` and `1` elsewhere is an integral unit
  let t' := Units.map (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).subtype.toMonoidHom t
  let a : integralUnits (𝓞 E) E := ⟨_, extendByOneUnits_map_mem_integralUnits S.finite_toSet t⟩
  have hz : IdeleGroup.toFiniteIdele (𝓞 E) E (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E
      a)).val = ((a / star a : integralUnits (𝓞 E) E) : (FiniteAdeleRing (𝓞 E) E)ˣ) := by
    rw [coe_ideleDivConj_ofFiniteIdele, IdeleGroup.toFiniteIdele_ofFiniteIdele, Subgroup.coe_div,
      coe_star_integralUnits]
  have hint : IdeleGroup.toFiniteIdele (𝓞 E) E (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E
      a)).val ∈ integralUnits (𝓞 E) E := hz ▸ (a / star a).property
  have ht' : (t : piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).val = t' := by
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Subring.coe_subtype]
  rw [HeckeCharacter.semilocalIntegerCharacter_apply_units, ht', semilocalCharacter_apply_units,
    h.apply _ hint, Φ.normOneWeightCharacter_apply_of_ideleInfiniteCoord_eq_one e fun w ↦ by
      rw [coe_ideleDivConj_ofFiniteIdele, InfinitePlace.ideleInfiniteCoord_ofFiniteIdele], one_mul]
  refine (map_prod Circle.coeHom _ _).trans (Finset.prod_congr rfl fun v _ ↦ ?_)
  refine congrArg _ (congrArg _ ?_)
  -- at `v ∈ S` the reduction of `a / conj a` is that of `t_v`, as `a` is `1` at `conj v ∉ S`
  have hstar : v.val.integralUnitsReduction (star a) = 1 :=
    (v.val.integralUnitsReduction_star_eq_one_iff a).2 <|
      v.val.conjPlace.integralUnitsReduction_eq_one_of_unitsProj_eq_one a <| Units.ext <| by
        rw [FiniteAdeleRing.coe_unitsProj_apply]
        exact extendByOneUnits_apply_of_notMem _ _ (by simpa using hS v v.property)
  have ha : (⟨_, hint⟩ : integralUnits (𝓞 E) E) = a / star a := Subtype.ext hz
  rw [ha, map_div, hstar, div_one]
  -- the component of `a` at `v ∈ S` is that of `t`
  exact v.val.integralUnitsReduction_eq_map_residue a _
    ((extendByOneUnits_apply_of_mem _ _ v.property).trans (coe_piIntegersEval_apply v _).symm)

/-- **The integral character of a character with tame part on `S`.** If `ν` has tame part `ψ` on
`S` and `S` contains no place together with its conjugate, then its integral character at `S` is
`x ↦ ∏_{v ∈ S} ψ_v(x mod v)` on `∏_{v ∈ S} 𝒪_v`. -/
theorem semilocalIntegerCharacter_apply (h : Φ.HasWeightTamePart e ψ ν)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S) (x : piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))) :
    semilocalIntegerCharacter S.finite_toSet ν x =
      MulChar.piCoprod (fun v ↦ Circle.toUnits.comp (ψ v))
        (piIntegersResidue E (S : Set (HeightOneSpectrum (𝓞 E))) x) := by
  -- `piIntegersResidue` is a local homomorphism; restate it with the reduction indexed by the
  -- finset `S` rather than by its coercion to a set, as `MulChar.piCoprod` expects
  have : IsLocalHom (show piIntegers E (S : Set (HeightOneSpectrum (𝓞 E))) →+*
      ∀ v : S, IsLocalRing.ResidueField (v.val.adicCompletionIntegers E) from
        piIntegersResidue E _) :=
    ⟨fun _ ↦ isUnit_of_isUnit_piIntegersResidue⟩
  -- both characters vanish off the units, so it suffices to compare them on units
  suffices heq : semilocalIntegerCharacter S.finite_toSet ν =
      (MulChar.piCoprod fun v ↦ Circle.toUnits.comp (ψ v)).compLocalHom
        (piIntegersResidue E (S : Set (HeightOneSpectrum (𝓞 E)))) from
    DFunLike.congr_fun heq x
  refine MulChar.ext fun t ↦ ?_
  rw [h.semilocalIntegerCharacter_apply_units hS, MulChar.compLocalHom_apply,
    ← (t.isUnit.map (piIntegersResidue E (S : Set (HeightOneSpectrum (𝓞 E))))).unit_spec,
    MulChar.piCoprod_apply_units]
  simp only [MonoidHom.comp_apply, Circle.toUnits_apply, Units.val_mk0]
  -- both factors at `v` are `ψ_v` at the residue of the component of `t` at `v`
  refine Finset.prod_congr rfl fun v _ ↦ congrArg _ (congrArg _ (Units.ext ?_))
  simp only [MulEquiv.val_piUnits_apply, IsUnit.unit_spec, Units.coe_map,
    RingHom.coe_toMonoidHom]
  -- as above, `piIntegersResidue_apply` is stated over `(S : Set _)`
  exact (piIntegersResidue_apply _ _).symm

/-- The integral character of a character with tame part on `S`, where `S` contains no place
together with its conjugate, is locally constant on `∏_{v ∈ S} 𝒪_v`. -/
theorem isLocallyConstant_semilocalIntegerCharacter (h : Φ.HasWeightTamePart e ψ ν)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S) :
    IsLocallyConstant (semilocalIntegerCharacter S.finite_toSet ν) := by
  have heq : ⇑(semilocalIntegerCharacter S.finite_toSet ν) =
      MulChar.piCoprod (fun v ↦ Circle.toUnits.comp (ψ v)) ∘
        piIntegersResidue E (S : Set (HeightOneSpectrum (𝓞 E))) :=
    funext (h.semilocalIntegerCharacter_apply hS)
  rw [heq]
  exact (isLocallyConstant_piIntegersResidue S.finite_toSet).comp _

/-- On `∏_{v ∈ S} 𝒪_v`, the inverse of the integral character of a character `ν` with tame part
`ψ` on `S`, where `S` contains no place together with its conjugate, is the inverse of the
character `∏_{v ∈ S} ψ_v` at the reduction. -/
theorem inv_piCoprod_piIntegersResidue (h : Φ.HasWeightTamePart e ψ ν)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S) (x : piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))) :
    (MulChar.piCoprod fun v ↦ Circle.toUnits.comp (ψ v))⁻¹
        (piIntegersResidue E (S : Set (HeightOneSpectrum (𝓞 E))) x) =
      (semilocalIntegerCharacter S.finite_toSet ν)⁻¹ x := by
  rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', h.semilocalIntegerCharacter_apply hS]

/-- **The tame reduction of a character with a tame part.** Let `ν` have tame part `ψ` on `S`,
nontrivial at every place, where `S` contains no place together with its conjugate, and let `ϖ`
have components of valuation `exp (-1)`. Then `ϖ` is integral and generates the kernel of the
reduction `𝒪_S → ∏_{v ∈ S} k_v`, the inverse `η` of `∏_{v ∈ S} ψ_v` is primitive on the reduction,
and `η` at the reduction of a unit is the inverse of the integral character of `ν`. These are the
hypotheses under which the Gauss sums of the integral character of `ν` are evaluated. -/
theorem exists_ker_piIntegersResidue_eq_span_and_inv_piCoprod_primitive
    (h : Φ.HasWeightTamePart e ψ ν)
    (hψ : ∀ v, ψ v ≠ 1) (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    {ϖ : (∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ.val v) = WithZero.exp (-1)) :
    ∃ hϖ' : (ϖ : ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) ∈
        piIntegers E (S : Set (HeightOneSpectrum (𝓞 E))),
      RingHom.ker (piIntegersResidue E (S : Set (HeightOneSpectrum (𝓞 E)))) =
        Ideal.span {⟨_, hϖ'⟩} ∧
      (∀ a : ∀ v : S, IsLocalRing.ResidueField (v.val.adicCompletionIntegers E), a ≠ 0 →
        ∃ c, IsUnit (1 + c * a) ∧
          (MulChar.piCoprod fun v ↦ Circle.toUnits.comp (ψ v))⁻¹ (1 + c * a) ≠ 1) ∧
      ∀ x : piIntegers E (S : Set (HeightOneSpectrum (𝓞 E))), IsUnit x →
        (MulChar.piCoprod fun v ↦ Circle.toUnits.comp (ψ v))⁻¹
            (piIntegersResidue E (S : Set (HeightOneSpectrum (𝓞 E))) x) =
          (semilocalIntegerCharacter S.finite_toSet ν)⁻¹ x :=
  ⟨mem_piIntegers_of_valued_eq_exp_neg_one hϖ, ker_piIntegersResidue hϖ,
    fun _ ↦ MulChar.exists_isUnit_one_add_mul_and_inv_piCoprod_ne_one fun v ↦
      mt (MonoidHom.comp_eq_one_iff (g := Circle.toUnits)
        (by exact unitSphereToUnits_injective)).1 (hψ v),
    fun x _ ↦ h.inv_piCoprod_piIntegersResidue hS x⟩

/-- Let `ν` have weight `e` and tame part `ψ` on `S`, where `S` contains no place together with its
conjugate. At a norm-one idele `x` with integral finite part, `ν(x)` is the value at `x` of the
weight character of `e` times `χ_S(x_S)`, for the semilocal character `χ_S(t) = ν(t / conj t)` of
`ν` at `S` and the components `x_S` of `x` at the places of `S`. -/
theorem apply_eq_mul_semilocalCharacter (h : Φ.HasWeightTamePart e ψ ν)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S) (x : normOneIdeles (maximalRealSubfield E) E)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E) :
    (ν x : ℂ) = Φ.normOneWeightCharacter e x *
      semilocalCharacter S.finite_toSet ν
        (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E)))
          (IdeleGroup.toFiniteIdele (𝓞 E) E x.val : FiniteAdeleRing (𝓞 E) E)) := by
  set a := IdeleGroup.toFiniteIdele (𝓞 E) E x.val
  have hint := mem_integralUnits_iff_forall_mem_adicCompletionIntegers.1 hx
  -- the components of `x` at `S`, as a unit of `∏_{v ∈ S} 𝒪_v`
  let t : (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E))))ˣ :=
    ⟨⟨restrictAt E _ (a : FiniteAdeleRing (𝓞 E) E),
        mem_piIntegers.2 fun v ↦ by
          simpa only [restrictAt_apply] using (hint v).1⟩,
      ⟨restrictAt E _ ((a⁻¹ : (FiniteAdeleRing (𝓞 E) E)ˣ) : FiniteAdeleRing (𝓞 E) E),
        mem_piIntegers.2 fun v ↦ by
          simpa only [restrictAt_apply] using (hint v).2⟩,
      Subtype.ext <| (map_mul _ _ _).symm.trans <| by rw [Units.mul_inv, map_one, Subring.coe_one],
      Subtype.ext <| (map_mul _ _ _).symm.trans <| by rw [Units.inv_mul, map_one, Subring.coe_one]⟩
  -- this holds by the definition of `t`
  have ht : ((t : piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))) :
      ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) =
        restrictAt E _ (a : FiniteAdeleRing (𝓞 E) E) := rfl
  rw [← ht, ← HeckeCharacter.semilocalIntegerCharacter_apply_units,
    h.semilocalIntegerCharacter_apply_units hS, h.apply x hx, Circle.coe_mul]
  refine congrArg _ ((map_prod Circle.coeHom _ _).trans (Finset.prod_congr rfl fun v _ ↦ ?_))
  -- the component of `x` at `v ∈ S` is that of `t`
  exact congrArg _ (congrArg (ψ v) (v.val.integralUnitsReduction_eq_map_residue ⟨a, hx⟩ _
    (((congrFun ht v).trans (restrictAt_apply _ _)).symm.trans
      (coe_piIntegersEval_apply v _).symm)))

/-- **The base change at a finite unit idele.** Let `ν` have weight `e` and tame part `ψ` on `S`,
where `S` contains no place together with its conjugate. At a unit `ζ` of `Ô`, the base change
`ν_E` is `χ_S(ζ_S) / χ_S(conj ζ_S)`, for the semilocal character `χ_S` of `ν` at `S`. -/
theorem coe_ofNormOneHom_ofFiniteIdele_mul_semilocalCharacter_star (h : Φ.HasWeightTamePart e ψ ν)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    {ζ : (FiniteAdeleRing (𝓞 E) E)ˣ} (hζ : ζ ∈ integralUnits (𝓞 E) E) :
    (ofNormOneHom (circleNormOneAutomorphicCharacter ν hν)
        (IdeleGroup.ofFiniteIdele (𝓞 E) E ζ) : ℂ) *
      semilocalCharacter S.finite_toSet ν
        (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E)))
          ((star ζ : (FiniteAdeleRing (𝓞 E) E)ˣ) : FiniteAdeleRing (𝓞 E) E)) =
      semilocalCharacter S.finite_toSet ν
        (restrictAt E (S : Set (HeightOneSpectrum (𝓞 E))) (ζ : FiniteAdeleRing (𝓞 E) E)) := by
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

end HasWeightTamePart

end CMType

end TauCeti
