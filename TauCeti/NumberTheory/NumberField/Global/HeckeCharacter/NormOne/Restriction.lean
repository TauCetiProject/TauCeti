/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Archimedean
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compatibility

/-!
# Restriction of splitting characters to norm-one ideles

A Hecke character restricts to a circle-valued character of the norm-one ideles and is trivial
on the principal ideles in that subgroup. For a splitting character, the restriction has
weight one in the chosen CM type and trivial tame part, also as `TauCeti.CMType.HasWeightTamePart`
on the kernel of the relative norm. Its pullback along `x ↦ x / conj x`
recovers the square of the splitting character.

For a CM field `E`, the same restriction with values in `ℂˣ` is an automorphic character of the
norm-one torus `U(1)`, giving a homomorphism
`TauCeti.GlobalNumberFields.HeckeCharacter.normOneAutomorphicRestriction` from Hecke characters
to `normOneAutomorphicCharacters E`; it is the circle-valued restriction read through
`circleNormOneAutomorphicCharacter`
(`TauCeti.GlobalNumberFields.HeckeCharacter.circleNormOneAutomorphicCharacter_normOneRestriction`).
If conjugation inverts `χ`, the base change of its
restriction is `χ ^ 2`
(`TauCeti.GlobalNumberFields.HeckeCharacter.ofNormOneHom_normOneAutomorphicRestriction`), and
for a splitting character the power `υ_1^k` of this restriction has weight `k`
(`IsSplitting.coe_normOneAutomorphicRestriction_pow_apply_of_mem_integralUnits`).

The restriction and pullback identities are those of `New.WeilData.upsilonU1_hasWeight` and
`New.WeilData.baseChange_upsilonU1` in
`grh/src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean` of lsernau/grh-lean
(revision `72fead1`).

The weight of `υ_1^k`
(`IsSplitting.coe_normOneAutomorphicRestriction_pow_apply_of_mem_integralUnits`) is the step
of `New.Exchange.realSlice_realPairWeil` in `grh/src/Lib/Weil/MixedModel/TargetZeroTerm.lean` of
grh-lean that uses the weight of `upsilonU1` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.IsCMField
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields.HeckeCharacter

section Relative

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

/-- A Hecke character takes values of absolute value one on the relative norm-one ideles. -/
theorem norm_apply_normOneIdeles (χ : HeckeCharacter E) (x : normOneIdeles K E) :
    ‖(χ (x.val : IdeleClassGroup (𝓞 E) E) : ℂ)‖ = 1 := by
  rw [χ.norm_apply_eq_rpow_shift, ideleClassNorm_mk, ideleNorm_eq_one_of_normOneIdeles]
  simp

/-- Restrict a Hecke character to the norm-one ideles of `E/K`, with values in the circle. -/
noncomputable def normOneRestriction (χ : HeckeCharacter E) : normOneIdeles K E →ₜ* Circle where
  toFun x := ⟨χ (x.val : IdeleClassGroup (𝓞 E) E),
    mem_sphere_zero_iff_norm.mpr (χ.norm_apply_normOneIdeles x)⟩
  map_one' := Circle.ext (by simp)
  map_mul' x y := Circle.ext (by simp; rfl)
  continuous_toFun :=
    ((Units.continuous_val.comp χ.continuous).comp
      (QuotientGroup.continuous_mk.comp continuous_subtypeVal)).subtype_mk _

/-- Evaluation of the restriction agrees with the Hecke character on the underlying idele class. -/
@[simp] theorem coe_normOneRestriction_apply (χ : HeckeCharacter E) (x : normOneIdeles K E) :
    (χ.normOneRestriction x : ℂ) = χ (x.val : IdeleClassGroup (𝓞 E) E) := (rfl)

/-- The restricted character is automorphic: it kills the principal norm-one ideles. -/
theorem normOneRestriction_apply_of_mem_principalSubgroup (χ : HeckeCharacter E)
    (x : normOneIdeles K E) (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) :
    χ.normOneRestriction x = 1 := by
  apply Circle.ext
  rw [coe_normOneRestriction_apply, (QuotientGroup.eq_one_iff _).2 hx, map_one]
  rfl

end Relative

variable {E : Type} [Field E] [NumberField E]

/-- Restriction of Hecke characters of `E` to the norm-one ideles of `E` over its maximal real
subfield, as a homomorphism to the automorphic characters of the norm-one torus `U(1)`. This is
`normOneRestriction` with values in `ℂˣ` instead of `Circle`
(`normOneAutomorphicRestriction_apply_eq_toUnits`). For a splitting character `υ`, this is
`υ_1`. -/
noncomputable def normOneAutomorphicRestriction :
    HeckeCharacter E →* normOneAutomorphicCharacters E where
  toFun χ :=
    ⟨{ toFun x := χ (x.val : IdeleClassGroup (𝓞 E) E)
       map_one' := by simp
       map_mul' x y := by simp
       continuous_toFun :=
         χ.continuous.comp (QuotientGroup.continuous_mk.comp continuous_subtypeVal) },
      mem_normOneAutomorphicCharacters_iff.mpr fun x hx ↦ by
        simp [(QuotientGroup.eq_one_iff _).2 hx]⟩
  map_one' := Subtype.ext (ContinuousMonoidHom.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (ContinuousMonoidHom.ext fun _ ↦ rfl)

/-- `normOneAutomorphicRestriction χ` evaluates `χ` at the class of a norm-one idele. -/
@[simp] theorem normOneAutomorphicRestriction_apply (χ : HeckeCharacter E)
    (x : normOneIdeles (maximalRealSubfield E) E) :
    (normOneAutomorphicRestriction χ).val x = χ (x.val : IdeleClassGroup (𝓞 E) E) :=
  (rfl)

/-- `normOneAutomorphicRestriction χ` is the `Circle`-valued `normOneRestriction χ`, viewed in
`ℂˣ`. -/
theorem normOneAutomorphicRestriction_apply_eq_toUnits (χ : HeckeCharacter E)
    (x : normOneIdeles (maximalRealSubfield E) E) :
    (normOneAutomorphicRestriction χ).val x = Circle.toUnits (χ.normOneRestriction x) :=
  Units.ext (rfl)

/-- On the restriction of a Hecke character to the norm-one ideles,
`circleNormOneAutomorphicCharacter` is `normOneAutomorphicRestriction`. -/
@[simp]
theorem circleNormOneAutomorphicCharacter_normOneRestriction (χ : HeckeCharacter E)
    (h : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ.normOneRestriction x = 1) :
    circleNormOneAutomorphicCharacter χ.normOneRestriction h = normOneAutomorphicRestriction χ :=
  Subtype.ext <| ContinuousMonoidHom.ext fun x ↦ by
    rw [circleNormOneAutomorphicCharacter_apply, normOneAutomorphicRestriction_apply_eq_toUnits]

variable [IsCMField E]

/-- If conjugation inverts the value of a Hecke character at `x`, then the pullback of its
norm-one restriction along division by conjugation takes the square of that value at `x`.
Splitting characters satisfy the inversion condition at every idele. -/
theorem normOneRestriction_ideleDivConj_eq_sq (χ : HeckeCharacter E) (x : IdeleGroup (𝓞 E) E)
    (hx : χ (complexConj E • (x : IdeleClassGroup (𝓞 E) E)) =
      (χ (x : IdeleClassGroup (𝓞 E) E))⁻¹) :
    Circle.toUnits (χ.normOneRestriction (ideleDivConj x)) =
      (χ ^ 2) (x : IdeleClassGroup (𝓞 E) E) := by
  apply Units.ext
  simp [← ideleClass_smul_mk, hx, div_eq_mul_inv, pow_two]

/-- If complex conjugation inverts `χ`, the base change from `U(1)` of its restriction to the
norm-one ideles is `χ ^ 2`. -/
theorem ofNormOneHom_normOneAutomorphicRestriction {χ : HeckeCharacter E}
    (hχ : ∀ c, χ (complexConj E • c) = (χ c)⁻¹) :
    ofNormOneHom (normOneAutomorphicRestriction χ) = χ ^ 2 :=
  ContinuousMonoidHom.ext fun c ↦ QuotientGroup.induction_on c fun x ↦ by
    rw [ofNormOneHom_apply_mk, normOneAutomorphicRestriction_apply_eq_toUnits,
      normOneRestriction_ideleDivConj_eq_sq χ x (hχ _)]

namespace IsSplitting

variable {υ : HeckeCharacter E} {Φ : CMType E}

/-- On norm-one ideles with integral finite part, the restriction of a splitting character
has weight one at every embedding of its CM type, with trivial tame part. -/
theorem normOneRestriction_apply_of_mem_integralUnits (hυ : υ.IsSplitting Φ)
    (x : normOneIdeles (maximalRealSubfield E) E)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ FiniteAdeleRing.integralUnits (𝓞 E) E) :
    (υ.normOneRestriction x : ℂ) =
      ∏ w : InfinitePlace E, Φ.completionEmbedding w (w.ideleInfiniteCoord x.val) := by
  rw [coe_normOneRestriction_apply, hυ.apply_of_mem_integralUnits _ hx,
    CMType.coe_idelePhase_apply]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hnorm := norm_extensionEmbedding_ideleInfiniteCoord w
    ⟨x.val, mem_normOneIdeles_iff.mp x.property⟩
  have h := (Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)
    (w.ideleInfiniteCoord x.val : w.Completion)
  rw [← h, hnorm, Complex.ofReal_one, div_one]

/-- Read on the kernel of the relative norm, the restriction of a splitting character has weight
one and trivial tame part at any finite set of places. -/
theorem hasWeightTamePart_normOneRestriction (hυ : υ.IsSplitting Φ)
    {Q : Finset (HeightOneSpectrum (𝓞 E))} :
    Φ.HasWeightTamePart (Q := Q) 1 1 υ.normOneRestriction := by
  refine CMType.hasWeightTamePart_iff.mpr fun x hx ↦ Circle.ext ?_
  simp only [Pi.one_apply, one_apply, Finset.prod_const_one, mul_one]
  refine (hυ.normOneRestriction_apply_of_mem_integralUnits x hx).trans ?_
  simp only [CMType.coe_normOneWeightCharacter_apply, Pi.one_apply, zpow_one]

/-- **The weight of `υ_1^k`**: for a splitting character `υ`, the `k`-th power of its restriction
`υ_1` to the norm-one ideles, as an automorphic character of `U(1)`, is the weight character of
the constant weight `k` at every norm-one idele `u` with integral finite part. -/
theorem coe_normOneAutomorphicRestriction_pow_apply_of_mem_integralUnits
    (hυ : υ.IsSplitting Φ) (k : ℕ) (u : normOneIdeles (maximalRealSubfield E) E)
    (hu : IdeleGroup.toFiniteIdele (𝓞 E) E u.val ∈ FiniteAdeleRing.integralUnits (𝓞 E) E) :
    ((normOneAutomorphicRestriction υ ^ k).val u : ℂ) =
      Φ.normOneWeightCharacter (fun _ ↦ (k : ℤ)) u := by
  -- With no tame places, the tame part is trivial on all integral units.
  have hw := ((hυ.hasWeightTamePart_normOneRestriction (Q := ∅)).pow
    k).apply_of_integralUnitsReduction_eq_one u hu fun v ↦ (Finset.notMem_empty _ v.property).elim
  have hk : (fun _ ↦ (k : ℤ)) = k • (1 : InfinitePlace E → ℤ) := funext fun _ ↦ by simp
  rw [hk, ← hw]
  simp only [SubgroupClass.coe_pow, _root_.pow_apply, Units.val_pow_eq_pow_val,
    normOneAutomorphicRestriction_apply, Circle.coe_pow, coe_normOneRestriction_apply]

end IsSplitting

end TauCeti.GlobalNumberFields.HeckeCharacter
