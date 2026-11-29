/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Ideles
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting
import Mathlib.Algebra.Category.Grp.Injective
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Existence criterion for CM splitting characters

We correct the archimedean phase so that it still agrees with the phase on ideles with integral
finite part and takes the value `1` on every idele whose class is `c * conj c`. These two
requirements agree exactly when the phase takes the value `1` on the intersection. The
correction factors through the discrete quotient by the integral-finite subgroup. The corrected
character kills the principal ideles (whose class is `1`) and descends to a splitting character.

The compatibility criterion is the one used for `New.nonempty_splittingChar` in
`Lib/ClassField/Global/CMSplittingCharacters.lean` of lsernau/grh-lean at `72fead1`.
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped NumberField AdeleGaloisAction

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation "G" => IdeleGroup (𝓞 E) E
local notation "Cₑ" => IdeleClassGroup (𝓞 E) E
local notation "U" => ideleCongruenceSubgroup (Modulus.one E)

/-- An idele has class of the form `c * conj c` precisely when it is a principal idele times
an idele of the form `b * conj b`. -/
theorem exists_class_mul_conj_iff {x : G} :
    (∃ c : Cₑ, (x : Cₑ) = c * (complexConj E • c)) ↔
      ∃ (a : Eˣ) (b : G), x = IdeleGroup.unitEmbedding (𝓞 E) E a * (b * (complexConj E • b)) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective c
    rw [ideleClass_smul_mk, ← QuotientGroup.mk_mul] at hc
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq_iff_div_mem.mp hc)
    exact ⟨a, b, (eq_mul_of_div_eq ha.symm)⟩
  · rintro ⟨a, b, rfl⟩
    have ha : (↑(IdeleGroup.unitEmbedding (𝓞 E) E a) : Cₑ) = 1 :=
      (QuotientGroup.eq_one_iff _).2 ⟨a, rfl⟩
    refine ⟨b, ?_⟩
    simp only [QuotientGroup.mk_mul, ha, ideleClass_smul_mk]
    exact one_mul (↑b * ↑(complexConj E • b) : Cₑ)

/-- The ideles whose class is a product of a class with its complex conjugate. -/
private def classNormPreimage : Subgroup G :=
  let conj := MulDistribMulAction.toMonoidHom Cₑ (complexConj E)
  let n : Cₑ →* Cₑ :=
    { toFun := fun c ↦ c * conj c
      map_one' := by
        rw [map_one]
        exact mul_one (1 : Cₑ)
      map_mul' x y := by
        rw [map_mul]
        exact mul_mul_mul_comm x y (conj x) (conj y) }
  n.range.comap (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 E) E))

private theorem mem_classNormPreimage {x : G} : x ∈ (classNormPreimage : Subgroup G) ↔
    ∃ c : Cₑ, (x : Cₑ) = c * (complexConj E • c) := by
  simp only [classNormPreimage, Subgroup.mem_comap, MonoidHom.mem_range, MonoidHom.coe_mk,
    OneHom.coe_mk, MulDistribMulAction.toMonoidHom_apply, QuotientGroup.mk'_apply]
  exact exists_congr fun _ ↦ eq_comm

/-- If the phase is trivial on the intersection of the two subgroups, it can be corrected to a
continuous character trivial on the norm-class preimage and equal to the phase on `U`. -/
private theorem exists_correctedPhase (Φ : CMType E)
    (h : ∀ x ∈ U, x ∈ (classNormPreimage : Subgroup G) → Φ.idelePhase x = 1) :
    ∃ ψ : ContinuousMonoidHom G Circle,
      (∀ x ∈ (classNormPreimage : Subgroup G), ψ x = 1) ∧
      (∀ x ∈ U, ψ x = Φ.idelePhase x) := by
  let N : Subgroup G := classNormPreimage
  let q := QuotientGroup.mk' U
  let f := q.comp N.subtype
  let g := ((Φ.idelePhase : G →* Circle).comp N.subtype)⁻¹
  have hk : f.rangeRestrict.ker ≤ g.ker := by
    intro x hx
    rw [MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker] at hx
    have hx' : (x : G) ∈ U := (QuotientGroup.eq_one_iff _).1 hx
    simp [g, h _ hx' x.property]
  let χ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨g, hk⟩
  let : DivisibleBy (Additive Circle) ℕ :=
    divisibleByOfSMulRightSurj (Additive Circle) ℕ fun hn x ↦ x.toMul.exists_pow_nat_eq hn
  let : DivisibleBy (Additive Circle) ℤ := AddGroup.divisibleByIntOfDivisibleByNat (Additive Circle)
  let j : Additive f.range →+ Additive (G ⧸ U) := f.range.subtype.toAdditive
  have hj : Function.Injective j := Subtype.val_injective
  obtain ⟨χ', hχ'⟩ := (Module.Baer.of_divisible (Additive Circle)).extension_property_addMonoidHom
    (M := Additive f.range) (N := Additive (G ⧸ U)) j hj χ.toAdditive
  have : DiscreteTopology (G ⧸ U) :=
    QuotientGroup.discreteTopology (isOpen_ideleCongruenceSubgroup _)
  let corr : ContinuousMonoidHom G Circle := ⟨χ'.toMultiplicative.comp q,
    (continuous_of_discreteTopology (f := χ'.toMultiplicative)).comp QuotientGroup.continuous_mk⟩
  have hcorr (x : G) : corr x = (χ' (Additive.ofMul (q x))).toMul := rfl
  refine ⟨Φ.idelePhase * corr, ?_, ?_⟩
  · intro x hx
    have he := DFunLike.congr_fun hχ' (Additive.ofMul (f.rangeRestrict ⟨x, hx⟩))
    have hc : corr x = χ (f.rangeRestrict ⟨x, hx⟩) := by
      rw [hcorr]
      exact congrArg Additive.toMul he
    simp [hc, χ, g]
  · intro x hx
    have hqx : q x = 1 := (QuotientGroup.eq_one_iff _).2 hx
    rw [ContinuousMonoidHom.mul_apply, hcorr, hqx]
    change Φ.idelePhase x * (χ' 0).toMul = _
    rw [map_zero, show (0 : Additive Circle).toMul = 1 from rfl, mul_one]

/-- A CM type admits a splitting character exactly when its archimedean phase is trivial on
ideles with integral finite part whose idele class is a product `c * conj c`. No root-of-unity
hypotheses are needed for this equivalence; they are used when verifying the phase condition.
Use `exists_class_mul_conj_iff` to check the condition on idele representatives. -/
theorem exists_isSplitting_iff (Φ : CMType E) :
    (∃ υ : HeckeCharacter E, υ.IsSplitting Φ) ↔
      ∀ x : G, IdeleGroup.toFiniteIdele (𝓞 E) E x ∈ FiniteAdeleRing.integralUnits (𝓞 E) E →
        (∃ c : Cₑ, (x : Cₑ) = c * (complexConj E • c)) → Φ.idelePhase x = 1 := by
  constructor
  · rintro ⟨υ, hυ⟩ x hx ⟨c, hc⟩
    apply Circle.ext
    rw [Φ.coe_idelePhase_apply, ← hυ.apply_of_mem_integralUnits x hx, hc, hυ.apply_mul_conj]
    rfl
  · intro h
    obtain ⟨ψ, hnorm, hphase⟩ := exists_correctedPhase Φ fun x hx hy ↦ h x
      (mem_ideleCongruenceSubgroup_one_iff_toFiniteIdele_mem_integralUnits.mp hx)
      (mem_classNormPreimage.mp hy)
    have hp : IdeleGroup.principalSubgroup (𝓞 E) E ≤ (ψ : G →* Circle).ker := by
      intro x hx
      exact hnorm x (mem_classNormPreimage.2 ⟨1, by simpa using (QuotientGroup.eq_one_iff _).2 hx⟩)
    let φ := ψ.quotientLift (IdeleGroup.principalSubgroup (𝓞 E) E) hp
    let υ : HeckeCharacter E := ⟨Circle.toUnits.comp φ.toMonoidHom,
      Circle.continuous_toUnits.comp φ.continuous⟩
    have hυ (c : Cₑ) : υ c = Circle.toUnits (φ c) := rfl
    have hmk (x : G) : υ (x : Cₑ) = Circle.toUnits (ψ x) := by
      rw [hυ, ContinuousMonoidHom.quotientLift_mk]
    refine ⟨υ, ?_, ?_, ?_⟩
    · intro c
      rw [hυ, Circle.toUnits_apply, Units.val_mk0]
      exact Circle.norm_coe (φ c)
    · intro c
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
      have hx : x * (complexConj E • x) ∈ (classNormPreimage : Subgroup G) :=
        mem_classNormPreimage.2 ⟨x, by simp [ideleClass_smul_mk]⟩
      have he : ψ x * ψ (complexConj E • x) = 1 := by rw [← map_mul, hnorm _ hx]
      rw [ideleClass_smul_mk, hmk, hmk, eq_inv_of_mul_eq_one_right he, map_inv]
    · intro x hx
      have hu := mem_ideleCongruenceSubgroup_one_iff_toFiniteIdele_mem_integralUnits.mpr hx
      rw [hmk, hphase x hu, ← Φ.coe_idelePhase_apply, Circle.toUnits_apply, Units.val_mk0]

end TauCeti.GlobalNumberFields.HeckeCharacter
