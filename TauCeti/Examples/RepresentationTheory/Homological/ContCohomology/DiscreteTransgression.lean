/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.TrivialAction
public import TauCeti.Examples.GroupTheory.Complement.CyclicFour
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression.Character
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteCyclic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression.FactorSet

/-!
# Checks: extending characters through the transgression

Checks of the character criterion
`TauCeti.ContCohomology.discreteTransgression_eq_zero_iff_exists_extension` for the transgression of
a discrete group with trivial coefficients `μ = ℤ/2`.

* `G = ℤ/4`, `N = 2ℤ/4` (`TauCeti.Examples.CyclicFour.twoSubgroup`): the nonzero character of
  `N` is conjugation-invariant but does not extend to `G`, since every homomorphism `ℤ/4 → ℤ/2`
  kills `2` (`not_exists_extension_charTwoZModFour`). Its transgression is therefore nonzero
  (`discreteTransgression_classTwoZModFour_ne_zero`), and the transgression is injective on
  `H¹(N, ℤ/2)^{G ⧸ N}` (`discreteTransgression_eq_zero_iff_zModFour`). The transgression is the
  class of the extension `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`: for every section `σ` of `ℤ/4 → ℤ/4 ⧸ 2ℤ/4`,
  the class of the factor set of `σ` read in `ℤ/2` through the identification `2ℤ/4 ≅ ℤ/2`
  (`discreteTransgression_classTwoZModFour_eq_factorSetCocycle`; after relabelling, the quotient
  extension is `TauCeti.zmodFourExtension` by
  `TauCeti.Examples.CyclicFour.quotientExtensionRelabelEquiv`). This class is
  therefore nonzero (`factorSetCocycle_charTwoZModFour_ne_zero`), and it generates
  `H²(ℤ/4 ⧸ 2ℤ/4, ℤ/2)`, which has two elements (`natCard_H2_quotient_twoSubgroup`).
* `G = ℤ/2 × ℤ/2`, `N = ℤ/2 × 0`: `N` is a retract of `G`, the nonzero character of `N` extends by
  the first projection, and every transgression vanishes (`discreteTransgression_eq_zero_kleinFour`,
  `exists_ne_zero_discreteTransgression_eq_zero_kleinFour`). This distinguishes the split extension
  from the nonsplit one of the previous check.
-/

public section

noncomputable section

open Multiplicative TauCeti.ContCohomology TauCeti.Examples.CyclicFour

namespace TauCeti.Examples.DiscreteTransgression

/-! ### `ℤ/4 ⊃ 2ℤ/4` -/

/-- The trivial action of `ℤ/4` on `ℤ/2`. -/
local instance trivialActionZModFour : DistribMulAction (Multiplicative (ZMod 4)) (ZMod 2) :=
  trivialZModAction 2 _

/-- The trivial action of `ℤ/4` on `ℤ/2` is continuous for the discrete topologies. -/
local instance continuousSMulZModFour : ContinuousSMul (Multiplicative (ZMod 4)) (ZMod 2) :=
  ⟨continuous_of_discreteTopology⟩

theorem smul_eq_self_zModFour (g : Multiplicative (ZMod 4)) (m : ZMod 2) : g • m = m := rfl

/-- The nonzero character `2ℤ/4 → ℤ/2`, the inverse of `twoSubgroupMulEquiv`. -/
def charTwoZModFour : twoSubgroup →ₜ* Multiplicative (ZMod 2) where
  toMonoidHom := twoSubgroupMulEquiv.symm.toMonoidHom
  continuous_toFun := continuous_of_discreteTopology

@[simp]
theorem charTwoZModFour_apply (n : twoSubgroup) : charTwoZModFour n = twoSubgroupMulEquiv.symm n :=
  (rfl)

theorem charTwoZModFour_twoGenerator : charTwoZModFour twoGenerator = ofAdd 1 := by
  simp

/-- The class of `charTwoZModFour` in `H¹(2ℤ/4, ℤ/2)`, invariant under conjugation by `ℤ/4`. -/
def classTwoZModFour : H1ConjInvariants (Multiplicative (ZMod 4)) (ZMod 2) twoSubgroup :=
  ⟨(H1EquivOfSmulEqSelf (fun (n : twoSubgroup) (m : ZMod 2) ↦ smul_eq_self_zModFour n m)).symm
      (Additive.ofMul charTwoZModFour),
    mem_H1ConjInvariants_of_smul_eq_self_of_le_center smul_eq_self_zModFour
      (le_top.trans_eq CommGroup.center_eq_top.symm) _⟩

/-- Every homomorphism `ℤ/4 → ℤ/2` kills `2`. -/
theorem map_ofAdd_two_zModFour (ψ : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2)) :
    ψ (ofAdd 2) = 1 := by
  have h : (ofAdd (2 : ZMod 4)) = ofAdd 1 * ofAdd 1 := by decide
  rw [h, map_mul]
  generalize ψ (ofAdd 1) = x
  induction x using Multiplicative.rec with
  | ofAdd a => revert a; decide

/-- **The nonzero character of `2ℤ/4` does not extend to `ℤ/4`.** -/
theorem not_exists_extension_charTwoZModFour :
    ¬ ∃ ψ : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2),
      ∀ n : twoSubgroup, ψ n = charTwoZModFour n := by
  rintro ⟨ψ, hψ⟩
  have h := hψ twoGenerator
  rw [charTwoZModFour_twoGenerator, coe_twoGenerator] at h
  exact absurd (h.symm.trans (map_ofAdd_two_zModFour ψ)) (by decide)

/-- **The transgression of the nonzero character of `2ℤ/4` is nonzero** in
`H²(ℤ/4 ⧸ 2ℤ/4, ℤ/2)`. -/
theorem discreteTransgression_classTwoZModFour_ne_zero :
    discreteTransgression (Multiplicative (ZMod 4)) (ZMod 2) twoSubgroup classTwoZModFour ≠ 0 := by
  rw [Ne, discreteTransgression_eq_zero_iff_exists_extension smul_eq_self_zModFour]
  simpa [classTwoZModFour] using not_exists_extension_charTwoZModFour

/-- **The transgression of `2ℤ/4 ⊂ ℤ/4` is injective** with coefficients `ℤ/2`: an invariant class
of `H¹(2ℤ/4, ℤ/2)` has vanishing transgression only if it is zero. -/
theorem discreteTransgression_eq_zero_iff_zModFour
    (y : H1ConjInvariants (Multiplicative (ZMod 4)) (ZMod 2) twoSubgroup) :
    discreteTransgression (Multiplicative (ZMod 4)) (ZMod 2) twoSubgroup y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ map_zero _⟩
  obtain ⟨ψ, hψ⟩ := (discreteTransgression_eq_zero_iff_exists_extension smul_eq_self_zModFour y).1 h
  have hχ : Additive.toMul (H1EquivOfSmulEqSelf
      (fun (n : twoSubgroup) (m : ZMod 2) ↦ smul_eq_self_zModFour n m) (y : H1 _ _)) = 1 := by
    ext n
    rw [← hψ]
    rcases eq_one_or_eq_twoGenerator n with rfl | rfl
    · simp
    · simpa using map_ofAdd_two_zModFour ψ
  apply Subtype.ext
  apply (H1EquivOfSmulEqSelf
    (fun (n : twoSubgroup) (m : ZMod 2) ↦ smul_eq_self_zModFour n m)).injective
  simp only [ZeroMemClass.coe_zero, map_zero]
  exact congrArg Additive.ofMul hχ

/-- The character `charTwoZModFour` is invariant under conjugation, `ℤ/4` being abelian. -/
theorem charTwoZModFour_conjNormal (g : Multiplicative (ZMod 4)) (n : twoSubgroup) :
    charTwoZModFour.toMonoidHom (MulAut.conjNormal g n) = charTwoZModFour.toMonoidHom n := by
  congr 1
  exact Subtype.ext (by simp [MulAut.conjNormal_apply, mul_inv_cancel_comm])

/-- **The transgression of the nonzero character of `2ℤ/4` is the class of the extension**
`0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`: for every section `σ` of `ℤ/4 → ℤ/4 ⧸ 2ℤ/4`, it is the class of the
factor set `(a, b) ↦ σ a * σ b * (σ (a * b))⁻¹` of `σ`, read in `ℤ/2` through `charTwoZModFour`.
With coefficients `ℤ/2` the sign of `discreteTransgression_eq_neg_factorSetCocycle` disappears. -/
theorem discreteTransgression_classTwoZModFour_eq_factorSetCocycle
    (σ : twoSubgroup.quotientExtension.Section) :
    discreteTransgression (Multiplicative (ZMod 4)) (ZMod 2) twoSubgroup classTwoZModFour =
      (factorSetCocycle smul_eq_self_zModFour σ charTwoZModFour.toMonoidHom
        charTwoZModFour_conjNormal : H2 _ _) := by
  rw [discreteTransgression_eq_neg_factorSetCocycle smul_eq_self_zModFour σ,
    ← QuotientAddGroup.mk_neg]
  congr 1
  refine Subtype.ext (funext fun p => Subtype.ext ?_)
  simp only [AddSubgroup.coe_neg, Pi.neg_apply, coe_factorSetCocycle_apply]
  simp [classTwoZModFour, ZMod.neg_eq_self_mod_two]

/-- **The class of the extension `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0` is nonzero**: the class of the factor
set of any section, read in `ℤ/2`, is the transgression of the nonzero character of `2ℤ/4`. -/
theorem factorSetCocycle_charTwoZModFour_ne_zero (σ : twoSubgroup.quotientExtension.Section) :
    (factorSetCocycle smul_eq_self_zModFour σ charTwoZModFour.toMonoidHom
      charTwoZModFour_conjNormal : H2 (Multiplicative (ZMod 4) ⧸ twoSubgroup)
        (FixedPoints.addSubgroup twoSubgroup (ZMod 2))) ≠ 0 := by
  rw [← discreteTransgression_classTwoZModFour_eq_factorSetCocycle]
  exact discreteTransgression_classTwoZModFour_ne_zero

/-- **`H²(ℤ/4 ⧸ 2ℤ/4, ℤ/2)` has two elements**, so the class of the extension is its generator. The
cyclic computation `explicitH2CyclicEquiv` identifies it with `H⁰ / N(H⁰)`; the action is trivial
and the norm is multiplication by `2`, which is zero. -/
theorem natCard_H2_quotient_twoSubgroup :
    Nat.card (H2 (Multiplicative (ZMod 4) ⧸ twoSubgroup)
      (FixedPoints.addSubgroup twoSubgroup (ZMod 2))) = 2 := by
  classical
  let Q := Multiplicative (ZMod 4) ⧸ twoSubgroup
  have : DiscreteTopology Q := QuotientGroup.discreteTopology (isOpen_discrete _)
  let _ : Fintype Q := Fintype.ofFinite Q
  have hQ : Nat.card Q = 2 := index_twoSubgroup
  have hg : ∀ x : Q, x ∈ Subgroup.zpowers ((ofAdd 1 : Multiplicative (ZMod 4)) : Q) := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      refine ⟨((Multiplicative.toAdd g).val : ℤ), ?_⟩
      dsimp only
      rw [← QuotientGroup.mk_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_natCast,
        ZMod.natCast_zmod_val, ofAdd_toAdd]
  have htriv : ∀ (q : Q) (m : FixedPoints.addSubgroup twoSubgroup (ZMod 2)), q • m = m :=
    quotient_smul_fixedPoints_addSubgroup_eq_of_smul_eq smul_eq_self_zModFour
  have hnorm : (groupNorm Q (FixedPoints.addSubgroup twoSubgroup (ZMod 2))).range = ⊥ := by
    refine (AddSubgroup.eq_bot_iff_forall _).2 fun m ⟨m', hm'⟩ => ?_
    rw [← hm', groupNorm_apply]
    simp only [htriv, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hQ]
    refine Subtype.ext ?_
    simp only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero]
    generalize (m' : ZMod 2) = a
    revert a
    decide
  rw [Nat.card_congr (explicitH2CyclicEquiv Q _ _ hg).toEquiv, hnorm,
    AddSubgroup.bot_addSubgroupOf, Nat.card_congr QuotientAddGroup.quotientBot.toEquiv]
  have htop : H0 Q (FixedPoints.addSubgroup twoSubgroup (ZMod 2)) = ⊤ :=
    (AddSubgroup.eq_top_iff' _).2 fun m q => htriv q m
  have htop' : FixedPoints.addSubgroup twoSubgroup (ZMod 2) = ⊤ :=
    (AddSubgroup.eq_top_iff' _).2 fun m n => smul_eq_self_zModFour n m
  rw [htop, Nat.card_congr AddSubgroup.topEquiv.toEquiv, htop',
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_zmod]

/-! ### `ℤ/2 × ℤ/2 ⊃ ℤ/2 × 0` -/

/-- The Klein four-group `ℤ/2 × ℤ/2`, written multiplicatively. -/
abbrev KleinFour : Type := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

/-- The trivial action of `ℤ/2 × ℤ/2` on `ℤ/2`. -/
local instance trivialActionKleinFour : DistribMulAction KleinFour (ZMod 2) :=
  trivialZModAction 2 _

/-- The trivial action of `ℤ/2 × ℤ/2` on `ℤ/2` is continuous for the discrete topologies. -/
local instance continuousSMulKleinFour : ContinuousSMul KleinFour (ZMod 2) :=
  ⟨continuous_of_discreteTopology⟩

theorem smul_eq_self_kleinFour (g : KleinFour) (m : ZMod 2) : g • m = m := rfl

/-- The first factor `ℤ/2 × 0` of `ℤ/2 × ℤ/2`. -/
abbrev firstFactor : Subgroup KleinFour := (MonoidHom.inl _ _).range

/-- The first projection retracts `ℤ/2 × ℤ/2` onto `ℤ/2 × 0`. -/
def firstFactorRetraction : KleinFour →* firstFactor :=
  (MonoidHom.inl (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).rangeRestrict.comp
    (MonoidHom.fst _ _)

@[simp]
theorem firstFactorRetraction_apply (n : firstFactor) : firstFactorRetraction n = n := by
  obtain ⟨_, a, rfl⟩ := n
  ext <;> simp [firstFactorRetraction]

/-- **Every transgression of `ℤ/2 × 0 ⊂ ℤ/2 × ℤ/2` vanishes**, since the first factor is a
retract. -/
theorem discreteTransgression_eq_zero_kleinFour
    (y : H1ConjInvariants KleinFour (ZMod 2) firstFactor) :
    discreteTransgression KleinFour (ZMod 2) firstFactor y = 0 :=
  discreteTransgression_eq_zero_of_retraction smul_eq_self_kleinFour firstFactorRetraction
    firstFactorRetraction_apply y

/-- The nonzero character of `ℤ/2 × 0`, the restriction of the first projection. -/
def charFirstFactor : firstFactor →ₜ* Multiplicative (ZMod 2) where
  toMonoidHom := (MonoidHom.fst _ _).comp firstFactor.subtype
  continuous_toFun := continuous_of_discreteTopology

@[simp]
theorem charFirstFactor_apply (n : firstFactor) : charFirstFactor n = (n : KleinFour).1 := (rfl)

theorem charFirstFactor_ne_one : charFirstFactor ≠ 1 := fun h ↦ by
  have h1 := DFunLike.congr_fun h ⟨MonoidHom.inl _ _ (ofAdd 1), ofAdd 1, rfl⟩
  simp only [charFirstFactor_apply, ContinuousMonoidHom.coe_one, Pi.one_apply,
    MonoidHom.inl_apply] at h1
  exact absurd h1 (by decide)

/-- **The nonzero character of `ℤ/2 × 0` has an invariant class with vanishing transgression**,
unlike the nonzero character of `2ℤ/4 ⊂ ℤ/4`. -/
theorem exists_ne_zero_discreteTransgression_eq_zero_kleinFour :
    ∃ y : H1ConjInvariants KleinFour (ZMod 2) firstFactor,
      Additive.toMul (H1EquivOfSmulEqSelf
        (fun (n : firstFactor) (m : ZMod 2) ↦ smul_eq_self_kleinFour n m) (y : H1 _ _)) =
          charFirstFactor ∧ y ≠ 0 ∧ discreteTransgression KleinFour (ZMod 2) firstFactor y = 0 := by
  refine ⟨⟨(H1EquivOfSmulEqSelf (fun (n : firstFactor) (m : ZMod 2) ↦
      smul_eq_self_kleinFour n m)).symm (Additive.ofMul charFirstFactor),
    mem_H1ConjInvariants_of_smul_eq_self_of_le_center smul_eq_self_kleinFour
      (le_top.trans_eq CommGroup.center_eq_top.symm) _⟩, by simp,
    fun h ↦ charFirstFactor_ne_one ?_, discreteTransgression_eq_zero_kleinFour _⟩
  apply Additive.ofMul.injective
  apply (H1EquivOfSmulEqSelf
    (fun (n : firstFactor) (m : ZMod 2) ↦ smul_eq_self_kleinFour n m)).symm.injective
  simpa using congrArg Subtype.val h

end TauCeti.Examples.DiscreteTransgression
