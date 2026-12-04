/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.TrivialAction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression.Character
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression.Cyclic

/-!
# Check: prescribed restriction to `2ℤ ⊂ ℤ` and the transgression

A Check of lifting through a finite central isogeny with prescribed restriction, in rank one
with `q` trivial: `G = ℤ`, `N = 2ℤ` and `ρ_N(2) = -1`. A lift of `q` restricting to `ρ_N` on `N`
is a homomorphism `ρ' : ℤ → D` with `ρ'(1)² = -1`. It exists for `D = μ₄` and not for `D = μ₂`,
and correspondingly the transgression of `χ = ρ_N` vanishes for `μ₄` and not for `μ₂`.

The cyclic groups are written additively, `μ₄ ≅ ℤ/4` and `μ₂ ≅ ℤ/2` with `-1` corresponding to
`2` and to `1`, and `ℤ` acts trivially. So `χ` is the character `2k ↦ 2k` of `2ℤ` into `ℤ/4`, the
restriction of reduction modulo `4`, and the character `2k ↦ k` into `ℤ/2`. By the character
criterion `TauCeti.ContCohomology.discreteTransgression_eq_zero_iff_exists_extension`, the
transgression `tg(χ) ∈ H²(ℤ ⧸ 2ℤ, D)` vanishes exactly when `χ` extends to `ℤ`: reduction
modulo `4` extends the first, while every homomorphism `ℤ → ℤ/2` kills `2`.

Correspondingly `tg(χ)` is the class of `-1` in `H²(ℤ ⧸ 2ℤ, D) ≃ D / D²`
(`TauCeti.ContCohomology.explicitH2CyclicEquiv`): by
`TauCeti.ContCohomology.explicitH2CyclicEquiv_discreteTransgression_of_smul_eq_self` it is the
class of `χ(2)⁻¹ = (-1)⁻¹ = -1`, written `-χ(2)` additively. It is the class of `2` in
`(ℤ/4) / 2 (ℤ/4)`, which is zero, and of `1` in `ℤ/2`, which is not.

## Main results

* `TauCeti.Examples.EvenSubgroupTransgression.discreteTransgression_classZModFour`: the
  transgression of `χ` with values in `μ₄ ≅ ℤ/4` vanishes.
* `TauCeti.Examples.EvenSubgroupTransgression.discreteTransgression_classZModTwo_ne_zero`: the
  transgression of `χ` with values in `μ₂ ≅ ℤ/2` does not vanish.
* `TauCeti.Examples.EvenSubgroupTransgression.not_exists_extension_charZModTwo`: no homomorphism
  `ℤ → ℤ/2` restricts to `χ`, that is, no `ρ' : ℤ → μ₂` has `ρ'(1)² = -1`.
* `explicitH2CyclicEquiv_discreteTransgression_classZModFour` and
  `explicitH2CyclicEquiv_discreteTransgression_classZModTwo` (in the namespace
  `TauCeti.Examples.EvenSubgroupTransgression`): `tg(χ)` is the class of `-1` in `D / D²`.
-/

public section

noncomputable section

open Multiplicative TauCeti.ContCohomology

namespace TauCeti.Examples.EvenSubgroupTransgression

/-- The subgroup `2ℤ` of `ℤ`, written multiplicatively. -/
abbrev evenSubgroup : Subgroup (Multiplicative ℤ) :=
  Subgroup.zpowers (ofAdd 2)

theorem two_dvd_toAdd (n : evenSubgroup) : (2 : ℤ) ∣ toAdd (n : Multiplicative ℤ) := by
  obtain ⟨_, k, rfl⟩ := n
  exact ⟨k, by simp [mul_comm]⟩

/-- The generator `2` of `2ℤ`. -/
abbrev two : evenSubgroup :=
  ⟨ofAdd 2, Subgroup.mem_zpowers _⟩

/-! ### `D = μ₄ ≅ ℤ/4` -/

/-- The trivial action of `ℤ` on `ℤ/4`. -/
local instance trivialActionZModFour : DistribMulAction (Multiplicative ℤ) (ZMod 4) :=
  trivialZModAction 4 _

/-- The trivial action of `ℤ` on `ℤ/4` is continuous for the discrete topologies. -/
local instance continuousSMulZModFour : ContinuousSMul (Multiplicative ℤ) (ZMod 4) :=
  ⟨continuous_of_discreteTopology⟩

theorem smul_eq_self_zModFour (g : Multiplicative ℤ) (m : ZMod 4) : g • m = m := rfl

/-- Reduction modulo `4`, `ℤ → ℤ/4`. -/
def reduceFour : Multiplicative ℤ →* Multiplicative (ZMod 4) :=
  (Int.castAddHom (ZMod 4)).toMultiplicative

@[simp]
theorem reduceFour_apply (n : Multiplicative ℤ) : reduceFour n = ofAdd ((toAdd n : ℤ) : ZMod 4) :=
  (rfl)

/-- The character `χ : 2ℤ → μ₄ ≅ ℤ/4`, `2k ↦ 2k`, with `χ(2) = 2`, the element corresponding to
`-1 ∈ μ₄`. -/
def charZModFour : evenSubgroup →ₜ* Multiplicative (ZMod 4) where
  toMonoidHom := reduceFour.comp evenSubgroup.subtype
  continuous_toFun := continuous_of_discreteTopology

@[simp]
theorem charZModFour_apply (n : evenSubgroup) : charZModFour n = reduceFour n :=
  (rfl)

theorem charZModFour_two : charZModFour two = ofAdd 2 := by
  simp

/-- The class of `charZModFour` in `H¹(2ℤ, ℤ/4)`, invariant under conjugation by `ℤ`. -/
def classZModFour : H1ConjInvariants (Multiplicative ℤ) (ZMod 4) evenSubgroup :=
  ⟨(H1EquivOfSmulEqSelf (fun (n : evenSubgroup) (m : ZMod 4) ↦ smul_eq_self_zModFour n m)).symm
      (Additive.ofMul charZModFour),
    mem_H1ConjInvariants_of_smul_eq_self_of_le_center smul_eq_self_zModFour
      (le_top.trans_eq CommGroup.center_eq_top.symm) _⟩

/-- **For `D = μ₄` the transgression of `χ` vanishes**: reduction modulo `4` extends `χ`, that is,
`ρ'(1) = i` has `ρ'(1)² = -1`. -/
theorem discreteTransgression_classZModFour :
    discreteTransgression (Multiplicative ℤ) (ZMod 4) evenSubgroup classZModFour = 0 := by
  rw [discreteTransgression_eq_zero_iff_exists_extension smul_eq_self_zModFour]
  exact ⟨reduceFour, fun n ↦ by simp [classZModFour]⟩

/-! ### `D = μ₂ ≅ ℤ/2` -/

/-- The trivial action of `ℤ` on `ℤ/2`. -/
local instance trivialActionZModTwo : DistribMulAction (Multiplicative ℤ) (ZMod 2) :=
  trivialZModAction 2 _

/-- The trivial action of `ℤ` on `ℤ/2` is continuous for the discrete topologies. -/
local instance continuousSMulZModTwo : ContinuousSMul (Multiplicative ℤ) (ZMod 2) :=
  ⟨continuous_of_discreteTopology⟩

theorem smul_eq_self_zModTwo (g : Multiplicative ℤ) (m : ZMod 2) : g • m = m := rfl

/-- The character `χ : 2ℤ → μ₂ ≅ ℤ/2`, `2k ↦ k`, with `χ(2) = 1`, the element corresponding to
`-1 ∈ μ₂`. -/
def charZModTwo : evenSubgroup →ₜ* Multiplicative (ZMod 2) where
  toFun n := ofAdd (((toAdd (n : Multiplicative ℤ) / 2 : ℤ)) : ZMod 2)
  map_one' := by simp
  map_mul' n n' := by
    simp only [Subgroup.coe_mul, toAdd_mul, ← ofAdd_add, Int.add_ediv_of_dvd_left (two_dvd_toAdd n),
      Int.cast_add]
  continuous_toFun := continuous_of_discreteTopology

@[simp]
theorem charZModTwo_apply (n : evenSubgroup) :
    charZModTwo n = ofAdd ((toAdd (n : Multiplicative ℤ) / 2 : ℤ) : ZMod 2) :=
  (rfl)

theorem charZModTwo_two : charZModTwo two = ofAdd 1 := by
  simp

/-- The class of `charZModTwo` in `H¹(2ℤ, ℤ/2)`, invariant under conjugation by `ℤ`. -/
def classZModTwo : H1ConjInvariants (Multiplicative ℤ) (ZMod 2) evenSubgroup :=
  ⟨(H1EquivOfSmulEqSelf (fun (n : evenSubgroup) (m : ZMod 2) ↦ smul_eq_self_zModTwo n m)).symm
      (Additive.ofMul charZModTwo),
    mem_H1ConjInvariants_of_smul_eq_self_of_le_center smul_eq_self_zModTwo
      (le_top.trans_eq CommGroup.center_eq_top.symm) _⟩

/-- **No `ρ' : ℤ → μ₂` restricts to `χ`**: every homomorphism `ℤ → ℤ/2` kills `2`, since
`x + x = 0` in `ℤ/2`, while `χ(2) = 1`. -/
theorem not_exists_extension_charZModTwo :
    ¬ ∃ ψ : Multiplicative ℤ →* Multiplicative (ZMod 2),
      ∀ n : evenSubgroup, ψ n = charZModTwo n := by
  rintro ⟨ψ, hψ⟩
  have h := hψ two
  have htwo : ((two : evenSubgroup) : Multiplicative ℤ) = ofAdd 1 * ofAdd 1 := by
    rw [← ofAdd_add]; norm_num
  rw [charZModTwo_two, htwo, map_mul] at h
  generalize ψ (ofAdd 1) = x at h
  induction x using Multiplicative.rec with
  | ofAdd a => revert a h; decide

/-- **For `D = μ₂` the transgression of `χ` does not vanish.** -/
theorem discreteTransgression_classZModTwo_ne_zero :
    discreteTransgression (Multiplicative ℤ) (ZMod 2) evenSubgroup classZModTwo ≠ 0 := by
  rw [Ne, discreteTransgression_eq_zero_iff_exists_extension smul_eq_self_zModTwo]
  simpa [classZModTwo] using not_exists_extension_charZModTwo

/-! ### The transgression in `H²(ℤ ⧸ 2ℤ, D) ≃ D / D²` -/

/-- The generator `1 + 2ℤ` of `ℤ ⧸ 2ℤ`. -/
abbrev oneMod : Multiplicative ℤ ⧸ evenSubgroup :=
  ((ofAdd 1 : Multiplicative ℤ) : Multiplicative ℤ ⧸ evenSubgroup)

theorem mem_zpowers_oneMod (q : Multiplicative ℤ ⧸ evenSubgroup) :
    q ∈ Subgroup.zpowers oneMod := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    refine ⟨toAdd x, ?_⟩
    dsimp only
    rw [ ← QuotientGroup.mk_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

theorem oneMod_pow_two : oneMod ^ 2 = 1 := by
  rw [oneMod, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact ⟨1, by simp [← ofAdd_nsmul]⟩

theorem orderOf_oneMod : orderOf oneMod = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime oneMod_pow_two ?_
  rw [Ne, oneMod, QuotientGroup.eq_one_iff, Subgroup.mem_zpowers_iff]
  rintro ⟨k, hk⟩
  have h := congrArg toAdd hk
  simp only [← ofAdd_zsmul, toAdd_ofAdd, smul_eq_mul] at h
  omega

/-- `ℤ ⧸ 2ℤ` is finite: it is generated by `oneMod`, of order two. -/
instance finite_quotient_evenSubgroup : Finite (Multiplicative ℤ ⧸ evenSubgroup) :=
  haveI : Finite (Subgroup.zpowers oneMod) :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, oneMod_pow_two⟩).finite_zpowers
  Finite.of_equiv _ (Equiv.subtypeUnivEquiv mem_zpowers_oneMod)

/-- A choice of `Fintype` structure on `ℤ ⧸ 2ℤ`. -/
noncomputable local instance fintypeQuotientEvenSubgroup :
    Fintype (Multiplicative ℤ ⧸ evenSubgroup) :=
  Fintype.ofFinite _

attribute [local instance] TauCeti.continuousSMul_quotient_fixedPoints_of_discreteTopology

/-- **For `D = μ₄` the transgression of `χ` is the class of `-1`**: under
`H²(ℤ ⧸ 2ℤ, ℤ/4) ≃ (ℤ/4) / 2 (ℤ/4)`, `tg(χ)` is the class of `2`, the element corresponding to
`-1 ∈ μ₄`; it is zero since `2 = 2 · 1`. -/
theorem explicitH2CyclicEquiv_discreteTransgression_classZModFour :
    explicitH2CyclicEquiv (Multiplicative ℤ ⧸ evenSubgroup)
        (FixedPoints.addSubgroup evenSubgroup (ZMod 4)) oneMod mem_zpowers_oneMod
        (discreteTransgression (Multiplicative ℤ) (ZMod 4) evenSubgroup classZModFour) =
      QuotientAddGroup.mk ⟨⟨2, mem_fixedPoints_of_smul_eq_self smul_eq_self_zModFour _⟩,
        mem_H0_quotient_of_smul_eq_self smul_eq_self_zModFour _⟩ := by
  rw [explicitH2CyclicEquiv_discreteTransgression_of_smul_eq_self smul_eq_self_zModFour
    (ofAdd 1) mem_zpowers_oneMod classZModFour
    ((Z1EquivOfSmulEqSelf (fun (n : evenSubgroup) (m : ZMod 4) ↦ smul_eq_self_zModFour n m)).symm
      (Additive.ofMul charZModFour))
    (by simp only [classZModFour, H1EquivOfSmulEqSelf_symm_apply]), ← QuotientAddGroup.mk_neg]
  congr 1
  ext
  simp only [orderOf_oneMod, ← ofAdd_nsmul, Int.nsmul_eq_mul, Nat.cast_ofNat, mul_one,
    Z1EquivOfSmulEqSelf_symm_apply, toMul_ofMul, charZModFour_apply, reduceFour_apply, toAdd_ofAdd,
    Int.cast_ofNat, NegMemClass.coe_neg]
  decide

/-- **For `D = μ₂` the transgression of `χ` is the class of `-1`**: under
`H²(ℤ ⧸ 2ℤ, ℤ/2) ≃ (ℤ/2) / 2 (ℤ/2) = ℤ/2`, `tg(χ)` is the class of `1`, the element corresponding
to `-1 ∈ μ₂`. -/
theorem explicitH2CyclicEquiv_discreteTransgression_classZModTwo :
    explicitH2CyclicEquiv (Multiplicative ℤ ⧸ evenSubgroup)
        (FixedPoints.addSubgroup evenSubgroup (ZMod 2)) oneMod mem_zpowers_oneMod
        (discreteTransgression (Multiplicative ℤ) (ZMod 2) evenSubgroup classZModTwo) =
      QuotientAddGroup.mk ⟨⟨1, mem_fixedPoints_of_smul_eq_self smul_eq_self_zModTwo _⟩,
        mem_H0_quotient_of_smul_eq_self smul_eq_self_zModTwo _⟩ := by
  rw [explicitH2CyclicEquiv_discreteTransgression_of_smul_eq_self smul_eq_self_zModTwo
    (ofAdd 1) mem_zpowers_oneMod classZModTwo
    ((Z1EquivOfSmulEqSelf (fun (n : evenSubgroup) (m : ZMod 2) ↦ smul_eq_self_zModTwo n m)).symm
      (Additive.ofMul charZModTwo))
    (by simp only [classZModTwo, H1EquivOfSmulEqSelf_symm_apply]), ← QuotientAddGroup.mk_neg]
  congr 1
  ext
  simp [Z1EquivOfSmulEqSelf_symm_apply, orderOf_oneMod, ← ofAdd_nsmul]

end TauCeti.Examples.EvenSubgroupTransgression
