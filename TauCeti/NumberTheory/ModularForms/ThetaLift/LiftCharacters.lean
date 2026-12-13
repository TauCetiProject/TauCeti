/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Tame
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Archimedean

/-!
# Characters of the lifts in a theta chain

Starting with the character of weight `-(κ + g)`, the splitting character of weight one,
and the weight-zero level character, form the character of lift `j`. The splitting character
lowers the weight by `2 * j * g`, while the level character contributes the `j`-th power of its
residue characters. The evaluation formulas apply on norm-one ideles with integral finite
components at which the initial and splitting characters equal their pure weight factors.
There, a weight-zero twist preserves the weight, and the tame factor is the product of the
powered residue characters over the union of the level and twist moduli.

The construction and the weight and tame formulas follow `New.Data.untwistedLiftChar`,
`New.Data.untwistedLiftChar_hasWeight`, `New.Data.liftTamePart`, `New.Data.hasWeight_liftChar`,
and `New.Data.chainChar` in [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/LevelAndTwists.lean
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField
open IsDedekindDomain.FiniteAdeleRing (integralUnits)
open TauCeti.GlobalNumberFields

namespace TauCeti.ThetaLift

section General

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- At lift `j`, multiply the initial character by `j` copies of the level character and of the
splitting character raised to minus twice the half-gap. -/
noncomputable def untwistedLiftCharacter (g j : ℕ) (μ υ χ : G →ₜ* Circle) : G →ₜ* Circle :=
  μ * (υ ^ (-(2 * (g : ℤ))) * χ) ^ j

/-- Evaluation of the untwisted character in terms of the three input characters. -/
@[simp] theorem untwistedLiftCharacter_apply (g j : ℕ) (μ υ χ : G →ₜ* Circle) (x : G) :
    untwistedLiftCharacter g j μ υ χ x = μ x * ((υ x) ^ (-(2 * (g : ℤ))) * χ x) ^ j := by
  simp [untwistedLiftCharacter, pow_apply, ContinuousMonoidHom.zpow_apply]

/-- At index zero the lift-character formula recovers the initial character. -/
@[simp] theorem untwistedLiftCharacter_zero (g : ℕ) (μ υ χ : G →ₜ* Circle) :
    untwistedLiftCharacter g 0 μ υ χ = μ := by
  simp [untwistedLiftCharacter]

/-- The lift character is trivial where its three input characters are trivial. -/
theorem untwistedLiftCharacter_apply_eq_one (g j : ℕ) {μ υ χ : G →ₜ* Circle} {x : G}
    (hμ : μ x = 1) (hυ : υ x = 1) (hχ : χ x = 1) : untwistedLiftCharacter g j μ υ χ x = 1 := by
  simp [hμ, hυ, hχ]

end General

variable {E : Type*} [Field E] [NumberField E]

local notation "E⁺" => maximalRealSubfield E
local notation "U" => normOneIdeles E⁺ E

/-- The lift character is trivial at a principal norm-one idele where the initial and
splitting characters are both trivial. -/
theorem untwistedLiftCharacter_apply_principal (g j : ℕ) {μ υ : U →ₜ* Circle}
    {Q : Finset (HeightOneSpectrum (𝓞 E))} (χ : NormOneTameCharacter E⁺ E Q)
    (x : U) (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) (hμ : μ x = 1) (hυ : υ x = 1) :
    untwistedLiftCharacter g j μ υ χ.toContinuousMonoidHom x = 1 :=
  untwistedLiftCharacter_apply_eq_one g j hμ hυ (χ.apply_principal x hx)

/-- The local residue product of the `j`-th power of the level character and the `n`-th power
of the twist, extended by one outside their respective moduli. See
`untwistedLiftCharacter_mul_twist_apply_integral` for when this gives the lift's tame factor. -/
noncomputable def liftTamePart (j n : ℕ) {Q R : Finset (HeightOneSpectrum (𝓞 E))}
    (χ : NormOneTameCharacter E⁺ E Q) (ξ : NormOneTameCharacter E⁺ E R)
    (w : HeightOneSpectrum (𝓞 E)) :
    (IsLocalRing.ResidueField (w.adicCompletionIntegers E))ˣ →* Circle :=
  ((χ ^ j).mulUnion (ξ ^ n)).residueCharacterAt w

/-- At a residue unit, evaluate the powered level and twist characters and multiply. -/
@[simp] theorem liftTamePart_apply (j n : ℕ) {Q R : Finset (HeightOneSpectrum (𝓞 E))}
    (χ : NormOneTameCharacter E⁺ E Q) (ξ : NormOneTameCharacter E⁺ E R)
    (w : HeightOneSpectrum (𝓞 E)) (u : (IsLocalRing.ResidueField (w.adicCompletionIntegers E))ˣ) :
    liftTamePart j n χ ξ w u = (χ.residueCharacterAt w u) ^ j * (ξ.residueCharacterAt w u) ^ n := by
  simp [liftTamePart, MonoidHom.mul_apply, MonoidHom.pow_apply]

/-- Outside the level modulus, only the twist contributes to the local character. -/
@[simp] theorem liftTamePart_of_notMem_left (j n : ℕ) {Q R : Finset (HeightOneSpectrum (𝓞 E))}
    (χ : NormOneTameCharacter E⁺ E Q) (ξ : NormOneTameCharacter E⁺ E R)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ Q) :
    liftTamePart j n χ ξ w = ξ.residueCharacterAt w ^ n := by
  simp [liftTamePart, hw]

/-- Outside the twist modulus, only the level character contributes to the local character. -/
@[simp] theorem liftTamePart_of_notMem_right (j n : ℕ) {Q R : Finset (HeightOneSpectrum (𝓞 E))}
    (χ : NormOneTameCharacter E⁺ E Q) (ξ : NormOneTameCharacter E⁺ E R)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ R) :
    liftTamePart j n χ ξ w = χ.residueCharacterAt w ^ j := by
  simp [liftTamePart, hw]

variable [IsCMField E]

/-- On an idele with integral finite part the untwisted lift has weight
`-(κ + (2 * j + 1) * g)` and tame part the `j`-th power of the level character's tame part.
The premises give the initial and splitting character values on that idele, with no tame factor. -/
theorem untwistedLiftCharacter_apply_integral {μ υ : U →ₜ* Circle}
    {Q : Finset (HeightOneSpectrum (𝓞 E))} (χ : NormOneTameCharacter E⁺ E Q)
    (κ : InfinitePlace E → ℕ) (g j : ℕ) (x : U)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E)
    (hμ : μ x = normOneWeightCharacter (fun v ↦ -((κ v : ℤ) + g))
      ⟨x.val, mem_normOneIdeles_iff.mp x.property⟩)
    (hυ : υ x = normOneWeightCharacter (fun _ : InfinitePlace E ↦ 1)
      ⟨x.val, mem_normOneIdeles_iff.mp x.property⟩) :
    untwistedLiftCharacter g j μ υ χ.toContinuousMonoidHom x =
      normOneWeightCharacter (fun v ↦ -((κ v : ℤ) + (2 * (j : ℤ) + 1) * g))
        ⟨x.val, mem_normOneIdeles_iff.mp x.property⟩ *
        ∏ w : Q, (χ.residueCharacter w
          (w.val.integralUnitsReduction ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩)) ^ j := by
  let e (v : InfinitePlace E) : ℤ := -((κ v : ℤ) + g)
  let f (_ : InfinitePlace E) : ℤ := 1
  have hweight : e + (-(2 * (g : ℤ)) * j) • f =
      fun v ↦ -((κ v : ℤ) + (2 * (j : ℤ) + 1) * g) := by
    funext v
    simp only [e, f, Pi.add_apply, Pi.smul_apply, Int.zsmul_eq_mul]
    ring
  have harch := congrArg (fun a ↦ normOneWeightCharacter a
    ⟨x.val, mem_normOneIdeles_iff.mp x.property⟩) hweight
  simp only [normOneWeightCharacter_add, normOneWeightCharacter_zsmul, zpow_mul, zpow_natCast,
    mul_apply, ContinuousMonoidHom.zpow_apply,
    pow_apply] at harch
  calc
    _ = (μ x * ((υ x) ^ (-(2 * (g : ℤ)))) ^ j) * (χ.toContinuousMonoidHom x) ^ j := by
      simp only [untwistedLiftCharacter_apply, mul_pow, mul_assoc]
    _ = _ := congrArg₂ (· * ·) (by simpa only [hμ, hυ] using harch)
      (by rw [χ.apply_integral x hx, Finset.prod_pow])

open scoped Classical in
/-- At a norm-one idele with integral finite part where the initial and splitting values equal
their pure weight factors, twisting lift `j` by the `n`-th power of a weight-zero tame character
preserves the weight. The tame factor is the product of `liftTamePart j n χ ξ` over the union of
the two moduli. Here `n = 1` is a single twist and `n = j` is the twist at step `j` of the chain. -/
theorem untwistedLiftCharacter_mul_twist_apply_integral {μ υ : U →ₜ* Circle}
    {Q R : Finset (HeightOneSpectrum (𝓞 E))} (χ : NormOneTameCharacter E⁺ E Q)
    (ξ : NormOneTameCharacter E⁺ E R) (κ : InfinitePlace E → ℕ) (g j n : ℕ) (x : U)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E)
    (hμ : μ x = normOneWeightCharacter (fun v ↦ -((κ v : ℤ) + g))
      ⟨x.val, mem_normOneIdeles_iff.mp x.property⟩)
    (hυ : υ x = normOneWeightCharacter (fun _ : InfinitePlace E ↦ 1)
      ⟨x.val, mem_normOneIdeles_iff.mp x.property⟩) :
    (untwistedLiftCharacter g j μ υ χ.toContinuousMonoidHom * (ξ ^ n).toContinuousMonoidHom) x =
      normOneWeightCharacter (fun v ↦ -((κ v : ℤ) + (2 * (j : ℤ) + 1) * g))
        ⟨x.val, mem_normOneIdeles_iff.mp x.property⟩ *
        ∏ w ∈ Q ∪ R, liftTamePart j n χ ξ w
          (w.integralUnitsReduction ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩) := by
  have hlevel := (χ ^ j).apply_integral x hx
  simp only [NormOneTameCharacter.toContinuousMonoidHom_pow, pow_apply,
    NormOneTameCharacter.residueCharacter_pow, MonoidHom.pow_apply] at hlevel
  have hunion := ((χ ^ j).mulUnion (ξ ^ n)).apply_integral_of_subset
    (S := Q ∪ R) Finset.Subset.rfl x hx
  simp only [NormOneTameCharacter.toContinuousMonoidHom_mulUnion, mul_apply,
    NormOneTameCharacter.toContinuousMonoidHom_pow χ, pow_apply] at hunion
  have htame := (congrArg (· * (ξ ^ n).toContinuousMonoidHom x) hlevel).symm.trans hunion
  simp only [mul_apply, mul_assoc,
    untwistedLiftCharacter_apply_integral χ κ g j x hx hμ hυ]
  refine congrArg (_ * ·) ?_
  rw [← Finset.prod_coe_sort (Q ∪ R)]
  simpa only [liftTamePart] using htame

end TauCeti.ThetaLift
