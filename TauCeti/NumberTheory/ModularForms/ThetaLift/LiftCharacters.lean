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

variable {E : Type*} [Field E] [NumberField E]

local notation "E⁺" => maximalRealSubfield E
local notation "U" =>
  MonoidHom.ker (ideleNormMap E⁺ E : IdeleGroup (𝓞 E) E →* IdeleGroup (𝓞 E⁺) E⁺)

/-- At lift `j`, multiply the initial character by `j` copies of the level character and of the
splitting character raised to minus twice the half-gap. -/
noncomputable def untwistedLiftCharacter (g j : ℕ) (μ υ : U →ₜ* Circle)
    {Q : Finset (HeightOneSpectrum (𝓞 E))} (χ : NormOneTameCharacter E⁺ E Q) : U →ₜ* Circle :=
  μ * (υ ^ (-(2 * (g : ℤ))) * χ.toContinuousMonoidHom) ^ j

/-- Evaluation of the untwisted character in terms of the three input characters. -/
@[simp] theorem untwistedLiftCharacter_apply (g j : ℕ) (μ υ : U →ₜ* Circle)
    {Q : Finset (HeightOneSpectrum (𝓞 E))} (χ : NormOneTameCharacter E⁺ E Q) (x : U) :
    untwistedLiftCharacter g j μ υ χ x =
      μ x * ((υ x) ^ (-(2 * (g : ℤ))) * χ.toContinuousMonoidHom x) ^ j := by
  simp [untwistedLiftCharacter, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply,
    ContinuousMonoidHom.zpow_apply]

/-- At index zero the lift-character formula recovers the initial character. -/
@[simp] theorem untwistedLiftCharacter_zero (g : ℕ) (μ υ : U →ₜ* Circle)
    {Q : Finset (HeightOneSpectrum (𝓞 E))} (χ : NormOneTameCharacter E⁺ E Q) :
    untwistedLiftCharacter g 0 μ υ χ = μ := by
  simp [untwistedLiftCharacter]

/-- The lift character is trivial at a principal norm-one idele where the initial and
splitting characters are both trivial. -/
theorem untwistedLiftCharacter_apply_principal (g j : ℕ) {μ υ : U →ₜ* Circle}
    {Q : Finset (HeightOneSpectrum (𝓞 E))} (χ : NormOneTameCharacter E⁺ E Q)
    (x : U) (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) (hμ : μ x = 1) (hυ : υ x = 1) :
    untwistedLiftCharacter g j μ υ χ x = 1 := by
  rw [untwistedLiftCharacter_apply, hμ, hυ, χ.apply_principal x hx]
  simp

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
    (hμ : μ x = normOneWeightCharacter (fun v ↦ -((κ v : ℤ) + g)) x)
    (hυ : υ x = normOneWeightCharacter (fun _ ↦ 1) x) :
    untwistedLiftCharacter g j μ υ χ x =
      normOneWeightCharacter (fun v ↦ -((κ v : ℤ) + (2 * (j : ℤ) + 1) * g)) x *
        ∏ w : Q, (χ.residueCharacter w
          (w.val.integralUnitsReduction ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩)) ^ j := by
  rw [untwistedLiftCharacter_apply, hμ, hυ, χ.apply_integral x hx, mul_pow, ← mul_assoc,
    ← Finset.prod_pow]
  congr 1
  let W : Multiplicative (InfinitePlace E → ℤ) →* Circle :=
    { toFun := fun e ↦ normOneWeightCharacter e.toAdd x
      map_one' := by
        simp only [toAdd_one, normOneWeightCharacter_zero, ContinuousMonoidHom.coe_one,
          Pi.one_apply]
      map_mul' := fun e f ↦ by
        simp only [toAdd_mul, normOneWeightCharacter_add, ContinuousMonoidHom.mul_apply] }
  let a : InfinitePlace E → ℤ := fun v ↦ -((κ v : ℤ) + g)
  let b : InfinitePlace E → ℤ := fun _ ↦ 1
  -- Fold the evaluations into `W (Multiplicative.ofAdd _)` so `map_zpow` and `map_mul` can
  -- combine them. By definition, `W (Multiplicative.ofAdd e)` is `normOneWeightCharacter e x`.
  change W (Multiplicative.ofAdd a) * (W (Multiplicative.ofAdd b) ^ _) ^ j =
    W (Multiplicative.ofAdd (fun v ↦ -((κ v : ℤ) + (2 * (j : ℤ) + 1) * g)))
  rw [← zpow_natCast _ j, ← zpow_mul, ← map_zpow, ← ofAdd_zsmul, ← map_mul]
  apply congrArg (fun e : InfinitePlace E → ℤ ↦ W (Multiplicative.ofAdd e))
  funext v
  simp [a, b]
  ring

open scoped Classical in
/-- At a norm-one idele with integral finite part where the initial and splitting values equal
their pure weight factors, twisting lift `j` by the `n`-th power of a weight-zero tame character
preserves the weight. The tame factor is the product of `liftTamePart j n χ ξ` over the union of
the two moduli. Here `n = 1` is a single twist and `n = j` is the twist at step `j` of the chain. -/
theorem untwistedLiftCharacter_mul_twist_apply_integral {μ υ : U →ₜ* Circle}
    {Q R : Finset (HeightOneSpectrum (𝓞 E))} (χ : NormOneTameCharacter E⁺ E Q)
    (ξ : NormOneTameCharacter E⁺ E R) (κ : InfinitePlace E → ℕ) (g j n : ℕ) (x : U)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E)
    (hμ : μ x = normOneWeightCharacter (fun v ↦ -((κ v : ℤ) + g)) x)
    (hυ : υ x = normOneWeightCharacter (fun _ ↦ 1) x) :
    (untwistedLiftCharacter g j μ υ χ * (ξ ^ n).toContinuousMonoidHom) x =
      normOneWeightCharacter (fun v ↦ -((κ v : ℤ) + (2 * (j : ℤ) + 1) * g)) x *
        ∏ w ∈ Q ∪ R, liftTamePart j n χ ξ w
          (w.integralUnitsReduction ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩) := by
  rw [ContinuousMonoidHom.mul_apply, untwistedLiftCharacter_apply_integral χ κ g j x hx hμ hυ,
    mul_assoc]
  congr 1
  have hχ := (χ ^ j).apply_integral x hx
  simp only [NormOneTameCharacter.residueCharacter_pow, MonoidHom.pow_apply] at hχ
  rw [← hχ, ← ContinuousMonoidHom.mul_apply, ← NormOneTameCharacter.toContinuousMonoidHom_mulUnion,
    NormOneTameCharacter.apply_integral _ x hx,
    ← Finset.prod_coe_sort (Q ∪ R) (fun w ↦ liftTamePart j n χ ξ w
      (w.integralUnitsReduction ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩))]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [liftTamePart, NormOneTameCharacter.residueCharacterAt_of_mem _ w.property]

end TauCeti.ThetaLift
