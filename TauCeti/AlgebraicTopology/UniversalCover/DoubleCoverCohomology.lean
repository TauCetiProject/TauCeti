/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Basic
public import TauCeti.Data.ZMod.IntUnitsPower
import TauCeti.Data.ZMod.Two
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.ULift
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.DegreeOne
public import TauCeti.AlgebraicTopology.Cohomology.Bockstein
public import TauCeti.Algebra.Category.ModuleCat.ZModCoefficientSequence
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.Linear

/-!
# The integral cohomology torsion of a simply connected double cover

The marked Hurewicz isomorphism of a regular cover with simply connected total space and
cyclic deck group of order two identifies its actual integral first singular homology with
`ZMod 2`. Its mod-two character supplies the integral Bockstein class.

The coefficient comparisons use the canonical `ModuleCat.instLinear` structure. Consumers
specializing the generic Kronecker or Bockstein APIs to integers should select this structure
locally, as this module does, rather than the other integer-linear category instance.

## References

J. P. May, *A Concise Course in Algebraic Topology* (1999), Chapters 3, 15, 17 and 22,
printed pages 29, 117–118, 134 and 185. The concrete Enriques covering and identification
of its canonical class are separate geometric prerequisites.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology

universe u

namespace TauCeti.DoubleCover

attribute [local instance 2000] ModuleCat.instLinear

variable {E B : TopCat.{u}} {p : E → B} {x : B}

/-- The marked fundamental-group comparison of a regular simply connected double cover. -/
def fundamentalGroupEquiv [SimplyConnectedSpace E] (hreg : Deck.IsRegular p)
    (hp : IsCoveringMap p) (e : p ⁻¹' {x}) (d : deck p ≃* Multiplicative (ZMod 2)) :
    FundamentalGroup B x ≃* Multiplicative (ZMod 2) :=
  (hreg.fundamentalGroupEquiv hp e).trans
    ((MulOpposite.unopMulEquivOfComm (fun a b => d.injective (by simp [mul_comm]))).trans d)

/-- The actual integral first singular homology of the base, with its marked deck character. -/
def homologyOneEquiv [SimplyConnectedSpace E]
    (hreg : Deck.IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x})
    (d : deck p ≃* Multiplicative (ZMod 2)) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj B ≃ₗ[ℤ] ZMod 2 := by
  letI : PathConnectedSpace B := hreg.1.pathConnectedSpace hp.continuous
  let f := fundamentalGroupEquiv hreg hp e d
  let _ : CommGroup (FundamentalGroup B x) :=
    { mul_comm := fun a b => f.injective (by simp [mul_comm]) }
  let a : Additive (FundamentalGroup B x) ≃+ ZMod 2 :=
    { toFun := fun g => (f g.toMul).toAdd
      invFun := fun z => Additive.ofMul (f.symm (Multiplicative.ofAdd z))
      left_inv := fun g => by simp
      right_inv := fun z => by simp
      map_add' := fun g h => by simp }
  exact ((HurewiczOne.hurewiczHomologyUliftAddEquiv x).symm.trans
    ((Group.Abelianization.equivOfComm (H := FundamentalGroup B x)).symm.toAdditive.trans
      a)).toIntLinearEquiv

/-- The marked isomorphism sends the actual singular class of a loop to its deck character. -/
theorem homologyOneEquiv_loop [SimplyConnectedSpace E]
    (hreg : Deck.IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x})
    (d : deck p ≃* Multiplicative (ZMod 2)) (γ : Path x x) :
    homologyOneEquiv hreg hp e d
      ((B.singularHomologyUliftAddEquiv.{u, 0} ℤ 1).symm
        (HurewiczOne.H₁AddEquivHomology (ULift.{u} ℤ) B
          (HurewiczOne.loopClass (ULift.{u} ℤ) γ))) =
      (fundamentalGroupEquiv hreg hp e d
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd := by
  let : PathConnectedSpace B := hreg.1.pathConnectedSpace hp.continuous
  let f := fundamentalGroupEquiv hreg hp e d
  let _ : CommGroup (FundamentalGroup B x) :=
    { mul_comm := fun a b => f.injective (by simp [mul_comm]) }
  dsimp [homologyOneEquiv, AddEquiv.toIntLinearEquiv]
  rw [← HurewiczOne.hurewiczHomologyUliftAddEquiv_ofMul_of_mk]
  simp only [AddEquiv.symm_apply_apply]
  change (fundamentalGroupEquiv hreg hp e d
    (Group.Abelianization.equivOfComm.symm (Group.Abelianization.of
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))).toAdd = _
  rw [← Group.Abelianization.equivOfComm_apply, MulEquiv.symm_apply_apply]


/-- The actual singular class of a sheet-switching loop maps to the nonzero generator. -/
theorem homologyOneEquiv_loop_of_monodromy_ne [SimplyConnectedSpace E]
    (hreg : Deck.IsRegular p) (hp : IsCoveringMap p) (e : p ⁻¹' {x})
    (d : deck p ≃* Multiplicative (ZMod 2)) (γ : Path x x)
    (hγ : hp.monodromy
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)).toPath e ≠ e) :
    homologyOneEquiv hreg hp e d
      ((B.singularHomologyUliftAddEquiv.{u, 0} ℤ 1).symm
        (HurewiczOne.H₁AddEquivHomology (ULift.{u} ℤ) B
          (HurewiczOne.loopClass (ULift.{u} ℤ) γ))) = 1 := by
  rw [homologyOneEquiv_loop]
  apply ZMod.ne_zero_iff_eq_one.mp
  intro h
  have hf : fundamentalGroupEquiv hreg hp e d
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 :=
    congrArg Multiplicative.ofAdd h
  rw [fundamentalGroupEquiv, MulEquiv.trans_apply, MulEquiv.map_eq_one_iff,
    MulEquiv.map_eq_one_iff] at hf
  exact hγ ((hreg.fundamentalGroupEquiv_eq_one_iff hp e _).mp (by rw [hf, map_one]))

/-- The coefficient injection `ZMod 2 → ZMod 4`, sending the nonzero class to two. -/
def modFourInjection : ZMod 2 →ₗ[ℤ] ZMod 4 :=
  ({ toFun := fun a => if a = 0 then 0 else 2
     map_zero' := by simp
     map_add' := by intro a b; fin_cases a <;> fin_cases b <;> decide } :
    ZMod 2 →+ ZMod 4).toIntLinearMap

/-- The mod-four coefficient reduction, as an integer-linear map. -/
def modFourReduction : ZMod 4 →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toIntLinearMap

/-- The kernel of reduction modulo two from `ZMod 4`. -/
theorem modFourReduction_eq_zero_iff (a : ZMod 4) :
    modFourReduction a = 0 ↔ a = 0 ∨ a = 2 := by
  change (a.cast : ZMod 2) = 0 ↔ a = 0 ∨ a = 2
  fin_cases a
  · change ((0 : ZMod 2) = 0 ↔ (0 : ZMod 4) = 0 ∨ (0 : ZMod 4) = 2)
    decide
  · change ((1 : ZMod 2) = 0 ↔ (1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2)
    decide
  · change ((0 : ZMod 2) = 0 ↔ (2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 2)
    decide
  · change ((1 : ZMod 2) = 0 ↔ (3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2)
    decide

/-- The actual mod-four short coefficient complex, including in arbitrary universes. -/
abbrev modFourCoefficientSequence : ShortComplex (ModuleCat.{u} ℤ) :=
  ShortComplex.mk
    (ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
      (modFourInjection.comp ULift.moduleEquiv.toLinearMap)))
    (ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
      (modFourReduction.comp ULift.moduleEquiv.toLinearMap))) (by
      ext a
      rcases a with ⟨a⟩
      fin_cases a <;> decide)

/-- The mod-four coefficient complex is short exact. -/
theorem modFourCoefficientSequence_shortExact :
    modFourCoefficientSequence.{u}.ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · rintro ⟨a⟩
    constructor
    · intro ha
      have ha' : modFourReduction a = 0 := congrArg ULift.down ha
      have h : a = 0 ∨ a = 2 := (modFourReduction_eq_zero_iff a).mp ha'
      rcases h with rfl | rfl
      · exact ⟨ULift.up 0, rfl⟩
      · exact ⟨ULift.up 1, rfl⟩
    · rintro ⟨b, hb⟩
      rw [← hb]
      rcases b with ⟨b⟩
      fin_cases b <;> rfl
  · rintro ⟨a⟩ ⟨b⟩ hab
    have h : modFourInjection a = modFourInjection b := congrArg ULift.down hab
    apply ULift.down_injective
    fin_cases a <;> fin_cases b <;> revert h <;> decide
  · rintro ⟨a⟩
    fin_cases a
    · exact ⟨ULift.up 0, rfl⟩
    · exact ⟨ULift.up 1, rfl⟩

/-- The morphism from the integral coefficient sequence to the mod-four sequence. -/
def integralToModFour : zmodCoefficientSequence.{u} 2 ⟶ modFourCoefficientSequence.{u} :=
  { τ₁ := (zmodCoefficientSequence 2).g
    τ₂ := (zmodCoefficientSequence 4).g
    τ₃ := 𝟙 _
    comm₁₂ := by
      ext a
      rcases a with ⟨a⟩
      change (if (a : ZMod 2) = 0 then (0 : ZMod 4) else 2) = ((2 * a : ℤ) : ZMod 4)
      push_cast
      rw [← ZMod.cast_intCast (by decide : 2 ∣ 4) a]
      generalize (a : ZMod 4) = b
      fin_cases b <;> decide
    comm₂₃ := by
      ext a
      rcases a with ⟨a⟩
      change ((a : ZMod 4).cast : ZMod 2) = (a : ZMod 2)
      exact ZMod.cast_intCast (by decide : 2 ∣ 4) a }

section Cohomology

variable (B : TopCat.{u})
  (h₁ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj B ≃ₗ[ℤ] ZMod 2)

/-- The degree-one mod-two character paired with the actual integral homology. -/
def character : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
    (ModuleCat.of ℤ (ULift.{u} (ZMod 2))) 1 :=
  (B.singularCohomologyOneLinearEquivOfHomologyLinearEquiv _ h₁).symm
    ULift.moduleEquiv.symm.toLinearMap

/-- The character evaluates as the marked homology equivalence. -/
@[simp]
theorem character_evaluation (c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj B) :
    B.singularKronecker ℤ 1 (character B h₁) c = ULift.up (h₁ c) :=
  B.singularKronecker_singularCohomologyOneLinearEquivOfHomologyLinearEquiv_symm _ h₁ _ c

include h₁ in
/-- First integral cohomology vanishes when actual first integral homology is cyclic of order two. -/
theorem integral_cohomology_one_eq_zero
    (α : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 1) : α = 0 := by
  let e := B.singularCohomologyOneLinearEquivOfHomologyLinearEquiv
    (ModuleCat.of ℤ (ULift.{u} ℤ)) h₁
  apply e.injective
  ext a
  have h : e α a + e α a = 0 := by
    rw [← map_add, CharTwo.add_self_eq_zero, map_zero]
  have hd := congrArg ULift.down h
  change (e α a).down + (e α a).down = 0 at hd
  rw [map_zero, LinearMap.zero_apply]
  change (e α a).down = 0
  omega

include h₁ in
/-- Reduction from mod-four to mod-two coefficients is zero in first cohomology. -/
theorem mod_four_cohomology_one_reduction_eq_zero
    (α : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} (ZMod 4))) 1) :
    HomologicalComplex.homologyMap
      (((TopCat.toSSet.obj B).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).linearYonedaObjMap ℤ
        modFourCoefficientSequence.g) 1 α = 0 := by
  let e₂ := B.singularCohomologyOneLinearEquivOfHomologyLinearEquiv
    (ModuleCat.of ℤ (ULift.{u} (ZMod 2))) h₁
  let e₄ := B.singularCohomologyOneLinearEquivOfHomologyLinearEquiv
    (ModuleCat.of ℤ (ULift.{u} (ZMod 4))) h₁
  have he (a : ZMod 2) : e₂ (HomologicalComplex.homologyMap
      (((TopCat.toSSet.obj B).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).linearYonedaObjMap ℤ
        modFourCoefficientSequence.g) 1 α) a = ULift.up (modFourReduction (e₄ α a).down) := by
    dsimp [e₂, e₄]
    rw [TopCat.singularCohomologyOneLinearEquivOfHomologyLinearEquiv_apply,
      TopCat.singularCohomologyOneLinearEquivOfHomologyLinearEquiv_apply,
      TopCat.singularKronecker_coefficient_naturality]
    rfl
  apply e₂.injective
  ext a
  rw [he, map_zero, LinearMap.zero_apply]
  have h : e₄ α a + e₄ α a = 0 := by
    rw [← map_add, CharTwo.add_self_eq_zero, map_zero]
  have hd := congrArg ULift.down h
  change (e₄ α a).down + (e₄ α a).down = 0 at hd
  change modFourReduction (e₄ α a).down = 0
  generalize (e₄ α a).down = b at hd ⊢
  fin_cases b <;> revert hd <;> decide

/-- First mod-two cohomology consists of zero and the double-cover character. -/
theorem cohomology_one_eq_zero_or_character
    (α : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} (ZMod 2))) 1) : α = 0 ∨ α = character B h₁ := by
  let e := B.singularCohomologyOneLinearEquivOfHomologyLinearEquiv
    (ModuleCat.of ℤ (ULift.{u} (ZMod 2))) h₁
  have hc : e (character B h₁) = ULift.moduleEquiv.symm.toLinearMap :=
    e.apply_symm_apply _
  have h := ZMod.eq_zero_or_eq_one (e α 1).down
  rcases h with h | h
  · left
    apply e.injective
    rw [map_zero]
    ext a
    fin_cases a
    · change (e α 0).down = 0
      rw [map_zero]
      rfl
    · exact h
  · right
    apply e.injective
    rw [hc]
    ext a
    fin_cases a
    · change (e α 0).down = 0
      rw [map_zero]
      rfl
    · exact h

/-- The mod-two character is nonzero, as witnessed by its marked Kronecker evaluation. -/
theorem character_ne_zero : character B h₁ ≠ 0 := by
  intro h
  have he := character_evaluation B h₁ (h₁.symm 1)
  rw [h, map_zero] at he
  have hd := congrArg ULift.down he
  simp at hd

include h₁ in
/-- The integral Bockstein is injective on first mod-two cohomology. -/
theorem integral_bockstein_injective : Function.Injective
    (B.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (zmodCoefficientSequence_shortExact 2) 1 2 (by decide)) := by
  have hmono := (B.singularCohomology_exact_coefficient₃
    (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (zmodCoefficientSequence_shortExact 2) 1 2).mono_g (by
      ext α
      rw [integral_cohomology_one_eq_zero B h₁ α]
      simp)
  exact (ModuleCat.mono_iff_injective _).mp hmono

include h₁ in
/-- The mod-four Bockstein is injective on first mod-two cohomology. -/
theorem mod_four_bockstein_injective : Function.Injective
    (B.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      modFourCoefficientSequence_shortExact 1 2 (by decide)) := by
  have hmono := (B.singularCohomology_exact_coefficient₃
    (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ modFourCoefficientSequence_shortExact 1 2).mono_g (by
      ext α
      exact mod_four_cohomology_one_reduction_eq_zero B h₁ α)
  exact (ModuleCat.mono_iff_injective _).mp hmono

/-- The integral Bockstein of the cover character. -/
def torsionClass : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
    (ModuleCat.of ℤ (ULift.{u} ℤ)) 2 :=
  B.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
    (zmodCoefficientSequence_shortExact 2) 1 2 (by decide) (character B h₁)

/-- The integral Bockstein of the double-cover character is nonzero. -/
theorem torsionClass_ne_zero : torsionClass B h₁ ≠ 0 := by
  intro h
  apply character_ne_zero B h₁
  apply integral_bockstein_injective B h₁
  simpa [torsionClass] using h

/-- The double-cover Bockstein class is killed by two. -/
theorem two_smul_torsionClass : (2 : ℤ) • torsionClass B h₁ = 0 := by
  have h := ConcreteCategory.congr_hom
    (B.singularCohomologyBockstein_comp (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (zmodCoefficientSequence_shortExact 2) 1 2) (character B h₁)
  simpa [torsionClass, ChainComplex.linearYonedaObjMap_smul,
    ChainComplex.linearYonedaObjMap_id, HomologicalComplex.homologyMap_smul,
    HomologicalComplex.homologyMap_id, two_smul, two_zsmul] using h

/-- Coefficient naturality identifies the reduction of the integral class with the mod-four
Bockstein of the character. -/
theorem reduction_torsionClass :
    HomologicalComplex.homologyMap
      (((TopCat.toSSet.obj B).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).linearYonedaObjMap ℤ
        (zmodCoefficientSequence 2).g) 2 (torsionClass B h₁) =
      B.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
        modFourCoefficientSequence_shortExact 1 2 (by decide) (character B h₁) := by
  have h := ConcreteCategory.congr_hom
    (B.singularCohomologyBockstein_naturality_coefficients (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (zmodCoefficientSequence_shortExact 2) modFourCoefficientSequence_shortExact
      integralToModFour 1 2) (character B h₁)
  simpa [torsionClass, integralToModFour, ChainComplex.linearYonedaObjMap_id,
    HomologicalComplex.homologyMap_id] using h

/-- The mod-two reduction of the nonzero integral torsion class is nonzero. -/
theorem reduction_torsionClass_ne_zero :
    HomologicalComplex.homologyMap
      (((TopCat.toSSet.obj B).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).linearYonedaObjMap ℤ
        (zmodCoefficientSequence 2).g) 2 (torsionClass B h₁) ≠ 0 := by
  rw [reduction_torsionClass]
  intro h
  apply character_ne_zero B h₁
  apply mod_four_bockstein_injective B h₁
  simpa using h

/-- The next integral Bockstein of the reduction of the torsion class vanishes. -/
theorem bockstein_reduction_torsionClass :
    B.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (zmodCoefficientSequence_shortExact 2) 2 3 (by decide)
      (HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj B).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).linearYonedaObjMap ℤ
          (zmodCoefficientSequence 2).g) 2 (torsionClass B h₁)) = 0 := by
  simpa using ConcreteCategory.congr_hom
    (B.comp_singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (zmodCoefficientSequence_shortExact 2) 2 3) (torsionClass B h₁)

include h₁ in
/-- First cohomology with odd cyclic coefficients vanishes. -/
theorem odd_cohomology_one_eq_zero (n : ℕ) (hn : Odd n)
    (α : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} (ZMod n))) 1) : α = 0 := by
  let e := B.singularCohomologyOneLinearEquivOfHomologyLinearEquiv
    (ModuleCat.of ℤ (ULift.{u} (ZMod n))) h₁
  apply e.injective
  ext a
  have h₂ : (e α a).down + (e α a).down = 0 := by
    have h := congrArg ULift.down (show e α a + e α a = 0 by
      rw [← map_add, CharTwo.add_self_eq_zero, map_zero])
    exact h
  have hₙ : n • (e α a).down = 0 := by
    simp [nsmul_eq_mul]
  obtain ⟨k, hk⟩ := hn
  have hk' : n = k + k + 1 := by omega
  conv at hₙ => lhs; arg 1; rw [hk']
  rw [add_nsmul, add_nsmul, one_nsmul, ← smul_add, h₂, smul_zero, zero_add] at hₙ
  rw [map_zero, LinearMap.zero_apply]
  exact hₙ

include h₁ in
/-- Multiplication by a positive odd integer has trivial kernel in integral second cohomology. -/
theorem odd_smul_eq_zero (n : ℕ) (hn : Odd n)
    (y : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2) (hy : (n : ℤ) • y = 0) : y = 0 := by
  have hpos : 0 < n := by
    obtain ⟨k, hk⟩ := hn
    omega
  let : NeZero n := ⟨Nat.ne_of_gt hpos⟩
  have he := B.singularCohomology_exact_coefficient₁ (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
    (zmodCoefficientSequence_shortExact n) 1 2
  have hy' : HomologicalComplex.homologyMap
      (((TopCat.toSSet.obj B).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).linearYonedaObjMap ℤ
        (zmodCoefficientSequence n).f) 2 y = 0 := by
    rw [← Int.cast_smul_eq_zsmul ℤ] at hy
    rw [zmodCoefficientSequence_f, ChainComplex.linearYonedaObjMap_smul,
      ChainComplex.linearYonedaObjMap_id, HomologicalComplex.homologyMap_smul,
      HomologicalComplex.homologyMap_id]
    exact hy
  obtain ⟨α, hα⟩ := (ShortComplex.moduleCat_exact_iff _).mp he y hy'
  rw [odd_cohomology_one_eq_zero B h₁ n hn α, map_zero] at hα
  exact hα.symm

/-- The Bockstein class is not twice any integral cohomology class. -/
theorem two_smul_ne_torsionClass
    (y : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2) : (2 : ℤ) • y ≠ torsionClass B h₁ := by
  intro hy
  apply reduction_torsionClass_ne_zero B h₁
  rw [← hy, two_zsmul, map_add]
  have hf : (2 : ℤ) • (zmodCoefficientSequence 2).g = 0 := by
    ext a
    change (2 : ℤ) • a.down.cast = (0 : ZMod 2)
    rw [two_smul ℤ]
    exact CharTwo.add_self_eq_zero _
  have hz := ConcreteCategory.congr_hom
    (show HomologicalComplex.homologyMap
      (((TopCat.toSSet.obj B).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).linearYonedaObjMap ℤ
        ((2 : ℤ) • (zmodCoefficientSequence 2).g)) 2 = 0 by
      rw [hf]
      have hz : (((TopCat.toSSet.obj B).chainComplex
          (ModuleCat.of ℤ (ULift.{u} ℤ))).linearYonedaObjMap ℤ
          (0 : (zmodCoefficientSequence 2).X₂ ⟶ (zmodCoefficientSequence 2).X₃)) = 0 := by
        rw [← zero_smul ℤ (zmodCoefficientSequence 2).g,
          ChainComplex.linearYonedaObjMap_smul]
        exact zero_smul ℤ _
      rw [hz, HomologicalComplex.homologyMap_zero]) y
  simpa [ChainComplex.linearYonedaObjMap_smul, HomologicalComplex.homologyMap_smul,
    two_smul] using hz

/-- The kernel of multiplication by two on actual integral second cohomology consists of
zero and the Bockstein class. -/
theorem two_smul_eq_zero_iff
    (y : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2) :
    (2 : ℤ) • y = 0 ↔ y = 0 ∨ y = torsionClass B h₁ := by
  constructor
  · intro hy
    have he := B.singularCohomology_exact_coefficient₁ (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (zmodCoefficientSequence_shortExact 2) 1 2
    have hy' : HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj B).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).linearYonedaObjMap ℤ
          (zmodCoefficientSequence 2).f) 2 y = 0 := by
      simpa [ChainComplex.linearYonedaObjMap_smul, ChainComplex.linearYonedaObjMap_id,
        HomologicalComplex.homologyMap_smul, HomologicalComplex.homologyMap_id,
        two_smul, two_zsmul] using hy
    obtain ⟨α, hα⟩ := (ShortComplex.moduleCat_exact_iff _).mp he y hy'
    rcases cohomology_one_eq_zero_or_character B h₁ α with rfl | rfl
    · left
      exact hα.symm.trans (map_zero _)
    · right
      exact hα.symm
  · rintro (rfl | rfl)
    · exact zsmul_zero _
    · exact two_smul_torsionClass B h₁

/-- Every positive integer annihilator in actual integral second cohomology already has
kernel contained in the two-element Bockstein subgroup. -/
theorem positive_smul_eq_zero (n : ℕ) (hn : 0 < n)
    (y : B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2) (hy : (n : ℤ) • y = 0) :
    y = 0 ∨ y = torsionClass B h₁ := by
  induction n using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    rcases Nat.even_or_odd n with heven | hodd
    · obtain ⟨k, hk⟩ := heven
      have hpos : 0 < k := by omega
      have hlt : k < n := by omega
      have hky : (k : ℤ) • ((2 : ℤ) • y) = 0 := by
        rw [smul_smul]
        have hnk : (k : ℤ) * 2 = (n : ℤ) := by omega
        rw [hnk]
        exact hy
      rcases ih k hlt hpos ((2 : ℤ) • y) hky with hzero | ht
      · exact (two_smul_eq_zero_iff B h₁ y).mp hzero
      · exact (two_smul_ne_torsionClass B h₁ y ht).elim
    · exact Or.inl (odd_smul_eq_zero B h₁ n hodd y hy)

/-- The Bockstein class belongs to the actual integral torsion subgroup. -/
theorem torsionClass_mem_torsion : torsionClass B h₁ ∈ AddCommGroup.torsion
    (B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2) := by
  apply (AddCommGroup.mem_torsion _).mpr
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨2, by decide, ?_⟩
  simpa only [two_nsmul, two_zsmul] using two_smul_torsionClass B h₁

/-- Every element of the actual integral torsion subgroup is zero or the Bockstein class. -/
theorem torsion_eq_zero_or
    (y : AddCommGroup.torsion (B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2)) : y.val = 0 ∨ y.val = torsionClass B h₁ := by
  obtain ⟨n, hn, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    ((AddCommGroup.mem_torsion _).mp y.property)
  apply positive_smul_eq_zero B h₁ n hn y.val
  simpa only [natCast_zsmul] using hy

/-- The entire actual integral second-cohomology torsion subgroup is the integer-linear
cyclic group of order two, with generator the Bockstein class. -/
def torsionLinearEquiv : ZMod 2 ≃ₗ[ℤ]
    AddCommGroup.torsion (B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2) := by
  classical
  let t := (⟨torsionClass B h₁, torsionClass_mem_torsion B h₁⟩ : AddCommGroup.torsion
    (B.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2))
  have ht : t ≠ 0 := by
    intro ht
    exact torsionClass_ne_zero B h₁ (congrArg Subtype.val ht)
  have h₂ : t + t = 0 := by
    apply Subtype.ext
    exact (show torsionClass B h₁ + torsionClass B h₁ = 0 by
      simpa only [two_zsmul] using two_smul_torsionClass B h₁)
  exact (show ZMod 2 ≃+ _ from
    { toFun := fun z => if z = 0 then 0 else t
      invFun := fun y => if y = 0 then 0 else 1
      left_inv := by
        intro z
        rcases ZMod.eq_zero_or_eq_one z with rfl | rfl
        · simp
        · simp [ht]
      right_inv := by
        intro y
        rcases torsion_eq_zero_or B h₁ y with h | h
        · have hy : y = 0 := Subtype.ext h
          simp [hy]
        · have hy : y = t := Subtype.ext h
          simp [hy, ht]
      map_add' := by
        intro z w
        rcases ZMod.eq_zero_or_eq_one z with rfl | rfl <;>
          rcases ZMod.eq_zero_or_eq_one w with rfl | rfl
        · simp
        · simp
        · simp
        · simp [CharTwo.add_self_eq_zero, h₂] }).toIntLinearEquiv

/-- The torsion equivalence sends one to the native integral Bockstein class. -/
@[simp]
theorem torsionLinearEquiv_one : (torsionLinearEquiv B h₁ 1).val = torsionClass B h₁ := by
  simp [torsionLinearEquiv]

end Cohomology

/-- A quotient-cover presentation uses the same marked homology comparison through the native
regularity theorem and the native acting-group-to-deck equivalence. -/
def quotientHomologyOneEquiv [SimplyConnectedSpace E] {G : Type*} [Group G] [MulAction G E]
    (hq : IsQuotientCoveringMap p G) (e : p ⁻¹' {x})
    (d : G ≃* Multiplicative (ZMod 2)) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj B ≃ₗ[ℤ] ZMod 2 :=
  homologyOneEquiv hq.isRegular hq.isCoveringMap e (hq.deckMulEquiv.symm.trans d)

/-- The actual integral first homology comparison for the antipodal two-sphere cover. -/
def realProjectiveHomologyOneEquiv
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (TauCeti.RealProjectiveSpace 2)) ≃ₗ[ℤ]
      ZMod 2 := by
  have := simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  exact homologyOneEquiv
    (E := TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (B := TopCat.of (TauCeti.RealProjectiveSpace 2)) (p := RealProjectiveSpace.mk 2)
    (RealProjectiveSpace.isRegular_mk 2)
    (RealProjectiveSpace.isCoveringMap_mk 2) ⟨v, rfl⟩
    ((RealProjectiveSpace.deckMulEquiv 2 (by decide)).symm.trans
      additiveIntUnitsAddEquiv.toMultiplicative)

/-- The actual singular homology class of the native antipodal loop maps to one. -/
theorem realProjectiveHomologyOneEquiv_loop
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (γ : Path v (-v)) :
    realProjectiveHomologyOneEquiv v
      (((TopCat.of (TauCeti.RealProjectiveSpace 2)).singularHomologyUliftAddEquiv.{0, 0} ℤ 1).symm
        (HurewiczOne.H₁AddEquivHomology (ULift.{0} ℤ) (TopCat.of (TauCeti.RealProjectiveSpace 2))
          (HurewiczOne.loopClass (ULift.{0} ℤ) (RealProjectiveSpace.antipodalLoop 2 γ)))) = 1 := by
  have := simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  rw [realProjectiveHomologyOneEquiv]
  apply homologyOneEquiv_loop_of_monodromy_ne
  intro h
  apply RealProjectiveSpace.fromPath_antipodalLoop_ne_one 2 (by decide) γ
  apply (RealProjectiveSpace.fundamentalGroupMulEquiv 2 (by decide) ⟨v, rfl⟩).map_eq_one_iff.mp
  exact (RealProjectiveSpace.fundamentalGroupMulEquiv_eq_one_iff 2 (by decide) ⟨v, rfl⟩ _).mpr h

end TauCeti.DoubleCover
