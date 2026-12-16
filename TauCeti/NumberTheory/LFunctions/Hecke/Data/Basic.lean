/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Data.Growth
public import TauCeti.NumberTheory.LFunctions.Data.Series
public import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.RealParity
import TauCeti.Analysis.Meromorphic.Continuation.Conjugate

/-!
# Analytic cards of primitive ray class characters

`heckeData` uses the primitive character both for the coefficients and for the conductor.
At a real place the shift is the indicator of the infinite part of the conductor, equivalently
the parity of the associated Hecke character. Each complex place contributes one unshifted
complex gamma factor. Thus the absolute degree is the degree of the number field.

The completion and root number come from `AnalyticLFunctionData.ofSeries`. The construction
records the expected poles. It does not establish continuation of the series or a functional
equation. Duality already holds for these canonical cards, since conjugate reflection
commutes with canonical continuation even when no continuation exists.

The normalization follows Neukirch, *Algebraic Number Theory*, Chapter VII, §8. The duality
argument follows `AnalyticLFunctionData.HasDirichletAgreement.dual` and `heckeLFunctionC_inv`.
-/

public section
noncomputable section

open Complex NumberField NumberField.InfinitePlace
open scoped ComplexConjugate

namespace TauCeti.LFunctions

open GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K] (ψ : PrimitiveRayClassCharacter K)

open scoped Classical in
/-- The analytic card of a primitive ray class character, with arithmetic conductor
`|d_K| N(𝔣₀)` and real shifts determined by the signs at infinity. -/
def heckeData : AnalyticLFunctionData :=
  AnalyticLFunctionData.ofSeries
    (normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction)
    (Nat.toPNat ((discr K).natAbs * Ideal.absNorm ψ.conductor.finitePart)
      (Nat.mul_pos (Int.natAbs_pos.mpr (discr_ne_zero K)) (NeZero.pos _)))
    (Finset.univ.val.map fun w ↦ if w ∈ ψ.conductor.infinitePart then 1 else 0)
    (Multiset.replicate (nrComplexPlaces K) 0)
    (if ψ = 1 then Finsupp.single 0 1 + Finsupp.single 1 1 else 0)

/-- The canonical completion of the primitive Hecke series, including the conductor power. -/
def completedHeckeLFunction : ℂ → ℂ := (heckeData K ψ).completed

/-- The root number extracted from the canonical completion of the primitive Hecke series. -/
def heckeRootNumber : ℂ := (heckeData K ψ).rootNumber

/-- The coefficients are the sums of the primitive character over ideals of each norm. -/
@[simp] theorem heckeData_coeff :
    (heckeData K ψ).coeff =
      normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction := by
  simp only [heckeData, AnalyticLFunctionData.ofSeries_coeff]

/-- Only the finite part of the conductor contributes to the conductor power. -/
@[simp] theorem heckeData_conductor :
    ((heckeData K ψ).conductor : ℕ) = (discr K).natAbs * Ideal.absNorm ψ.conductor.finitePart := by
  rw [heckeData, AnalyticLFunctionData.ofSeries_conductor]
  rfl

open scoped Classical in
/-- The real places in the conductor contribute shift one, the others shift zero. -/
@[simp] theorem heckeData_gammaR :
    (heckeData K ψ).gammaR =
      Finset.univ.val.map fun w ↦ if w ∈ ψ.conductor.infinitePart then 1 else 0 := by
  simp only [heckeData, AnalyticLFunctionData.ofSeries_gammaR]

open scoped Classical in
/-- The real shifts are the local parities of the corresponding idele class character. -/
theorem heckeData_gammaR_eq_map_realParity :
    (heckeData K ψ).gammaR = Finset.univ.val.map fun w ↦
      (((HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character).infinityType.realParity
        w).val : ℂ) := by
  rw [heckeData_gammaR]
  refine congrArg (fun f ↦ Finset.univ.val.map f) (funext fun w ↦ ?_)
  have h := HeckeCharacter.isFiniteOrder_ofRayClassCharacter ψ.character
  have h₁ := HeckeCharacter.mem_conductor_infinitePart_iff h w
  have h₀ := HeckeCharacter.realParity_infinityType_eq_zero_iff h w
  rw [HeckeCharacter.conductor_ofRayClassCharacter, ψ.conductor_character] at h₁ h₀
  split
  · rw [h₁.mp ‹_›, ZMod.val_one, Nat.cast_one]
  · simp [h₀.mpr ‹_›]

/-- Each complex place has shift zero. -/
@[simp] theorem heckeData_gammaC :
    (heckeData K ψ).gammaC = Multiset.replicate (nrComplexPlaces K) 0 := by
  simp only [heckeData, AnalyticLFunctionData.ofSeries_gammaC]

open scoped Classical in
/-- The prescribed divisor consists of simple poles at zero and one for the trivial
character and is empty for all other primitive characters. -/
@[simp] theorem heckeData_polarOrder :
    (heckeData K ψ).polarOrder =
      if ψ = 1 then Finsupp.single 0 1 + Finsupp.single 1 1 else 0 := by
  simp only [heckeData, AnalyticLFunctionData.ofSeries_polarOrder]

/-- The completed function of the primitive card. -/
@[simp] theorem heckeData_completed :
    (heckeData K ψ).completed = completedHeckeLFunction K ψ := (rfl)

/-- The root number of the primitive card. -/
@[simp] theorem heckeData_rootNumber :
    (heckeData K ψ).rootNumber = heckeRootNumber K ψ := (rfl)

/-- The absolute degree counts a complex place twice. -/
@[simp] theorem heckeData_degree : (heckeData K ψ).degree = Module.finrank ℚ K := by
  simpa [AnalyticLFunctionData.degree_def] using card_add_two_mul_card_eq_rank K

open scoped Classical in
/-- The archimedean factor as a product over the real places and a power of `Γ_ℂ`. -/
@[simp] theorem heckeData_gammaFactor (s : ℂ) :
    (heckeData K ψ).gammaFactor s =
      (∏ w, Gammaℝ (s + if w ∈ ψ.conductor.infinitePart then 1 else 0)) *
        Gammaℂ s ^ nrComplexPlaces K := by
  simp [AnalyticLFunctionData.gammaFactor_def, Multiset.map_map]

/-- The primitive coefficients satisfy average absolute coefficient growth. -/
theorem heckeData_hasAverageCoefficientGrowth : (heckeData K ψ).HasAverageCoefficientGrowth := by
  rw [AnalyticLFunctionData.hasAverageCoefficientGrowth_iff_abscissaOfAbsConv_le, heckeData_coeff]
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) fun y hy ↦ ?_
  exact LSeriesSummable_normCoeff K (summable_idealTerm_of_unitary_of_one_lt_re _
    (by simpa using hy))

/-- The completed function is the canonical continuation from `Re s > 1`. -/
theorem completedHeckeLFunction_def :
    completedHeckeLFunction K ψ = meromorphicContinuation 1 (fun s ↦
      (((heckeData K ψ).conductor : ℕ) : ℂ) ^ (s / 2) * (heckeData K ψ).gammaFactor s *
        LSeries (heckeData K ψ).coeff s) := by
  simp only [completedHeckeLFunction, heckeData, AnalyticLFunctionData.ofSeries_completed,
    AnalyticLFunctionData.ofSeries_conductor, AnalyticLFunctionData.ofSeries_coeff]

/-- Canonical completion takes the normal-form value at every point, including poles. -/
theorem meromorphicNFOn_completedHeckeLFunction :
    MeromorphicNFOn (completedHeckeLFunction K ψ) Set.univ := by
  rw [← heckeData_completed, heckeData]
  apply AnalyticLFunctionData.meromorphicNFOn_ofSeries_completed

/-- The defining quotient of completed values for the root number. -/
theorem heckeRootNumber_def :
    heckeRootNumber K ψ =
      completedHeckeLFunction K ψ 2 / conj (completedHeckeLFunction K ψ (-1)) := by
  simp only [heckeRootNumber, completedHeckeLFunction, heckeData,
    AnalyticLFunctionData.ofSeries_rootNumber]

/-- The conductor, shifts, coefficients and prescribed divisor determine the primitive card
via canonical continuation and root-number extraction. -/
theorem heckeData_eq_ofSeries :
    heckeData K ψ = AnalyticLFunctionData.ofSeries (heckeData K ψ).coeff
      (heckeData K ψ).conductor (heckeData K ψ).gammaR (heckeData K ψ).gammaC
      (heckeData K ψ).polarOrder := by
  simp [heckeData]

/-- Inverting the primitive character conjugates the completed function at conjugate
arguments. This includes the normal-form values at poles. -/
theorem completedHeckeLFunction_inv :
    completedHeckeLFunction K ψ⁻¹ = conj ∘ completedHeckeLFunction K ψ ∘ conj := by
  rw [completedHeckeLFunction_def, completedHeckeLFunction_def, ← meromorphicContinuation_conj_conj]
  congr 1
  funext s
  have hN := TauCeti.ofReal_cpow_conj ((heckeData K ψ).conductor : ℕ).cast_nonneg (s / 2)
  rw [Complex.ofReal_natCast, map_div₀, map_ofNat] at hN
  simp only [heckeData_conductor] at hN
  rw [heckeData_gammaFactor, PrimitiveRayClassCharacter.conductor_inv]
  simp [-Nat.cast_mul, RayClassCharacter.toUnitaryIdealWeight_inv,
    UnitaryIdealWeight.LSeries_normCoeff_conj, ← Gammaℝ_conj, ← Gammaℂ_conj, hN,
    map_prod, apply_ite (starRingEnd ℂ)]

/-- The root number extracted for the inverse character is the conjugate root number. -/
@[simp] theorem heckeRootNumber_inv :
    heckeRootNumber K ψ⁻¹ = conj (heckeRootNumber K ψ) := by
  simp [heckeRootNumber_def, completedHeckeLFunction_inv, map_ofNat]

/-- The dual card is the card of the inverse primitive character, including the coefficient
at zero and the entire prescribed polar divisor. -/
@[simp] theorem heckeData_dual : (heckeData K ψ).dual = heckeData K ψ⁻¹ := by
  classical
  ext n
  · simp only [AnalyticLFunctionData.dual_coeff, heckeData_coeff,
      PrimitiveRayClassCharacter.character_inv, RayClassCharacter.toUnitaryIdealWeight_inv,
      UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, UnitaryIdealWeight.val_conj,
      MultiplicativeIdealWeight.toIdealArithmeticFunction_conj, normCoeff_star_apply,
      Complex.star_def]
  · apply PNat.eq
    simp
  · simp [Multiset.map_map, apply_ite (starRingEnd ℂ)]
  · simp
  · simp
  · simp [AnalyticLFunctionData.dual_completed_apply, completedHeckeLFunction_inv]
  · by_cases h : ψ = 1
    · simp [h, Finsupp.single_apply, eq_comm (a := (0 : ℂ)), eq_comm (a := (1 : ℂ)),
        map_eq_one_iff _ (starRingEnd ℂ).injective]
    · simp [inv_eq_iff_eq_inv, h]

end TauCeti.LFunctions
