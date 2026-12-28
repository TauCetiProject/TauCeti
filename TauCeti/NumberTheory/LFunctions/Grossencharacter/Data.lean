/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Data.DedekindZeta
public import TauCeti.NumberTheory.LFunctions.Data.DedekindZeta.Rat
public import TauCeti.NumberTheory.LFunctions.Data.Growth
public import TauCeti.NumberTheory.LFunctions.Data.Series
public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Conductor
public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Harmonic
public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Inverse
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.LFunctions.DedekindZeta.TrivialZeros

/-!
# The analytic card of a Grossencharacter

The analytic card `TauCeti.LFunctions.grossencharacterData χ` of a presentation `χ` of an
algebraic Hecke character is the card of its **unitary part** at the conductor, built with
`AnalyticLFunctionData.ofSeries`:

* coefficients: the norm-regrouped primitive unitary ideal weight
  `χ.toHeckeCharacter.unitaryIdealWeight`, the ideal character of the unitary part on the ideals
  prime to the finite conductor `𝔣₀` and `0` elsewhere;
* conductor `|d_K| N(𝔣₀)`;
* one real gamma shift per real place `w`, the parity `ε_w` of the archimedean restriction there,
  and one complex gamma shift per complex place, half the absolute angular frequency
  `|n_τ - n_{conj τ}| / 2`; both are read off `Grossencharacter.harmonicExponent`, so the gamma
  factor is `∏_{w real} Γ_ℝ(s + P_w) ∏_{w complex} Γ_ℂ(s + P_w / 2)`;
* simple poles at `0` and `1` exactly when the unitary part is trivial.

Its completed function and root number are the canonical continuation of the completed series
from `Re s > 1` and `Λ(2) / conj Λ(-1)`; they define `Grossencharacter.unitaryCompletion` and
`Grossencharacter.rootNumber`. The full completion `Grossencharacter.completed` recentres the
unitary completion at the ideal-side shift: `Λ(χ, s) = Λ_u(χ, s - σ)`. For a general character
no analytic property of the card is asserted here: agreement with the series and the functional
equation need the continuation that Hecke's theta kernel supplies.

What this file does prove is what the card is as a function of the character. It depends only
on the Hecke character, not on the presentation modulus (`grossencharacterData_congr`). It has
degree `[K : ℚ]`, first coefficient `1` and average coefficient growth. The card of a
presentation of the inverse character is the dual card
(`grossencharacterData_of_toHeckeCharacter_eq_inv`), so its
unitary completion is the reflected one and its root number is the conjugate. When the unitary
part is trivial the card is the Dedekind zeta card away from the coefficient at zero
(`grossencharacterData_eqOffZero_dedekindZetaData`), its root number is `1`, and its completion
is `completedDedekindZeta`. Over `ℚ` it is then the Riemann zeta card with its completion in
meromorphic normal form (`grossencharacterData_rat_of_unitaryPart_eq_one`), even for the odd norm
powers, whose presentation conductor contains the real place.

## Main definitions

* `TauCeti.LFunctions.grossencharacterData`: the analytic card of a Grossencharacter.
* `TauCeti.LFunctions.Grossencharacter.unitaryCompletion`,
  `TauCeti.LFunctions.Grossencharacter.rootNumber`: its completed function and root number.
* `TauCeti.LFunctions.Grossencharacter.completed`: the full completion, recentred at the shift.

## Main results

* `TauCeti.LFunctions.grossencharacterData_conductor`, `grossencharacterData_gammaFactor`,
  `grossencharacterData_degree`, `grossencharacterData_coeff_one`: the data of the card.
* `TauCeti.LFunctions.grossencharacterData_hasAverageCoefficientGrowth`.
* `TauCeti.LFunctions.grossencharacterData_congr`: the card is a function of the Hecke character.
* `TauCeti.LFunctions.grossencharacterData_of_toHeckeCharacter_eq_inv`: the inverse character has
  the dual card.
* `TauCeti.LFunctions.grossencharacterData_eqOffZero_dedekindZetaData`: a trivial unitary part
  gives the Dedekind zeta card.
* `TauCeti.LFunctions.grossencharacterData_rat_of_unitaryPart_eq_one`,
  `TauCeti.LFunctions.grossencharacterData_normPow_rat`: over `ℚ`, a trivial unitary part, in
  particular a norm power, gives the Riemann zeta card.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §§7–8.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, §5.1.
-/

public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace
open scoped ComplexConjugate NumberField

namespace TauCeti.LFunctions

open GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K}

/-- The conductor `|d_K| N(𝔣₀)` of the card of a Hecke character, `𝔣₀` its finite conductor, as
a positive natural number. -/
private def cardConductor (φ : HeckeCharacter K) : ℕ+ :=
  ⟨(discr K).natAbs * Ideal.absNorm φ.finiteConductor,
    Nat.mul_pos (Int.natAbs_pos.mpr (discr_ne_zero K))
      (Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mpr φ.finiteConductor_ne_bot))⟩

private theorem coe_cardConductor (φ : HeckeCharacter K) :
    (cardConductor φ : ℕ) = (discr K).natAbs * Ideal.absNorm φ.finiteConductor :=
  (rfl)

open scoped Classical in
/-- **The analytic card of a Grossencharacter** `χ` is the card of its unitary part at the
conductor (Neukirch VII §8): coefficients the norm-regrouped primitive unitary ideal weight,
conductor `|d_K| N(𝔣₀)` with `𝔣₀` the finite conductor, real gamma shifts the parities `ε_w` of
the archimedean restriction, complex gamma shifts `|n_τ - n_{conj τ}| / 2`, and simple poles at
`0` and `1` exactly when the unitary part is trivial. Its completed function and root number
are those of `AnalyticLFunctionData.ofSeries`, both `0` when the completed series has no
continuation. -/
def grossencharacterData (χ : Grossencharacter K 𝔪) : AnalyticLFunctionData :=
  AnalyticLFunctionData.ofSeries
    (normCoeff K χ.toHeckeCharacter.unitaryIdealWeight.toIdealArithmeticFunction)
    (cardConductor χ.toHeckeCharacter)
    ((Finset.univ : Finset {w : InfinitePlace K // w.IsReal}).val.map
      fun w ↦ (χ.harmonicExponent w.val : ℂ))
    ((Finset.univ : Finset {w : InfinitePlace K // w.IsComplex}).val.map
      fun w ↦ (χ.harmonicExponent w.val : ℂ) / 2)
    (if χ.toHeckeCharacter.unitaryPart = 1 then Finsupp.single 0 1 + Finsupp.single 1 1 else 0)

/-! ### The data of the card -/

section Fields

variable (χ : Grossencharacter K 𝔪)

/-- The coefficients of the card are the norm-regrouped primitive unitary ideal weight. -/
@[simp]
theorem grossencharacterData_coeff (n : ℕ) :
    (grossencharacterData χ).coeff n =
      normCoeff K χ.toHeckeCharacter.unitaryIdealWeight.toIdealArithmeticFunction n := by
  rw [grossencharacterData, AnalyticLFunctionData.ofSeries_coeff]

/-- The conductor of the card is `|d_K|` times the norm of the finite part of the presentation
conductor `χ.conductor`, which is the finite conductor of the Hecke character. -/
@[simp]
theorem grossencharacterData_conductor :
    ((grossencharacterData χ).conductor : ℕ) =
      (discr K).natAbs * Ideal.absNorm χ.conductor.finitePart := by
  rw [grossencharacterData, AnalyticLFunctionData.ofSeries_conductor, coe_cardConductor,
    Grossencharacter.finitePart_conductor]

open scoped Classical in
/-- The real gamma shifts are the parities `ε_w` of the archimedean restriction at the real
places. -/
@[simp]
theorem grossencharacterData_gammaR :
    (grossencharacterData χ).gammaR =
      (Finset.univ : Finset {w : InfinitePlace K // w.IsReal}).val.map
        fun w ↦ (χ.harmonicExponent w.val : ℂ) := by
  rw [grossencharacterData, AnalyticLFunctionData.ofSeries_gammaR]

open scoped Classical in
/-- The complex gamma shifts are half the absolute angular frequencies at the complex places. -/
@[simp]
theorem grossencharacterData_gammaC :
    (grossencharacterData χ).gammaC =
      (Finset.univ : Finset {w : InfinitePlace K // w.IsComplex}).val.map
        fun w ↦ (χ.harmonicExponent w.val : ℂ) / 2 := by
  rw [grossencharacterData, AnalyticLFunctionData.ofSeries_gammaC]

open scoped Classical in
/-- The card records simple poles at `0` and `1` exactly when the unitary part is trivial. -/
@[simp]
theorem grossencharacterData_polarOrder :
    (grossencharacterData χ).polarOrder =
      if χ.toHeckeCharacter.unitaryPart = 1 then Finsupp.single 0 1 + Finsupp.single 1 1
      else 0 := by
  rw [grossencharacterData, AnalyticLFunctionData.ofSeries_polarOrder]

open scoped Classical in
/-- The gamma factor of the card is `∏_{w real} Γ_ℝ(s + P_w) ∏_{w complex} Γ_ℂ(s + P_w / 2)`, with
`P_w = χ.harmonicExponent w`. -/
@[simp]
theorem grossencharacterData_gammaFactor (s : ℂ) :
    (grossencharacterData χ).gammaFactor s =
      (∏ w : {w : InfinitePlace K // w.IsReal}, Gammaℝ (s + χ.harmonicExponent w.val)) *
        ∏ w : {w : InfinitePlace K // w.IsComplex}, Gammaℂ (s + χ.harmonicExponent w.val / 2) := by
  simp only [AnalyticLFunctionData.gammaFactor_def, grossencharacterData_gammaR,
    grossencharacterData_gammaC, Multiset.map_map, Function.comp_def,
    Finset.prod_eq_multiset_prod]

/-- The completed function of the card is the canonical continuation of its completed series from
`Re s > 1`. -/
theorem grossencharacterData_completed :
    (grossencharacterData χ).completed =
      meromorphicContinuation 1 fun s ↦
        ((discr K).natAbs * Ideal.absNorm χ.conductor.finitePart : ℂ) ^ (s / 2) *
          (grossencharacterData χ).gammaFactor s *
            LSeries (normCoeff K χ.toHeckeCharacter.unitaryIdealWeight.toIdealArithmeticFunction)
              s := by
  rw [grossencharacterData, AnalyticLFunctionData.ofSeries_completed]
  simp only [coe_cardConductor, Nat.cast_mul, Grossencharacter.finitePart_conductor]

/-- The card has degree `[K : ℚ]`: one real gamma factor per real place and one complex gamma
factor, counting twice, per complex place. -/
@[simp]
theorem grossencharacterData_degree :
    (grossencharacterData χ).degree = Module.finrank ℚ K := by
  simpa [AnalyticLFunctionData.degree_def] using card_add_two_mul_card_eq_rank K

/-- The first coefficient of the card is `1`, the weight of the unit ideal. -/
theorem grossencharacterData_coeff_one : (grossencharacterData χ).coeff 1 = 1 := by
  rw [grossencharacterData_coeff, normCoeff_apply_one,
    UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
  exact map_one _

/-- The completed function of the card is in meromorphic normal form on `ℂ`. -/
theorem meromorphicNFOn_grossencharacterData_completed :
    MeromorphicNFOn (grossencharacterData χ).completed Set.univ :=
  AnalyticLFunctionData.meromorphicNFOn_ofSeries_completed _ _ _ _ _

/-- **Average coefficient growth.** The `n`-th coefficient is a sum of values of absolute value at
most `1` over the integral ideals of norm `n`, so the partial sums of the absolute coefficients
are at most the ideal counts. -/
theorem grossencharacterData_hasAverageCoefficientGrowth :
    (grossencharacterData χ).HasAverageCoefficientGrowth := by
  rw [AnalyticLFunctionData.hasAverageCoefficientGrowth_def]
  intro t ht
  simp only [grossencharacterData_coeff]
  have h1 := (TauCeti.LSeries.abscissaOfAbsConv_le_iff_sum_norm_isBigO zero_le_one).mp
    (abscissaOfAbsConv_normCoeff_one_le K) t (by exact_mod_cast ht)
  refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)).trans h1
  rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact Finset.sum_le_sum fun k _ ↦
    χ.toHeckeCharacter.unitaryIdealWeight.norm_normCoeff_le_norm_normCoeff_one K k

end Fields

/-! ### Independence of the presentation -/

/-- **The card is a function of the Hecke character alone**: it does not see the presentation
modulus. -/
theorem grossencharacterData_congr {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) :
    grossencharacterData χ = grossencharacterData ψ := by
  rw [grossencharacterData, grossencharacterData, h]
  simp only [Grossencharacter.harmonicExponent_congr h]

/-- The primitive presentation has the same card. -/
@[simp]
theorem grossencharacterData_primitive (χ : Grossencharacter K 𝔪) :
    grossencharacterData χ.primitive = grossencharacterData χ :=
  grossencharacterData_congr χ.toHeckeCharacter_primitive

/-! ### The inverse character and the dual card -/

/-- **The inverse character has the dual card.** If `ψ` presents the inverse of the Hecke
character of `χ`, the card of `ψ` has the conjugate coefficients, the same conductor and gamma
shifts, the reflected completed function `s ↦ conj Λ(conj s)` and the conjugate root number: the
unitary part of the inverse is the conjugate of the unitary part, and inversion keeps the finite
conductor and every harmonic exponent. -/
theorem grossencharacterData_of_toHeckeCharacter_eq_inv {χ : Grossencharacter K 𝔪}
    {ψ : Grossencharacter K 𝔫}
    (h : ψ.toHeckeCharacter = χ.toHeckeCharacter⁻¹) :
    grossencharacterData ψ = (grossencharacterData χ).dual := by
  classical
  rw [grossencharacterData, grossencharacterData, AnalyticLFunctionData.ofSeries_dual]
  congr 1
  · funext n
    simp [h, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, normCoeff_star_apply]
  · exact PNat.eq (by rw [coe_cardConductor, coe_cardConductor, h,
      HeckeCharacter.finiteConductor_inv])
  · simp [Multiset.map_map, Grossencharacter.harmonicExponent_of_toHeckeCharacter_eq_inv h]
  · simp [Multiset.map_map, map_div₀, map_ofNat,
      Grossencharacter.harmonicExponent_of_toHeckeCharacter_eq_inv h]
  · rw [h, HeckeCharacter.unitaryPart_inv, inv_eq_one]
    split_ifs <;> simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single]

/-- The inverse presentation has the dual card. -/
@[simp]
theorem grossencharacterData_inverse (χ : Grossencharacter K 𝔪) :
    grossencharacterData χ.inverse = (grossencharacterData χ).dual :=
  grossencharacterData_of_toHeckeCharacter_eq_inv χ.toHeckeCharacter_inverse

/-! ### A trivial unitary part -/

/-- **A trivial unitary part gives the Dedekind zeta card**, away from the coefficient at zero:
the coefficients count the ideals of each norm, the finite conductor is `𝓞_K`, every gamma shift
is `0`, and the completed series is that of `ζ_K`, so its continuation is
`completedDedekindZeta K` and its root number is `1`. The two cards differ at the coefficient at
zero, which `LSeries` does not read. -/
theorem grossencharacterData_eqOffZero_dedekindZetaData (χ : Grossencharacter K 𝔪)
    (h : χ.toHeckeCharacter.unitaryPart = 1) :
    (grossencharacterData χ).EqOffZero (dedekindZetaData K) := by
  classical
  have hP := χ.harmonicExponent_eq_zero_of_unitaryPart_eq_one h
  have hw : χ.toHeckeCharacter.unitaryIdealWeight = 1 := by
    rw [← HeckeCharacter.unitaryIdealWeight_unitaryPart, h, HeckeCharacter.unitaryIdealWeight_one]
  have hf : χ.toHeckeCharacter.finiteConductor = ⊤ := by
    rw [← HeckeCharacter.finiteConductor_unitaryPart, h, HeckeCharacter.finiteConductor_one]
  have hcard : grossencharacterData χ =
      AnalyticLFunctionData.ofSeries (normCoeff K (1 : IdealArithmeticFunction K))
        (dedekindZetaData K).conductor (dedekindZetaData K).gammaR (dedekindZetaData K).gammaC
        (dedekindZetaData K).polarOrder := by
    rw [grossencharacterData]
    congr 1
    · simp [hw, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    · exact PNat.eq (by simp [coe_cardConductor, hf])
    · simp [hP, Multiset.map_const', nrRealPlaces]
    · simp [hP, Multiset.map_const', nrComplexPlaces]
    · simp [h]
  have h2 : (dedekindZetaData K).polarOrder 2 = 0 := by
    simp
  have hne : (dedekindZetaData K).completed 2 ≠ 0 := by
    rw [dedekindZetaData_completed, show (2 : ℂ) = 1 - (-1) by norm_num,
      completedDedekindZeta_one_sub]
    exact completedDedekindZeta_ne_zero_of_re_neg K (by norm_num)
  have hded := AnalyticLFunctionData.ofSeries_eq (dedekindZetaData_hasDirichletAgreement K)
    (dedekindZetaData_hasFunctionalEquation K)
    (by rw [dedekindZetaData_completed]; exact meromorphicNFOn_completedDedekindZeta K) h2 hne
  have hoff := AnalyticLFunctionData.ofSeries_eqOffZero
    (normCoeff K (1 : IdealArithmeticFunction K)) (dedekindZetaData K).conductor
    (dedekindZetaData K).gammaR (dedekindZetaData K).gammaC
    (dedekindZetaData K).polarOrder (b := (dedekindZetaData K).coeff) fun n hn ↦ by
      simp [hn]
  rw [hded] at hoff
  rwa [hcard]

/-- **Over `ℚ`, a trivial unitary part gives the Riemann zeta card**, with its completed function
put in meromorphic normal form: conductor `1`, the single real gamma shift `0` and root number
`1`. This holds whatever the parity of the algebraic exponent, so in particular for the norm
powers `N^m` with `m` odd, whose presentation conductor contains the real place. -/
theorem grossencharacterData_rat_of_unitaryPart_eq_one {𝔣 : Modulus ℚ}
    (χ : Grossencharacter ℚ 𝔣) (h : χ.toHeckeCharacter.unitaryPart = 1) :
    grossencharacterData χ =
      { riemannZetaData with completed := toMeromorphicNFOn completedRiemannZeta Set.univ } :=
  ((grossencharacterData_eqOffZero_dedekindZetaData χ h).trans dedekindZetaData_rat_eqOffZero).eq
    (by simp)

/-- **The card of the norm power `N^m` over `ℚ` is the Riemann zeta card**, with its completed
function put in meromorphic normal form, for every `m : ℤ`. Its conductor is `1` and its real
gamma shift is `0` even for odd `m`, where the presentation conductor of
`Grossencharacter.normPow ℚ m` is the narrow modulus
(`Grossencharacter.conductor_normPow_of_odd`): the card reads the unitary part, which is
trivial. -/
theorem grossencharacterData_normPow_rat (m : ℤ) :
    grossencharacterData (Grossencharacter.normPow ℚ m) =
      { riemannZetaData with completed := toMeromorphicNFOn completedRiemannZeta Set.univ } :=
  grossencharacterData_rat_of_unitaryPart_eq_one _ <| by
    simpa using HeckeCharacter.unitaryPart_normPow_ofReal (K := ℚ) (-m)

/-! ### The completions and the root number -/

namespace Grossencharacter

/-- **The unitary completion** of a Grossencharacter: the completed function of its card, the
completed L-function `Λ(χ_u, s)` of the unitary part at the conductor. -/
def unitaryCompletion (χ : Grossencharacter K 𝔪) : ℂ → ℂ :=
  (grossencharacterData χ).completed

/-- **The root number** of a Grossencharacter: the root number of its card. -/
def rootNumber (χ : Grossencharacter K 𝔪) : ℂ :=
  (grossencharacterData χ).rootNumber

/-- **The full completion** of a Grossencharacter, recentred at the ideal-side shift `σ`:
`Λ(χ, s) = Λ(χ_u, s - σ)`. It is not the completed function of an analytic card when `σ ≠ 0`: its
critical line is `Re s = 1/2 + σ`. -/
def completed (χ : Grossencharacter K 𝔪) (s : ℂ) : ℂ :=
  χ.unitaryCompletion (s - χ.idealShift)

/-- The defining equation of `Grossencharacter.unitaryCompletion`. -/
theorem unitaryCompletion_def (χ : Grossencharacter K 𝔪) :
    χ.unitaryCompletion = (grossencharacterData χ).completed :=
  (rfl)

/-- The defining equation of `Grossencharacter.rootNumber`. -/
theorem rootNumber_def (χ : Grossencharacter K 𝔪) :
    χ.rootNumber = (grossencharacterData χ).rootNumber :=
  (rfl)

/-- The defining equation of `Grossencharacter.completed`. -/
theorem completed_def (χ : Grossencharacter K 𝔪) (s : ℂ) :
    χ.completed s = χ.unitaryCompletion (s - χ.idealShift) :=
  (rfl)

/-- The root number is `Λ(χ_u, 2) / conj Λ(χ_u, -1)`. -/
theorem rootNumber_eq_div (χ : Grossencharacter K 𝔪) :
    χ.rootNumber = χ.unitaryCompletion 2 / conj (χ.unitaryCompletion (-1)) :=
  AnalyticLFunctionData.ofSeries_rootNumber _ _ _ _ _

/-- The unitary completion is in meromorphic normal form on `ℂ`. -/
theorem meromorphicNFOn_unitaryCompletion (χ : Grossencharacter K 𝔪) :
    MeromorphicNFOn χ.unitaryCompletion Set.univ :=
  meromorphicNFOn_grossencharacterData_completed χ

/-- The unitary completion depends only on the Hecke character. -/
theorem unitaryCompletion_congr {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) :
    χ.unitaryCompletion = ψ.unitaryCompletion :=
  congrArg AnalyticLFunctionData.completed (grossencharacterData_congr h)

/-- The root number depends only on the Hecke character. -/
theorem rootNumber_congr {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) :
    χ.rootNumber = ψ.rootNumber :=
  congrArg AnalyticLFunctionData.rootNumber (grossencharacterData_congr h)

/-- The full completion depends only on the Hecke character. -/
theorem completed_congr {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) :
    χ.completed = ψ.completed := by
  funext s
  rw [completed_def, completed_def, unitaryCompletion_congr h, idealShift_congr h]

/-- The unitary completion of a presentation of the inverse character is the reflection of the
unitary completion. -/
theorem unitaryCompletion_of_toHeckeCharacter_eq_inv {χ : Grossencharacter K 𝔪}
    {ψ : Grossencharacter K 𝔫}
    (h : ψ.toHeckeCharacter = χ.toHeckeCharacter⁻¹) (s : ℂ) :
    ψ.unitaryCompletion s = conj (χ.unitaryCompletion (conj s)) := by
  rw [unitaryCompletion_def, grossencharacterData_of_toHeckeCharacter_eq_inv h,
    AnalyticLFunctionData.dual_completed_apply, unitaryCompletion_def]

/-- A presentation of the inverse character has the conjugate root number. -/
theorem rootNumber_of_toHeckeCharacter_eq_inv {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : ψ.toHeckeCharacter = χ.toHeckeCharacter⁻¹) :
    ψ.rootNumber = conj χ.rootNumber := by
  rw [rootNumber_def, grossencharacterData_of_toHeckeCharacter_eq_inv h,
    AnalyticLFunctionData.dual_rootNumber,
    rootNumber_def]

/-- The full completion of a presentation of the inverse character, whose shift is `-σ`, is the
reflection of the full completion with the argument moved by `2σ`. -/
theorem completed_of_toHeckeCharacter_eq_inv {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : ψ.toHeckeCharacter = χ.toHeckeCharacter⁻¹) (s : ℂ) :
    ψ.completed s = conj (χ.completed (conj s + 2 * χ.idealShift)) := by
  have hσ : ψ.idealShift = -χ.idealShift := by
    rw [idealShift_congr (h.trans χ.toHeckeCharacter_inverse.symm), idealShift_inverse]
  rw [completed_def, completed_def, unitaryCompletion_of_toHeckeCharacter_eq_inv h, hσ]
  congr 2
  simp only [Complex.ofReal_neg, sub_neg_eq_add, map_add, Complex.conj_ofReal]
  ring

/-- If the unitary part is trivial, the unitary completion is the completed Dedekind zeta
function. -/
theorem unitaryCompletion_eq_completedDedekindZeta (χ : Grossencharacter K 𝔪)
    (h : χ.toHeckeCharacter.unitaryPart = 1) :
    χ.unitaryCompletion = completedDedekindZeta K :=
  (grossencharacterData_eqOffZero_dedekindZetaData χ h).completed_eq.trans
    (dedekindZetaData_completed K)

/-- If the unitary part is trivial, the root number is `1`. -/
theorem rootNumber_eq_one_of_unitaryPart_eq_one (χ : Grossencharacter K 𝔪)
    (h : χ.toHeckeCharacter.unitaryPart = 1) :
    χ.rootNumber = 1 :=
  (grossencharacterData_eqOffZero_dedekindZetaData χ h).rootNumber_eq.trans
    (dedekindZetaData_rootNumber K)

end Grossencharacter

end TauCeti.LFunctions
