/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.NumberTheory.LFunctions.Hecke.FamilyMellin
public import TauCeti.NumberTheory.LFunctions.Hecke.FamilyRieszRemainder
import TauCeti.Analysis.LaplaceTransform.Mellin
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Mellin
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Riesz.Mellin
import TauCeti.NumberTheory.LFunctions.Hecke.ChangeModulus

/-!
# Mellin transforms of ray class Riesz remainders

On `Re s > 1`, the upper Mellin transform of the first Riesz remainder of a primitive ray
class character is the normalized logarithmic-derivative expression. For a nontrivial
character we require the continued Hecke L-function to be nonzero at `1`: this both ensures
that the canonical continuation exists and identifies the main term with the regular
logarithmic derivative at `1`. For the trivial character the main term instead comes from
the simple pole of the Dedekind zeta function.

For a finitely supported real-weighted family, taking real parts of the remainders pairs
characters with their inverses in the Mellin expression. This gives the Laplace transform
of the family remainder in logarithmic coordinates, as used in one-sided estimates.

The rational case follows the normalization of Levent Alpöge's
`Deduction.mellin_Gchi_modOne` and `Deduction.mellin_Gchi_of_ne_one` in
[his formalization](https://github.com/leanprover-community/riemann-hypothesis).
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate nonZeroDivisors NumberField Topology

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-- The Mellin transform of the first Riesz remainder of a primitive ray class character on
`Re s > 1`. Only the nontrivial character needs nonvanishing at `1`; the trivial character
uses the pole-subtracted Dedekind zeta remainder. -/
theorem PrimitiveRayClassCharacter.integral_rieszRemainder_mul_cpow
    (ψ : PrimitiveRayClassCharacter K) (hψ : ψ ≠ 1 → heckeLFunctionC ψ.character 1 ≠ 0)
    {s : ℂ} (hs : 1 < s.re) :
    (∫ y : ℝ in Ioi 1, ψ.rieszRemainder y * (y : ℂ) ^ (-s - 1)) =
      rieszRemainderMellin (heckeLFunctionC ψ.character) s := by
  by_cases h : ψ = 1
  · subst ψ
    have hmain (y : ℝ) :
        ((y * (1 + NumberField.eulerKroneckerConstant K) - y * Real.log y : ℝ) : ℂ) =
          (1 + (NumberField.eulerKroneckerConstant K : ℂ)) * y - y * Real.log y := by
      push_cast
      ring
    simpa only [PrimitiveRayClassCharacter.rieszRemainder_one, hmain,
      PrimitiveRayClassCharacter.character_one, heckeLFunctionC_one_modulus_one] using
      (integrableOn_and_integral_rieszSum_normCoeff_vonMangoldt_add_mul_cpow K hs).2
  let w := ψ.character.toUnitaryIdealWeight
  let L := heckeLFunctionC ψ.character
  have hL₁ : L 1 ≠ 0 := hψ h
  have heq : EqOn L (LSeries (normCoeff K w.toIdealArithmeticFunction)) {z : ℂ | 1 < z.re} := by
    dsimp only [L] at hL₁ ⊢
    rw [heckeLFunctionC_def] at hL₁ ⊢
    apply meromorphicContinuation_eqOn
    by_contra hcont
    exact hL₁ (by simp only [meromorphicContinuation_of_not_exists hcont, Pi.zero_apply])
  have ho := meromorphicNFOn_heckeLFunctionC ψ.character (mem_univ (1 : ℂ))
  have horder := ho.meromorphicOrderAt_eq_zero_iff.mpr hL₁
  have ha₁ := ho.meromorphicOrderAt_nonneg_iff_analyticAt.mp horder.ge
  have ha := analyticOnNhd_heckeLFunctionC ψ.character s hs
  have hne : L s ≠ 0 := by
    rw [heq hs, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact w.val.LSeries_ne_zero_of_summable_idealTerm (by
      simpa only [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using
        summable_idealTerm_of_unitary_of_one_lt_re w hs)
  have hder := (logDeriv_congr_nhds
    (heq.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hs))).eq_of_nhds
  have hw (I : (Ideal (𝓞 K))⁰) :
      ‖w.val.toIdealArithmeticFunction I‖ ≤ 1 := by
    rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
    exact w.norm_le_one I
  have hsum := w.val.LSeriesHasSum_normCoeff_vonMangoldtTransform
    (idealAbscissaOfAbsConv_lt_re_of_bounded hw hs)
  have hLS : LSeries ψ.rieszCoeff s = -logDeriv L s := by
    rw [hder, ψ.rieszCoeff_def]
    simpa only [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using hsum.LSeries_eq
  have hM := Meromorphic.integrableOn_and_integral_rieszSum_add_mul_cpow_eq_rieszRemainderMellin
    (meromorphic_heckeLFunctionC ψ.character) hs (ψ.LSeriesSummable_rieszCoeff hs) hLS ha hne
  simpa only [horder, WithTop.untop₀_zero, Int.cast_zero, sub_zero, zero_mul, add_zero,
    ha₁.logDerivFinitePart_eq_logDeriv hL₁, ψ.rieszRemainder_of_ne_one h,
    mul_comm (logDeriv (heckeLFunctionC ψ.character) 1)] using hM.2

/-- The upper Mellin integral of a finitely supported real-weighted family of primitive ray
class characters. Nonvanishing at `1` is needed only for the supported nontrivial characters,
not separately for their inverses. -/
theorem integral_familyRieszRemainder_mul_cpow (w : PrimitiveRayClassCharacter K →₀ ℝ)
    (hw : ∀ ψ ∈ w.support, ψ ≠ 1 → heckeLFunctionC ψ.character 1 ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    (∫ y : ℝ in Ioi 1, (familyRieszRemainder K w y : ℂ) * (y : ℂ) ^ (-s - 1)) =
      heckeFamilyRieszRemainderMellin w s := by
  simp only [ofReal_familyRieszRemainder, heckeFamilyRieszRemainderMellin_apply, Finsupp.sum,
    Finset.sum_mul]
  let g (ψ : PrimitiveRayClassCharacter K) (y : ℝ) :=
    ψ.rieszRemainder y * (y : ℂ) ^ (-s - 1)
  have hsplit (ψ : PrimitiveRayClassCharacter K) (y : ℝ) :
      (w ψ : ℂ) * ((ψ.rieszRemainder y + ψ⁻¹.rieszRemainder y) / 2) * (y : ℂ) ^ (-s - 1) =
        ((w ψ : ℂ) / 2) * (g ψ y + g ψ⁻¹ y) := by
    dsimp only [g]
    ring
  have hint (ψ : PrimitiveRayClassCharacter K) : IntegrableOn (g ψ) (Ioi 1) :=
    ψ.integrableOn_rieszRemainder_mul_cpow hs
  simp_rw [hsplit]
  rw [integral_finsetSum w.support
    (f := fun ψ y ↦ ((w ψ : ℂ) / 2) * (g ψ y + g ψ⁻¹ y))
    (fun ψ _ ↦ ((hint ψ).add (hint ψ⁻¹)).const_mul ((w ψ : ℂ) / 2))]
  refine Finset.sum_congr rfl fun ψ hmem ↦ ?_
  have hinv (h : ψ⁻¹ ≠ 1) : heckeLFunctionC ψ⁻¹.character 1 ≠ 0 := by
    have hψ : ψ ≠ 1 := fun he ↦ h (by simp [he])
    simpa only [PrimitiveRayClassCharacter.character_inv, ← heckeLFunctionC_inv_conj, map_one] using
      (map_ne_zero (f := conj)).mpr (hw ψ hmem hψ)
  rw [integral_const_mul, integral_add (hint ψ) (hint ψ⁻¹)]
  dsimp only [g]
  rw [ψ.integral_rieszRemainder_mul_cpow (hw ψ hmem) hs,
    ψ⁻¹.integral_rieszRemainder_mul_cpow hinv hs]
  ring

/-- In logarithmic coordinates the family remainder has the same upper transform, now as a
Laplace transform with absolute convergence on `Re s > 1`. -/
theorem hasLaplace_familyRieszRemainder_comp_exp (w : PrimitiveRayClassCharacter K →₀ ℝ)
    (hw : ∀ ψ ∈ w.support, ψ ≠ 1 → heckeLFunctionC ψ.character 1 ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    HasLaplace (fun u : ℝ ↦ (familyRieszRemainder K w (Real.exp u) : ℂ)) s
      (heckeFamilyRieszRemainderMellin w s) := by
  apply (hasLaplace_comp_exp_iff (fun y ↦ (familyRieszRemainder K w y : ℂ)) s _ 0).mpr
  rw [Real.exp_zero]
  have hexp : -(s + 1) = -s - 1 := neg_add' _ _
  simp only [hexp, smul_eq_mul, mul_comm (_ ^ _)]
  exact ⟨integrableOn_familyRieszRemainder_mul_cpow K w hs,
    integral_familyRieszRemainder_mul_cpow w hw hs⟩

end TauCeti.LFunctions
