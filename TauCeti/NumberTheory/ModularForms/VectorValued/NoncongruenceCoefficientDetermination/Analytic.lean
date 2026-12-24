/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.NoncongruenceCoefficientDetermination.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
public import TauCeti.NumberTheory.ModularForms.Derivative.Wronskian

/-!
# Analytic estimates for uniform coefficient determination

The shifted expansions with real exponents give exponential cusp bounds for the components
and the scalar coordinates on the value span. The modular Wronskian of these coordinates
transforms by the determinant of the restricted representation, as in Gannon's Lemma 2.2(a).
The references in the accompanying Sturm module give the full citation.
-/

public section

open Complex Derivative Filter Function Matrix.SpecialLinearGroup ModularForm UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups
namespace TauCeti

noncomputable section

namespace HolomorphicWeakVectorForm

variable {d : ℕ} {data : NormalizedCuspData d} {k : ℤ}
private theorem exp_mul_height (a y : ℝ) :
    Real.exp (a * y) = Real.exp a * Real.exp (a * (y - 1)) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem norm_cuspTerm_le (F : HolomorphicWeakVectorForm data k) (i : Fin d)
    (C : ℝ) (hcoeff : ∀ n, F.coeff i n ≠ 0 → C ≤ data.exponent i n)
    (τ : ℍ) (hτ : 1 ≤ τ.im) (n : ℤ) :
    ‖F.coeff i n * Complex.exp (2 * Real.pi * Complex.I * data.exponent i n * (τ : ℂ))‖ ≤
      ‖F.coeff i n‖ * Real.exp (-2 * Real.pi * data.exponent i n) *
        Real.exp (-2 * Real.pi * C * (τ.im - 1)) := by
  by_cases hn : F.coeff i n = 0
  · simp [hn]
  have hexp : -2 * Real.pi * data.exponent i n * (τ.im - 1) ≤
      -2 * Real.pi * C * (τ.im - 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left (hcoeff n hn)
      (by nlinarith [Real.pi_pos]))
      (sub_nonneg.mpr hτ)
  rw [F.norm_mul_exp_exponent]
  calc
    _ = ‖F.coeff i n‖ * Real.exp (-2 * Real.pi * data.exponent i n) *
        Real.exp (-2 * Real.pi * data.exponent i n * (τ.im - 1)) := by
      rw [exp_mul_height (-2 * Real.pi * data.exponent i n) τ.im, ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)

/-- A lower bound `C` on the exponents of nonzero coefficients in a component gives the
cusp bound `O(exp(-2π C Im τ))` for that component. -/
theorem cuspComponent_isBigO_exp_of_le_exponent
    (F : HolomorphicWeakVectorForm data k) (i : Fin d) (C : ℝ)
    (hcoeff : ∀ n, F.coeff i n ≠ 0 → C ≤ data.exponent i n) :
    (fun τ ↦ data.cuspBasis (F τ) i) =O[atImInfty]
      fun τ ↦ Real.exp (-2 * Real.pi * C * τ.im) := by
  let a : ℤ → ℝ := fun n ↦ ‖F.coeff i n‖ * Real.exp (-2 * Real.pi * data.exponent i n)
  let A := ∑' n, a n
  have ha : Summable a := by
    simpa only [a, mul_one] using F.summable_norm_coeff_mul_exp i 1 one_pos
  refine Asymptotics.isBigO_iff.mpr ⟨A * Real.exp (2 * Real.pi * C), ?_⟩
  refine (UpperHalfPlane.atImInfty_mem _).mpr ⟨1, fun τ hτ ↦ ?_⟩
  have hmajor : HasSum (fun n ↦ a n * Real.exp (-2 * Real.pi * C * (τ.im - 1)))
      (A * Real.exp (-2 * Real.pi * C * (τ.im - 1))) := ha.hasSum.mul_right _
  calc
    ‖data.cuspBasis (F τ) i‖ ≤ A * Real.exp (-2 * Real.pi * C * (τ.im - 1)) :=
      (F.hasSum_expansion i τ).norm_le_of_bounded hmajor (F.norm_cuspTerm_le i C hcoeff τ hτ)
    _ = (A * Real.exp (2 * Real.pi * C)) * ‖Real.exp (-2 * Real.pi * C * τ.im)‖ := by
      have hcancel : Real.exp (2 * Real.pi * C) * Real.exp (-2 * Real.pi * C) = 1 := by
        rw [← Real.exp_add, show 2 * Real.pi * C + -2 * Real.pi * C = 0 by ring, Real.exp_zero]
      rw [Real.norm_eq_abs, Real.abs_exp, exp_mul_height (-2 * Real.pi * C) τ.im,
        mul_assoc A, ← mul_assoc (Real.exp (2 * Real.pi * C)), hcancel, one_mul]

/-- Each cusp component has an exponential bound from its finite lower cutoff. -/
theorem cuspComponent_isBigO_exp (F : HolomorphicWeakVectorForm data k) (i : Fin d) :
    ∃ C : ℝ, (fun τ ↦ data.cuspBasis (F τ) i) =O[atImInfty]
      fun τ ↦ Real.exp (C * τ.im) := by
  let e := data.exponent i (data.lower i)
  refine ⟨-2 * Real.pi * e, F.cuspComponent_isBigO_exp_of_le_exponent i e ?_⟩
  intro n hn
  have hlow : (data.lower i : ℝ) ≤ n := by exact_mod_cast F.lower_le_of_coeff_ne_zero hn
  simp only [e, NormalizedCuspData.exponent_def]
  linarith

/-- If the exponents of all nonzero coefficients are at least `C`, every value-span coordinate
is `O(exp(-2π C Im τ))` at the cusp. -/
theorem scalarCoordinate_isBigO_exp_of_le_exponent
    (F : HolomorphicWeakVectorForm data k) (C : ℝ)
    (hcoeff : ∀ i n, F.coeff i n ≠ 0 → C ≤ data.exponent i n)
    (j : Fin F.effectiveRank) :
    F.scalarCoordinate j =O[atImInfty]
      fun τ ↦ Real.exp ((-2 * Real.pi * C) * τ.im) := by
  classical
  obtain ⟨L₀, hL₀⟩ := F.exists_scalarCoordinate_eq_linearMap j
  let L := L₀.comp data.cuspBasis.symm.toLinearMap
  let c : Fin d → ℂ := fun i ↦ L (fun t ↦ if i = t then 1 else 0)
  have hcoord (τ : ℍ) :
      F.scalarCoordinate j τ = ∑ i, c i * data.cuspBasis (F τ) i := by
    rw [hL₀]
    have h := L.pi_apply_eq_sum_univ (data.cuspBasis (F τ))
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, smul_eq_mul] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hsum := Asymptotics.IsBigO.sum (s := Finset.univ)
    (A := fun i τ ↦ c i * data.cuspBasis (F τ) i) fun i _ ↦
      (F.cuspComponent_isBigO_exp_of_le_exponent i C (hcoeff i)).const_mul_left (c i)
  exact hsum.congr_left fun τ ↦ by simpa only [Finset.sum_apply] using (hcoord τ).symm

/-- Every actual value-span coordinate has an exponential cusp bound from the lower cutoffs of
the normally convergent component expansions. -/
theorem scalarCoordinate_isBigO_exp (F : HolomorphicWeakVectorForm data k)
    (j : Fin F.effectiveRank) :
    ∃ C : ℝ, F.scalarCoordinate j =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  let B := ∑ i, |data.exponent i (data.lower i)|
  refine ⟨-2 * Real.pi * (-B),
    F.scalarCoordinate_isBigO_exp_of_le_exponent (-B) ?_ j⟩
  intro i n hn
  have hlow : (data.lower i : ℝ) ≤ n := by exact_mod_cast F.lower_le_of_coeff_ne_zero hn
  have hB : |data.exponent i (data.lower i)| ≤ B :=
    Finset.single_le_sum (fun t _ ↦ abs_nonneg (data.exponent t (data.lower t))) (Finset.mem_univ i)
  have he : -B ≤ data.exponent i (data.lower i) := by
    linarith [neg_abs_le (data.exponent i (data.lower i))]
  simp only [NormalizedCuspData.exponent_def] at he ⊢
  linarith

/-- The modular Wronskian of the actual value-span coordinates has weight `s (k + s - 1)`, where
`s` is the effective rank, and transforms by the determinant character. -/
theorem modularWronskian_scalarCoordinate_slash {d : ℕ} {data : NormalizedCuspData d} {k : ℤ}
    (F : HolomorphicWeakVectorForm data k) (γ : SL(2, ℤ)) :
    modularWronskian k F.scalarCoordinate ∣[(F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)] γ =
      fun τ ↦ (F.determinantCharacter γ : ℂ) * modularWronskian k F.scalarCoordinate τ := by
  rw [TauCeti.modularWronskian_slash F.scalarCoordinate_mdifferentiable
    (A := F.restrictedMatrix γ) fun i ↦ ?_, F.restrictedMatrix_det]
  rw [F.scalarCoordinate_slash γ i]
  funext τ
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply]

end HolomorphicWeakVectorForm

end
end TauCeti
