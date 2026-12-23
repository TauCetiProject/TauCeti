/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.SieveSystem

/-!
# Finite-place floor and density normalization

The two descent formulas meet at the last-entry density. The raw mass estimates
use the same denominator at every floor.

Adapted from `norm_div_massRatio_le`, `norm_floorForm_zero_div_massRatio_le` and
`exists_intermediateGroup_sieveSystem` in `New/Spanning/MainTerm/FiniteSieveSystem.lean`
of leanprover-community/riemann-hypothesis at `bc0e48a9c6`, from lsernau/grh-lean
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open MeasureTheory Function Matrix
open scoped ENNReal NNReal ComplexOrder

namespace TauCeti.SieveSystem

/-- Convert an extended norm bound with a mass factor to a bound on the normalized form. -/
theorem norm_div_toReal_le_of_enorm_le_mul {z : ℂ} {m D : ℝ≥0∞}
    (hD : D ≠ ∞) (h : ‖z‖ₑ ≤ D * m) :
    ‖z / (m.toReal : ℂ)‖ ≤ D.toReal := by
  simpa [norm_div] using ENNReal.toReal_mono hD (ENNReal.div_le_of_le_mul h : ‖z‖ₑ / m ≤ D)

/-- A full-group mass estimate and a relative subgroup saving bound the normalized bottom floor. -/
theorem norm_floor_zero_div_massRatio_le {z : ℂ} {full subgroup level integral : ℝ≥0∞}
    {unipotent : ℝ≥0} {base saving : ℝ} (hfull : full ≠ 0) (hfull' : full ≠ ∞)
    (hunipotent : unipotent ≠ 0)
    (hbase : 0 ≤ base) (hsaving : 0 < saving)
    (hzero : ‖z‖ₑ * full ≤ integral * subgroup)
    (hintegral : integral ≤ full * level * ENNReal.ofReal (base / saving)) :
    ‖z / ((subgroup * level / (unipotent : ℝ≥0∞) ^ 2).toReal : ℂ)‖ ≤
      base * (unipotent : ℝ) ^ 2 / saving := by
  have hbound : ‖z‖ₑ ≤ ENNReal.ofReal (base / saving) * (subgroup * level) := by
    rw [← ENNReal.mul_le_mul_iff_left hfull hfull']
    calc
      ‖z‖ₑ * full ≤ integral * subgroup := hzero
      _ ≤ (full * level * ENNReal.ofReal (base / saving)) * subgroup :=
        by gcongr
      _ = ENNReal.ofReal (base / saving) * (subgroup * level) * full := by ac_rfl
  have hu : (unipotent : ℝ≥0∞) ^ 2 ≠ 0 := by simpa using hunipotent
  have hm : (unipotent : ℝ≥0∞) ^ 2 ≠ ∞ :=
    ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hcancel := ENNReal.div_mul_cancel (b := subgroup * level) hu hm
  have hnormalized : ‖z‖ₑ ≤ ENNReal.ofReal (base / saving) * (unipotent : ℝ≥0∞) ^ 2 *
      (subgroup * level / (unipotent : ℝ≥0∞) ^ 2) := by
    rw [mul_assoc, mul_comm ((unipotent : ℝ≥0∞) ^ 2), hcancel]
    exact hbound
  have hreal := norm_div_toReal_le_of_enorm_le_mul
    (ne_of_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_ne le_top hm))) hnormalized
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hbase hsaving.le),
    ENNReal.toReal_pow, ENNReal.coe_toReal] at hreal
  convert hreal using 1
  ring

section

variable {C U : Type*} [Ring C] [MeasureSpace C] [TopologicalSpace U]
  {u : C → U} {back : U → C} {n : ℕ}
  {floor : ℕ → (ℕ → U) → (ℕ → U) → ℂ}
  {density : (ℕ → U) → (ℕ → U) → ℂ}
  {twistedFloor : ℕ → (ℕ → U) → (ℕ → U) → C → ℂ}
  {ψ : C → ℂ} {mass : ℝ} {energy : ℝ}
  {weight : ℕ → (ℕ → U) → ℝ} {decay : C → ℝ}

/-- Stitch the two raw floor descent formulas and divide by the common finite-place mass. -/
theorem of_floor_descent
    (hψ : ψ 0 = 1) (hmass : 0 ≤ mass)
    (hfloorInt : ∀ i, i < n → ∀ p q ξ, Integrable fun c ↦
      ψ (ξ * c) * floor (i + 1) (update p i (u c)) (update q i (u c)))
    (hfloorEq : ∀ i, i < n → ∀ p q ξ,
      (∫ c, ψ (ξ * c) * floor (i + 1) (update p i (u c)) (update q i (u c))) =
        twistedFloor i p q ξ)
    (hdensityInt : ∀ p q ξ, Integrable fun c ↦
      ψ (ξ * c) * density (update p n (u c)) (update q n (u c)))
    (hdensityEq : ∀ p q ξ,
      (∫ c, ψ (ξ * c) * density (update p n (u c)) (update q n (u c))) =
        twistedFloor n p q ξ)
    (hzero : ∀ i p q, twistedFloor i p q 0 = floor i p q)
    (htwist : ∀ i, i ≤ n → ∀ p q ξ, IsUnit ξ →
      ‖twistedFloor i p q ξ / (mass : ℂ)‖ ≤ decay ξ * (weight i p * weight i q))
    (hpos : ∀ {ι : Type} [Fintype ι] (a : ι → ℕ → U) (t : U), (∀ k, a k n = t) →
      (Matrix.of fun k l ↦ density (a k) (a l)).PosSemidef)
    (hcontinuous : Continuous density.uncurry)
    (hbottom : ∀ p q, ‖floor 0 p q / (mass : ℂ)‖ ≤ energy)
    (hoff : ∀ i, i < n → ∀ p q, IsUnit (back (p i) - back (q i)) →
      ‖floor (i + 1) p q / (mass : ℂ)‖ ≤
        decay (back (p i) - back (q i)) * (weight (i + 1) p * weight (i + 1) q)) :
    SieveSystem u back n
      (fun i p q ↦ (if i ≤ n then floor i p q else density p q) / (mass : ℂ))
      ψ energy weight decay := by
  have hstep (i : ℕ) (hi : i ≤ n) (p q : ℕ → U) (ξ : C) :
      let f := fun c ↦ ψ (ξ * c) * ((if i + 1 ≤ n then
        floor (i + 1) (update p i (u c)) (update q i (u c))
        else density (update p i (u c)) (update q i (u c))) / (mass : ℂ))
      Integrable f ∧ ∫ c, f c = twistedFloor i p q ξ / (mass : ℂ) := by
    dsimp only
    simp_rw [← mul_div_assoc, integral_div]
    by_cases h : i < n
    · simp only [ite_eq_left (show i + 1 ≤ n from h), hfloorEq i h]
      exact ⟨(hfloorInt i h p q ξ).div_const _, trivial⟩
    · have hei : i = n := le_antisymm hi (Nat.le_of_not_gt h)
      subst i
      simp only [ite_eq_right (Nat.not_succ_le_self n), hdensityEq]
      exact ⟨(hdensityInt p q ξ).div_const _, trivial⟩
  refine ⟨hψ, fun i hi p q ξ ↦ (hstep i hi p q ξ).1, ?_,
    fun i hi p q ξ hξ ↦ ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi p q
    simpa only [zero_mul, hψ, one_mul, ite_eq_left hi, hzero] using (hstep i hi p q 0).2
  · rw [(hstep i hi p q ξ).2]
    exact htwist i hi p q ξ hξ
  · intro ι _ a t ha
    simp only [Nat.not_succ_le_self, ite_false, div_eq_inv_mul]
    exact (hpos a t ha).smul (α := ℂ) (by positivity)
  · simpa only [uncurry_def, Nat.not_succ_le_self, ite_false] using
      hcontinuous.div_const (mass : ℂ)
  · simpa only [Nat.zero_le, ite_true] using hbottom
  · intro i hi p q hξ
    simpa only [ite_eq_left (Nat.succ_le_of_lt hi)] using hoff i hi p q hξ

end

end TauCeti.SieveSystem
