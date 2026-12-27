/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.AllOrderFrobenius.Convergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Frobenius solutions on the logarithmic cover

This file pulls the arbitrary-order Frobenius construction back along the complex exponential.
It identifies the `d`th derivative upstairs with `exp (z * α)` times the `d`th
shifted Euler iterate of the factor at `exp z`, and proves
the pulled-back scalar equation. It also proves the scalar deck-translation law. No modular-form
hypotheses are used.
-/

public noncomputable section

open Complex Filter Finset FormalMultilinearSeries Topology
open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-- The expression obtained by pulling a formal Frobenius branch back along the exponential
coordinate. Analyticity is established separately from coefficient convergence. -/
def frobeniusLogCoverSolution (s : ℕ) (u : Fin s → ℕ → ℂ) (a z : ℂ) : ℂ :=
  Complex.exp (z * a) * frobeniusHolomorphicFactor s u a (Complex.exp z)

/-- Evaluation formula for a Frobenius branch on the logarithmic cover. -/
@[simp] theorem frobeniusLogCoverSolution_apply
    (s : ℕ) (u : Fin s → ℕ → ℂ) (a z : ℂ) :
    frobeniusLogCoverSolution s u a z =
      Complex.exp (z * a) * frobeniusHolomorphicFactor s u a (Complex.exp z) := by
  simp only [frobeniusLogCoverSolution]

/-- The `d`th derivative upstairs is `exp (z * α)` times the `d`th shifted Euler iterate
of the factor evaluated at `exp z`, under coefficient-radius bounds. -/
theorem iteratedDeriv_frobeniusLogCoverSolution {s : ℕ}
    {u : Fin s → ℕ → ℂ} {r : ℝ≥0∞} {α : ℂ}
    (hu : ∀ j, r ≤ (ofScalars ℂ (u j)).radius)
    {z : ℂ} (hz : ‖Complex.exp z‖ₑ < r) (d : ℕ) :
    iteratedDeriv d (frobeniusLogCoverSolution s u α) z =
      Complex.exp (z * α) * ((TauCeti.shiftedEulerOp α)^[d])
        (frobeniusHolomorphicFactor s u α) (Complex.exp z) := by
  have hf := hasFPowerSeriesOnBall_frobeniusHolomorphicFactor (lt_of_le_of_lt bot_le hz)
    hu α
  have hshift (e : ℕ) := HasFPowerSeriesOnBall.iterate_shiftedEulerOp_ofScalars hf α e
  induction d generalizing z with
  | zero => simp [iteratedDeriv, frobeniusLogCoverSolution_apply]
  | succ d ih =>
      have hopen : IsOpen (Complex.exp ⁻¹' Metric.eball (0 : ℂ) r) :=
        Metric.isOpen_eball.preimage Complex.continuous_exp
      have hzopen : z ∈ Complex.exp ⁻¹' Metric.eball (0 : ℂ) r :=
        mem_eball_zero_iff.mpr hz
      have hlocal : iteratedDeriv d (frobeniusLogCoverSolution s u α) =ᶠ[𝓝 z]
          fun w ↦ Complex.exp (w * α) * ((TauCeti.shiftedEulerOp α)^[d])
            (frobeniusHolomorphicFactor s u α) (Complex.exp w) :=
        Filter.eventually_of_mem (hopen.mem_nhds hzopen) fun w hw ↦
          ih (mem_eball_zero_iff.mp hw)
      rw [iteratedDeriv_succ, hlocal.deriv_eq]
      have he : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * α))
          (α * Complex.exp (z * α)) z := by
        convert (Complex.hasDerivAt_exp (z * α)).comp z
          ((hasDerivAt_id z).mul_const α) using 1
        · funext w
          apply congrArg Complex.exp
          simp only [id_eq]
        · ring
      have hg := (hshift d).differentiableOn.differentiableAt
        (Metric.isOpen_eball.mem_nhds (mem_eball_zero_iff.mpr hz)) |>.hasDerivAt
      have hcomp := hg.comp z (Complex.hasDerivAt_exp z)
      have hcomp' : HasDerivAt (fun w : ℂ ↦ ((TauCeti.shiftedEulerOp α)^[d])
          (frobeniusHolomorphicFactor s u α) (Complex.exp w))
          (deriv (((TauCeti.shiftedEulerOp α)^[d])
              (frobeniusHolomorphicFactor s u α)) (Complex.exp z) * Complex.exp z) z := by
        convert hcomp using 1
        funext w
        rfl
      have hproduct : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * α) *
          ((TauCeti.shiftedEulerOp α)^[d])
            (frobeniusHolomorphicFactor s u α) (Complex.exp w)) (
          α * Complex.exp (z * α) * ((TauCeti.shiftedEulerOp α)^[d])
              (frobeniusHolomorphicFactor s u α) (Complex.exp z) +
            Complex.exp (z * α) *
              (deriv (((TauCeti.shiftedEulerOp α)^[d])
                (frobeniusHolomorphicFactor s u α)) (Complex.exp z) *
                Complex.exp z)) z := by
        convert he.mul hcomp' using 1
      rw [hproduct.deriv, Function.iterate_succ_apply', TauCeti.shiftedEulerOp_apply]
      ring

/-- The scalar Euler operator pulled back to the logarithmic covering coordinate. -/
def scalarLogCoverOperator (s : ℕ) (U : Fin s → ℂ → ℂ)
    (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  iteratedDeriv s f z + ∑ j : Fin s, U j (Complex.exp z) * iteratedDeriv j f z

/-- Evaluation formula for the pulled-back scalar Euler operator. -/
@[simp] theorem scalarLogCoverOperator_apply (s : ℕ) (U : Fin s → ℂ → ℂ)
    (f : ℂ → ℂ) (z : ℂ) :
    scalarLogCoverOperator s U f z =
      iteratedDeriv s f z + ∑ j : Fin s, U j (Complex.exp z) * iteratedDeriv j f z := by
  simp only [scalarLogCoverOperator]

/-- Every logarithmic-cover Frobenius branch is analytic on the full lifted coefficient domain. -/
theorem analyticAt_frobeniusLogCoverSolution {s : ℕ}
    {u : Fin s → ℕ → ℂ} {r : ℝ≥0∞} {α : ℂ}
    (hu : ∀ j, r ≤ (ofScalars ℂ (u j)).radius)
    {z : ℂ} (hz : ‖Complex.exp z‖ₑ < r) :
    AnalyticAt ℂ (frobeniusLogCoverSolution s u α) z := by
  have hf := hasFPowerSeriesOnBall_frobeniusHolomorphicFactor (lt_of_le_of_lt bot_le hz)
    hu α
  rw [funext fun w ↦ frobeniusLogCoverSolution_apply s u α w]
  exact ((analyticAt_id.mul analyticAt_const).cexp.mul
    ((hf.analyticAt_of_mem (mem_eball_zero_iff.mpr hz)).comp
      analyticAt_cexp))

/-- At a nonresonant indicial exponent, convergent logarithmic-cover branches satisfy the
pulled-back order-`s` equation. -/
theorem scalarLogCoverOperator_frobeniusLogCoverSolution_eq_zero_of_isNonresonantIndicialExponent
    {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {α : ℂ}
    (hα : IsNonresonantIndicialExponent s u α)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    {z : ℂ} (hz : ‖Complex.exp z‖ₑ < r) :
    scalarLogCoverOperator s U (frobeniusLogCoverSolution s u α) z = 0 := by
  rw [scalarLogCoverOperator_apply,
    iteratedDeriv_frobeniusLogCoverSolution (fun j ↦ (hU j).r_le) hz]
  simp_rw [iteratedDeriv_frobeniusLogCoverSolution (fun j ↦ (hU j).r_le) hz]
  calc
    _ = Complex.exp (z * α) *
        (((TauCeti.shiftedEulerOp α)^[s])
            (frobeniusHolomorphicFactor s u α) (Complex.exp z) +
          ∑ j : Fin s, U j (Complex.exp z) *
            ((TauCeti.shiftedEulerOp α)^[j])
              (frobeniusHolomorphicFactor s u α) (Complex.exp z)) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by
      rw [shiftedEulerOperator_frobeniusHolomorphicFactor_eq_zero_of_isNonresonantIndicialExponent
        hα hU hz, mul_zero]

/-- Each branch of a complete nonresonant root family solves the logarithmic-cover equation. -/
theorem scalarLogCoverOperator_frobeniusLogCoverSolution_eq_zero {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hroots : IsIndicialRootFamily s u a) (hnr : PairwiseNonintegral a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    (i : Fin s) {z : ℂ} (hz : ‖Complex.exp z‖ₑ < r) :
    scalarLogCoverOperator s U (frobeniusLogCoverSolution s u (a i)) z = 0 :=
  scalarLogCoverOperator_frobeniusLogCoverSolution_eq_zero_of_isNonresonantIndicialExponent
    (hroots.isNonresonantIndicialExponent hnr i) hU hz

/-- Deck translation by one positive period multiplies the logarithmic-cover expression by
`exp (2πi a)`. Under the convergence hypotheses of
`analyticAt_frobeniusLogCoverSolution`, this identity describes one-turn analytic continuation. -/
theorem frobeniusLogCoverSolution_add_two_pi_mul_I
    (s : ℕ) (u : Fin s → ℕ → ℂ) (a z : ℂ) :
    frobeniusLogCoverSolution s u a (z + 2 * Real.pi * I) =
      Complex.exp (2 * Real.pi * I * a) * frobeniusLogCoverSolution s u a z := by
  rw [frobeniusLogCoverSolution_apply, frobeniusLogCoverSolution_apply]
  rw [show (z + 2 * Real.pi * I) * a = 2 * Real.pi * I * a + z * a by ring,
    Complex.exp_add, Complex.exp_periodic]
  ring

end TauCeti
