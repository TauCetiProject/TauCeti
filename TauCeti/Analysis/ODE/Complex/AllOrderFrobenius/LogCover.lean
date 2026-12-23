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
It identifies ordinary derivatives upstairs with shifted Euler derivatives downstairs and proves
the pulled-back scalar equation. No modular-form hypotheses are used.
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

/-- On the logarithmic cover, ordinary derivatives are the shifted Euler derivatives of the
holomorphic Frobenius factor. -/
theorem iteratedDeriv_frobeniusLogCoverSolution {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    (i : Fin s) {z : ℂ} (hz : ‖Complex.exp z‖ₑ < r) (d : ℕ) :
    iteratedDeriv d (frobeniusLogCoverSolution s u (a i)) z =
      Complex.exp (z * a i) * shiftedIteratedEulerDeriv (a i) d
        (frobeniusHolomorphicFactor s u (a i)) (Complex.exp z) := by
  have hf := hasFPowerSeriesOnBall_frobeniusHolomorphicFactor (hU i).r_pos
    (fun j ↦ (hU j).r_le) (a i)
  have hshift (e : ℕ) := HasFPowerSeriesOnBall.shiftedIteratedEulerDeriv_ofScalars hf (a i) e
  induction d generalizing z with
  | zero => simp [iteratedDeriv, frobeniusLogCoverSolution_apply]
  | succ d ih =>
      have hopen : IsOpen (Complex.exp ⁻¹' Metric.eball (0 : ℂ) r) :=
        Metric.isOpen_eball.preimage Complex.continuous_exp
      have hzopen : z ∈ Complex.exp ⁻¹' Metric.eball (0 : ℂ) r :=
        mem_eball_zero_iff.mpr hz
      have hlocal : iteratedDeriv d (frobeniusLogCoverSolution s u (a i)) =ᶠ[𝓝 z]
          fun w ↦ Complex.exp (w * a i) * shiftedIteratedEulerDeriv (a i) d
            (frobeniusHolomorphicFactor s u (a i)) (Complex.exp w) :=
        Filter.eventually_of_mem (hopen.mem_nhds hzopen) fun w hw ↦
          ih (mem_eball_zero_iff.mp hw)
      rw [iteratedDeriv_succ, hlocal.deriv_eq]
      have he : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * a i))
          (a i * Complex.exp (z * a i)) z := by
        convert (Complex.hasDerivAt_exp (z * a i)).comp z
          ((hasDerivAt_id z).mul_const (a i)) using 1
        · funext w
          apply congrArg Complex.exp
          simp only [id_eq]
        · ring
      have hg := (hshift d).differentiableOn.differentiableAt
        (Metric.isOpen_eball.mem_nhds (mem_eball_zero_iff.mpr hz)) |>.hasDerivAt
      have hcomp := hg.comp z (Complex.hasDerivAt_exp z)
      have hcomp' : HasDerivAt (fun w : ℂ ↦ shiftedIteratedEulerDeriv (a i) d
          (frobeniusHolomorphicFactor s u (a i)) (Complex.exp w))
          (deriv (shiftedIteratedEulerDeriv (a i) d
              (frobeniusHolomorphicFactor s u (a i))) (Complex.exp z) * Complex.exp z) z := by
        convert hcomp using 1
        funext w
        rfl
      have hproduct : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * a i) *
          shiftedIteratedEulerDeriv (a i) d
            (frobeniusHolomorphicFactor s u (a i)) (Complex.exp w)) (
          a i * Complex.exp (z * a i) * shiftedIteratedEulerDeriv (a i) d
              (frobeniusHolomorphicFactor s u (a i)) (Complex.exp z) +
            Complex.exp (z * a i) *
              (deriv (shiftedIteratedEulerDeriv (a i) d
                (frobeniusHolomorphicFactor s u (a i))) (Complex.exp z) *
                Complex.exp z)) z := by
        convert he.mul hcomp' using 1
      rw [hproduct.deriv, shiftedIteratedEulerDeriv_succ]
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
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    (i : Fin s) {z : ℂ} (hz : ‖Complex.exp z‖ₑ < r) :
    AnalyticAt ℂ (frobeniusLogCoverSolution s u (a i)) z := by
  have hf := hasFPowerSeriesOnBall_frobeniusHolomorphicFactor (hU i).r_pos
    (fun j ↦ (hU j).r_le) (a i)
  exact ((analyticAt_id.mul analyticAt_const).cexp.mul
    ((hf.analyticAt_of_mem (mem_eball_zero_iff.mpr hz)).comp
      analyticAt_cexp))

/-- The logarithmic-cover branches satisfy the pulled-back order-`s` equation. -/
theorem scalarLogCoverOperator_frobeniusLogCoverSolution_eq_zero {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hroots : IsIndicialRootFamily s u a) (hnr : PairwiseNonintegral a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    (i : Fin s) {z : ℂ} (hz : ‖Complex.exp z‖ₑ < r) :
    scalarLogCoverOperator s U (frobeniusLogCoverSolution s u (a i)) z = 0 := by
  rw [scalarLogCoverOperator_apply,
    iteratedDeriv_frobeniusLogCoverSolution hU i hz]
  simp_rw [iteratedDeriv_frobeniusLogCoverSolution hU i hz]
  calc
    _ = Complex.exp (z * a i) *
        (shiftedIteratedEulerDeriv (a i) s
            (frobeniusHolomorphicFactor s u (a i)) (Complex.exp z) +
          ∑ j : Fin s, U j (Complex.exp z) *
            shiftedIteratedEulerDeriv (a i) j
              (frobeniusHolomorphicFactor s u (a i)) (Complex.exp z)) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by
      rw [shiftedEulerOperator_frobeniusHolomorphicFactor_eq_zero
        hroots hnr hU i hz, mul_zero]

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

/-- Deck translation is diagonal on the indexed Frobenius family. Under convergence, root, and
nonresonance hypotheses this family forms the local Frobenius basis, so the identity gives local
monodromy. -/
theorem frobeniusLogCoverFamily_monodromy_diagonal
    (s : ℕ) (u : Fin s → ℕ → ℂ) (a : Fin s → ℂ) (z : ℂ) (i : Fin s) :
    frobeniusLogCoverSolution s u (a i) (z + 2 * Real.pi * I) =
      Matrix.diagonal (fun j ↦ Complex.exp (2 * Real.pi * I * a j)) i i *
        frobeniusLogCoverSolution s u (a i) z := by
  rw [Matrix.diagonal_apply_eq]
  exact frobeniusLogCoverSolution_add_two_pi_mul_I s u (a i) z

end TauCeti
