/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.NilpotentIndicialAnalyticGauge.LogarithmCover

/-! # Conditional exact companion transport for nilpotent regular-singular systems -/

open scoped ENNReal Matrix Matrix.Norms.Operator
attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti
@[expose] public section

section CompanionTransport

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- An exact companion transport turns the constructed vector fundamental matrix into a local
scalar basis: the recovered columns `recover (Y *ᵥ Pi.single i 1)` are scalar solutions, every
scalar solution is a unique constant linear combination of them on `U`, and the deck shift acts
on the coefficient vector by the local monodromy. The recovery map is complex-linear. The
transport is universally quantified: no particular MLDE implementation or external proof file is
assumed here. -/
theorem existsUnique_eqOn_companionSolution_and_deck
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = nilpotentIndicialMatrix r N)
    (hN : LieAlgebra.ad ℂ _ N ^ k = 0)
    {U : Set ℂ} (hU : IsOpen U) (hUconn : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hdom : ∀ z ∈ U, ‖Complex.exp z‖ₑ < R)
    (ScalarSolution : (ℂ → ℂ) → Prop)
    (jet : (ℂ → ℂ) → ℂ → d → ℂ)
    (recover : (ℂ → d → ℂ) →ₗ[ℂ] (ℂ → ℂ))
    (hjet_solution : ∀ f, ScalarSolution f → ∀ z ∈ U,
      HasDerivAt (jet f) (Bfun (Complex.exp z) *ᵥ jet f z) z)
    (hrecover_solution : ∀ v : ℂ → d → ℂ,
      (∀ z ∈ U, HasDerivAt v (Bfun (Complex.exp z) *ᵥ v z) z) →
      ScalarSolution (recover v))
    (hrecover_jet : ∀ f, ScalarSolution f → Set.EqOn (recover (jet f)) f U)
    (hrecover_congr : ∀ {v w : ℂ → d → ℂ}, Set.EqOn v w U →
      Set.EqOn (recover v) (recover w) U)
    (hrecover_injective : ∀ {v w : ℂ → d → ℂ},
      (∀ z ∈ U, HasDerivAt v (Bfun (Complex.exp z) *ᵥ v z) z) →
      (∀ z ∈ U, HasDerivAt w (Bfun (Complex.exp z) *ᵥ w z) z) →
      Set.EqOn (recover v) (recover w) U → Set.EqOn v w U)
    (hrecover_shift : ∀ (v : ℂ → d → ℂ) z, z ∈ U →
      z + 2 * Real.pi * Complex.I ∈ U →
      recover v (z + 2 * Real.pi * Complex.I) =
        recover (fun u ↦ v (u + 2 * Real.pi * Complex.I)) z)
    {f : ℂ → ℂ} (hf : ScalarSolution f) :
    (∀ c : d → ℂ, ScalarSolution
      (recover (fun z ↦ nilpotentLogFundamentalMatrix B r N k z *ᵥ c))) ∧
    (∃! c : d → ℂ, Set.EqOn f (fun z ↦ ∑ i, c i *
      recover (fun u ↦ nilpotentLogFundamentalMatrix B r N k u *ᵥ Pi.single i 1) z) U) ∧
    ∀ (c : d → ℂ) z, z ∈ U → z + 2 * Real.pi * Complex.I ∈ U →
      recover (fun u ↦ nilpotentLogFundamentalMatrix B r N k u *ᵥ c)
          (z + 2 * Real.pi * Complex.I) =
        recover (fun u ↦ nilpotentLogFundamentalMatrix B r N k u *ᵥ
          (nilpotentLocalMonodromy r N *ᵥ c)) z := by
  let Y := nilpotentLogFundamentalMatrix B r N k
  have hvec := existsUnique_eqOn_nilpotentLogFundamentalMatrix_mulVec
    hB hB0 hN hU hUconn hz₀ hdom (hjet_solution f hf)
  obtain ⟨c, hc, hc_unique⟩ := hvec
  have hscalar : Set.EqOn f (recover (fun z ↦ Y z *ᵥ c)) U := by
    exact (hrecover_jet f hf).symm.trans (hrecover_congr hc)
  refine ⟨fun e ↦ hrecover_solution _ fun z hz ↦
      hasDerivAt_nilpotentLogFundamentalVec hB hB0 hN e (hdom z hz), ?_, ?_⟩
  · have hcols (e : d → ℂ) (z : ℂ) :
        recover (fun u ↦ nilpotentLogFundamentalMatrix B r N k u *ᵥ e) z =
          ∑ i, e i * recover (fun u ↦ nilpotentLogFundamentalMatrix B r N k u *ᵥ
            Pi.single i 1) z := by
      have hY : (fun u ↦ nilpotentLogFundamentalMatrix B r N k u *ᵥ e) =
          ∑ i, e i • fun u ↦ nilpotentLogFundamentalMatrix B r N k u *ᵥ Pi.single i 1 := by
        funext u j
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hY, map_sum]
      simp [Finset.sum_apply]
    simp only [← hcols]
    refine ⟨c, hscalar, fun e he ↦ ?_⟩
    apply hc_unique e
    apply hrecover_injective (hjet_solution f hf)
      (fun z hz ↦ hasDerivAt_nilpotentLogFundamentalVec hB hB0 hN e (hdom z hz))
    exact (hrecover_jet f hf).trans he
  · intro e z hz hzshift
    rw [hrecover_shift _ z hz hzshift]
    apply (hrecover_congr
      (v := fun u ↦ Y (u + 2 * Real.pi * Complex.I) *ᵥ e)
      (w := fun u ↦ Y u *ᵥ (nilpotentLocalMonodromy r N *ᵥ e)) ?_) hz
    intro u _hu
    change Y (u + 2 * Real.pi * Complex.I) *ᵥ e =
      Y u *ᵥ (nilpotentLocalMonodromy r N *ᵥ e)
    rw [show Y (u + 2 * Real.pi * Complex.I) =
      Y u * nilpotentLocalMonodromy r N by
        exact nilpotentLogFundamentalMatrix_add_two_pi_mul_I B r N k u,
      Matrix.mulVec_mulVec]

/-- Conditional companion transport specialized directly to an analytic coefficient matrix.
The Taylor coefficients and their convergence are obtained internally from `Bfun`. -/
theorem existsUnique_eqOn_analytic_companionSolution_and_deck
    {Bfun : ℂ → Matrix d d ℂ} {r : ℂ} {N : Matrix d d ℂ}
    {k : ℕ} {R : ℝ≥0∞}
    (hB : DifferentiableOn ℂ Bfun (Metric.eball 0 R)) (hR : 0 < R)
    (hB0 : Bfun 0 = nilpotentIndicialMatrix r N)
    (hN : LieAlgebra.ad ℂ _ N ^ k = 0)
    {U : Set ℂ} (hU : IsOpen U) (hUconn : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hdom : ∀ z ∈ U, ‖Complex.exp z‖ₑ < R)
    (ScalarSolution : (ℂ → ℂ) → Prop)
    (jet : (ℂ → ℂ) → ℂ → d → ℂ)
    (recover : (ℂ → d → ℂ) →ₗ[ℂ] (ℂ → ℂ))
    (hjet_solution : ∀ f, ScalarSolution f → ∀ z ∈ U,
      HasDerivAt (jet f) (Bfun (Complex.exp z) *ᵥ jet f z) z)
    (hrecover_solution : ∀ v : ℂ → d → ℂ,
      (∀ z ∈ U, HasDerivAt v (Bfun (Complex.exp z) *ᵥ v z) z) →
      ScalarSolution (recover v))
    (hrecover_jet : ∀ f, ScalarSolution f → Set.EqOn (recover (jet f)) f U)
    (hrecover_congr : ∀ {v w : ℂ → d → ℂ}, Set.EqOn v w U →
      Set.EqOn (recover v) (recover w) U)
    (hrecover_injective : ∀ {v w : ℂ → d → ℂ},
      (∀ z ∈ U, HasDerivAt v (Bfun (Complex.exp z) *ᵥ v z) z) →
      (∀ z ∈ U, HasDerivAt w (Bfun (Complex.exp z) *ᵥ w z) z) →
      Set.EqOn (recover v) (recover w) U → Set.EqOn v w U)
    (hrecover_shift : ∀ (v : ℂ → d → ℂ) z, z ∈ U →
      z + 2 * Real.pi * Complex.I ∈ U →
      recover v (z + 2 * Real.pi * Complex.I) =
        recover (fun u ↦ v (u + 2 * Real.pi * Complex.I)) z)
    {f : ℂ → ℂ} (hf : ScalarSolution f) :
    (∀ c : d → ℂ, ScalarSolution
      (recover (fun z ↦ nilpotentLogFundamentalMatrix
        (analyticMatrixTaylorCoeff Bfun) r N k z *ᵥ c))) ∧
    (∃! c : d → ℂ, Set.EqOn f (fun z ↦ ∑ i, c i *
      recover (fun u ↦ nilpotentLogFundamentalMatrix
        (analyticMatrixTaylorCoeff Bfun) r N k u *ᵥ Pi.single i 1) z) U) ∧
    ∀ (c : d → ℂ) z, z ∈ U → z + 2 * Real.pi * Complex.I ∈ U →
      recover (fun u ↦ nilpotentLogFundamentalMatrix
          (analyticMatrixTaylorCoeff Bfun) r N k u *ᵥ c)
          (z + 2 * Real.pi * Complex.I) =
        recover (fun u ↦ nilpotentLogFundamentalMatrix
          (analyticMatrixTaylorCoeff Bfun) r N k u *ᵥ
          (nilpotentLocalMonodromy r N *ᵥ c)) z := by
  exact existsUnique_eqOn_companionSolution_and_deck
    (hasFPowerSeriesOnBall_analyticMatrixTaylorCoeff hB hR)
    (by simpa using hB0) hN hU hUconn hz₀ hdom ScalarSolution jet recover
    hjet_solution hrecover_solution hrecover_jet hrecover_congr hrecover_injective
    hrecover_shift hf

end CompanionTransport

end
end TauCeti
