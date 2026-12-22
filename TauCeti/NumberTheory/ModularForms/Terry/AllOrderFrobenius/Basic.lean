/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.OfScalars
public import TauCeti.Analysis.ODE.Complex.LinearSystem
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Instances.Matrix

/-!
# Euler operators and companion systems

This file defines scalar Euler operators, their iterated jets, and the first-order companion
system on the ordinary locus. It transfers uniqueness of the native complex linear system to
scalar Euler equations, independently of the Frobenius recurrence and convergence estimates.
-/

public noncomputable section

open Complex Filter Finset FormalMultilinearSeries Topology
open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-- The `n`-fold iterate of the Euler derivative `θ f(q) = q f'(q)`. -/
@[expose] def iteratedEulerDeriv : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | n + 1, f => fun q => q * deriv (iteratedEulerDeriv n f) q

/-- Iteration of the shifted Euler operator `α + θ`, acting on the holomorphic Frobenius
factor after `q^α` has been removed. -/
@[expose] def shiftedIteratedEulerDeriv (α : ℂ) : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | n + 1, f => fun q ↦
      α * shiftedIteratedEulerDeriv α n f q +
        q * deriv (shiftedIteratedEulerDeriv α n f) q

/-- A monic scalar Euler differential operator of order `s`. -/
@[expose] def scalarEulerOperator (s : ℕ) (u : Fin s → ℂ → ℂ) (f : ℂ → ℂ) (q : ℂ) : ℂ :=
  iteratedEulerDeriv s f q + ∑ j : Fin s, u j q * iteratedEulerDeriv j f q

/-- The vector of Euler jets of orders strictly below `s`. -/
@[expose] def eulerJet (s : ℕ) (f : ℂ → ℂ) (q : ℂ) : Fin s → ℂ :=
  fun d ↦ iteratedEulerDeriv d f q

@[simp]
theorem eulerJet_apply (s : ℕ) (f : ℂ → ℂ) (q : ℂ) (d : Fin s) :
    eulerJet s f q d = iteratedEulerDeriv d f q := rfl

/-- The constant shift part of the ordinary first-order system for Euler jets. -/
noncomputable def eulerJetShift (s : ℕ) : (Fin s → ℂ) →L[ℂ] (Fin s → ℂ) :=
  ({ toFun := fun v d ↦ if h : d.val + 1 < s then v ⟨d.val + 1, h⟩ else 0,
      map_add' := by
        intro v w
        ext d
        simp only [Pi.add_apply]
        split_ifs <;> simp,
      map_smul' := by
        intro c v
        ext d
        simp only [Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp } : (Fin s → ℂ) →ₗ[ℂ] (Fin s → ℂ)).toContinuousLinearMap

/-- The constant map inserting one coordinate into the final Euler-jet slot. -/
noncomputable def eulerJetLast (s : ℕ) (j : Fin s) :
    (Fin s → ℂ) →L[ℂ] (Fin s → ℂ) :=
  ({ toFun := fun v d ↦ if d.val + 1 = s then v j else 0,
      map_add' := by
        intro v w
        ext d
        simp only [Pi.add_apply]
        split_ifs <;> simp,
      map_smul' := by
        intro c v
        ext d
        simp only [Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp } : (Fin s → ℂ) →ₗ[ℂ] (Fin s → ℂ)).toContinuousLinearMap

/-- On the ordinary locus `q ≠ 0`, the scalar Euler equation is the first-order system on Euler
jets with this companion operator. -/
noncomputable def eulerCompanionSystem (s : ℕ) (u : Fin s → ℂ → ℂ) (q : ℂ) :
    (Fin s → ℂ) →L[ℂ] (Fin s → ℂ) :=
  q⁻¹ • eulerJetShift s + ∑ j : Fin s, (-q⁻¹ * u j q) • eulerJetLast s j

@[simp]
theorem eulerCompanionSystem_apply_of_lt {s : ℕ} {u : Fin s → ℂ → ℂ} {q : ℂ}
    (v : Fin s → ℂ) (d : Fin s) (hd : d.val + 1 < s) :
    eulerCompanionSystem s u q v d = q⁻¹ * v ⟨d.val + 1, hd⟩ := by
  classical
  simp [eulerCompanionSystem, eulerJetShift, eulerJetLast, hd, Nat.ne_of_lt hd]

@[simp]
theorem eulerCompanionSystem_apply_last {s : ℕ} {u : Fin s → ℂ → ℂ} {q : ℂ}
    (v : Fin s → ℂ) (d : Fin s) (hd : d.val + 1 = s) :
    eulerCompanionSystem s u q v d = -q⁻¹ * ∑ j : Fin s, u j q * v j := by
  classical
  simp [eulerCompanionSystem, eulerJetShift, eulerJetLast, hd, Finset.mul_sum]
  ring_nf

/-- Analytic scalar coefficients give an analytic companion system at every ordinary point. -/
theorem analyticAt_eulerCompanionSystem {s : ℕ} {u : Fin s → ℂ → ℂ} {q : ℂ}
    (hq : q ≠ 0) (hu : ∀ j, AnalyticAt ℂ (u j) q) :
    AnalyticAt ℂ (eulerCompanionSystem s u) q := by
  apply ((analyticAt_id.inv hq).smul analyticAt_const).add
  exact Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
    ((analyticAt_id.inv hq).neg.mul (hu j)).smul analyticAt_const

/-- At an ordinary point, a scalar Euler solution has Euler jets satisfying the companion
first-order system. -/
theorem hasDerivAt_eulerJet_of_scalarEulerOperator_eq_zero {s : ℕ} {u : Fin s → ℂ → ℂ}
    {f : ℂ → ℂ} {q : ℂ} (hq : q ≠ 0)
    (hdiff : ∀ d : Fin s, DifferentiableAt ℂ (iteratedEulerDeriv d f) q)
    (heq : scalarEulerOperator s u f q = 0) :
    HasDerivAt (eulerJet s f) (eulerCompanionSystem s u q (eulerJet s f q)) q := by
  rw [hasDerivAt_pi]
  intro d
  by_cases hd : d.val + 1 < s
  · rw [eulerCompanionSystem_apply_of_lt _ _ hd]
    apply (hdiff d).hasDerivAt.congr_deriv
    change deriv (iteratedEulerDeriv d f) q = q⁻¹ * iteratedEulerDeriv (d.val + 1) f q
    rw [iteratedEulerDeriv, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  · have hdlast : d.val + 1 = s := by omega
    rw [eulerCompanionSystem_apply_last _ _ hdlast]
    apply (hdiff d).hasDerivAt.congr_deriv
    have hleading : iteratedEulerDeriv s f q = -∑ j : Fin s,
        u j q * iteratedEulerDeriv j f q := by
      rw [scalarEulerOperator] at heq
      linear_combination heq
    change deriv (iteratedEulerDeriv d f) q =
      -q⁻¹ * ∑ j : Fin s, u j q * iteratedEulerDeriv j f q
    calc
      deriv (iteratedEulerDeriv d f) q =
          q⁻¹ * iteratedEulerDeriv (d.val + 1) f q := by
        rw [iteratedEulerDeriv, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
      _ = q⁻¹ * iteratedEulerDeriv s f q := by rw [hdlast]
      _ = -q⁻¹ * ∑ j : Fin s, u j q * iteratedEulerDeriv j f q := by
        rw [hleading]
        ring

/-- Euler jets are differentiable on a domain when every scalar jet coordinate is. -/
theorem differentiableOn_eulerJet {s : ℕ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (hf : ∀ d : Fin s, DifferentiableOn ℂ (iteratedEulerDeriv d f) Ω) :
    DifferentiableOn ℂ (eulerJet s f) Ω := by
  exact differentiableOn_pi.mpr hf

/-- On an open preconnected ordinary domain, two scalar Euler solutions with the same initial
Euler jets agree everywhere.  This is the scalar-to-system adapter consuming the native complex
linear-system uniqueness theorem. -/
theorem eqOn_of_scalarEulerOperator_eq_zero {s : ℕ}
    {u : Fin s → ℂ → ℂ} {f g : ℂ → ℂ} {Ω : Set ℂ} {q₀ : ℂ}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hq₀ : q₀ ∈ Ω)
    (hordinary : ∀ q ∈ Ω, q ≠ 0) (hu : ∀ j, AnalyticAt ℂ (u j) q₀)
    (hf : ∀ d : Fin s, DifferentiableOn ℂ (iteratedEulerDeriv d f) Ω)
    (hg : ∀ d : Fin s, DifferentiableOn ℂ (iteratedEulerDeriv d g) Ω)
    (hfeq : ∀ q ∈ Ω, scalarEulerOperator s u f q = 0)
    (hgeq : ∀ q ∈ Ω, scalarEulerOperator s u g q = 0)
    (hjet : eulerJet s f q₀ = eulerJet s g q₀) :
    Set.EqOn f g Ω := by
  rcases Nat.eq_zero_or_pos s with hs0 | hs
  · subst s
    intro q hq
    simpa [scalarEulerOperator, iteratedEulerDeriv] using
      (hfeq q hq).trans (hgeq q hq).symm
  have hfode : ∀ᶠ q in 𝓝 q₀,
      HasDerivAt (eulerJet s f) (eulerCompanionSystem s u q (eulerJet s f q)) q :=
    Filter.eventually_of_mem (hΩ.mem_nhds hq₀) fun q hq ↦
      hasDerivAt_eulerJet_of_scalarEulerOperator_eq_zero (hordinary q hq)
        (fun d ↦ (hf d q hq).differentiableAt (hΩ.mem_nhds hq)) (hfeq q hq)
  have hgode : ∀ᶠ q in 𝓝 q₀,
      HasDerivAt (eulerJet s g) (eulerCompanionSystem s u q (eulerJet s g q)) q :=
    Filter.eventually_of_mem (hΩ.mem_nhds hq₀) fun q hq ↦
      hasDerivAt_eulerJet_of_scalarEulerOperator_eq_zero (hordinary q hq)
        (fun d ↦ (hg d q hq).differentiableAt (hΩ.mem_nhds hq)) (hgeq q hq)
  have hfode' : ∀ᶠ q in 𝓝 q₀, HasDerivAt (eulerJet s f)
      (eulerCompanionSystem s u q (eulerJet s f q) + (fun _ : ℂ ↦ (0 : Fin s → ℂ)) q) q :=
    hfode.mono fun q hq ↦ by simpa using hq
  have hgode' : ∀ᶠ q in 𝓝 q₀, HasDerivAt (eulerJet s g)
      (eulerCompanionSystem s u q (eulerJet s g q) + (fun _ : ℂ ↦ (0 : Fin s → ℂ)) q) q :=
    hgode.mono fun q hq ↦ by simpa using hq
  have hjets := eqOn_of_hasDerivAt_clm_apply_add hΩ hΩc hq₀
    (analyticAt_eulerCompanionSystem (hordinary q₀ hq₀) hu)
    (differentiableOn_eulerJet hf) (differentiableOn_eulerJet hg)
    hfode' hgode' hjet
  intro q hq
  have hzero := congrFun (hjets hq) (⟨0, hs⟩ : Fin s)
  simpa [eulerJet, iteratedEulerDeriv] using hzero

end TauCeti
