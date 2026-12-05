/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# A local minimum test for a squared cutoff
-/

public section

open Filter
open scoped Topology

namespace TauCeti
/-- At a local minimum of `a² u` with positive cutoff `a`, the first derivative relation
eliminates the mixed term from the second derivative inequality. -/
theorem sq_mul_second_deriv_nonneg_at_localMin {a u : ℝ → ℝ} {s a₂ u₂ : ℝ}
    (ha : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ a t)
    (hu : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ u t)
    (ha₂ : HasDerivAt (deriv a) a₂ s) (hu₂ : HasDerivAt (deriv u) u₂ s)
    (ha0 : 0 < a s) (hmin : IsLocalMin (fun t ↦ (a t) ^ 2 * u t) s) :
    (a s) * deriv u s + 2 * deriv a s * u s = 0 ∧
      0 ≤ (a s) ^ 2 * u₂ + (2 * a s * a₂ - 6 * (deriv a s) ^ 2) * u s := by
  let F : ℝ → ℝ := a ^ 2 * u
  let D (t : ℝ) := (2 * a t * deriv a t) * u t + (a t) ^ 2 * deriv u t
  have hD {t : ℝ} (hat : DifferentiableAt ℝ a t) (hut : DifferentiableAt ℝ u t) :
      HasDerivAt F (D t) t := by
    simpa only [D, F, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (hat.hasDerivAt.pow 2).mul hut.hasDerivAt
  have hder := hD ha.self_of_nhds hu.self_of_nhds
  have hminF : IsLocalMin F s := hmin
  have hFirst := hminF.deriv_eq_zero
  rw [hder.deriv] at hFirst
  have hFirstFact : a s * (a s * deriv u s + 2 * deriv a s * u s) = 0 := by
    dsimp only [D] at hFirst
    linarith only [congrArg (fun x : ℝ ↦ x) hFirst]
  have hzero := (mul_eq_zero.mp hFirstFact).resolve_left ha0.ne'
  refine ⟨hzero, ?_⟩
  have hDeq : deriv F =ᶠ[𝓝 s] D :=
    (ha.and hu).mono fun _ ht ↦ (hD ht.1 ht.2).deriv
  have ha₁ := ha.self_of_nhds.hasDerivAt
  have hu₁ := hu.self_of_nhds.hasDerivAt
  have hD₂raw := (((ha₁.const_mul 2).mul ha₂).mul hu₁).add ((ha₁.pow 2).mul hu₂)
  have hD₂ := hD₂raw.congr_of_eventuallyEq hDeq
  have hSecond := deriv_deriv_nonneg_of_isLocalMin hder.continuousAt hminF
  rw [hD₂.deriv] at hSecond
  simp only [Pi.mul_apply, Pi.pow_apply] at hSecond
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hSecond
  have hcross := congrArg (fun x : ℝ ↦ 4 * deriv a s * x) hzero
  nlinarith only [hSecond, hcross]

end TauCeti
