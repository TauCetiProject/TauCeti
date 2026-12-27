/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Solution
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Checks for the entropy equation

* The static entropy wave `ρ = exp (-⟪w, x⟫ / γ)`, `v = 0`, `s = ⟪w, x⟫` of the ideal gas
  `P = k eˢ ρ ^ γ` has constant pressure `k`, so it is a stationary solution. Its entropy is not
  constant when `w ≠ 0`, so it is not a barotropic flow.
* For this wave the density part `ρ⁻¹ ∂_ρ P ∂_w ρ` of the pressure force is
  `-k ‖w‖² exp (⟪w, x⟫ / γ)`, which does not vanish when `w ≠ 0`: the momentum equation must also
  contain the derivative of the pressure in the entropy.
* The field `(1, 0, t)` is not a solution, since `Bs = 1`.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler.Examples

variable {n : ℕ} {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}

/-- The static entropy wave with wave vector `w` for the exponent `γ`: density
`exp (-⟪w, x⟫ / γ)`, zero velocity and entropy `⟪w, x⟫`. -/
noncomputable def staticEntropyWave (γ : ℝ) (w : EuclideanSpace ℝ (Fin n))
    (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ × EuclideanSpace ℝ (Fin n) × ℝ :=
  (Real.exp (-⟪w, q.2⟫ / γ), 0, ⟪w, q.2⟫)

/-- The components of the static entropy wave. -/
@[simp] theorem staticEntropyWave_apply (γ : ℝ) (w : EuclideanSpace ℝ (Fin n))
    (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    staticEntropyWave γ w q = (Real.exp (-⟪w, q.2⟫ / γ), 0, ⟪w, q.2⟫) := (rfl)

/-- The pressure of an ideal gas with exponent `γ` is constant on the static entropy wave. -/
theorem idealGas_pressure_staticEntropyWave {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (w : EuclideanSpace ℝ (Fin n)) (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    (EquationOfState.idealGas k γ hk hγ).pressure
      ((staticEntropyWave γ w q).1, (staticEntropyWave γ w q).2.2) = k := by
  rw [EquationOfState.idealGas_pressure _ _ _ _ (by simp [Real.exp_pos])]
  simp only [staticEntropyWave_apply]
  rw [← Real.exp_mul, div_mul_cancel₀ _ hγ.ne', mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, mul_one]

/-- The derivative of the static entropy wave. -/
private theorem hasFDerivAt_staticEntropyWave (γ : ℝ) (w : EuclideanSpace ℝ (Fin n))
    (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (staticEntropyWave γ w)
      ((Real.exp (-⟪w, q.2⟫ / γ) • -γ⁻¹ • (innerSL ℝ w).comp (.snd ℝ ℝ _)).prod
        ((0 : ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
          ((innerSL ℝ w).comp (.snd ℝ ℝ _)))) q := by
  have hs : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ⟪w, q.2⟫)
      ((innerSL ℝ w).comp (.snd ℝ ℝ _)) q := ((innerSL ℝ w).comp (.snd ℝ ℝ _)).hasFDerivAt
  have hρ := (hs.const_mul (-γ⁻¹)).exp
  simp only [show ∀ r : ℝ, -γ⁻¹ * r = -r / γ from fun r ↦ by ring] at hρ
  unfold staticEntropyWave
  exact hρ.prodMk ((hasFDerivAt_const 0 q).prodMk hs)

/-- The derivative of the static entropy wave in the direction `(τ, y)`. -/
theorem fderiv_staticEntropyWave_apply (γ : ℝ) (w : EuclideanSpace ℝ (Fin n))
    (q τy : ℝ × EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (staticEntropyWave γ w) q τy =
      (-(Real.exp (-⟪w, q.2⟫ / γ) * γ⁻¹ * ⟪w, τy.2⟫), 0, ⟪w, τy.2⟫) := by
  simp [(hasFDerivAt_staticEntropyWave γ w q).fderiv, mul_assoc]

/-- The static entropy wave is a classical solution for the ideal gas. -/
theorem isSolution_staticEntropyWave {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (w : EuclideanSpace ℝ (Fin n)) (hD : UniqueDiffOn ℝ D) :
    (EquationOfState.idealGas k γ hk hγ).IsSolution D (staticEntropyWave γ w) := by
  have hd (q) (hq : q ∈ D) :=
    (hasFDerivAt_staticEntropyWave γ w q).differentiableAt.fderivWithin (hD q hq)
  refine ⟨hD, ?_, fun q _ ↦ by simp [Real.exp_pos],
    fun q hq ↦ ?_, fun q hq y ↦ ?_, fun q hq ↦ ?_⟩
  · have hs : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ⟪w, q.2⟫) :=
      contDiff_const.inner ℝ contDiff_snd
    unfold staticEntropyWave
    exact ((Real.contDiff_exp.comp (hs.neg.div_const γ)).prodMk
      (contDiff_const.prodMk hs)).contDiffOn
  · simp [hd q hq, fderiv_staticEntropyWave_apply]
  · simp only [idealGas_pressure_staticEntropyWave]
    simp [hd q hq, fderiv_staticEntropyWave_apply]
  · simp [hd q hq, fderiv_staticEntropyWave_apply]

/-- The entropy of the static entropy wave is not constant when `w ≠ 0`. -/
theorem not_exists_staticEntropyWave_entropy_eq (γ : ℝ) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ≠ 0) : ¬∃ s₀, ∀ q, (staticEntropyWave γ w q).2.2 = s₀ := by
  rintro ⟨s₀, h⟩
  have h₀ := (h (0, 0)).trans (h (0, w)).symm
  have hw₀ : ‖w‖ ^ 2 ≠ 0 := by simpa using hw
  exact hw₀ (by simpa using h₀.symm)

/-- On the static entropy wave the density part `ρ⁻¹ ∂_ρ P ∂_w ρ` of the pressure force along `w`
is `-k ‖w‖² exp (⟪w, x⟫ / γ)`, although the velocity and the pressure gradient vanish. -/
theorem densityDerivative_mul_fderiv_staticEntropyWave {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (w : EuclideanSpace ℝ (Fin n)) (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    ((staticEntropyWave γ w q).1)⁻¹ * (EquationOfState.idealGas k γ hk hγ).densityDerivative
        ((staticEntropyWave γ w q).1, (staticEntropyWave γ w q).2.2) *
        (fderiv ℝ (staticEntropyWave γ w) q (0, w)).1 =
      -k * ‖w‖ ^ 2 * Real.exp (⟪w, q.2⟫ / γ) := by
  have hρ : 0 < (staticEntropyWave γ w q).1 := by simp [Real.exp_pos]
  have hP := idealGas_pressure_staticEntropyWave hk hγ w q
  rw [EquationOfState.idealGas_pressure _ _ _ _ hρ] at hP
  rw [← EquationOfState.soundSpeed_sq _ (by simpa using hρ),
    EquationOfState.soundSpeed_idealGas_sq hk hγ hρ, fderiv_staticEntropyWave_apply,
    Real.rpow_sub_one hρ.ne']
  have hexp : Real.exp (-⟪w, q.2⟫ / γ) = (staticEntropyWave γ w q).1 := by simp
  have hinv : Real.exp (⟪w, q.2⟫ / γ) = ((staticEntropyWave γ w q).1)⁻¹ := by
    rw [← hexp, ← Real.exp_neg, neg_div, neg_neg]
  rw [real_inner_self_eq_norm_sq, hexp, hinv]
  dsimp only at hP ⊢
  rw [mul_assoc, mul_eq_left₀ hk.ne'] at hP
  field_simp
  linear_combination (-‖w‖ ^ 2) * hP

/-- The field `(1, 0, t)` is not a solution on any nonempty spacetime set, for any equation of
state: its entropy increases along the material curves. -/
theorem not_isSolution_entropy_time (e : EquationOfState) (hne : D.Nonempty) :
    ¬e.IsSolution D (fun q ↦ (1, 0, q.1)) := by
  intro h
  obtain ⟨q, hq⟩ := hne
  have hd : HasFDerivWithinAt
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)), q.1))
      ((0 : _ →L[ℝ] ℝ).prod
        ((0 : _ →L[ℝ] EuclideanSpace ℝ (Fin n)).prod (ContinuousLinearMap.fst ℝ ℝ _))) D q :=
    (hasFDerivWithinAt_const 1 q D).prodMk
      ((hasFDerivWithinAt_const 0 q D).prodMk hasFDerivWithinAt_fst)
  have hs := h.entropy q hq
  rw [hd.fderivWithin (h.uniqueDiffOn q hq)] at hs
  simp at hs

end TauCeti.CompressibleEuler.Examples
