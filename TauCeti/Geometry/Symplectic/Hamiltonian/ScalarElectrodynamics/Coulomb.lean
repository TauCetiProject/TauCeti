/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.ScalarElectrodynamics.Gauss
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Total charge for an electric field with a Coulomb tail

In dimension `n`, let the electric momentum agree with `k x / ‖x‖ⁿ` outside a ball.
Gauss law forces the charge to have compact support. For a globally `C¹` field the
total charge is `k` times the surface area of the unit sphere, in particular `4π k`
in three dimensions with Lebesgue measure. The formula for the field is prescribed only
for `‖x‖ > R`, leaving its form near the origin free when `R > 0`.
-/

public section

noncomputable section

open MeasureTheory Metric

namespace TauCeti.ScalarElectrodynamics

variable {ι : Type*} [Fintype ι]

local notation "X" => EuclideanSpace ℝ ι

variable {e R k : ℝ} {φ : EuclideanSpace ℝ ι → ℂ} {p : EuclideanSpace ℝ ι → StrongDual ℝ ℂ}
  {P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

/-- The Coulomb tail is divergence-free, so the charge is compactly supported. -/
theorem hasCompactSupport_mul_charge_of_coulomb (hg : gaussResidual e φ p P = 0)
    (ht : ∀ x : X, R < ‖x‖ → P x = k • (‖x‖ ^ (-(Fintype.card ι : ℝ)) • x)) :
    HasCompactSupport fun x ↦ e * charge (φ x) (momentum (p x)) := by
  simp_rw [(gaussResidual_eq_zero_iff e φ p P).mp hg]
  exact hasCompactSupport_trace_fderiv_of_coulomb (R := R) (k := k) (by simpa using ht)

/-- **Coulomb normalization.** For a globally `C¹` electric momentum satisfying Gauss law and
equal to `k x / ‖x‖ⁿ` for `‖x‖ > R`, the charge density `e j⁰` is integrable and has integral
`k n μ(B₁)` with respect to the additive Haar measure `μ`. -/
theorem integral_mul_charge_of_coulomb {μ : Measure X} [μ.IsAddHaarMeasure]
    (hP : ContDiff ℝ 1 P) (hg : gaussResidual e φ p P = 0)
    (ht : ∀ x : X, R < ‖x‖ → P x = k • (‖x‖ ^ (-(Fintype.card ι : ℝ)) • x)) :
    Integrable (fun x ↦ e * charge (φ x) (momentum (p x))) μ ∧
      (∫ x, e * charge (φ x) (momentum (p x)) ∂μ) =
        k * (Fintype.card ι : ℝ) * μ.real (ball (0 : X) 1) := by
  simp_rw [(gaussResidual_eq_zero_iff e φ p P).mp hg]
  simpa only [finrank_euclideanSpace] using
    integral_trace_fderiv_of_coulomb (μ := μ) (R := R) (k := k) hP (by simpa using ht)

/-- In three dimensions the flux normalization is `4π k`. -/
theorem integral_mul_charge_of_coulomb_fin_three
    {φ : EuclideanSpace ℝ (Fin 3) → ℂ} {p : EuclideanSpace ℝ (Fin 3) → StrongDual ℝ ℂ}
    {P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hP : ContDiff ℝ 1 P) (hg : gaussResidual e φ p P = 0)
    (ht : ∀ x, R < ‖x‖ → P x = k • (‖x‖ ^ (-3 : ℝ) • x)) :
    Integrable (fun x ↦ e * charge (φ x) (momentum (p x))) ∧
      (∫ x, e * charge (φ x) (momentum (p x))) = 4 * Real.pi * k := by
  obtain ⟨hi, he⟩ :=
    integral_mul_charge_of_coulomb (μ := volume) (R := R) (k := k) hP hg (by simpa using ht)
  refine ⟨hi, he.trans ?_⟩
  rw [EuclideanSpace.volume_real_ball_fin_three 0 zero_le_one]
  norm_num
  ring

end TauCeti.ScalarElectrodynamics
