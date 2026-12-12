/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.NBody.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Dynamics.NBody.LagrangeJacobi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The virial theorem for the Newtonian `n`-body problem

Along a solution `(x, v)` of the Newtonian `n`-body problem the virial `J = Σ mⱼ ⟪xⱼ, vⱼ⟫` has
derivative `2T - U = T + H`, with `T` the kinetic energy, `U` the force function and `H` the
energy, which is constant. Integrating gives `∫ₐᵇ T = J(b) - J(a) - (b - a) H`. So, along a
solution on `[0, ∞)`, the time average `τ⁻¹ ∫₀^τ T` tends to `-H` exactly when `J(τ) / τ`
tends to `0`, for instance when `J` stays bounded. This is the virial theorem `⟨T⟩ = ½ ⟨U⟩`, for
arbitrary real masses.

## Main statements

* `TauCeti.NBody.IsSolutionOn.integral_kineticEnergy_eq`: the integrated Lagrange-Jacobi
  identity.
* `TauCeti.NBody.IsSolutionOn.tendsto_average_kineticEnergy_iff`: the average of the kinetic
  energy tends to `-H` exactly when `τ⁻¹ J(τ)` tends to `0`.
* `TauCeti.NBody.IsSolutionOn.tendsto_average_kineticEnergy`: the **virial theorem** for a
  bounded virial.

## References

* D. Tong, *Cosmology*, lecture notes, University of Cambridge, 2019, on the author's page
  http://www.damtp.cam.ac.uk/user/tong/cosmo.html, §1.4.3, the Virial Theorem and its proof,
  pp. 60-61, where positions and velocities are assumed bounded and the time averages are
  assumed to exist.
-/

public section

noncomputable section

namespace TauCeti.NBody.IsSolutionOn

open Finset Filter Set Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {m : Fin n → ℝ} {x v : ℝ → Fin n → E} {s : Set ℝ}

/-- The integrated Lagrange-Jacobi identity: along a solution on an interval `s`, for `a, b ∈ s`,
`∫ₐᵇ T = J(b) - J(a) - (b - a) H`, with `J = Σ mⱼ ⟪xⱼ, vⱼ⟫` the virial and `H` the energy. -/
theorem integral_kineticEnergy_eq (h : IsSolutionOn m x v s) (hs : s.OrdConnected) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) :
    ∫ t in a..b, kineticEnergy m (v t) =
      ∑ j, m j * ⟪x b j, v b j⟫ - ∑ j, m j * ⟪x a j, v a j⟫ - (b - a) * energy m (x a) (v a) := by
  -- `J(t) - t H` has derivative `T` within `s`, since `2T - U - H = T`.
  have hG (t : ℝ) (ht : t ∈ s) : HasDerivWithinAt
      (fun σ ↦ ∑ j, m j * ⟪x σ j, v σ j⟫ - σ * energy m (x a) (v a))
      (kineticEnergy m (v t)) s t := by
    convert (h.hasDerivWithinAt_sum_mul_inner ht).sub
      ((hasDerivAt_id' t).hasDerivWithinAt.mul_const (energy m (x a) (v a))) using 1
    rw [one_mul, ← energy_eq h hs ha ht, energy_def]
    ring
  have hsub : uIcc a b ⊆ s := hs.uIcc_subset ha hb
  have hIcc : Icc (min a b) (max a b) ⊆ s := by
    rw [Set.Icc_min_max]
    exact hsub
  have hT : ContinuousOn (fun t ↦ kineticEnergy m (v t)) (uIcc a b) := fun t ht ↦
    (hasDerivWithinAt_kineticEnergy m (h.hasDerivWithinAt_vel t (hsub ht))).continuousWithinAt.mono
      hsub
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (fun t ht ↦ (hG t (hsub ht)).continuousWithinAt.mono hsub)
    (fun t ht ↦ (((hG t (hIcc (Ioo_subset_Icc_self ht))).mono hIcc).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    hT.intervalIntegrable
  rw [hFTC]
  ring

/-- The average `τ⁻¹ ∫₀^τ T` of the kinetic energy along a solution on `[0, ∞)` tends to minus
the energy exactly when `τ⁻¹ J(τ)` tends to `0`, with `J = Σ mⱼ ⟪xⱼ, vⱼ⟫` the virial. -/
theorem tendsto_average_kineticEnergy_iff (h : IsSolutionOn m x v (Ici 0)) :
    Tendsto (fun τ ↦ τ⁻¹ * ∫ t in 0..τ, kineticEnergy m (v t)) atTop
        (𝓝 (-energy m (x 0) (v 0))) ↔
      Tendsto (fun τ ↦ τ⁻¹ * ∑ j, m j * ⟪x τ j, v τ j⟫) atTop (𝓝 0) := by
  have heq : (fun τ ↦ τ⁻¹ * ∑ j, m j * ⟪x τ j, v τ j⟫ - τ⁻¹ * ∑ j, m j * ⟪x 0 j, v 0 j⟫ -
      energy m (x 0) (v 0)) =ᶠ[atTop] fun τ ↦ τ⁻¹ * ∫ t in 0..τ, kineticEnergy m (v t) := by
    filter_upwards [eventually_gt_atTop 0] with τ hτ
    rw [h.integral_kineticEnergy_eq ordConnected_Ici self_mem_Ici (mem_Ici.2 hτ.le), sub_zero,
      mul_sub, mul_sub, inv_mul_cancel_left₀ hτ.ne']
  have h0 : Tendsto (fun τ : ℝ ↦ τ⁻¹ * ∑ j, m j * ⟪x 0 j, v 0 j⟫) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const (∑ j, m j * ⟪x 0 j, v 0 j⟫)
  rw [← tendsto_congr' heq]
  constructor
  · intro hT
    have hsum := (hT.add h0).add_const (energy m (x 0) (v 0))
    rw [add_zero, neg_add_cancel] at hsum
    exact hsum.congr fun τ ↦ by ring
  · intro hT
    have hsub := (hT.sub h0).sub_const (energy m (x 0) (v 0))
    rwa [sub_zero, zero_sub] at hsub

/-- **The virial theorem.** Along a solution on `[0, ∞)` whose virial `Σ mⱼ ⟪xⱼ, vⱼ⟫` stays
bounded, the time average `τ⁻¹ ∫₀^τ T` of the kinetic energy tends to minus the energy. -/
theorem tendsto_average_kineticEnergy (h : IsSolutionOn m x v (Ici 0))
    (hJ : ∃ R, ∀ t, 0 ≤ t → |∑ j, m j * ⟪x t j, v t j⟫| ≤ R) :
    Tendsto (fun τ ↦ τ⁻¹ * ∫ t in 0..τ, kineticEnergy m (v t)) atTop
      (𝓝 (-energy m (x 0) (v 0))) := by
  obtain ⟨R, hR⟩ := hJ
  refine h.tendsto_average_kineticEnergy_iff.2
    (tendsto_inv_atTop_zero.zero_mul_isBoundedUnder_le
      (isBoundedUnder_of_eventually_le (a := R) ?_))
  filter_upwards [eventually_ge_atTop 0] with t ht
  simpa only [Function.comp_apply, Real.norm_eq_abs] using hR t ht

end TauCeti.NBody.IsSolutionOn
