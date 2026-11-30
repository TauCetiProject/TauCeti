/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UnitDisc.SobolevIndex
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# An inhomogeneous real-trace Sobolev disc solution

The section `i(1 - |z|²)` has zero boundary values. Its weak conjugate Wirtinger derivative is
`-i z`, which is nonzero in `L²` of the disc.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient

namespace TauCeti.Examples.UnitDisc

local notation "D" => unitBallOpens ℂ
local notation "μ" => volume.restrict (D : Set ℂ)
local notation "X" => (W1p volume D 2 × W1p0 volume D 2)

private def radialQuadratic (z : ℂ) : ℝ := 1 - ‖z‖ ^ 2

private theorem exists_radialQuadratic_jet :
    ∃ v : W1p0 volume D 2, W1p.value (v : W1p volume D 2) =ᵐ[μ] radialQuadratic ∧
      W1p.gradient (v : W1p volume D 2) =ᵐ[μ] fun z ↦ (-2 : ℝ) • z := by
  have hg : ContDiff ℝ 1 radialQuadratic := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hD : (D : Set ℂ) ⊆ closedBall 0 1 := by
    simpa only [coe_unitBallOpens] using (ball_subset_closedBall : ball (0 : ℂ) 1 ⊆ closedBall 0 1)
  have hbounded : Bornology.IsBounded (D : Set ℂ) := by
    simp only [coe_unitBallOpens, isBounded_ball]
  obtain ⟨v, hv, hvg⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := D) (p := 2)
      isOpen_univ hg.contDiffOn (isCompact_closedBall 0 1) hD (subset_univ _)
  have hv₀ : v ∈ w1p0Submodule volume D 2 := by
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp) hbounded
      hg.continuous.continuousOn ?_ hv
    intro z hz
    have hz' : z ∈ sphere (0 : ℂ) 1 := by
      simpa only [coe_unitBallOpens, frontier_ball (0 : ℂ) one_ne_zero] using hz
    simp [radialQuadratic, mem_sphere_zero_iff_norm.mp hz']
  have hgrad (z : ℂ) : ∇ radialQuadratic z = (-2 : ℝ) • z := by
    have he : radialQuadratic = fun a : ℂ ↦ ((-2 : ℝ) / 2) * ‖a‖ ^ 2 + 1 := by
      funext a
      dsimp [radialQuadratic]
      ring
    rw [he, gradient_mul_norm_sq_add]
  exact ⟨⟨v, hv₀⟩, hv, hvg.mono fun z hz ↦ hz.trans (hgrad z)⟩

/-- The imaginary radial quadratic gives a real-trace Sobolev solution for the nonzero forcing
`z ↦ -I * z`. -/
theorem exists_radial_quadratic_sobolevConjWirtingerL :
    ∃ u : X,
      W1p.value u.1 = 0 ∧
      W1p.value (u.2 : W1p volume D 2) =ᵐ[μ] (fun z ↦ 1 - ‖z‖ ^ 2) ∧
      TauCeti.UnitDisc.sobolevConjWirtingerL u =ᵐ[μ] (fun z ↦ -Complex.I * z) ∧
      TauCeti.UnitDisc.sobolevConjWirtingerL u ≠ 0 := by
  obtain ⟨v, hv, hvg⟩ := exists_radialQuadratic_jet
  let u : X := ⟨0, v⟩
  have hderiv : TauCeti.UnitDisc.sobolevConjWirtingerL u =ᵐ[μ] fun z ↦ -Complex.I * z := by
    filter_upwards [TauCeti.UnitDisc.sobolevConjWirtingerL_apply_ae u, hvg,
      Lp.coeFn_zero ℂ 2 μ] with z hz hzv hz₀
    have hv' : W1p.gradient (u.2 : W1p volume D 2) z = (-2 : ℝ) • z := by
      simpa only [u] using hzv
    have hre : W1p.gradient u.1 = 0 := W1p.gradient_zero
    rw [hz, hre, hz₀, Pi.zero_apply, hv']
    simp only [neg_smul, real_smul, ofReal_ofNat, mul_neg, zero_add, smul_neg, ofReal_inv,
      neg_mul, neg_inj]
    ring
  refine ⟨u, W1p.value_zero, hv, hderiv, ?_⟩
  intro h
  have hconst : (fun z : ℂ ↦ -Complex.I * z) =ᵐ[μ] (0 : ℂ → ℂ) := by
    rw [h] at hderiv
    exact hderiv.symm.trans (Lp.coeFn_zero ℂ 2 μ)
  have hzero : ∀ᵐ z ∂μ, z = (0 : ℂ) := hconst.mono fun z hz ↦ by
    exact (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  have hn : ∀ᵐ z ∂μ, z ≠ (0 : ℂ) :=
    ae_restrict_of_ae (by simp [ae_iff])
  have : (ae μ).NeBot :=
    ae_restrict_neBot.2 ((unitBallOpens ℂ).isOpen.measure_ne_zero volume ⟨0, by simp⟩)
  obtain ⟨_, hz, hzn⟩ := (hzero.and hn).exists
  exact hzn hz

end TauCeti.Examples.UnitDisc
