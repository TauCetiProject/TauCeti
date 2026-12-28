/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# The Floer operator on the cylinder along maps close to an orbit

The Floer operator of a map depends on the map only through its values and first derivatives, and it
vanishes on the stationary cylinder over an orbit `x`. So it is small along a map that is close in
`C¹` to `x`. This file proves this as an `ε`-`δ` estimate at a point of the cylinder, with the
factor `(1 + ‖J‖)² ‖dJ‖` with which the Floer operator enters the comparison of the linearized
operator with its reading in a chart. It does not assume that the map solves the Floer equation. The
corresponding estimate for the coefficients of the linearized operator is
`TauCeti.SymplecticForm.exists_pos_forall_norm_floerJetCoeff_sub_stationaryJetCoeff_lt`, and the two
are combined on the ends of a pair of pants in
`TauCeti.SymplecticForm.exists_forall_pos_exists_norm_floerConformalJetCoeff_sub_le`.

## Main results

* `TauCeti.SymplecticForm.exists_pos_forall_mul_norm_floerOperator_lt`: the weighted Floer operator
  of a map close to the orbit is small.
-/

public section

open Set Function

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The Floer operator near an orbit.** Let `x` be continuous on a compact set `T` of times, and
let the endomorphisms `J_t` and the Hamiltonians `H_t` be of class `C¹`. For every `ε > 0` there is
`δ > 0` such that, for a map `w` within `δ` of `x` at a point `z` with `z.2 ∈ T`, with derivative
within `δ` of `X_H(x) dt`, the Floer operator of `w` at `z`, multiplied by the factor
`(1 + ‖J‖)² ‖dJ‖` at `w z`, is less than `ε`. -/
theorem exists_pos_forall_mul_norm_floerOperator_lt (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} (hJ : ContDiff ℝ 1 (uncurry J))
    (hH : ContDiff ℝ 1 (uncurry H)) {x : ℝ → V} {T : Set ℝ} (hT : IsCompact T)
    (hx : ContinuousOn x T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (w : ℝ × ℝ → V) (z : ℝ × ℝ), z.2 ∈ T → ‖w z - x z.2‖ < δ →
      ‖fderiv ℝ w z -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H z.2) (x z.2))‖ < δ →
      (1 + ‖J z.2 (w z)‖) ^ 2 * ‖fderiv ℝ (J z.2) (w z)‖ *
        ‖ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w z‖ < ε := by
  have hX : Continuous fun p : ℝ × V ↦ ω.hamiltonianVectorField (H p.1) p.2 :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hH)).continuous
  have hdJ : Continuous fun p : ℝ × V ↦ fderiv ℝ (J p.1) p.2 := continuous_fderiv_slice_right hJ
  -- The weighted operator is a continuous function of the time, the value and the derivative.
  have hp : Continuous fun p : ℝ × V × (ℝ × ℝ →L[ℝ] V) ↦ (p.1, p.2.1) := by fun_prop
  have hJ' : Continuous fun p : ℝ × V × (ℝ × ℝ →L[ℝ] V) ↦ J p.1 p.2.1 := hJ.continuous.comp hp
  have hdJ' : Continuous fun p : ℝ × V × (ℝ × ℝ →L[ℝ] V) ↦ fderiv ℝ (J p.1) p.2.1 := hdJ.comp hp
  have hX' : Continuous fun p : ℝ × V × (ℝ × ℝ →L[ℝ] V) ↦
    ω.hamiltonianVectorField (H p.1) p.2.1 := hX.comp hp
  have hev (v : ℝ × ℝ) : Continuous fun p : ℝ × V × (ℝ × ℝ →L[ℝ] V) ↦ p.2.2 v := by fun_prop
  have hΦ : Continuous fun p : ℝ × V × (ℝ × ℝ →L[ℝ] V) ↦ (1 + ‖J p.1 p.2.1‖) ^ 2 *
      ‖fderiv ℝ (J p.1) p.2.1‖ *
        ‖p.2.2 (1, 0) + J p.1 p.2.1 (p.2.2 (0, 1) - ω.hamiltonianVectorField (H p.1) p.2.1)‖ := by
    refine .mul (.mul (.pow (.add continuous_const hJ'.norm) 2) ?_)
      (.norm (.add (hev _) (hJ'.clm_apply (.sub (hev _) hX'))))
    exact (continuous_norm (E := V →L[ℝ] V →L[ℝ] V)).comp hdJ'
  -- It vanishes along the compact curve of jets of the orbit.
  have hγ : ContinuousOn (fun t ↦ (x t, (snd ℝ ℝ ℝ).smulRight
      (ω.hamiltonianVectorField (H t) (x t)))) T :=
    hx.prodMk ((smulRightL ℝ ℝ ℝ (ℝ × ℝ) V (snd ℝ ℝ ℝ)).continuous.comp_continuousOn
      (hX.comp_continuousOn (continuousOn_id.prodMk hx)))
  obtain ⟨δ, hδ, h⟩ := hT.exists_pos_forall_dist_lt hγ (fun _ _ ↦ hΦ.continuousAt) hε
  refine ⟨δ, hδ, fun w z hz h₀ h₁ ↦ ?_⟩
  have hw := h z.2 hz (w z, fderiv ℝ w z) (by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt h₀ h₁)
  have hz₀ (X : V) (A : V →L[ℝ] V) : ‖(snd ℝ ℝ ℝ).smulRight X ((1, 0) : ℝ × ℝ) +
      A ((snd ℝ ℝ ℝ).smulRight X ((0, 1) : ℝ × ℝ) - X)‖ = 0 := by simp
  simp only [hz₀, mul_zero, dist_zero_right] at hw
  simpa only [floerOperator_def, stdComplexLineImag_eq, stdComplexLineReal_eq,
    hamiltonianVectorField_const, Pi.zero_apply, sub_zero] using (Real.le_norm_self _).trans_lt hw

end TauCeti.SymplecticForm
