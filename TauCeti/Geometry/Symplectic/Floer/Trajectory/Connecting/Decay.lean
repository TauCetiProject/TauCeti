/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.Regularity
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Sobolev.Strip.ExpWeight
import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Neck

/-!
# Exponential decay of connecting trajectories

A connecting trajectory `u` of the Floer equation in a compact set converges exponentially, together
with its derivative, to its ends `x₀` and `x₁` when these one-periodic orbits are nondegenerate
(`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp`).
This is the exponential estimate for long necks of small energy
(`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`)
on windows centred at `s` whose length grows with `|s|`: near an end the loops of `u` are close to
the orbit, and the energy of a window is a difference of actions, which is small.

The file records the consequences that put a connecting trajectory in the scope of the Sobolev
theory of the linearized operator:

* the infinitesimal translation `∂_s u` decays exponentially and lies in every `Lᵖ`, `p ≠ 0`, of the
  strip `ℝ × [0, 1]`
  (`TauCeti.SymplecticForm.IsConnectingTrajectory.memLp_fderiv_apply_one_zero`), and it does not
  vanish almost everywhere unless `u` is stationary
  (`TauCeti.SymplecticForm.IsConnectingTrajectory.not_fderiv_apply_one_zero_ae_eq_zero`);
* the difference of two connecting trajectories with the same ends decays exponentially with its
  first derivatives
  (`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_pos_norm_jet_sub_le_exp`);
* the slice defect of `u` tends uniformly to zero at both ends
  (`TauCeti.SymplecticForm.IsConnectingTrajectory.tendstoUniformlyOn_sliceDefect`), which is the
  asymptotic condition in the Fredholm theory of the linearized operator.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Proposition 1.21 and Section 2.7, on exponential decay.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Section 8.9.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open StripSobolev (jet stripMeasure)

/-- A continuous function on the plane that is at most `C e^{-κ |s|}` on the strip `ℝ × [0, 1]` for
`|s| ≥ R` is at most `C' e^{-κ |s|}` on the whole strip, for some `C'`. -/
private theorem exists_forall_le_mul_exp_of_le_abs {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {κ C R : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ s, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1, f (s, t) ≤ C * Real.exp (-(κ * |s|))) :
    ∃ C', ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, f (s, t) ≤ C' * Real.exp (-(κ * |s|)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-R) R ×ˢ Icc (0 : ℝ) 1))
    |>.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C (|M| * Real.exp (κ * R)), fun s t ht ↦ ?_⟩
  rcases le_total R |s| with hs | hs
  · exact (h s hs t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · calc f (s, t) ≤ |M| := (le_abs_self _).trans
          ((hM _ ⟨abs_le.1 hs, ht⟩).trans (le_abs_self M))
      _ ≤ |M| * (Real.exp (κ * R) * Real.exp (-(κ * |s|))) := by
          rw [← Real.exp_add]
          exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by nlinarith))
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

namespace IsConnectingTrajectory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {L : ℝ≥0} {x₀ x₁ : ℝ → V} {u v : ℝ × ℝ → V}

/-- **Exponential decay on windows.** If a connecting trajectory `u` is `δ`-close to a nondegenerate
one-periodic orbit `x` on the window `[a, b] × ℝ`, and the action increases by at most `δ` along the
window, then `u` and its derivative are exponentially close to those of the stationary cylinder at
`x` in the distance to the ends of the window. -/
private theorem exists_pos_forall_window_le_exp (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hper : Periodic x 1)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0)) :
    ∃ δ > 0, ∃ ρ > 0, ∃ κ > 0, ∃ C, ∀ a b, a ≤ b →
      (∀ s ∈ Icc a b, ∀ t, ‖u (s, t) - x t‖ ≤ δ) →
      ω.hamiltonianAction H (fun t ↦ u (b, t)) - ω.hamiltonianAction H (fun t ↦ u (a, t)) ≤ δ →
      ∀ s ∈ Icc (a + ρ) (b - ρ), ∀ t ∈ Icc (0 : ℝ) 1,
        ‖u (s, t) - x t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * min (s - a) (b - s))) := by
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  obtain ⟨δ, hδ, ρ, hρ, κ, hκ, C, hC⟩ :=
    exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min hH hHper isOpen_univ
      hJ.contDiffOn hJper hK (subset_univ _) hJt hx (by simpa using hper 0)
      (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL hH2 hx hnd)
  refine ⟨δ, hδ, ρ, hρ, κ, hκ, C, fun a b hab hclose hact ↦ ?_⟩
  -- The energy of the window is the difference of the actions of its two sides.
  have henergy := ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub
    (hH.of_le (by norm_num)) isOpen_univ (h.contDiff_nat 2).contDiffOn hab (subset_univ _)
    (fun s _ ↦ by simpa using h.periodic s 0)
  exact hC isOpen_univ (h.contDiff_nat 3).contDiffOn (subset_univ _)
    (fun s _ ↦ h.periodic s) (fun _ _ _ ↦ h.mem _) (fun z _ ↦ h.isComplexLinearMap z)
    (fun z hz ↦ hclose z.1 hz.1 z.2) (henergy.trans_le hact)

/-- A connecting trajectory converges exponentially to its negative end. -/
private theorem exists_pos_forall_le_exp_atBot (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0)) :
    ∃ κ > 0, ∃ C R, ∀ s ≤ -R, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (s, t) - x₀ t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x₀ t))‖ ≤
          C * Real.exp (-(κ * |s|)) := by
  obtain ⟨δ, hδ, ρ, hρ, κ, hκ, C, hC⟩ :=
    h.exists_pos_forall_window_le_exp hH hHper hJ hJper hK hJt hL hx₀ h.left_periodic hnd₀
  obtain ⟨T, hT⟩ := eventually_atBot.1
    ((Metric.tendstoUniformly_iff.1 h.tendstoUniformly_atBot δ hδ).and
      ((h.tendsto_hamiltonianAction_atBot (hH.of_le (by norm_num)) hHper hJ hK hJt hx₀).eventually
        (Metric.ball_mem_nhds _ (half_pos hδ))))
  refine ⟨κ, hκ, C * Real.exp (κ * |T|), |T| + ρ, fun s hs t ht ↦ ?_⟩
  have hT0 := neg_abs_le T
  -- The window `[2s + |T|, -|T|]` is symmetric about `s`.
  have ha := abs_lt.1 (Real.dist_eq _ _ ▸ Metric.mem_ball.1 (hT (2 * s + |T|) (by linarith)).2)
  have hb := abs_lt.1 (Real.dist_eq _ _ ▸ Metric.mem_ball.1 (hT (-|T|) hT0).2)
  refine (hC (2 * s + |T|) (-|T|) (by linarith) (fun s' hs' t ↦ ?_)
    (by linarith [ha.1, hb.2]) s ⟨by linarith, by linarith⟩ t ht).trans_eq ?_
  · rw [← dist_eq_norm']
    exact ((hT s' (hs'.2.trans hT0)).1 t).le
  · rw [abs_of_nonpos (show s ≤ 0 by linarith [abs_nonneg T]), mul_assoc, ← Real.exp_add,
      show s - (2 * s + |T|) = -|T| - s by ring, min_self]
    ring_nf

/-- A connecting trajectory converges exponentially to its positive end. -/
private theorem exists_pos_forall_le_exp_atTop (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    ∃ κ > 0, ∃ C R, ∀ s ≥ R, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (s, t) - x₁ t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x₁ t))‖ ≤
          C * Real.exp (-(κ * |s|)) := by
  obtain ⟨δ, hδ, ρ, hρ, κ, hκ, C, hC⟩ :=
    h.exists_pos_forall_window_le_exp hH hHper hJ hJper hK hJt hL hx₁ h.right_periodic hnd₁
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((Metric.tendstoUniformly_iff.1 h.tendstoUniformly_atTop δ hδ).and
      ((h.tendsto_hamiltonianAction_atTop (hH.of_le (by norm_num)) hHper hJ hK hJt hx₁).eventually
        (Metric.ball_mem_nhds _ (half_pos hδ))))
  refine ⟨κ, hκ, C * Real.exp (κ * |T|), |T| + ρ, fun s hs t ht ↦ ?_⟩
  have hT0 := le_abs_self T
  -- The window `[|T|, 2s - |T|]` is symmetric about `s`.
  have ha := abs_lt.1 (Real.dist_eq _ _ ▸ Metric.mem_ball.1 (hT |T| hT0).2)
  have hb := abs_lt.1 (Real.dist_eq _ _ ▸ Metric.mem_ball.1 (hT (2 * s - |T|) (by linarith)).2)
  refine (hC |T| (2 * s - |T|) (by linarith) (fun s' hs' t ↦ ?_)
    (by linarith [ha.1, hb.2]) s ⟨by linarith, by linarith⟩ t ht).trans_eq ?_
  · rw [← dist_eq_norm']
    exact ((hT s' (hT0.trans hs'.1)).1 t).le
  · rw [abs_of_nonneg (show 0 ≤ s by linarith [abs_nonneg T]), mul_assoc, ← Real.exp_add,
      show 2 * s - |T| - s = s - |T| by ring, min_self]
    ring_nf

/-- Lowering the rate and taking the absolute value of the constant weakens an exponential bound. -/
private theorem mul_exp_neg_mul_abs_le {κ κ' C s : ℝ} (hκ : κ ≤ κ') :
    C * Real.exp (-(κ' * |s|)) ≤ |C| * Real.exp (-(κ * |s|)) :=
  mul_le_mul (le_abs_self _) (Real.exp_le_exp.2
    (neg_le_neg (mul_le_mul_of_nonneg_right hκ (abs_nonneg s)))) (Real.exp_pos _).le (abs_nonneg _)

/-- **Connecting trajectories converge exponentially at both ends.** Let `u` be a connecting
trajectory in the compact set `K` between the nondegenerate one-periodic orbits `x₀` and `x₁`. There
are `κ > 0`, `C` and `R` such that, for `t ∈ [0, 1]`, the sum of the distances of `u(s, t)` and
`du(s, t)` to the value and the derivative of the stationary cylinder at `x₀` is at most
`C e^{-κ |s|}` for `s ≤ -R`, and likewise at `x₁` for `s ≥ R`. -/
theorem exists_pos_norm_sub_add_norm_fderiv_sub_le_exp
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    ∃ κ > 0, ∃ C R, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      (s ≤ -R → ‖u (s, t) - x₀ t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x₀ t))‖ ≤
          C * Real.exp (-(κ * |s|))) ∧
      (R ≤ s → ‖u (s, t) - x₁ t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x₁ t))‖ ≤
          C * Real.exp (-(κ * |s|))) := by
  obtain ⟨κ₀, hκ₀, C₀, R₀, h₀⟩ :=
    h.exists_pos_forall_le_exp_atBot hH hHper hJ hJper hK hJt hL hx₀ hnd₀
  obtain ⟨κ₁, hκ₁, C₁, R₁, h₁⟩ :=
    h.exists_pos_forall_le_exp_atTop hH hHper hJ hJper hK hJt hL hx₁ hnd₁
  refine ⟨min κ₀ κ₁, lt_min hκ₀ hκ₁, max |C₀| |C₁|, max R₀ R₁, fun s t ht ↦
    ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩⟩
  · exact ((h₀ s (by linarith [le_max_left R₀ R₁]) t ht).trans
      (mul_exp_neg_mul_abs_le (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · exact ((h₁ s ((le_max_right _ _).trans hs) t ht).trans
      (mul_exp_neg_mul_abs_le (min_le_right _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- **The derivative `∂_s u` of a connecting trajectory decays exponentially**: it is at most
`C e^{-κ |s|}` on the strip `ℝ × [0, 1]`, for some `κ > 0`. -/
theorem exists_pos_norm_fderiv_apply_one_zero_le_exp
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    ∃ κ > 0, ∃ C, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) (1, 0)‖ ≤ C * Real.exp (-(κ * |s|)) := by
  obtain ⟨κ, hκ, C, R, hdec⟩ := h.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp hH hHper
    hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁
  -- The derivative of a stationary cylinder vanishes on `(1, 0)`.
  have hle (A : ℝ × ℝ →L[ℝ] V) (w : V) :
      ‖A (1, 0)‖ ≤ ‖A - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w‖ := by
    simpa using (A - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w).unit_le_opNorm (1, 0) (by simp)
  refine ⟨κ, hκ, exists_forall_le_mul_exp_of_le_abs (R := R) (C := C)
    (((h.contDiff_nat 1).continuous_fderiv (by simp)).clm_apply continuous_const).norm hκ.le
    fun s hs t ht ↦ ?_⟩
  rcases le_abs'.1 hs with hs | hs
  · exact ((hle _ _).trans (le_add_of_nonneg_left (norm_nonneg _))).trans ((hdec s t ht).1 hs)
  · exact ((hle _ _).trans (le_add_of_nonneg_left (norm_nonneg _))).trans ((hdec s t ht).2 hs)

/-- The infinitesimal translation `∂_s u` of a connecting trajectory lies in every `Lᵖ`, `p ≠ 0`,
of the strip `ℝ × [0, 1]`. -/
theorem memLp_fderiv_apply_one_zero (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    {p : ℝ≥0∞} (hp : p ≠ 0) : MemLp (fun z ↦ fderiv ℝ u z (1, 0)) p stripMeasure := by
  obtain ⟨κ, hκ, C, hC⟩ := h.exists_pos_norm_fderiv_apply_one_zero_le_exp hH hHper hJ hJper
    hK hJt hL hx₀ hnd₀ hx₁ hnd₁
  refine ((StripSobolev.memLp_exp_neg_mul_abs_fst hκ p hp).const_mul C).of_le
    (((h.contDiff_nat 1).continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  exact (hC z.1 z.2 hz.2).trans (le_abs_self _)

/-- **The jet of the difference of two connecting trajectories with the same ends decays
exponentially**: the value and both partial derivatives of `v - u` are at most `C e^{-κ |s|}` on the
strip `ℝ × [0, 1]`, for some `κ > 0`. -/
theorem exists_pos_norm_jet_sub_le_exp
    (hu : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hv : ω.IsConnectingTrajectory H J K x₀ x₁ v)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    ∃ κ > 0, ∃ C, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖jet (v - u) (s, t)‖ ≤ C * Real.exp (-(κ * |s|)) := by
  obtain ⟨κ₁, hκ₁, C₁, R₁, hdu⟩ := hu.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp hH
    hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁
  obtain ⟨κ₂, hκ₂, C₂, R₂, hdv⟩ := hv.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp hH
    hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁
  have hu1 := hu.contDiff_nat 1
  have hv1 := hv.contDiff_nat 1
  set κ := min κ₁ κ₂
  have hκ : 0 < κ := lt_min hκ₁ hκ₂
  -- The jet of `v - u` is bounded by the distances of `u` and `v` to a common stationary cylinder.
  have hjet (z : ℝ × ℝ) (y : V) (A : ℝ × ℝ →L[ℝ] V) : ‖jet (v - u) z‖ ≤
      (‖v z - y‖ + ‖fderiv ℝ v z - A‖) + (‖u z - y‖ + ‖fderiv ℝ u z - A‖) := by
    have hd : fderiv ℝ (v - u) z = fderiv ℝ v z - fderiv ℝ u z :=
      fderiv_sub (hv1.differentiable (by simp) z) (hu1.differentiable (by simp) z)
    have h1 : ‖(v - u) z‖ ≤ ‖v z - y‖ + ‖u z - y‖ := by
      simpa using norm_sub_le (v z - y) (u z - y)
    have h2 : ‖fderiv ℝ (v - u) z‖ ≤ ‖fderiv ℝ v z - A‖ + ‖fderiv ℝ u z - A‖ := by
      rw [hd]
      simpa using norm_sub_le (fderiv ℝ v z - A) (fderiv ℝ u z - A)
    have h3 := (fderiv ℝ (v - u) z).unit_le_opNorm (1, 0) (by simp)
    have h4 := (fderiv ℝ (v - u) z).unit_le_opNorm (0, 1) (by simp)
    have := norm_nonneg (v z - y)
    have := norm_nonneg (u z - y)
    have := norm_nonneg (fderiv ℝ v z - A)
    have := norm_nonneg (fderiv ℝ u z - A)
    rw [StripSobolev.jet_apply]
    exact norm_prod_le_iff.2 ⟨by linarith, norm_prod_le_iff.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨κ, hκ, exists_forall_le_mul_exp_of_le_abs (R := max R₁ R₂) (C := |C₂| + |C₁|)
    (StripSobolev.continuous_jet (hv1.sub hu1)).norm hκ.le fun s hs t ht ↦ ?_⟩
  rw [add_mul]
  rcases le_abs'.1 hs with hs | hs
  · exact (hjet _ _ _).trans (add_le_add
      (((hdv s t ht).1 (by linarith [le_max_right R₁ R₂])).trans
        (mul_exp_neg_mul_abs_le (min_le_right _ _)))
      (((hdu s t ht).1 (by linarith [le_max_left R₁ R₂])).trans
        (mul_exp_neg_mul_abs_le (min_le_left _ _))))
  · exact (hjet _ _ _).trans (add_le_add
      (((hdv s t ht).2 ((le_max_right _ _).trans hs)).trans
        (mul_exp_neg_mul_abs_le (min_le_right _ _)))
      (((hdu s t ht).2 ((le_max_left _ _).trans hs)).trans
        (mul_exp_neg_mul_abs_le (min_le_left _ _))))

/-- The infinitesimal translation `∂_s u` of a nonstationary connecting trajectory does not vanish
almost everywhere on the strip `ℝ × [0, 1]`. -/
theorem not_fderiv_apply_one_zero_ae_eq_zero (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hns : ∃ s t, u (s, t) ≠ u (0, t)) :
    ¬(fun z ↦ fderiv ℝ u z (1, 0)) =ᵐ[stripMeasure] 0 := fun hae ↦ by
  obtain ⟨z, hz⟩ := h.exists_fderiv_apply_one_zero_ne_zero hns
  exact hz (congrFun (CylinderSobolev.eq_zero_of_ae_eq_zero
    (((h.contDiff_nat 1).continuous_fderiv (by simp)).clm_apply continuous_const)
    (fun s t ↦ by rw [fderiv_add_snd_of_periodic_snd (fun s t ↦ h.periodic s t) s t]) hae) z)

/-- **The slice defect of a connecting trajectory tends uniformly to zero at both ends.** The slice
defect `∂_t u - X_{H_t}(u)` measures the failure of the loop `u(s, ·)` to be an orbit; it tends to
zero as `s → ±∞`, uniformly in `t ∈ [0, 1]`. -/
theorem tendstoUniformlyOn_sliceDefect (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0
        atBot (Icc 0 1) ∧
      TendstoUniformlyOn
        (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atTop
          (Icc 0 1) := by
  obtain ⟨κ, hκ, C, hC⟩ := h.exists_pos_norm_fderiv_apply_one_zero_le_exp hH hHper hJ hJper
    hK hJt hL hx₀ hnd₀ hx₁ hnd₁
  have hzero {l : Filter ℝ} (hl : Tendsto (fun s : ℝ ↦ |s|) l atTop) :
      TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t) stdComplexLineReal) 0 l (Icc 0 1) := by
    have hlim : Tendsto (fun s ↦ C * Real.exp (-(κ * |s|))) l (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (hl.const_mul_atTop hκ))).const_mul C
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with s hs t ht
    simpa [stdComplexLineReal_eq] using (hC s t ht).trans_lt hs
  have hcont {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) :
      ContinuousOn x (Icc 0 1) := fun t _ ↦ (hx t).continuousAt.continuousWithinAt
  exact ⟨ω.tendstoUniformlyOn_sliceDefect_of_floerOperator_eq_zero hJ.continuous isCompact_Icc
      (hcont hx₀) h.tendstoUniformly_atBot.tendstoUniformlyOn
      (.of_forall fun s t _ ↦ h.floerOperator_eq_zero (s, t)) (hzero tendsto_abs_atBot_atTop),
    ω.tendstoUniformlyOn_sliceDefect_of_floerOperator_eq_zero hJ.continuous isCompact_Icc
      (hcont hx₁) h.tendstoUniformly_atTop.tendstoUniformlyOn
      (.of_forall fun s t _ ↦ h.floerOperator_eq_zero (s, t)) (hzero tendsto_abs_atTop_atTop)⟩

end IsConnectingTrajectory

end TauCeti.SymplecticForm
