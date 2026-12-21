/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.NavierStokesHsSolution.Existence
import TauCeti.Analysis.Calculus.Deriv.Norm.Sq
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# The `Hˢ` energy estimate along `Hˢ` solutions of the Navier–Stokes and Euler equations

Let `s > d / 2 + 1`, where `d` is the dimension of `E`, and `s ≥ 2`. This file proves the energy
estimate of Kato's theory along `Hˢ` solutions `u` of the Navier–Stokes equations with viscosity
`ν ≥ 0` (`TauCeti.IsNavierStokesHsSolution`; `ν = 0` gives the Euler equations): the lift `w` of
`u` to `Hˢ` satisfies

`‖w(t)‖_{Hˢ} ≤ ‖w(a)‖_{Hˢ} exp (C ∫ₐᵗ ‖∇u(τ)‖_∞ dτ)`

on the whole interval `[a, b]` of the solution, with `C` depending only on `s` and `E`, not on
`ν`, the solution or the interval
(`TauCeti.exists_norm_le_mul_exp_integral_of_isNavierStokesHsSolution`).
This is the integrated form of `d/dt ‖u‖_{Hˢ} ≤ C ‖∇u‖_∞ ‖u‖_{Hˢ}`. Unlike the Riccati bound
`‖w(t)‖ ≤ ‖w(0)‖ / (1 - C t ‖w(0)‖)` of `TauCeti.exists_isNavierStokesHsSolution`, it is linear in
`‖w‖` and controls the `Hˢ` norm by the sup norm of the gradient alone, the form behind the
continuation criterion and the Beale–Kato–Majda criterion.

The time derivative of `w` lies only in `H^{s-2}`, so `‖w‖²_{Hˢ}` cannot be differentiated
directly. On short time intervals the solution is the uniform limit in `Hˢ` of the solutions of the
Fourier-truncated equations
(`TauCeti.exists_tendstoUniformlyOn_isTruncatedNavierStokesSolution_of_isNavierStokesHsSolution`),
for which the commutator estimate `|Re ⟪(v · ∇) P_N v, v⟫_{Hˢ}| ≤ C ‖∇v‖_∞ ‖v‖²_{Hˢ}`
(`BesselPotentialSpace.exists_abs_re_inner_convectiveCLM_le`) and Grönwall's inequality give the
estimate. Since `Hˢ` embeds in `C¹`, the gradients of the truncated solutions converge uniformly to
that of `u`, and the estimate passes to the limit. The equations are autonomous
(`TauCeti.IsNavierStokesHsSolution.comp_add_const`), so the short-time estimate holds from every
starting time, with a step bounded below on the compact interval `[a, b]`, and the steps chain
(`TauCeti.le_mul_exp_integral_of_forall_le_mul_exp_integral`).

## Main declarations

* `TauCeti.exists_norm_le_mul_exp_integral_of_isNavierStokesHsSolution`: the `Hˢ` energy estimate.

## References

* T. Kato, *Nonstationary flows of viscous and ideal fluids in `ℝ³`*, J. Funct. Anal. **9** (1972),
  296–305.
* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Section 3.2.
* J. Bedrossian and V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations*, Graduate Studies in Math. **225**, AMS, 2022, Chapter 2.
-/

public section

noncomputable section

open MeasureTheory Module Filter Topology InnerProductSpace WithLp
open Set hiding inclusion
open scoped BesselPotentialSpace ENNReal InnerProductSpace

namespace TauCeti

open BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

local notation "E_ℂ" => WithLp 2 (Complexification E)

/-- **The energy estimate for the truncated equations.** Let `s > d / 2 + 1`. There is `C ≥ 0` such
that every solution `v` of the truncated equations on `[0, T]`, `ν ≥ 0`, whose real fields `V τ`
satisfy `‖∇V(τ)‖ ≤ K τ` for a continuous `K`, has `‖v(t)‖ ≤ ‖v(0)‖ exp (C ∫₀ᵗ K)` on `[0, T]`. -/
private theorem exists_norm_le_mul_exp_integral_of_isTruncatedNavierStokesSolution
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν N T : ℝ} {v : ℝ → H^{s}(E, E_ℂ)} {V : ℝ → E → E} {K : ℝ → ℝ}, 0 ≤ ν →
      IsTruncatedNavierStokesSolution (by linarith) ν N T v →
      (∀ τ ∈ Icc 0 T, ∀ x, toZeroAtInfty (by linarith) (v τ) x =
        complexificationOfRealₗᵢ E (V τ x)) →
      ContinuousOn K (Icc 0 T) → (∀ τ ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (V τ) x‖ ≤ K τ) →
      ∀ t ∈ Icc 0 T, ‖v t‖ ≤ ‖v 0‖ * Real.exp (C * ∫ τ in 0..t, K τ) := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  obtain ⟨C, hC, hE⟩ := exists_abs_re_inner_convectiveCLM_le hs
  refine ⟨C, hC, fun {ν N T v V K} hν hv hV hK hVK t ht ↦ ?_⟩
  -- `y = ‖v‖²` has derivative `2 Re ⟪v, F(v)⟫ ≤ 2 C K y`, where `F` is the truncated field.
  have hy (τ : ℝ) (hτ : τ ∈ Icc 0 T) : HasDerivWithinAt (fun τ ↦ ‖v τ‖ ^ 2)
      (2 * (⟪v τ, truncatedNavierStokesField hs0 ν N (v τ)⟫_ℂ).re) (Icc 0 T) τ :=
    (hv.hasDerivWithinAt τ hτ).norm_sq_re_inner ℂ
  have hle (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      2 * (⟪v τ, truncatedNavierStokesField hs0 ν N (v τ)⟫_ℂ).re ≤ 2 * C * K τ * ‖v τ‖ ^ 2 := by
    obtain ⟨hN, hP, -⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1
      (hv.truncatedSolenoidalRealProjectionCLM_eq τ hτ)
    have hB := hE hN (hV τ hτ) (hVK τ hτ)
      (trace_fderiv_eq_zero_of_lerayProjectionCLM_eq_self hs (hV τ hτ) hP)
    have hΔ : (⟪v τ, (ν : ℂ) • laplacianTruncationCLM N s (v τ)⟫_ℂ).re ≤ 0 := by
      rw [inner_smul_right, Complex.re_ofReal_mul, ← inner_conj_symm, Complex.conj_re]
      exact mul_nonpos_of_nonneg_of_nonpos hν (re_inner_laplacianTruncationCLM_self_nonpos _ _)
    rw [truncatedNavierStokesField_def, inner_add_right, inner_neg_right,
      ← inner_truncationCLM_left, hN, ← inner_lerayProjectionCLM_left, hP, Complex.add_re,
      Complex.neg_re, ← inner_conj_symm, Complex.conj_re]
    linarith [neg_le_abs (⟪convectiveCLM hs0 (v τ) (truncationCLM N (s + 1) s (v τ)), v τ⟫_ℂ).re]
  -- Grönwall's inequality on `[0, t]`.
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hq : ContinuousOn (fun τ ↦ 2 * C * K τ) (Icc 0 t) := (hK.mono hsub).const_smul (2 * C)
  have h := le_mul_exp_integral_of_deriv_le_mul ht.1 (f := fun τ ↦ ‖v τ‖ ^ 2)
    (fun τ hτ ↦ (hy τ (hsub hτ)).continuousWithinAt.mono hsub) (hq.mono Ioo_subset_Icc_self)
    (hq.intervalIntegrable_of_Icc ht.1)
    (fun τ hτ ↦ (hy τ (hsub (Ioo_subset_Icc_self hτ))).hasDerivAt
      (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2)))
    (fun τ hτ ↦ hle τ (hsub (Ioo_subset_Icc_self hτ)))
  rw [intervalIntegral.integral_const_mul] at h
  have hexp : Real.exp (C * ∫ τ in 0..t, K τ) ^ 2 = Real.exp (2 * C * ∫ τ in 0..t, K τ) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, hexp]
  exact h

/-- **The energy estimate on short time intervals.** Let `s > d / 2 + 1`, `s ≥ 2`. There are
`C₀, C ≥ 0` such that every `Hˢ` solution on `[0, T]`, `ν ≥ 0`, with lift `w` and
`2 C₀ T ‖w(0)‖ ≤ 1` satisfies `‖w(t)‖ ≤ ‖w(0)‖ exp (C ∫₀ᵗ ‖∇u‖_∞)` on `[0, T]`. -/
private theorem exists_norm_le_mul_exp_integral_of_isNavierStokesHsSolution_of_le
    (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) (hs2 : 2 ≤ s) :
    ∃ C₀ C, 0 ≤ C₀ ∧ 0 ≤ C ∧ ∀ {ν T : ℝ} {w : ℝ → H^{s}(E, E_ℂ)} {u : ℝ → E → E}
      {p : ℝ → E → ℝ}, 0 ≤ ν → IsNavierStokesHsSolution hs ν 0 T u p →
      (∀ t ∈ Icc 0 T, ∀ x, toZeroAtInfty (by linarith) (w t) x =
        complexificationOfRealₗᵢ E (u t x)) → 2 * C₀ * T * ‖w 0‖ ≤ 1 →
      ∀ t ∈ Icc 0 T, ‖w t‖ ≤
        ‖w 0‖ * Real.exp (C * ∫ τ in 0..t, lpNorm (fderiv ℝ (u τ)) ∞ volume) := by
  have hs' : (finrank ℝ E : ℝ) + 2 < 2 * s := by linarith
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  obtain ⟨C₀, hC₀, happ⟩ :=
    exists_tendstoUniformlyOn_isTruncatedNavierStokesSolution_of_isNavierStokesHsSolution hs hs2
  obtain ⟨C, hC, hgr⟩ := exists_norm_le_mul_exp_integral_of_isTruncatedNavierStokesSolution hs'
  obtain ⟨C₂, hC₂, hD⟩ :=
    exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal (X := E) hs'
  refine ⟨C₀, C, hC₀, hC, fun {ν T w u p} hν hu hw hT t ht ↦ ?_⟩
  obtain ⟨v, hv0, hv, -, hvw, -⟩ := happ hν hu hw hT (ht.1.trans ht.2)
  set k : ℝ → ℝ := fun τ ↦ lpNorm (fderiv ℝ (u τ)) ∞ volume
  have hk : ContinuousOn k (Icc 0 T) := hu.continuousOn_lpNorm_fderiv
  -- The real fields of the truncated solutions.
  set V : ℕ → ℝ → E → E := fun n τ x ↦ complexificationReCLM E (toZeroAtInfty hs0 (v n τ) x)
  have hV (n : ℕ) (τ : ℝ) (hτ : τ ∈ Icc 0 T) (x : E) :
      toZeroAtInfty hs0 (v n τ) x = complexificationOfRealₗᵢ E (V n τ x) :=
    toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs0
      (truncatedSolenoidalRealProjectionCLM_eq_self_iff.1
        ((hv n).truncatedSolenoidalRealProjectionCLM_eq τ hτ)).2.2 x
  -- At distance `ε` from `w`, the truncated solution satisfies the estimate with `k + C₂ ε`.
  have key (ε : ℝ) (hε : 0 < ε) :
      ‖w t‖ ≤ ‖w 0‖ * Real.exp (C * ((∫ τ in 0..t, k τ) + C₂ * ε * t)) + ε := by
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hvw ε hε).exists
    have hK (τ : ℝ) (hτ : τ ∈ Icc 0 T) (x : E) : ‖fderiv ℝ (V n τ) x‖ ≤ k τ + C₂ * ε := by
      have hdV := (contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs0 (k := 1)
        (by push_cast; linarith) (hV n τ hτ)).differentiable one_ne_zero x
      have h₁ : ‖fderiv ℝ (V n τ) x - fderiv ℝ (u τ) x‖ ≤ C₂ * ‖v n τ - w τ‖ := by
        rw [← fderiv_sub hdV (hu.differentiable_velocity τ hτ x)]
        exact hD (toZeroAtInfty_sub_eq_complexificationOfReal hs0 (hV n τ hτ) (hw τ hτ)) x
      have h₂ : ‖v n τ - w τ‖ ≤ ε := by simpa [dist_eq_norm, norm_sub_rev] using (hn τ hτ).le
      exact (norm_le_insert' _ _).trans
        (add_le_add (hu.norm_fderiv_le_lpNorm hτ x) (h₁.trans (mul_le_mul_of_nonneg_left h₂ hC₂)))
    have hg := hgr hν (hv n) (hV n) (hk.add continuousOn_const) hK t ht
    simp only [Pi.add_apply] at hg
    rw [intervalIntegral.integral_add
      ((hk.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero, hv0] at hg
    have h₃ : ‖w t - v n t‖ < ε := by simpa [dist_eq_norm] using hn t ht
    calc ‖w t‖ ≤ ‖v n t‖ + ‖w t - v n t‖ := norm_le_insert' _ _
      _ ≤ ‖w 0‖ * Real.exp (C * ((∫ τ in 0..t, k τ) + C₂ * ε * t)) + ε := by
        refine add_le_add (hg.trans ?_) h₃.le
        rw [mul_comm t]
        exact mul_le_mul_of_nonneg_right (norm_truncationCLM_apply_le_of_le le_rfl _ _)
          (Real.exp_pos _).le
  -- Let `ε → 0`.
  have hc : Continuous fun ε : ℝ ↦
      ‖w 0‖ * Real.exp (C * ((∫ τ in 0..t, k τ) + C₂ * ε * t)) + ε := by
    fun_prop
  have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [mul_zero, zero_mul, add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ key ε hε)

/-- **The `Hˢ` energy estimate along `Hˢ` solutions.** Let `s > d / 2 + 1`, `s ≥ 2`. There is
`C ≥ 0`, depending only on `s` and `E`, such that every `Hˢ` solution `u` of the Navier–Stokes
equations on `[a, b]` with viscosity `ν ≥ 0` (the Euler equations for `ν = 0`) and lift `w` to `Hˢ`
satisfies `‖w(t)‖_{Hˢ} ≤ ‖w(a)‖_{Hˢ} exp (C ∫ₐᵗ ‖∇u(τ)‖_∞ dτ)` for every `t ∈ [a, b]`: the
integrated form of `d/dt ‖u‖_{Hˢ} ≤ C ‖∇u‖_∞ ‖u‖_{Hˢ}`. -/
theorem exists_norm_le_mul_exp_integral_of_isNavierStokesHsSolution
    (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) (hs2 : 2 ≤ s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν a b : ℝ} {w : ℝ → H^{s}(E, E_ℂ)} {u : ℝ → E → E} {p : ℝ → E → ℝ},
      0 ≤ ν → IsNavierStokesHsSolution hs ν a b u p →
      (∀ t ∈ Icc a b, ∀ x, toZeroAtInfty (by linarith) (w t) x =
        complexificationOfRealₗᵢ E (u t x)) →
      ∀ t ∈ Icc a b, ‖w t‖ ≤
        ‖w a‖ * Real.exp (C * ∫ τ in a..t, lpNorm (fderiv ℝ (u τ)) ∞ volume) := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  obtain ⟨C₀, C, hC₀, hC, hloc⟩ :=
    exists_norm_le_mul_exp_integral_of_isNavierStokesHsSolution_of_le hs hs2
  refine ⟨C, hC, fun {ν a b w u p} hν hu hw ↦ ?_⟩
  set k : ℝ → ℝ := fun τ ↦ lpNorm (fderiv ℝ (u τ)) ∞ volume
  have hk : ContinuousOn k (Icc a b) := hu.continuousOn_lpNorm_fderiv
  -- `w` agrees with the lift in the definition of a solution, so it is continuous and bounded.
  have hwc : ContinuousOn w (Icc a b) := by
    obtain ⟨W, -, -, hWc, -, -, hW, -⟩ := hu.exists_hasDerivWithinAt
    refine hWc.congr fun t ht ↦
      toZeroAtInfty_injective (hs := hs0) (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
    rw [hw t ht, hW t ht]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hwc
  set M' := max M 0
  set δ := 1 / (2 * C₀ * M' + 1)
  have hδ : 0 < δ := by positivity
  have hδM : 2 * C₀ * δ * M' ≤ 1 := by
    rw [show 2 * C₀ * δ * M' = 2 * C₀ * M' / (2 * C₀ * M' + 1) by ring,
      div_le_one (by positivity)]
    linarith
  -- **One step**: the estimate holds from every `t₀ ∈ [a, b]` on `[t₀, min b (t₀ + δ)]`.
  have hstep (t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc t₀ b) (htδ : t ≤ t₀ + δ) :
      ‖w t‖ ≤ ‖w t₀‖ * Real.exp (∫ τ in t₀..t, C * k τ) := by
    have hu' := (hu.mono ht₀.1 (min_le_left b (t₀ + δ))).comp_add_const t₀
    rw [sub_self] at hu'
    have hsub : Icc t₀ (min b (t₀ + δ)) ⊆ Icc a b :=
      Icc_subset_Icc ht₀.1 (min_le_left b (t₀ + δ))
    have hT : 2 * C₀ * (min b (t₀ + δ) - t₀) * ‖w (0 + t₀)‖ ≤ 1 := by
      rw [zero_add]
      have h₁ : min b (t₀ + δ) - t₀ ≤ δ := by linarith [min_le_right b (t₀ + δ)]
      have h₂ : ‖w t₀‖ ≤ M' := (hM t₀ ht₀).trans (le_max_left M 0)
      calc 2 * C₀ * (min b (t₀ + δ) - t₀) * ‖w t₀‖ ≤ 2 * C₀ * δ * M' := by
            have : 0 ≤ min b (t₀ + δ) - t₀ := sub_nonneg.2 (le_min ht₀.2 (by linarith))
            gcongr
        _ ≤ 1 := hδM
    have h := hloc (w := fun τ ↦ w (τ + t₀)) hν hu'
      (fun τ hτ x ↦ hw _ (hsub ⟨by linarith [hτ.1], by linarith [hτ.2]⟩) x) hT (t - t₀)
      ⟨by linarith [ht.1], by linarith [le_min ht.2 htδ]⟩
    simp only [sub_add_cancel, zero_add] at h
    rwa [intervalIntegral.integral_comp_add_right (fun τ ↦ k τ), zero_add, sub_add_cancel,
      ← intervalIntegral.integral_const_mul] at h
  -- Chain the steps.
  intro t ht
  simpa only [intervalIntegral.integral_const_mul] using
    le_mul_exp_integral_of_forall_le_mul_exp_integral (f := fun t ↦ ‖w t‖) (k := fun τ ↦ C * k τ)
      ((continuousOn_const.mul hk).intervalIntegrable_of_Icc (ht.1.trans ht.2)) hδ hstep ht

end TauCeti
