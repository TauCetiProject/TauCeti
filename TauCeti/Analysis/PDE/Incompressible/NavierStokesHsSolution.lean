/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.EulerHsSolution
public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.BesselPotential
public import TauCeti.Analysis.PDE.Incompressible.Vorticity.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Operator
import TauCeti.Analysis.Calculus.Deriv.Norm.Sq
import TauCeti.Analysis.Fourier.Laplacian.Symbol
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Continuity

/-!
# `Hˢ` solutions of the Navier–Stokes equations: uniqueness, stability and the inviscid rate

Let `E` be a finite-dimensional real inner product space of dimension `d`, let `s > d / 2 + 1` and
`ν ≥ 0`. An **`Hˢ` solution of the Navier–Stokes equations** with viscosity `ν` on `[a, b]` is a
divergence-free velocity field `u` with a pressure `p` such that
`u ∈ C([a, b]; Hˢ) ∩ C¹([a, b]; H^{s-2})` and

`∂ₜu + (u·∇)u + ∇p = νΔu`

(`TauCeti.IsNavierStokesHsSolution`). As for the Euler equations
(`TauCeti.IsEulerHsSolution`), the `Hˢ` norm of a real field is that of its complexification. The
velocity and the nonlinear term `-((u·∇)u + ∇p)` are given by the continuous representatives of
elements of `Hˢ` and `H^{s-1}`, while the viscous term `νΔu` is taken in `H^{s-2}`
(`BesselPotentialSpace.laplacianCLM`), which need not embed in the continuous functions. For
`ν = 0` the class contains the `Hˢ` solutions of the Euler equations
(`TauCeti.IsEulerHsSolution.isNavierStokesHsSolution`).

For `s ≥ 2` both solutions and their time derivatives are `L²` paths, and the energy method applies.
For two solutions `u` and `v` with viscosities `ν` and `ν'`, `w = u - v` satisfies

`½ d/dt ‖w‖₂² = -∫ ⟪w, (w·∇)v⟫ + ν ⟪w, Δw⟫ + (ν - ν') ⟪w, Δv⟫`,

the transport term `⟪w, (u·∇)w⟫` and the pressure term vanishing as in the Euler case
(`TauCeti.inner_inclusionLp_sub_eq_neg_integral_inner`). The Laplacian is dissipative,
`Re ⟪w, Δw⟫ ≤ 0` (`MeasureTheory.Lp.re_inner_nonpos_of_laplacian_toTemperedDistribution_eq`), so

`d/dt ‖w‖₂² ≤ 2 ‖∇v‖_∞ ‖w‖₂² + 2 |ν - ν'| ‖Δv‖₂ ‖w‖₂`.

* For `ν = ν'` Grönwall's inequality gives the **`L²` stability estimate**
  `‖u(t) - v(t)‖₂ ≤ ‖u(a) - v(a)‖₂ exp (∫ₐᵗ ‖∇v‖_∞)`
  (`TauCeti.IsNavierStokesHsSolution.eLpNorm_sub_le`), hence **uniqueness**
  (`TauCeti.IsNavierStokesHsSolution.eqOn`); comparing with the zero solution gives the energy
  inequality `‖u(t)‖₂ ≤ ‖u(a)‖₂` (`TauCeti.IsNavierStokesHsSolution.eLpNorm_le`).
* For an `Hˢ` solution `u⁰` of the Euler equations and `ν' = 0` this gives the differential
  inequality of the inviscid limit, `½ d/dt ‖w‖₂² ≤ ‖∇u⁰‖_∞ ‖w‖₂² + ν ‖Δu⁰‖₂ ‖w‖₂`
  (`TauCeti.IsNavierStokesHsSolution.exists_hasDerivWithinAt_eLpNorm_sub_sq_le`). A comparison
  argument for `y = ‖w‖₂` with the integrating factor `exp (-∫ₐᵗ ‖∇u⁰‖_∞)` then gives
  `‖u^ν(t) - u⁰(t)‖₂ ≤ (‖u^ν(a) - u⁰(a)‖₂ + ν (t - a) M) exp (∫ₐᵗ ‖∇u⁰‖_∞)`, where `M` bounds
  `‖Δu⁰‖₂` on `[a, t]` (`TauCeti.IsNavierStokesHsSolution.eLpNorm_sub_le_of_isEulerHsSolution`).
  The Laplacian `Δu⁰` there is the classical one, so these two statements assume that `u⁰` is `C²`
  in space, which holds for `s > d / 2 + 2`.

The hypothesis `s ≥ 2` holds in every dimension `d ≥ 2`.

## Main declarations

* `TauCeti.IsNavierStokesHsSolution`: `Hˢ` solutions of the Navier–Stokes equations.
* `TauCeti.IsEulerHsSolution.isNavierStokesHsSolution`: `Hˢ` solutions of the Euler equations
  are `Hˢ` solutions of the Navier–Stokes equations with `ν = 0`.
* `TauCeti.isNavierStokesHsSolution_zero`: the zero solution.
* `TauCeti.IsNavierStokesHsSolution.comp_add_const`: time translation of solutions.
* `TauCeti.IsNavierStokesHsSolution.lerayProjectionCLM_eq_self_of_hasDerivWithinAt`: the time
  derivative of a solution is solenoidal.
* `TauCeti.IsNavierStokesHsSolution.memLp_top_vorticity`,
  `TauCeti.IsNavierStokesHsSolution.continuousOn_lpNorm_vorticity`: the vorticity is bounded at
  every time, and its sup norm is continuous in time.
* `TauCeti.IsNavierStokesHsSolution.eLpNorm_sub_le`: **`L²` stability**.
* `TauCeti.IsNavierStokesHsSolution.eqOn`: **uniqueness**.
* `TauCeti.IsNavierStokesHsSolution.eLpNorm_le`: the energy inequality.
* `TauCeti.IsNavierStokesHsSolution.exists_hasDerivWithinAt_eLpNorm_sub_sq_le`: the differential
  inequality of the inviscid limit.
* `TauCeti.IsNavierStokesHsSolution.eLpNorm_sub_le_of_isEulerHsSolution`,
  `TauCeti.IsNavierStokesHsSolution.eLpNorm_sub_le_of_eq_of_isEulerHsSolution`: **the rate of the
  inviscid limit**, `‖u^ν(t) - u⁰(t)‖₂ ≤ ν (t - a) M exp (∫ₐᵗ ‖∇u⁰‖_∞)` for equal data.

## References

* T. Kato, *Nonstationary flows of viscous and ideal fluids in `ℝ³`*, J. Funct. Anal. 9 (1972),
  296–305.
* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 3 (energy methods and the inviscid limit).
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and Navier–Stokes
  Equations: An Introduction*, American Mathematical Society, 2022, Chapters 2 and 3.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Module Set WithLp
open scoped BesselPotentialSpace ENNReal Gradient InnerProductSpace Laplacian
open BesselPotentialSpace (coeFn_inclusionLp_ae_eq_complexificationOfReal
  contDiff_of_toZeroAtInfty_eq_complexificationOfReal
  continuousOn_lpNorm_fderiv_of_toZeroAtInfty_eq_complexificationOfReal
  eLpNorm_eq_enorm_inclusionLp_of_toZeroAtInfty_eq_complexificationOfReal
  exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal
  hasDerivWithinAt_inclusionLp inner_inclusionLp_eq_integral_inner
  memLp_top_fderiv_of_toZeroAtInfty_eq_complexificationOfReal
  memLp_two_of_toZeroAtInfty_eq_complexificationOfReal toZeroAtInfty_sub_eq_complexificationOfReal)

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- An **`Hˢ` solution of the Navier–Stokes equations** with viscosity `ν` on the time interval
`[a, b]`, for `s > d / 2 + 1` where `d` is the dimension of `E`: a velocity field `u` and a
differentiable pressure `p` with `u ∈ C([a, b]; Hˢ) ∩ C¹([a, b]; H^{s-2})`, `div u = 0` and
`∂ₜu + (u·∇)u + ∇p = νΔu`. The `Hˢ` norm of a real field is that of its complexification.

Concretely, there are a path `w` in `Hˢ` and a path `w'` in `H^{s-2}`, both continuous on `[a, b]`,
and elements `n t` of `H^{s-1}`, such that `w'` is the derivative of `w` in `H^{s-2}`, the
continuous representative of `w t` is the complexification of `u t`, that of `n t` is the
complexification of `-((u t · ∇) u t + ∇ p t)`, and `w' t = n t + ν Δ(w t)` in `H^{s-2}`. -/
structure IsNavierStokesHsSolution (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) (ν a b : ℝ)
    (u : ℝ → E → E) (p : ℝ → E → ℝ) : Prop where
  /-- The velocity is a `C¹` path in `H^{s-2}` and a continuous path in `Hˢ`, and the momentum
  equation holds in `H^{s-2}`, with the nonlinear term given by its continuous representative. -/
  exists_hasDerivWithinAt : ∃ (w : ℝ → H^{s}(E, WithLp 2 (Complexification E)))
      (w' : ℝ → H^{s - 2}(E, WithLp 2 (Complexification E)))
      (n : ℝ → H^{s - 1}(E, WithLp 2 (Complexification E))),
    ContinuousOn w (Icc a b) ∧ ContinuousOn w' (Icc a b) ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt
      (fun τ ↦ BesselPotentialSpace.inclusion (by linarith) (w τ)) (w' t) (Icc a b) t) ∧
    (∀ t ∈ Icc a b, ∀ x,
      BesselPotentialSpace.toZeroAtInfty (by linarith) (w t) x =
        complexificationOfRealₗᵢ E (u t x)) ∧
    (∀ t ∈ Icc a b, ∀ x,
      BesselPotentialSpace.toZeroAtInfty (by linarith) (n t) x =
        complexificationOfRealₗᵢ E (-(fderiv ℝ (u t) x (u t x) + ∇ (p t) x))) ∧
    ∀ t ∈ Icc a b, w' t = BesselPotentialSpace.inclusion (by linarith) (n t) +
      (ν : ℂ) • BesselPotentialSpace.laplacianCLM (s - 2) ((w t).copy (s - 2 + 2) (by ring))
  /-- The velocity is divergence-free. -/
  trace_fderiv_eq_zero : ∀ t ∈ Icc a b, ∀ x, LinearMap.trace ℝ E (fderiv ℝ (u t) x) = 0
  /-- The pressure is differentiable in space. -/
  differentiable : ∀ t ∈ Icc a b, Differentiable ℝ (p t)

variable {hs : (finrank ℝ E : ℝ) / 2 + 1 < s} {ν a b : ℝ} {u : ℝ → E → E} {p : ℝ → E → ℝ}

/-- **`Hˢ` solutions of the Euler equations are `Hˢ` solutions of the Navier–Stokes equations
with viscosity `0`.** -/
theorem IsEulerHsSolution.isNavierStokesHsSolution (h : IsEulerHsSolution hs a b u p) :
    IsNavierStokesHsSolution hs 0 a b u p := by
  obtain ⟨⟨w, w', hw, hw', hd, hu, heq⟩, hdiv, hp⟩ := h
  refine ⟨⟨w, fun t ↦ BesselPotentialSpace.inclusion (by linarith) (w' t), w', hw,
    fun t ht ↦ ((BesselPotentialSpace.inclusion (E := E) (G := WithLp 2 (Complexification E))
      (p := 2) (by linarith : s - 2 ≤ s - 1)).continuous.continuousAt).comp_continuousWithinAt
        (hw' t ht), fun t ht ↦ ?_, hu, heq,
    fun t _ ↦ by simp⟩, hdiv, hp⟩
  have := ((BesselPotentialSpace.inclusion (E := E) (G := WithLp 2 (Complexification E)) (p := 2)
    (by linarith : s - 2 ≤ s - 1)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
  simpa [Function.comp_def, BesselPotentialSpace.inclusion_inclusion] using this

variable (hs ν a b) in
/-- The zero velocity with zero pressure is an `Hˢ` solution of the Navier–Stokes equations. -/
theorem isNavierStokesHsSolution_zero : IsNavierStokesHsSolution hs ν a b 0 0 := by
  refine ⟨⟨0, 0, 0, continuousOn_const, continuousOn_const, fun t _ ↦ ?_, fun t _ x ↦ by simp,
    fun t _ x ↦ by simp, fun t _ ↦ by simp⟩, fun t _ x ↦ by simp, fun t _ ↦ ?_⟩
  · simpa using hasDerivWithinAt_const t (Icc a b)
      (0 : H^{s - 2}(E, WithLp 2 (Complexification E)))
  · exact differentiable_const 0

namespace IsNavierStokesHsSolution

/-- An `Hˢ` solution on `[a, b]` restricts to an `Hˢ` solution on every subinterval. -/
theorem mono (h : IsNavierStokesHsSolution hs ν a b u p) {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    IsNavierStokesHsSolution hs ν a' b' u p := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  obtain ⟨w, w', n, hw, hw', hd, hu, hn, heq⟩ := h.exists_hasDerivWithinAt
  exact ⟨⟨w, w', n, hw.mono hsub, hw'.mono hsub, fun t ht ↦ (hd t (hsub ht)).mono hsub,
      fun t ht ↦ hu t (hsub ht), fun t ht ↦ hn t (hsub ht), fun t ht ↦ heq t (hsub ht)⟩,
    fun t ht ↦ h.trace_fderiv_eq_zero t (hsub ht), fun t ht ↦ h.differentiable t (hsub ht)⟩

/-- An `Hˢ` solution only depends on the velocity and the pressure at the times of `[a, b]`. -/
theorem congr (h : IsNavierStokesHsSolution hs ν a b u p) {u' : ℝ → E → E} {p' : ℝ → E → ℝ}
    (hu : EqOn u u' (Icc a b)) (hp : EqOn p p' (Icc a b)) :
    IsNavierStokesHsSolution hs ν a b u' p' := by
  obtain ⟨w, w', n, hw, hw', hd, hU, hn, heq⟩ := h.exists_hasDerivWithinAt
  refine ⟨⟨w, w', n, hw, hw', hd, fun t ht x ↦ ?_, fun t ht x ↦ ?_, heq⟩, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · rw [← hu ht, hU t ht]
  · rw [← hu ht, ← hp ht, hn t ht]
  · rw [← hu ht]
    exact h.trace_fderiv_eq_zero t ht
  · rw [← hp ht]
    exact h.differentiable t ht

/-- **Time translation.** An `Hˢ` solution on `[a, b]`, shifted in time by `c`, is an `Hˢ`
solution on `[a - c, b - c]`: the equations are autonomous. -/
theorem comp_add_const (h : IsNavierStokesHsSolution hs ν a b u p) (c : ℝ) :
    IsNavierStokesHsSolution hs ν (a - c) (b - c) (fun t ↦ u (t + c)) (fun t ↦ p (t + c)) := by
  have hmaps : MapsTo (· + c) (Icc (a - c) (b - c)) (Icc a b) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc : ContinuousOn (· + c) (Icc (a - c) (b - c)) := by fun_prop
  obtain ⟨w, w', n, hw, hw', hd, hu, hn, heq⟩ := h.exists_hasDerivWithinAt
  refine ⟨⟨fun t ↦ w (t + c), fun t ↦ w' (t + c), fun t ↦ n (t + c), hw.comp hc hmaps,
    hw'.comp hc hmaps, fun t ht ↦ ?_, fun t ht ↦ hu _ (hmaps ht), fun t ht ↦ hn _ (hmaps ht),
    fun t ht ↦ heq _ (hmaps ht)⟩, fun t ht ↦ h.trace_fderiv_eq_zero _ (hmaps ht),
    fun t ht ↦ h.differentiable _ (hmaps ht)⟩
  simpa [Function.comp_def] using
    (hd _ (hmaps ht)).scomp t ((hasDerivAt_id' t).add_const c).hasDerivWithinAt hmaps

/-- **The time derivative of an `Hˢ` solution is solenoidal.** On a nondegenerate interval
`[a, b]`, the derivative in `H^{s-2}` of a lift `w` of the velocity to `Hˢ` is fixed by the Leray
projection, since `ℙ (w t) = w t` at every time. -/
theorem lerayProjectionCLM_eq_self_of_hasDerivWithinAt (h : IsNavierStokesHsSolution hs ν a b u p)
    (hab : a < b) {w : ℝ → H^{s}(E, WithLp 2 (Complexification E))}
    (hw : ∀ t ∈ Icc a b, ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) (w t) x =
      complexificationOfRealₗᵢ E (u t x))
    {w' : H^{s - 2}(E, WithLp 2 (Complexification E))} {t : ℝ} (ht : t ∈ Icc a b)
    (hd : HasDerivWithinAt (fun τ ↦ BesselPotentialSpace.inclusion (r := s - 2) (by linarith)
      (w τ)) w' (Icc a b) t) :
    BesselPotentialSpace.lerayProjectionCLM (s - 2) w' = w' := by
  have hP (τ : ℝ) (hτ : τ ∈ Icc a b) : BesselPotentialSpace.lerayProjectionCLM s (w τ) = w τ :=
    BesselPotentialSpace.lerayProjectionCLM_eq_self_of_trace_fderiv_eq_zero (by linarith)
      (hw τ hτ) (h.trace_fderiv_eq_zero τ hτ)
  refine (uniqueDiffOn_Icc hab t ht).eq_deriv _ ?_ hd
  refine (((BesselPotentialSpace.lerayProjectionCLM (E := E) (s - 2)).restrictScalars ℝ
    ).hasFDerivAt.comp_hasDerivWithinAt t hd).congr_of_mem (fun τ hτ ↦ ?_) ht
  simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    BesselPotentialSpace.lerayProjectionCLM_inclusion, hP τ hτ]

/-- **`Hˢ` solutions are smooth in space**: at every time, the velocity is `Cᵏ` for
`k < s - d / 2`, in particular `C¹`. -/
theorem contDiff (h : IsNavierStokesHsSolution hs ν a b u p) {k : ℕ}
    (hk : finrank ℝ E + 2 * k < 2 * s) {t : ℝ} (ht : t ∈ Icc a b) : ContDiff ℝ k (u t) := by
  obtain ⟨w, -, -, -, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  exact contDiff_of_toZeroAtInfty_eq_complexificationOfReal _ hk (hu t ht)

/-- The velocity of an `Hˢ` solution is differentiable in space at every time. -/
theorem differentiable_velocity (h : IsNavierStokesHsSolution hs ν a b u p) :
    ∀ t ∈ Icc a b, Differentiable ℝ (u t) := fun _ ht ↦
  (h.contDiff (k := 1) (by push_cast; linarith) ht).differentiable one_ne_zero

/-- The velocity of an `Hˢ` solution is square integrable at every time. -/
theorem memLp_two (h : IsNavierStokesHsSolution hs ν a b u p) {t : ℝ} (ht : t ∈ Icc a b) :
    MemLp (u t) 2 volume := by
  obtain ⟨w, -, -, -, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  exact memLp_two_of_toZeroAtInfty_eq_complexificationOfReal (by linarith) (hu t ht)

/-- The gradient of the velocity of an `Hˢ` solution is bounded at every time. -/
theorem memLp_top_fderiv (h : IsNavierStokesHsSolution hs ν a b u p) {t : ℝ}
    (ht : t ∈ Icc a b) : MemLp (fderiv ℝ (u t)) ∞ volume := by
  obtain ⟨w, -, -, -, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  exact memLp_top_fderiv_of_toZeroAtInfty_eq_complexificationOfReal (by linarith) (hu t ht)

/-- The sup norm `‖∇u(t)‖_∞` of the gradient of an `Hˢ` solution bounds it at every point, since
the gradient is continuous (`ContinuousAt.eNorm_le_eLpNorm_top`). -/
theorem norm_fderiv_le_lpNorm (h : IsNavierStokesHsSolution hs ν a b u p) {t : ℝ}
    (ht : t ∈ Icc a b) (x : E) : ‖fderiv ℝ (u t) x‖ ≤ lpNorm (fderiv ℝ (u t)) ∞ volume := by
  rw [← toReal_eNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono (h.memLp_top_fderiv ht).eLpNorm_ne_top
    ((h.contDiff (k := 1) (by push_cast; linarith) ht).continuous_fderiv
      one_ne_zero).continuousAt.eNorm_le_eLpNorm_top

/-- **The sup norm of the gradient is continuous in time.** For an `Hˢ` solution of the
Navier–Stokes equations, `t ↦ ‖∇u(t)‖_∞` is continuous on `[a, b]`. -/
theorem continuousOn_lpNorm_fderiv (h : IsNavierStokesHsSolution hs ν a b u p) :
    ContinuousOn (fun t ↦ lpNorm (fderiv ℝ (u t)) ∞ volume) (Icc a b) := by
  obtain ⟨w, -, -, hw, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  exact continuousOn_lpNorm_fderiv_of_toZeroAtInfty_eq_complexificationOfReal (by linarith) hw hu

/-- The vorticity of an `Hˢ` solution is bounded at every time. -/
theorem memLp_top_vorticity (h : IsNavierStokesHsSolution hs ν a b u p) {t : ℝ}
    (ht : t ∈ Icc a b) : MemLp (vorticity (u t)) ∞ volume :=
  (h.memLp_top_fderiv ht).of_le_mul (continuous_vorticity <|
    (h.contDiff (k := 1) (by push_cast; linarith) ht).continuous_fderiv
      one_ne_zero).aestronglyMeasurable (.of_forall (norm_vorticity_le (u t)))

/-- **The sup norm of the vorticity is continuous in time.** For an `Hˢ` solution of the
Navier–Stokes equations, `t ↦ ‖Ω(t)‖_∞` is continuous on `[a, b]`. -/
theorem continuousOn_lpNorm_vorticity (h : IsNavierStokesHsSolution hs ν a b u p) :
    ContinuousOn (fun t ↦ lpNorm (vorticity (u t)) ∞ volume) (Icc a b) := by
  have hs₁ : (finrank ℝ E : ℝ) + 2 < 2 * s := by linarith
  obtain ⟨w, -, -, hw, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  obtain ⟨C, hC₀, hC⟩ :=
    exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal (X := E) hs₁
  have hd (t : ℝ) (ht : t ∈ Icc a b) (x : E) : DifferentiableAt ℝ (u t) x :=
    h.differentiable_velocity t ht x
  -- The vorticities at two times differ by at most `2 C` times the distance of the `Hˢ` paths.
  refine continuousOn_lpNorm_of_lpNorm_sub_le (L := 2 * C) le_top hw
    (fun _ ↦ h.memLp_top_vorticity) fun t ht t' ht' ↦ ?_
  rw [dist_eq_norm]
  refine (lpNorm_mono_real (memLp_top_const (2 * C * ‖w t - w t'‖)) fun x ↦ ?_).trans ?_
  · rw [Pi.sub_apply, ← vorticity_sub (hd t ht x) (hd t' ht' x)]
    refine (norm_vorticity_le _ x).trans ?_
    rw [mul_assoc]
    gcongr
    exact hC (toZeroAtInfty_sub_eq_complexificationOfReal _ (hu t ht) (hu t' ht')) x
  · simp [lpNorm_const ENNReal.top_ne_zero (NeZero.ne _), abs_of_nonneg hC₀]

/-! ### The energy method for a difference -/

/-- The time derivative of the `L²` path of the difference of two solutions, split into the
nonlinear term, the viscous term of the difference and the viscous term of `v`. -/
private theorem inclusionLp_sub_eq {ν' : ℝ} (hs2 : 2 ≤ s)
    {w₁ w₂ : H^{s}(E, WithLp 2 (Complexification E))}
    {n₁ n₂ : H^{s - 1}(E, WithLp 2 (Complexification E))} :
    BesselPotentialSpace.inclusionLp (p := 2) (by linarith : (0 : ℝ) ≤ s - 2)
      ((BesselPotentialSpace.inclusion (by linarith) n₁ +
          (ν : ℂ) • BesselPotentialSpace.laplacianCLM (s - 2) (w₁.copy (s - 2 + 2) (by ring))) -
        (BesselPotentialSpace.inclusion (by linarith) n₂ +
          (ν' : ℂ) • BesselPotentialSpace.laplacianCLM (s - 2) (w₂.copy (s - 2 + 2) (by ring)))) =
      BesselPotentialSpace.inclusionLp (by linarith : (0 : ℝ) ≤ s - 1) (n₁ - n₂) +
        (ν : ℂ) • BesselPotentialSpace.inclusionLp (by linarith : (0 : ℝ) ≤ s - 2)
          (BesselPotentialSpace.laplacianCLM (s - 2) ((w₁ - w₂).copy (s - 2 + 2) (by ring))) +
        ((ν - ν' : ℝ) : ℂ) • BesselPotentialSpace.inclusionLp (by linarith : (0 : ℝ) ≤ s - 2)
          (BesselPotentialSpace.laplacianCLM (s - 2) (w₂.copy (s - 2 + 2) (by ring))) := by
  simp only [map_add, map_sub, map_smul, BesselPotentialSpace.inclusionLp_inclusion,
    BesselPotentialSpace.copy_sub]
  push_cast
  module

/-- **The energy inequality for a difference at one time.** For two solutions with viscosities
`ν ≥ 0` and `ν'`, represented at one time by `w₁, w₂ ∈ Hˢ` and `n₁, n₂ ∈ H^{s-1}`, the real part of
the `L²` inner product of `w₁ - w₂` with its time derivative is at most
`‖∇V‖_∞ ‖w₁ - w₂‖² + |ν - ν'| ‖w₁ - w₂‖ ‖Δw₂‖`. -/
private theorem re_inner_le {ν' : ℝ} (hν : 0 ≤ ν) (hs2 : 2 ≤ s)
    {w₁ w₂ : H^{s}(E, WithLp 2 (Complexification E))}
    {n₁ n₂ : H^{s - 1}(E, WithLp 2 (Complexification E))} {U V : E → E} {q₁ q₂ : E → ℝ}
    (hw₁ : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w₁ x =
      complexificationOfRealₗᵢ E (U x))
    (hw₂ : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w₂ x =
      complexificationOfRealₗᵢ E (V x))
    (hn₁ : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) n₁ x =
      complexificationOfRealₗᵢ E (-(fderiv ℝ U x (U x) + ∇ q₁ x)))
    (hn₂ : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) n₂ x =
      complexificationOfRealₗᵢ E (-(fderiv ℝ V x (V x) + ∇ q₂ x)))
    (hdiv₁ : ∀ x, LinearMap.trace ℝ E (fderiv ℝ U x) = 0)
    (hdiv₂ : ∀ x, LinearMap.trace ℝ E (fderiv ℝ V x) = 0)
    (hq₁ : Differentiable ℝ q₁) (hq₂ : Differentiable ℝ q₂) (hV : MemLp (fderiv ℝ V) ∞ volume) :
    (⟪BesselPotentialSpace.inclusionLp (p := 2) (by linarith : (0 : ℝ) ≤ s) (w₁ - w₂),
      BesselPotentialSpace.inclusionLp (by linarith : (0 : ℝ) ≤ s - 1) (n₁ - n₂) +
        (ν : ℂ) • BesselPotentialSpace.inclusionLp (by linarith : (0 : ℝ) ≤ s - 2)
          (BesselPotentialSpace.laplacianCLM (s - 2) ((w₁ - w₂).copy (s - 2 + 2) (by ring))) +
        ((ν - ν' : ℝ) : ℂ) • BesselPotentialSpace.inclusionLp (by linarith : (0 : ℝ) ≤ s - 2)
          (BesselPotentialSpace.laplacianCLM (s - 2) (w₂.copy (s - 2 + 2) (by ring)))⟫_ℂ).re ≤
      lpNorm (fderiv ℝ V) ∞ volume *
          ‖BesselPotentialSpace.inclusionLp (p := 2) (by linarith : (0 : ℝ) ≤ s) (w₁ - w₂)‖ ^ 2 +
        |ν - ν'| * ‖BesselPotentialSpace.inclusionLp (by linarith : (0 : ℝ) ≤ s - 2)
            (BesselPotentialSpace.laplacianCLM (s - 2) (w₂.copy (s - 2 + 2) (by ring)))‖ *
          ‖BesselPotentialSpace.inclusionLp (p := 2) (by linarith : (0 : ℝ) ≤ s) (w₁ - w₂)‖ := by
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  set g := BesselPotentialSpace.inclusionLp (p := 2) (by linarith : (0 : ℝ) ≤ s) (w₁ - w₂)
  set Λ := BesselPotentialSpace.inclusionLp (p := 2) (by linarith : (0 : ℝ) ≤ s - 2)
    (BesselPotentialSpace.laplacianCLM (s - 2) (w₂.copy (s - 2 + 2) (by ring)))
  have hrep (x : E) : BesselPotentialSpace.toZeroAtInfty hs₀ (w₁ - w₂) x =
      complexificationOfRealₗᵢ E ((U - V) x) :=
    toZeroAtInfty_sub_eq_complexificationOfReal hs₀ hw₁ hw₂ x
  -- The nonlinear term: `-∫ ⟪W, (W·∇)V⟫ ≤ ‖∇V‖_∞ ‖W‖²`.
  have hN := inner_inclusionLp_sub_eq_neg_integral_inner hs hw₁ hw₂ hn₁ hn₂ hdiv₁ hdiv₂ hq₁ hq₂
  have hg2 : ‖g‖ ^ 2 = ∫ x, ‖U x - V x‖ ^ 2 := by
    have h : ⟪g, g⟫_ℂ = _ := inner_inclusionLp_eq_integral_inner hs₀
      (coeFn_inclusionLp_ae_eq_complexificationOfReal hs₀ hrep) hrep
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, Pi.sub_apply, real_inner_self_eq_norm_sq]
  have hW2 : MemLp (fun x ↦ U x - V x) 2 volume :=
    (memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hw₁).sub
      (memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hw₂)
  have hA := abs_integral_inner_apply_le (W := fun x ↦ U x - V x) hW2 hV
  -- The viscous term of the difference is dissipative.
  have hB : (⟪g, BesselPotentialSpace.inclusionLp (by linarith : (0 : ℝ) ≤ s - 2)
      (BesselPotentialSpace.laplacianCLM (s - 2)
        ((w₁ - w₂).copy (s - 2 + 2) (by ring)))⟫_ℂ).re ≤ 0 :=
    Lp.re_inner_nonpos_of_laplacian_toTemperedDistribution_eq (by
      simp only [g, BesselPotentialSpace.toTemperedDistribution_inclusionLp,
        BesselPotentialSpace.toDistr_laplacianCLM]
      exact congrArg Δ (BesselPotentialSpace.toDistr_copy (w₁ - w₂) (by ring)).symm)
  -- The viscous term of `v` is bounded by Cauchy–Schwarz.
  have hC : (ν - ν') * (⟪g, Λ⟫_ℂ).re ≤ |ν - ν'| * ‖Λ‖ * ‖g‖ := by
    calc (ν - ν') * (⟪g, Λ⟫_ℂ).re ≤ |ν - ν'| * |(⟪g, Λ⟫_ℂ).re| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |ν - ν'| * (‖g‖ * ‖Λ‖) := by
          gcongr; exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      _ = |ν - ν'| * ‖Λ‖ * ‖g‖ := by ring
  rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hN, Complex.ofReal_re, hg2]
  nlinarith [neg_le_abs (∫ x, ⟪U x - V x, fderiv ℝ V x (U x - V x)⟫_ℝ),
    mul_nonpos_of_nonneg_of_nonpos hν hB]

/-- **The differential inequality for the difference of two solutions.** For `Hˢ` solutions `u`,
`v` of the Navier–Stokes equations with viscosities `ν ≥ 0` and `ν'`, `s ≥ 2`, the function
`y = ‖u - v‖₂²` has a derivative `y'` within `[a, b]` with
`y' ≤ 2 ‖∇v‖_∞ y + 2 |ν - ν'| ‖Λ‖₂ √y`, where `Λ ∈ L²` is the Laplacian of `v`, the classical one
when `v` is `C²` in space. -/
private theorem exists_hasDerivWithinAt_sq_le (hν : 0 ≤ ν) (hs2 : 2 ≤ s) {ν' : ℝ}
    {v : ℝ → E → E} {q : ℝ → E → ℝ} (hu : IsNavierStokesHsSolution hs ν a b u p)
    (hv : IsNavierStokesHsSolution hs ν' a b v q) :
    ∃ (y' : ℝ → ℝ) (Λ : ℝ → Lp (WithLp 2 (Complexification E)) 2 volume), ∀ τ ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ (eLpNorm (u τ - v τ) 2 volume).toReal ^ 2) (y' τ) (Icc a b) τ ∧
      y' τ ≤ 2 * lpNorm (fderiv ℝ (v τ)) ∞ volume * (eLpNorm (u τ - v τ) 2 volume).toReal ^ 2 +
        2 * |ν - ν'| * ‖Λ τ‖ * (eLpNorm (u τ - v τ) 2 volume).toReal ∧
      (ContDiff ℝ 2 (v τ) →
        ⇑(Λ τ) =ᵐ[volume] fun x ↦ complexificationOfRealₗᵢ E (Δ (v τ) x)) := by
  obtain ⟨w₁, w₁', n₁, -, -, hd₁, hu₁, hn₁, heq₁⟩ := hu.exists_hasDerivWithinAt
  obtain ⟨w₂, w₂', n₂, -, -, hd₂, hv₂, hn₂, heq₂⟩ := hv.exists_hasDerivWithinAt
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have h₀ : (0 : ℝ) ≤ s - 2 := by linarith
  set g : ℝ → Lp (WithLp 2 (Complexification E)) 2 volume := fun τ ↦
    BesselPotentialSpace.inclusionLp (by linarith : (0 : ℝ) ≤ s) (w₁ τ - w₂ τ)
  set g' : ℝ → Lp (WithLp 2 (Complexification E)) 2 volume := fun τ ↦
    BesselPotentialSpace.inclusionLp h₀ (w₁' τ - w₂' τ)
  have hnorm (τ : ℝ) (hτ : τ ∈ Icc a b) : (eLpNorm (u τ - v τ) 2 volume).toReal = ‖g τ‖ := by
    rw [eLpNorm_eq_enorm_inclusionLp_of_toZeroAtInfty_eq_complexificationOfReal hs₀
      (toZeroAtInfty_sub_eq_complexificationOfReal hs₀ (hu₁ τ hτ) (hv₂ τ hτ)), toReal_eNorm]
  refine ⟨fun τ ↦ 2 * (⟪g τ, g' τ⟫_ℂ).re, fun τ ↦ BesselPotentialSpace.inclusionLp h₀
    (BesselPotentialSpace.laplacianCLM (s - 2) ((w₂ τ).copy (s - 2 + 2) (by ring))),
    fun τ hτ ↦ ⟨?_, ?_, fun hC ↦ ?_⟩⟩
  · -- `‖g‖²` has derivative `2 Re ⟪g, g'⟫`.
    have hg : HasDerivWithinAt g (g' τ) (Icc a b) τ := by
      convert (hasDerivWithinAt_inclusionLp _ h₀ (hd₁ τ hτ)).sub
        (hasDerivWithinAt_inclusionLp _ h₀ (hd₂ τ hτ)) using 1
      · exact funext fun σ ↦ map_sub _ _ _
      · exact map_sub _ _ _
    exact (hg.norm_sq_re_inner ℂ).congr (fun σ hσ ↦ by rw [hnorm σ hσ]) (by rw [hnorm τ hτ])
  · rw [hnorm τ hτ]
    have h := re_inner_le (hs := hs) (ν' := ν') hν hs2 (hu₁ τ hτ) (hv₂ τ hτ) (hn₁ τ hτ)
      (hn₂ τ hτ) (hu.trace_fderiv_eq_zero τ hτ) (hv.trace_fderiv_eq_zero τ hτ)
      (hu.differentiable τ hτ) (hv.differentiable τ hτ) (hv.memLp_top_fderiv hτ)
    rw [← inclusionLp_sub_eq hs2] at h
    simp only [g', heq₁ τ hτ, heq₂ τ hτ]
    linarith
  · -- The `L²` function of `Δ(w₂ τ)` is the classical Laplacian of `v τ`.
    have hcplx : ContDiff ℝ 2 fun x ↦ complexificationOfRealₗᵢ E (v τ x) :=
      (complexificationOfRealₗᵢ E).contDiff.comp hC
    refine (BesselPotentialSpace.coeFn_inclusionLp_laplacianCLM_ae_eq_laplacian h₀ hcplx ?_).trans
      (.of_forall fun x ↦ ?_)
    · rw [BesselPotentialSpace.inclusionLp_copy]
      exact coeFn_inclusionLp_ae_eq_complexificationOfReal hs₀ (hv₂ τ hτ)
    · exact (hC.contDiffAt (x := x)).laplacian_CLM_comp_left
        (l := (complexificationOfRealₗᵢ E).toContinuousLinearMap)

/-! ### Stability and uniqueness -/

/-- **`L²` stability of `Hˢ` solutions of the Navier–Stokes equations.** If `u` and `v` are `Hˢ`
solutions with the same viscosity `ν ≥ 0` on `[a, b]`, `s ≥ 2`, with pressures `p` and `q`, then
for every `t ∈ [a, b]`, `‖u(t) - v(t)‖₂ ≤ ‖u(a) - v(a)‖₂ exp (∫ₐᵗ ‖∇v‖_∞)`. -/
theorem eLpNorm_sub_le (hν : 0 ≤ ν) (hs2 : 2 ≤ s) {v : ℝ → E → E} {q : ℝ → E → ℝ}
    (hu : IsNavierStokesHsSolution hs ν a b u p) (hv : IsNavierStokesHsSolution hs ν a b v q)
    {t : ℝ} (ht : t ∈ Icc a b) :
    eLpNorm (u t - v t) 2 volume ≤ eLpNorm (u a - v a) 2 volume *
      ENNReal.ofReal (Real.exp (∫ τ in a..t, lpNorm (fderiv ℝ (v τ)) ∞ volume)) := by
  -- It suffices to argue on `[a, t]`.
  replace hu := hu.mono le_rfl ht.2
  replace hv := hv.mono le_rfl ht.2
  obtain ⟨ha, ht⟩ : a ∈ Icc a t ∧ t ∈ Icc a t := ⟨left_mem_Icc.2 ht.1, right_mem_Icc.2 ht.1⟩
  obtain ⟨y', _Λ, hy'⟩ := exists_hasDerivWithinAt_sq_le hν hs2 hu hv
  -- Grönwall's inequality for `y = ‖u - v‖₂²`, with `y' ≤ 2 ‖∇v‖_∞ y`.
  have hK := hv.continuousOn_lpNorm_fderiv.const_mul 2
  have hgron := le_mul_exp_integral_of_deriv_le_mul ht.1
    (fun τ hτ ↦ (hy' τ hτ).1.continuousWithinAt) (hK.mono Ioo_subset_Icc_self)
    (hK.intervalIntegrable_of_Icc ht.1)
    (fun τ hτ ↦ (hy' τ (Ioo_subset_Icc_self hτ)).1.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
    (fun τ hτ ↦ by simpa using (hy' τ (Ioo_subset_Icc_self hτ)).2.1)
  have hle : (eLpNorm (u t - v t) 2 volume).toReal ≤ (eLpNorm (u a - v a) 2 volume).toReal *
      Real.exp (∫ τ in a..t, lpNorm (fderiv ℝ (v τ)) ∞ volume) := by
    refine (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg (by positivity) two_ne_zero).1 ?_
    simpa only [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat,
      intervalIntegral.integral_const_mul] using hgron
  rw [← ENNReal.ofReal_toReal ((hu.memLp_two ht).sub (hv.memLp_two ht)).eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal ((hu.memLp_two ha).sub (hv.memLp_two ha)).eLpNorm_ne_top,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hle

/-- **Uniqueness of `Hˢ` solutions of the Navier–Stokes equations.** Two `Hˢ` solutions with the
same viscosity `ν ≥ 0` on `[a, b]`, `s ≥ 2`, with the same velocity at time `a` have the same
velocity at every time of `[a, b]`. -/
theorem eqOn (hν : 0 ≤ ν) (hs2 : 2 ≤ s) {v : ℝ → E → E} {q : ℝ → E → ℝ}
    (hu : IsNavierStokesHsSolution hs ν a b u p) (hv : IsNavierStokesHsSolution hs ν a b v q)
    (h : u a = v a) : EqOn u v (Icc a b) := by
  intro t ht
  have hc {w : ℝ → E → E} {r : ℝ → E → ℝ} (hw : IsNavierStokesHsSolution hs ν a b w r) :
      Continuous (w t) :=
    (hw.contDiff (k := 0) (by push_cast; linarith) ht).continuous
  have h0 : eLpNorm (u t - v t) 2 volume = 0 :=
    le_antisymm (by simpa [h] using hu.eLpNorm_sub_le hν hs2 hv ht) bot_le
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h0
  exact ((hc hu).ae_eq_iff_eq volume (hc hv)).1 ((sub_ae_eq_zero _ _).1 h0)

/-- **The energy inequality.** The `L²` norm of the velocity of an `Hˢ` solution of the
Navier–Stokes equations with `ν ≥ 0`, `s ≥ 2`, does not increase: `‖u t‖₂ ≤ ‖u a‖₂` for
`t ∈ [a, b]`. -/
theorem eLpNorm_le (hν : 0 ≤ ν) (hs2 : 2 ≤ s) (hu : IsNavierStokesHsSolution hs ν a b u p)
    {t : ℝ} (ht : t ∈ Icc a b) : eLpNorm (u t) 2 volume ≤ eLpNorm (u a) 2 volume := by
  simpa using hu.eLpNorm_sub_le hν hs2 (isNavierStokesHsSolution_zero hs ν a b) ht

/-! ### The inviscid limit -/

/-- **The inviscid rate, differential form.** Let `u` be an `Hˢ` solution of the Navier–Stokes
equations with viscosity `ν ≥ 0` and `v` an `Hˢ` solution of the Euler equations on `[a, b]`,
`s ≥ 2`, with `v` of class `C²` in space. Then `y = ‖u - v‖₂²` has a derivative `y'` within
`[a, b]` with `½ y' ≤ ‖∇v‖_∞ y + ν ‖Δv‖₂ √y`. -/
theorem exists_hasDerivWithinAt_eLpNorm_sub_sq_le (hν : 0 ≤ ν) (hs2 : 2 ≤ s) {v : ℝ → E → E}
    {q : ℝ → E → ℝ} (hu : IsNavierStokesHsSolution hs ν a b u p) (hv : IsEulerHsSolution hs a b v q)
    (hv2 : ∀ τ ∈ Icc a b, ContDiff ℝ 2 (v τ)) :
    ∃ y' : ℝ → ℝ, ∀ τ ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ (eLpNorm (u τ - v τ) 2 volume).toReal ^ 2) (y' τ) (Icc a b) τ ∧
      y' τ ≤ 2 * lpNorm (fderiv ℝ (v τ)) ∞ volume * (eLpNorm (u τ - v τ) 2 volume).toReal ^ 2 +
        2 * ν * (eLpNorm (Δ (v τ)) 2 volume).toReal * (eLpNorm (u τ - v τ) 2 volume).toReal := by
  -- `½ d/dt ‖w‖² = -∫ ⟪w, (w·∇)v⟫ + ν ⟪Δu, w⟫`, with `⟪Δu, w⟫ = ⟪Δw, w⟫ + ⟪Δv, w⟫ ≤ ⟪Δv, w⟫`.
  obtain ⟨y', Λ, hy'⟩ := exists_hasDerivWithinAt_sq_le hν hs2 hu hv.isNavierStokesHsSolution
  refine ⟨y', fun τ hτ ↦ ⟨(hy' τ hτ).1, ?_⟩⟩
  have hΛ : ‖Λ τ‖ = (eLpNorm (Δ (v τ)) 2 volume).toReal := by
    have hae : (fun x ↦ ‖(Λ τ : E → WithLp 2 (Complexification E)) x‖) =ᵐ[volume]
        fun x ↦ ‖Δ (v τ) x‖ :=
      ((hy' τ hτ).2.2 (hv2 τ hτ)).mono fun x hx ↦ by simp only [hx, LinearIsometry.norm_map]
    rw [Lp.norm_def, ← eLpNorm_norm _ (Lp.aestronglyMeasurable _), eLpNorm_congr_ae hae,
      eLpNorm_norm _ (hv2 τ hτ).continuous_laplacian.aestronglyMeasurable]
  simpa only [sub_zero, abs_of_nonneg hν, hΛ] using (hy' τ hτ).2.1

/-- **The rate of the inviscid limit.** Let `u` be an `Hˢ` solution of the Navier–Stokes
equations with viscosity `ν ≥ 0` and `v` an `Hˢ` solution of the Euler equations on `[a, b]`,
`s ≥ 2`. If on `[a, t]` the velocity `v` is `C²` in space with `‖Δv‖₂ ≤ M`, then
`‖u(t) - v(t)‖₂ ≤ (‖u(a) - v(a)‖₂ + ν (t - a) M) exp (∫ₐᵗ ‖∇v‖_∞)`. -/
theorem eLpNorm_sub_le_of_isEulerHsSolution (hν : 0 ≤ ν) (hs2 : 2 ≤ s) {v : ℝ → E → E}
    {q : ℝ → E → ℝ} (hu : IsNavierStokesHsSolution hs ν a b u p) (hv : IsEulerHsSolution hs a b v q)
    {t : ℝ} (ht : t ∈ Icc a b) {M : ℝ} (hv2 : ∀ τ ∈ Icc a t, ContDiff ℝ 2 (v τ))
    (hM : ∀ τ ∈ Icc a t, eLpNorm (Δ (v τ)) 2 volume ≤ ENNReal.ofReal M) :
    eLpNorm (u t - v t) 2 volume ≤
      (eLpNorm (u a - v a) 2 volume + ENNReal.ofReal (ν * (t - a) * M)) *
        ENNReal.ofReal (Real.exp (∫ τ in a..t, lpNorm (fderiv ℝ (v τ)) ∞ volume)) := by
  replace hu := hu.mono le_rfl ht.2
  replace hv := hv.mono le_rfl ht.2
  obtain ⟨ha, ht'⟩ : a ∈ Icc a t ∧ t ∈ Icc a t := ⟨left_mem_Icc.2 ht.1, right_mem_Icc.2 ht.1⟩
  obtain ⟨y', hy'⟩ := exists_hasDerivWithinAt_eLpNorm_sub_sq_le hν hs2 hu hv hv2
  have hM₀ : 0 ≤ ν * max M 0 := mul_nonneg hν (le_max_right M 0)
  have hm (τ : ℝ) (hτ : τ ∈ Icc a t) : (eLpNorm (Δ (v τ)) 2 volume).toReal ≤ max M 0 :=
    ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      ((hM τ hτ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hreal := le_mul_exp_integral_of_deriv_sq_le ht.1
    (Y := fun τ ↦ (eLpNorm (u τ - v τ) 2 volume).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg)
    hv.continuousOn_lpNorm_fderiv (fun _ _ ↦ lpNorm_nonneg) hM₀ (fun τ hτ ↦ (hy' τ hτ).1)
    (fun τ hτ ↦ (hy' τ hτ).2.trans <| by
      have := mul_le_mul_of_nonneg_left (hm τ hτ) hν
      have h0 : (0 : ℝ) ≤ (eLpNorm (u τ - v τ) 2 volume).toReal := ENNReal.toReal_nonneg
      nlinarith)
  -- Back to extended reals.
  have hfin (τ : ℝ) (hτ : τ ∈ Icc a t) : eLpNorm (u τ - v τ) 2 volume ≠ ∞ :=
    ((hu.memLp_two hτ).sub (hv.isNavierStokesHsSolution.memLp_two hτ)).eLpNorm_ne_top
  have hνM : ENNReal.ofReal (ν * max M 0 * (t - a)) ≤ ENNReal.ofReal (ν * (t - a) * M) := by
    rcases le_total 0 M with h | h
    · rw [max_eq_left h]; exact le_of_eq (by ring_nf)
    · simp [max_eq_right h]
  rw [← ENNReal.ofReal_toReal (hfin t ht')]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_mul (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hM₀ (sub_nonneg.2 ht.1))),
    ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hM₀ (sub_nonneg.2 ht.1)),
    ENNReal.ofReal_toReal (hfin a ha)]
  gcongr

/-- **The rate of the inviscid limit for equal data.** If moreover `u(a) = v(a)`, then
`‖u^ν(t) - u⁰(t)‖₂ ≤ ν (t - a) M exp (∫ₐᵗ ‖∇u⁰‖_∞)`, where `u^ν = u` solves the Navier–Stokes
equations, `u⁰ = v` solves the Euler equations and `M` bounds `‖Δu⁰‖₂` on `[a, t]`. In
particular `u^ν(t) → u⁰(t)` in `L²` as `ν → 0`, at rate `O(ν)`. -/
theorem eLpNorm_sub_le_of_eq_of_isEulerHsSolution (hν : 0 ≤ ν) (hs2 : 2 ≤ s) {v : ℝ → E → E}
    {q : ℝ → E → ℝ} (hu : IsNavierStokesHsSolution hs ν a b u p) (hv : IsEulerHsSolution hs a b v q)
    (h : u a = v a) {t : ℝ} (ht : t ∈ Icc a b) {M : ℝ} (hv2 : ∀ τ ∈ Icc a t, ContDiff ℝ 2 (v τ))
    (hM : ∀ τ ∈ Icc a t, eLpNorm (Δ (v τ)) 2 volume ≤ ENNReal.ofReal M) :
    eLpNorm (u t - v t) 2 volume ≤ ENNReal.ofReal
      (ν * (t - a) * M * Real.exp (∫ τ in a..t, lpNorm (fderiv ℝ (v τ)) ∞ volume)) := by
  have := hu.eLpNorm_sub_le_of_isEulerHsSolution hν hs2 hv ht hv2 hM
  rwa [h, sub_self, eLpNorm_zero, zero_add, ← ENNReal.ofReal_mul' (Real.exp_pos _).le] at this

end IsNavierStokesHsSolution

end TauCeti
