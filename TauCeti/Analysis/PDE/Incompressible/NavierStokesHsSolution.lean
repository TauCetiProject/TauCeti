/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.EulerHsSolution
public import TauCeti.Analysis.Sobolev.BesselPotential.Operator
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.Sobolev.BesselPotential.Laplacian.Inner
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Topology.Order.ProjIcc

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
`Re ⟪w, Δw⟫ ≤ 0` (`BesselPotentialSpace.re_inner_inclusionLp_laplacianCLM_nonpos`), so

`d/dt ‖w‖₂² ≤ 2 ‖∇v‖_∞ ‖w‖₂² + 2 |ν - ν'| ‖Δv‖₂ ‖w‖₂`.

* For `ν = ν'` Grönwall's inequality gives the **`L²` stability estimate**
  `‖u(t) - v(t)‖₂ ≤ ‖u(a) - v(a)‖₂ exp (∫ₐᵗ ‖∇v‖_∞)`
  (`TauCeti.IsNavierStokesHsSolution.eLpNorm_sub_le`), hence **uniqueness**
  (`TauCeti.IsNavierStokesHsSolution.eqOn`); comparing with the zero solution gives the energy
  inequality `‖u(t)‖₂ ≤ ‖u(a)‖₂` (`TauCeti.IsNavierStokesHsSolution.eLpNorm_le`).
* For an `Hˢ` solution `u⁰` of the Euler equations and `ν' = 0` this is the **inviscid rate**
  check of the roadmap, `½ d/dt ‖w‖₂² ≤ ‖∇u⁰‖_∞ ‖w‖₂² + ν ‖Δu⁰‖₂ ‖w‖₂`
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
  eLpNorm_eq_enorm_inclusionLp_of_toZeroAtInfty_eq_complexificationOfReal
  exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal
  inner_inclusionLp_eq_integral_inner memLp_two_of_toZeroAtInfty_eq_complexificationOfReal
  toZeroAtInfty_sub_eq_complexificationOfReal)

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
  have hc : (0 : H^{s}(E, WithLp 2 (Complexification E))).copy (s - 2 + 2) (by ring) = 0 :=
    BesselPotentialSpace.toDistrCLM_injective (by simp [BesselPotentialSpace.toDistr_copy])
  refine ⟨⟨0, 0, 0, continuousOn_const, continuousOn_const, fun t _ ↦ ?_, fun t _ x ↦ by simp,
    fun t _ x ↦ by simp, fun t _ ↦ by simp [hc]⟩, fun t _ x ↦ by simp, fun t _ ↦ ?_⟩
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
  obtain ⟨C, -, hC⟩ := exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal (X := E)
    (s := s) (by linarith)
  exact memLp_top_of_bound ((h.contDiff (k := 1) (by push_cast; linarith) ht).continuous_fderiv
    one_ne_zero).aestronglyMeasurable _ (.of_forall (hC (hu t ht)))

/-- **The sup norm of the gradient is continuous in time.** For an `Hˢ` solution of the
Navier–Stokes equations, `t ↦ ‖∇u(t)‖_∞` is continuous on `[a, b]`. -/
theorem continuousOn_lpNorm_fderiv (h : IsNavierStokesHsSolution hs ν a b u p) :
    ContinuousOn (fun t ↦ lpNorm (fderiv ℝ (u t)) ∞ volume) (Icc a b) := by
  obtain ⟨w, -, -, hw, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  obtain ⟨C, hC₀, hC⟩ := exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal
    (X := E) (s := s) (by linarith)
  -- The gradients at two times differ by at most `C` times the distance of the `Hˢ` paths.
  have hdist {t t' : ℝ} (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) :
      lpNorm (fderiv ℝ (u t) - fderiv ℝ (u t')) ∞ volume ≤ C * ‖w t - w t'‖ := by
    have hrep (x : E) : BesselPotentialSpace.toZeroAtInfty (by linarith) (w t - w t') x =
        complexificationOfRealₗᵢ E ((u t - u t') x) :=
      toZeroAtInfty_sub_eq_complexificationOfReal _ (hu t ht) (hu t' ht') x
    refine (lpNorm_mono_real (memLp_top_const (C * ‖w t - w t'‖)) fun x ↦ ?_).trans ?_
    · rw [Pi.sub_apply, ← fderiv_sub (h.differentiable_velocity t ht x)
        (h.differentiable_velocity t' ht' x)]
      exact hC hrep x
    · simp [lpNorm_const ENNReal.top_ne_zero (NeZero.ne _), abs_of_nonneg hC₀]
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t' ↦ C * ‖w t' - w t‖) (.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun t' ht' ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_sub_le_iff]
    constructor
    · linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := fderiv ℝ (u t')) (h.memLp_top_fderiv ht)
        le_top, hdist ht' ht]
    · rw [← norm_sub_rev]
      linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := fderiv ℝ (u t)) (h.memLp_top_fderiv ht')
        le_top, hdist ht ht']
  · simpa using (((hw t ht).sub_const (w t)).norm.const_mul C)

/-! ### The energy method for a difference -/

/-- A `C¹` path in `H^{s-2}`, `s ≥ 2`, is a `C¹` path in `L²`. -/
private theorem hasDerivWithinAt_inclusionLp (hs2 : 2 ≤ s)
    {w : ℝ → H^{s}(E, WithLp 2 (Complexification E))}
    {w₀' : H^{s - 2}(E, WithLp 2 (Complexification E))} {I : Set ℝ} {t : ℝ}
    (hd : HasDerivWithinAt (fun τ ↦ BesselPotentialSpace.inclusion (by linarith) (w τ)) w₀' I t) :
    HasDerivWithinAt
      (fun τ ↦ BesselPotentialSpace.inclusionLp (p := 2) (by linarith : (0 : ℝ) ≤ s) (w τ))
      (BesselPotentialSpace.inclusionLp (by linarith : (0 : ℝ) ≤ s - 2) w₀') I t := by
  have := ((BesselPotentialSpace.inclusionLp (E := E) (G := WithLp 2 (Complexification E))
    (p := 2) (by linarith : (0 : ℝ) ≤ s - 2)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt
      t hd
  simpa [Function.comp_def, BesselPotentialSpace.inclusionLp_inclusion] using this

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
  have hc : (w₁ - w₂).copy (s - 2 + 2) (by ring) =
      w₁.copy (s - 2 + 2) (by ring) - w₂.copy (s - 2 + 2) (by ring) :=
    BesselPotentialSpace.toDistrCLM_injective (by simp [BesselPotentialSpace.toDistr_copy])
  simp only [map_add, map_sub, map_smul, BesselPotentialSpace.inclusionLp_inclusion, hc]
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
    have h := inner_inclusionLp_eq_integral_inner hs₀
      (coeFn_inclusionLp_ae_eq_complexificationOfReal hs₀ hrep) hrep
    have h' : (⟪g, g⟫_ℂ).re = ∫ x, ‖U x - V x‖ ^ 2 := by
      rw [show ⟪g, g⟫_ℂ = _ from h, Complex.ofReal_re]
      simp only [Pi.sub_apply, real_inner_self_eq_norm_sq]
    rw [← h']
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  have hW2 : MemLp (fun x ↦ U x - V x) 2 volume :=
    (memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hw₁).sub
      (memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hw₂)
  have hA := abs_integral_inner_apply_le (W := fun x ↦ U x - V x) hW2 hV
  -- The viscous term of the difference is dissipative.
  have hB := BesselPotentialSpace.re_inner_inclusionLp_laplacianCLM_nonpos
    (by linarith : (0 : ℝ) ≤ s - 2) ((w₁ - w₂).copy (s - 2 + 2) (by ring))
  rw [BesselPotentialSpace.inclusionLp_copy (by linarith : (0 : ℝ) ≤ s)] at hB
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
      convert (hasDerivWithinAt_inclusionLp hs2 (hd₁ τ hτ)).sub
        (hasDerivWithinAt_inclusionLp hs2 (hd₂ τ hτ)) using 1
      · exact funext fun σ ↦ map_sub _ _ _
      · exact map_sub _ _ _
    have hφ : HasDerivWithinAt (fun τ ↦ ‖g τ‖ ^ 2) (2 * (⟪g τ, g' τ⟫_ℂ).re) (Icc a b) τ := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt τ (hg.inner ℂ hg)
      convert this using 1
      · exact funext fun σ ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (g σ)).symm
      · rw [Complex.reCLM_apply, Complex.add_re, ← inner_conj_symm (g' τ) (g τ), Complex.conj_re]
        ring
    exact hφ.congr (fun σ hσ ↦ by rw [hnorm σ hσ]) (by rw [hnorm τ hτ])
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
    · rw [BesselPotentialSpace.inclusionLp_copy (by linarith : (0 : ℝ) ≤ s)]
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
`[a, b]` with `½ y' ≤ ‖∇v‖_∞ y + ν ‖Δv‖₂ √y`. This is the computation
`½ d/dt ‖w‖² = -∫ ⟪w, (w·∇)v⟫ + ν ⟪Δu, w⟫` with `⟪Δu, w⟫ = ⟪Δw, w⟫ + ⟪Δv, w⟫ ≤ ⟪Δv, w⟫`. -/
theorem exists_hasDerivWithinAt_eLpNorm_sub_sq_le (hν : 0 ≤ ν) (hs2 : 2 ≤ s) {v : ℝ → E → E}
    {q : ℝ → E → ℝ} (hu : IsNavierStokesHsSolution hs ν a b u p) (hv : IsEulerHsSolution hs a b v q)
    (hv2 : ∀ τ ∈ Icc a b, ContDiff ℝ 2 (v τ)) :
    ∃ y' : ℝ → ℝ, ∀ τ ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ (eLpNorm (u τ - v τ) 2 volume).toReal ^ 2) (y' τ) (Icc a b) τ ∧
      y' τ ≤ 2 * lpNorm (fderiv ℝ (v τ)) ∞ volume * (eLpNorm (u τ - v τ) 2 volume).toReal ^ 2 +
        2 * ν * (eLpNorm (Δ (v τ)) 2 volume).toReal * (eLpNorm (u τ - v τ) 2 volume).toReal := by
  obtain ⟨y', Λ, hy'⟩ := exists_hasDerivWithinAt_sq_le hν hs2 hu hv.isNavierStokesHsSolution
  refine ⟨y', fun τ hτ ↦ ⟨(hy' τ hτ).1, ?_⟩⟩
  have hΛ : ‖Λ τ‖ = (eLpNorm (Δ (v τ)) 2 volume).toReal := by
    have hae : (fun x ↦ ‖(Λ τ : E → WithLp 2 (Complexification E)) x‖) =ᵐ[volume]
        fun x ↦ ‖Δ (v τ) x‖ :=
      ((hy' τ hτ).2.2 (hv2 τ hτ)).mono fun x hx ↦ by simp only [hx, LinearIsometry.norm_map]
    rw [Lp.norm_def, ← eLpNorm_norm _ (Lp.aestronglyMeasurable _), eLpNorm_congr_ae hae,
      eLpNorm_norm _ (hv2 τ hτ).continuous_laplacian.aestronglyMeasurable]
  simpa only [sub_zero, abs_of_nonneg hν, hΛ] using (hy' τ hτ).2.1

/-- Freezing the integrating factor: a continuous comparison function `R` with
`R' = (c + ε) exp (∫ₐ K) + R K` stays above `Y` as long as `(Y²)' ≤ 2 K Y² + 2 c Y`. -/
private theorem sq_le_of_deriv_sq_le_aux {a t c ε : ℝ} {Y y' K : ℝ → ℝ} (hε : 0 < ε) (hc : 0 ≤ c)
    (hK : Continuous K) (hK₀ : ∀ τ ∈ Icc a t, 0 ≤ K τ) (hY₀ : ∀ τ ∈ Icc a t, 0 ≤ Y τ)
    (hd : ∀ τ ∈ Icc a t, HasDerivWithinAt (fun τ ↦ Y τ ^ 2) (y' τ) (Icc a t) τ)
    (hle : ∀ τ ∈ Icc a t, y' τ ≤ 2 * K τ * Y τ ^ 2 + 2 * c * Y τ) {τ : ℝ} (hτ : τ ∈ Icc a t) :
    Y τ ^ 2 ≤ ((Y a + ε + (c + ε) * (τ - a)) * Real.exp (∫ σ in a..τ, K σ)) ^ 2 := by
  set R : ℝ → ℝ := fun τ ↦ (Y a + ε + (c + ε) * (τ - a)) * Real.exp (∫ σ in a..τ, K σ)
  have hR (x : ℝ) : HasDerivAt R ((c + ε) * Real.exp (∫ σ in a..x, K σ) + R x * K x) x := by
    have h := ((((hasDerivAt_id x).sub_const a).const_mul (c + ε)).const_add (Y a + ε)).mul
      ((hK.integral_hasStrictDerivAt a x).hasDerivAt.exp)
    convert h using 1 <;> first | rfl | (simp only [R, id]; ring)
  have hexp (x : ℝ) (hx : x ∈ Icc a t) : 1 ≤ Real.exp (∫ σ in a..x, K σ) :=
    Real.one_le_exp (intervalIntegral.integral_nonneg hx.1 fun σ hσ ↦
      hK₀ σ ⟨hσ.1, hσ.2.trans hx.2⟩)
  have hRpos (x : ℝ) (hx : x ∈ Icc a t) : 0 < R x :=
    mul_pos (by nlinarith [hY₀ a (left_mem_Icc.2 (hx.1.trans hx.2)), hx.1])
      (Real.exp_pos _)
  refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun τ ↦ Y τ ^ 2)
    (B := fun τ ↦ R τ ^ 2) (fun x hx ↦ (hd x hx).continuousWithinAt)
    (fun x hx ↦ (hd x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)) ?_
    (Continuous.continuousOn (continuous_iff_continuousAt.2 fun x ↦ ((hR x).pow 2).continuousAt))
    (fun x _ ↦ ((hR x).pow 2).hasDerivWithinAt) (fun x hx hYR ↦ ?_) hτ
  · have hYa := hY₀ a (left_mem_Icc.2 (hτ.1.trans hτ.2))
    simp only [R, sub_self, mul_zero, add_zero, intervalIntegral.integral_same, Real.exp_zero,
      mul_one]
    nlinarith
  · have hx := Ico_subset_Icc_self hx
    have hY : Y x = R x := (sq_eq_sq₀ (hY₀ x hx) (hRpos x hx).le).1 hYR
    have h1 := hexp x hx
    have h2 := hRpos x hx
    have h3 := hle x hx
    rw [hY] at h3
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    nlinarith [mul_pos h2 (by nlinarith : 0 < (c + ε) * Real.exp (∫ σ in a..x, K σ) - c)]

/-- **A comparison lemma for `y = ‖w‖`.** If `Y ≥ 0` on `[a, t]`, `K ≥ 0` is continuous, `c ≥ 0`
and `(Y²)' ≤ 2 K Y² + 2 c Y` within `[a, t]`, then `Y t ≤ (Y a + c (t - a)) exp (∫ₐᵗ K)`. -/
private theorem le_mul_exp_of_deriv_sq_le {a t c : ℝ} (hat : a ≤ t) {Y y' K : ℝ → ℝ}
    (hY₀ : ∀ τ ∈ Icc a t, 0 ≤ Y τ) (hK : ContinuousOn K (Icc a t))
    (hK₀ : ∀ τ ∈ Icc a t, 0 ≤ K τ) (hc : 0 ≤ c)
    (hd : ∀ τ ∈ Icc a t, HasDerivWithinAt (fun τ ↦ Y τ ^ 2) (y' τ) (Icc a t) τ)
    (hle : ∀ τ ∈ Icc a t, y' τ ≤ 2 * K τ * Y τ ^ 2 + 2 * c * Y τ) :
    Y t ≤ (Y a + c * (t - a)) * Real.exp (∫ τ in a..t, K τ) := by
  -- Extend `K` continuously to the whole line.
  obtain ⟨r, hr, hmem, hfix⟩ := exists_continuous_retraction_Icc hat
  have hK' : Continuous fun τ ↦ K (r τ) := hK.comp_continuous hr hmem
  have hint : ∫ τ in a..t, K (r τ) = ∫ τ in a..t, K τ := intervalIntegral.integral_congr
    fun τ hτ ↦ by simp only [hfix (by rwa [uIcc_of_le hat] at hτ)]
  have ht : t ∈ Icc a t := right_mem_Icc.2 hat
  have hYa := hY₀ a (left_mem_Icc.2 hat)
  have hta := sub_nonneg.2 hat
  set e := Real.exp (∫ τ in a..t, K τ)
  have he : 0 < e := Real.exp_pos _
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε := δ / ((1 + (t - a)) * e)
  have hε : 0 < ε := div_pos hδ (mul_pos (by linarith) he)
  have h := sq_le_of_deriv_sq_le_aux hε hc hK' (fun τ hτ ↦ by simpa only [hfix hτ] using hK₀ τ hτ)
    hY₀ hd (fun τ hτ ↦ by simpa only [hfix hτ] using hle τ hτ) ht
  rw [hint] at h
  have h' := (pow_le_pow_iff_left₀ (hY₀ t ht)
    (mul_nonneg (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c + ε) hta]) he.le)
    two_ne_zero).1 h
  calc Y t ≤ (Y a + ε + (c + ε) * (t - a)) * e := h'
    _ = (Y a + c * (t - a)) * e + δ := by
      have h1 : 1 + (t - a) ≠ 0 := by linarith
      simp only [ε]
      field_simp
      ring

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
  have hreal := le_mul_exp_of_deriv_sq_le ht.1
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
