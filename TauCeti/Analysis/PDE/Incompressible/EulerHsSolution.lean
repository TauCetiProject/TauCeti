/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Complexification
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.PDE.Incompressible.PressureOperator
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.FDeriv.RankOne
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.PDE.Incompressible.Annihilator
import TauCeti.Analysis.PDE.Incompressible.Convective.Basic
import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Divergence
import TauCeti.Analysis.PDE.Incompressible.LogGradientEstimate
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.Sobolev.WeakDeriv.Connected
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# `Hˢ` solutions of the Euler equations: energy, pressure and uniqueness

Let `E` be a finite-dimensional real inner product space of dimension `d` and let
`s > d / 2 + 1`. An **`Hˢ` solution of the Euler equations** on a time interval `[a, b]` is a
velocity field `u` with a pressure `p` such that `u ∈ C([a, b]; Hˢ) ∩ C¹([a, b]; H^{s-1})`, every
`u t` is divergence-free, and

`∂ₜu + (u·∇)u + ∇p = 0`.

The `Hˢ` norm of a real field is that of its complexification, with values in
`WithLp 2 (Complexification E)`, as in `TauCeti.Analysis.PDE.Incompressible.LogGradientEstimate`.
Since `s - 1 > d / 2`, every element of `Hˢ` and of `H^{s-1}` has a continuous representative
(`BesselPotentialSpace.toZeroAtInfty`), and the definition asks that the velocity and the
momentum equation be given by these representatives at every point.

This is the setting of the local well-posedness theory of Kato and of the conservation laws of
smooth inviscid flows. Each `u t` is `C¹` in space (`TauCeti.IsEulerHsSolution.contDiff`), and
the momentum equation holds pointwise (`TauCeti.IsEulerHsSolution.hasDerivWithinAt`), in the
form taken as a hypothesis by Cauchy's vorticity formula and Kelvin's circulation theorem.

The `L²` norm of the velocity is conserved (`TauCeti.IsEulerHsSolution.eLpNorm_eq`):
`d/dt ‖u‖₂² = -2 ∫ ⟪(u·∇)u + ∇p, u⟫`. The convective term vanishes because `u` is bounded and
divergence-free. The pressure term vanishes because `∇p` is a square integrable gradient, hence
orthogonal to the solenoidal fields
(`TauCeti.IsSolenoidalOn.integral_inner_eq_zero_of_hasWeakFDerivOn`). No decay of `p` is
assumed: the momentum equation itself puts `∇p` in `L²`.

The same computation for the difference `w = u - v` of two `Hˢ` solutions gives
`d/dt ‖w‖₂² = -2 ∫ ⟪w, (w·∇)v⟫ ≤ 2 ‖∇v‖_∞ ‖w‖₂²`, since
`(u·∇)u - (v·∇)v = (u·∇)w + (w·∇)v` and the transport term `⟪w, (u·∇)w⟫` integrates to zero.
Grönwall's inequality then gives the `L²` stability estimate
`‖u(t) - v(t)‖₂ ≤ ‖u(a) - v(a)‖₂ exp (∫ₐᵗ ‖∇v‖_∞)`
(`TauCeti.IsEulerHsSolution.eLpNorm_sub_le`), so an `Hˢ` solution is determined by its initial
velocity (`TauCeti.IsEulerHsSolution.eqOn`), and on a nondegenerate interval `a < b` so is its
pressure gradient (`TauCeti.IsEulerHsSolution.eqOn_gradient`). Here `‖∇v(t)‖_∞` is finite and
continuous in `t` by the embedding of `Hˢ` into `C¹`.

The pressure is determined by the velocity up to a constant at each time, and may be chosen as
`p = Π(u ⊗ u)`, where `Π = ∑ⱼₖ RⱼRₖ` is the pressure operator
(`TauCeti.IsEulerHsSolution.exists_ae_eq_pressureOperator_add`,
`TauCeti.IsEulerHsSolution.exists_isEulerHsSolution_ae_eq_pressureOperator`). The time derivative
`∂ₜu` is divergence-free, as a limit in `L²` of difference quotients of divergence-free fields, so
the Leray projection removes `∇p` from the momentum equation and leaves `∂ₜu`:
`∇p = ℙ div (u ⊗ u) - div (u ⊗ u) = ∇Π(u ⊗ u)` (`TauCeti.hasWeakFDerivOn_pressureOperator`), and a
function with vanishing weak gradient is constant. Taking the divergence of the momentum equation
gives the pressure Poisson equation `-Δp = tr ((∇u)²)` in distributions
(`TauCeti.IsEulerHsSolution.integral_laplacian_mul_eq_neg_integral_mul_trace`). These statements
need an interval `a < b`: at a single time the derivative within `{a}` is arbitrary.

## Main declarations

* `TauCeti.IsEulerHsSolution`: `Hˢ` solutions of the Euler equations.
* `TauCeti.IsEulerHsSolution.mono`: restriction to a smaller time interval.
* `TauCeti.IsEulerHsSolution.contDiff`: `u t` is `Cᵏ` in space for `k < s - d / 2`.
* `TauCeti.IsEulerHsSolution.differentiable_velocity`: `u t` is differentiable in space.
* `TauCeti.IsEulerHsSolution.hasDerivWithinAt`: the momentum equation holds pointwise.
* `TauCeti.IsEulerHsSolution.continuousOn_velocity`: `u · x` is continuous in time.
* `TauCeti.IsEulerHsSolution.memLp_two`: `u t` is square integrable.
* `TauCeti.IsEulerHsSolution.eLpNorm_eq`: **conservation of energy**, `‖u t‖₂ = ‖u a‖₂`.
* `TauCeti.IsEulerHsSolution.isSolenoidalOn_neg_fderiv_apply_add_gradient`: the time derivative
  `-((u·∇)u + ∇p)` is divergence-free.
* `TauCeti.IsEulerHsSolution.memLp_two_rankOne`: `u t ⊗ u t` is square integrable.
* `TauCeti.IsEulerHsSolution.exists_ae_eq_pressureOperator_add`: `p t = Π(u t ⊗ u t) + c`.
* `TauCeti.IsEulerHsSolution.exists_isEulerHsSolution_ae_eq_pressureOperator`: the pressure may be
  chosen as `Π(u ⊗ u)`.
* `TauCeti.IsEulerHsSolution.integral_laplacian_mul_eq_neg_integral_mul_trace`: the pressure
  Poisson equation `-Δp = tr ((∇u)²)`.
* `TauCeti.memLp_top_fderiv_of_toZeroAtInfty_eq_complexificationOfReal`,
  `TauCeti.continuousOn_lpNorm_fderiv_of_toZeroAtInfty_eq_complexificationOfReal`: the gradient of
  a real field represented in `Hˢ` is bounded, and its sup norm is continuous along a continuous
  `Hˢ` path.
* `TauCeti.IsEulerHsSolution.memLp_top_fderiv`: `∇u(t)` is bounded.
* `TauCeti.IsEulerHsSolution.continuousOn_lpNorm_fderiv`: `‖∇u(t)‖_∞` is continuous in `t`.
* `TauCeti.IsEulerHsSolution.eLpNorm_sub_le`: **`L²` stability**,
  `‖u t - v t‖₂ ≤ ‖u a - v a‖₂ exp (∫ₐᵗ ‖∇v‖_∞)`.
* `TauCeti.IsEulerHsSolution.eqOn`, `TauCeti.IsEulerHsSolution.eqOn_gradient`: **uniqueness** of
  the velocity, and for `a < b` of the pressure gradient, given the velocity at time `a`.

## References

* T. Kato, *Nonstationary flows of viscous and ideal fluids in `ℝ³`*, J. Funct. Anal. 9 (1972),
  296–305.
* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 1 (the pressure Poisson equation) and Chapter 3 (energy methods, conservation
  of energy, and the `L²` estimate for the difference of two solutions).
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and Navier–Stokes
  Equations: An Introduction*, American Mathematical Society, 2022, Chapter 2.
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Module Set TopologicalSpace WithLp
open scoped BesselPotentialSpace Distributions ENNReal Gradient InnerProductSpace
open BesselPotentialSpace (contDiff_of_toZeroAtInfty_eq_complexificationOfReal
  coeFn_inclusionLp_ae_eq_complexificationOfReal
  eLpNorm_eq_enorm_inclusionLp_of_toZeroAtInfty_eq_complexificationOfReal
  exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal
  inner_inclusionLp_eq_integral_inner memLp_two_of_toZeroAtInfty_eq_complexificationOfReal
  norm_le_of_toZeroAtInfty_eq_complexificationOfReal toZeroAtInfty_sub_eq_complexificationOfReal)

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- An **`Hˢ` solution of the Euler equations** on the time interval `[a, b]`, for
`s > d / 2 + 1` where `d` is the dimension of `E`: a velocity field `u` and a differentiable
pressure `p` with `u ∈ C([a, b]; Hˢ) ∩ C¹([a, b]; H^{s-1})`, `div u = 0` and
`∂ₜu + (u·∇)u + ∇p = 0`. The `Hˢ` norm of a real field is that of its complexification.

Concretely, there are a path `w` in `Hˢ`, continuous on `[a, b]`, and a path `w'` in `H^{s-1}`,
continuous on `[a, b]`, such that `w'` is the derivative of `w` in `H^{s-1}`, the continuous
representative of `w t` is the complexification of `u t`, and the continuous representative of
`w' t` is the complexification of `-((u t · ∇) u t + ∇ p t)`. -/
structure IsEulerHsSolution (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) (a b : ℝ) (u : ℝ → E → E)
    (p : ℝ → E → ℝ) : Prop where
  /-- The velocity is a `C¹` path in `H^{s-1}` and a continuous path in `Hˢ`, and the momentum
  equation holds between the continuous representatives. -/
  exists_hasDerivWithinAt : ∃ (w : ℝ → H^{s}(E, WithLp 2 (Complexification E)))
      (w' : ℝ → H^{s - 1}(E, WithLp 2 (Complexification E))),
    ContinuousOn w (Icc a b) ∧ ContinuousOn w' (Icc a b) ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt
      (fun τ ↦ BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (w τ)) (w' t)
      (Icc a b) t) ∧
    (∀ t ∈ Icc a b, ∀ x,
      BesselPotentialSpace.toZeroAtInfty (by linarith) (w t) x =
        complexificationOfRealₗᵢ E (u t x)) ∧
    ∀ t ∈ Icc a b, ∀ x,
      BesselPotentialSpace.toZeroAtInfty (by linarith) (w' t) x =
        complexificationOfRealₗᵢ E (-(fderiv ℝ (u t) x (u t x) + ∇ (p t) x))
  /-- The velocity is divergence-free. -/
  trace_fderiv_eq_zero : ∀ t ∈ Icc a b, ∀ x, LinearMap.trace ℝ E (fderiv ℝ (u t) x) = 0
  /-- The pressure is differentiable in space. -/
  differentiable : ∀ t ∈ Icc a b, Differentiable ℝ (p t)

/-! ### The velocity and the pressure gradient at one time -/

/-- A field `U` represented by `w ∈ Hˢ`, `s > d / 2 + 1`, whose derivative is trace free is `C¹`
and divergence-free. -/
private theorem contDiff_and_isSolenoidalOn (hs : (finrank ℝ E : ℝ) / 2 + 1 < s)
    {w : H^{s}(E, WithLp 2 (Complexification E))} {U : E → E}
    (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w x =
      complexificationOfRealₗᵢ E (U x))
    (hdiv : ∀ x, LinearMap.trace ℝ E (fderiv ℝ U x) = 0) :
    ContDiff ℝ 1 U ∧ IsSolenoidalOn volume ⊤ U := by
  have hU1 : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal (by linarith) (by push_cast; linarith) hw
  exact ⟨hU1, hU1.contDiffOn.isSolenoidalOn_iff.2 fun x _ ↦ hdiv x⟩

/-- **The gradient at one time.** If a divergence-free `C¹` field `U` is represented by
`w ∈ Hˢ`, `s > d / 2 + 1`, then `∇U` is square integrable, by the Beale–Kato–Majda estimate. -/
private theorem memLp_two_fderiv (hs : (finrank ℝ E : ℝ) / 2 + 1 < s)
    {w : H^{s}(E, WithLp 2 (Complexification E))} {U : E → E}
    (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w x =
      complexificationOfRealₗᵢ E (U x))
    (hU1 : ContDiff ℝ 1 U) (hsol : IsSolenoidalOn volume ⊤ U) :
    MemLp (fderiv ℝ U) 2 volume := by
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hU2 : MemLp U 2 volume := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hw
  set Uℓ := hU2.toLp U
  have hUℓ : (Uℓ : E → E) =ᵐ[volume] U := hU2.coeFn_toLp
  have hD : HasWeakFDerivOn volume ⊤ U (fderiv ℝ U) := hU1.contDiffOn.hasWeakFDerivOn_fderiv
  have hdistr : w.toDistr = ((complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp Uℓ :
      Lp (WithLp 2 (Complexification E)) 2 volume) := by
    refine ((BesselPotentialSpace.inclusionLp_eq_iff
      (nonneg_of_finrank_lt_two_mul hs₀)).1 (Lp.ext ?_)).symm
    filter_upwards [coeFn_inclusionLp_ae_eq_complexificationOfReal hs₀ hw, hUℓ,
      ContinuousLinearMap.coeFn_compLp (complexificationOfRealₗᵢ E).toContinuousLinearMap Uℓ]
      with x hx hx' hx''
    simp [hx, hx'', hx']
  obtain ⟨C, -, hC⟩ := exists_lpNorm_weakFDeriv_top_le_mul_posLog hs
  exact (hC hdistr (hsol.congr_ae (ae_restrict_of_ae hUℓ.symm))
    (hD.congr_ae (ae_restrict_of_ae hUℓ.symm))).1

/-- **The transport term at one time.** If divergence-free `C¹` fields `U` and `W` are
represented by `w, w₀ ∈ Hˢ`, `s > d / 2 + 1`, then `(U·∇)W` is square integrable and orthogonal to
`W` in `L²`. -/
private theorem memLp_and_integral_inner_fderiv_apply_eq_zero
    (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) {w w₀ : H^{s}(E, WithLp 2 (Complexification E))}
    {U W : E → E}
    (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w x =
      complexificationOfRealₗᵢ E (U x))
    (hw₀ : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w₀ x =
      complexificationOfRealₗᵢ E (W x))
    (hU1 : ContDiff ℝ 1 U) (hsol : IsSolenoidalOn volume ⊤ U) (hW1 : ContDiff ℝ 1 W)
    (hWsol : IsSolenoidalOn volume ⊤ W) :
    MemLp (fun x ↦ fderiv ℝ W x (U x)) 2 volume ∧ ∫ x, ⟪W x, fderiv ℝ W x (U x)⟫_ℝ = 0 := by
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  -- `U` is bounded, and `W` and its derivative are square integrable.
  have hW2 : MemLp W 2 volume := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hw₀
  set M := ‖BesselPotentialSpace.toZeroAtInfty hs₀ w‖
  have hUM := norm_le_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hw
  have hD2 := memLp_two_fderiv hs hw₀ hW1 hWsol
  refine ⟨hD2.of_le_mul ((hW1.continuous_fderiv one_ne_zero).clm_apply
      hU1.continuous).aestronglyMeasurable <| .of_forall fun x ↦
    ((fderiv ℝ W x).le_opNorm (U x)).trans <| by rw [mul_comm]; gcongr; exact hUM x, ?_⟩
  -- The transport term is orthogonal to `W` because `U` is bounded and divergence-free.
  simpa only [real_inner_comm (fderiv ℝ W _ (U _))] using
    hsol.integral_inner_apply_self_eq_zero_of_memLp_top hW1.contDiffOn.hasWeakFDerivOn_fderiv
      (memLp_top_of_bound hU1.continuous.aestronglyMeasurable M (.of_forall hUM)) hW2 hD2

/-- **The pressure gradient at one time.** If `U` is the real field represented by `w ∈ Hˢ`, it is
divergence-free, and `w' ∈ H^{s-1}` represents `-((U·∇)U + ∇q)` for a differentiable `q`, then
`q` is `C¹` and its gradient is square integrable. -/
private theorem contDiff_and_memLp_gradient (hs : (finrank ℝ E : ℝ) / 2 + 1 < s)
    {w : H^{s}(E, WithLp 2 (Complexification E))}
    {w' : H^{s - 1}(E, WithLp 2 (Complexification E))} {U : E → E} {q : E → ℝ}
    (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w x =
      complexificationOfRealₗᵢ E (U x))
    (hw' : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w' x =
      complexificationOfRealₗᵢ E (-(fderiv ℝ U x (U x) + ∇ q x)))
    (hU1 : ContDiff ℝ 1 U) (hsol : IsSolenoidalOn volume ⊤ U) (hq : Differentiable ℝ q) :
    ContDiff ℝ 1 q ∧ MemLp (∇ q) 2 volume := by
  have hs₁ : (finrank ℝ E : ℝ) < 2 * (s - 1) := by linarith
  obtain ⟨hA2, -⟩ := memLp_and_integral_inner_fderiv_apply_eq_zero hs hw hw hU1 hsol hU1 hsol
  -- `V = -(A + ∇q)` is the real field represented by `w'`, so `∇q = -V - A` is continuous and
  -- square integrable.
  set V : E → E := fun x ↦ complexificationReCLM E (BesselPotentialSpace.toZeroAtInfty hs₁ w' x)
  have hV (x : E) : V x = -(fderiv ℝ U x (U x) + ∇ q x) := by
    simp only [V, hw', complexificationReCLM_complexificationOfRealₗᵢ]
  have hV2 : MemLp V 2 volume :=
    memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₁ fun x ↦ by rw [hV, hw']
  have hVc : Continuous V :=
    (complexificationReCLM E).continuous.comp (BesselPotentialSpace.toZeroAtInfty hs₁ w').continuous
  have hG : ∇ q = fun x ↦ -V x - fderiv ℝ U x (U x) := funext fun x ↦ by rw [hV]; abel
  refine ⟨contDiff_one_iff_fderiv.2 ⟨hq, ?_⟩, hG ▸ hV2.neg.sub hA2⟩
  have hfd : fderiv ℝ q = fun x ↦ toDual ℝ E (∇ q x) := funext fun _ ↦ toDual_gradient.symm
  rw [hfd, hG]
  exact (toDual ℝ E).continuous.comp
    (hVc.neg.sub ((hU1.continuous_fderiv one_ne_zero).clm_apply hU1.continuous))

/-! ### The gradient of a field represented in `Hˢ` -/

section Gradient

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The gradient of a real field represented by an element of `Hˢ`, `s > d / 2 + 1`, is
bounded. -/
theorem memLp_top_fderiv_of_toZeroAtInfty_eq_complexificationOfReal
    (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) {w : H^{s}(E, WithLp 2 (Complexification X))}
    {U : E → X} (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w x =
      complexificationOfRealₗᵢ X (U x)) :
    MemLp (fderiv ℝ U) ∞ volume := by
  obtain ⟨C, -, hC⟩ := exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal (X := X)
    (s := s) (by linarith)
  exact memLp_top_of_bound ((contDiff_of_toZeroAtInfty_eq_complexificationOfReal _ (k := 1)
    (by push_cast; linarith) hw).continuous_fderiv one_ne_zero).aestronglyMeasurable _
    (.of_forall (hC hw))

/-- **The sup norm of the gradient along a continuous `Hˢ` path is continuous.** If `w` is a
path in `Hˢ`, `s > d / 2 + 1`, continuous on `I`, and `w t` represents the real field `U t` for
`t ∈ I`, then `t ↦ ‖∇U(t)‖_∞` is continuous on `I`. -/
theorem continuousOn_lpNorm_fderiv_of_toZeroAtInfty_eq_complexificationOfReal
    (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) {w : ℝ → H^{s}(E, WithLp 2 (Complexification X))}
    {U : ℝ → E → X} {I : Set ℝ} (hw : ContinuousOn w I)
    (hU : ∀ t ∈ I, ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) (w t) x =
      complexificationOfRealₗᵢ X (U t x)) :
    ContinuousOn (fun t ↦ lpNorm (fderiv ℝ (U t)) ∞ volume) I := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal
    (X := X) (s := s) (by linarith)
  have hd (t : ℝ) (ht : t ∈ I) : Differentiable ℝ (U t) :=
    (contDiff_of_toZeroAtInfty_eq_complexificationOfReal _ (k := 1) (by push_cast; linarith)
      (hU t ht)).differentiable one_ne_zero
  -- The gradients at two times differ by at most `C` times the distance of the `Hˢ` paths.
  have hdist {t t' : ℝ} (ht : t ∈ I) (ht' : t' ∈ I) :
      lpNorm (fderiv ℝ (U t) - fderiv ℝ (U t')) ∞ volume ≤ C * ‖w t - w t'‖ := by
    have hrep (x : E) : BesselPotentialSpace.toZeroAtInfty (by linarith) (w t - w t') x =
        complexificationOfRealₗᵢ X ((U t - U t') x) :=
      toZeroAtInfty_sub_eq_complexificationOfReal _ (hU t ht) (hU t' ht') x
    refine (lpNorm_mono_real (memLp_top_const (C * ‖w t - w t'‖)) fun x ↦ ?_).trans ?_
    · rw [Pi.sub_apply, ← fderiv_sub (hd t ht x) (hd t' ht' x)]
      exact hC hrep x
    · simp [lpNorm_const ENNReal.top_ne_zero (NeZero.ne _), abs_of_nonneg hC₀]
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t' ↦ C * ‖w t' - w t‖) (.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun t' ht' ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_sub_le_iff]
    constructor
    · linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := fderiv ℝ (U t'))
        (memLp_top_fderiv_of_toZeroAtInfty_eq_complexificationOfReal hs (hU t ht)) le_top,
        hdist ht' ht]
    · rw [← norm_sub_rev]
      linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := fderiv ℝ (U t))
        (memLp_top_fderiv_of_toZeroAtInfty_eq_complexificationOfReal hs (hU t' ht')) le_top,
        hdist ht ht']
  · simpa using (((hw t ht).sub_const (w t)).norm.const_mul C)

end Gradient

/-! ### The energy identity at one time -/

/-- **The energy identity at one time.** If `u` is the real field represented by `w ∈ Hˢ`, it is
divergence-free, and `w' ∈ H^{s-1}` represents `-((u·∇)u + ∇q)`, then `w` and `w'` are orthogonal
in `L²`. -/
private theorem inner_inclusionLp_eq_zero (hs : (finrank ℝ E : ℝ) / 2 + 1 < s)
    {w : H^{s}(E, WithLp 2 (Complexification E))}
    {w' : H^{s - 1}(E, WithLp 2 (Complexification E))} {U : E → E} {q : E → ℝ}
    (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w x =
      complexificationOfRealₗᵢ E (U x))
    (hw' : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w' x =
      complexificationOfRealₗᵢ E (-(fderiv ℝ U x (U x) + ∇ q x)))
    (hdiv : ∀ x, LinearMap.trace ℝ E (fderiv ℝ U x) = 0) (hq : Differentiable ℝ q) :
    ⟪BesselPotentialSpace.inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E)
        (by linarith)) w,
      BesselPotentialSpace.inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E)
        (by linarith)) w'⟫_ℂ = 0 := by
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hs₁ : (finrank ℝ E : ℝ) < 2 * (s - 1) := by linarith
  obtain ⟨hU1, hsol⟩ := contDiff_and_isSolenoidalOn hs hw hdiv
  have hU2 : MemLp U 2 volume := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hw
  set A : E → E := fun x ↦ fderiv ℝ U x (U x)
  obtain ⟨hA2, hconv⟩ := memLp_and_integral_inner_fderiv_apply_eq_zero hs hw hw hU1 hsol hU1 hsol
  obtain ⟨hq1, hG2⟩ := contDiff_and_memLp_gradient hs hw hw' hU1 hsol hq
  -- The pressure gradient is a square integrable gradient, so it is orthogonal to `U`.
  have hpres : ∫ x, ⟪U x, ∇ q x⟫_ℝ = 0 :=
    hsol.integral_inner_eq_zero_of_hasWeakFDerivOn (p := 2) (q := 2) ENNReal.ofNat_ne_top
      ENNReal.ofNat_ne_top hU2
      (hasWeakFDerivOn_gradient_of_contDiffOn hq1.contDiffOn) hG2
  set V : E → E := fun x ↦ -(A x + ∇ q x)
  have hint : ∫ x, ⟪U x, V x⟫_ℝ = 0 := by
    have hi {f : E → E} (hf : MemLp f 2 volume) : Integrable (fun x ↦ ⟪U x, f x⟫_ℝ) volume :=
      (memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hU2 hf)).congr
        (.of_forall fun x ↦ innerSL_apply_apply (𝕜 := ℝ) (U x) (f x))
    simp_rw [V, inner_neg_right, inner_add_right]
    rw [integral_neg, integral_add (hi hA2) (hi hG2), hconv, hpres, add_zero, neg_zero]
  -- The complex `L²` inner product of `w` and `w'` is the real one of `U` and `V`.
  rw [inner_inclusionLp_eq_integral_inner hs₁
    (coeFn_inclusionLp_ae_eq_complexificationOfReal hs₀ hw) hw']
  exact_mod_cast hint

/-- **The energy identity for a difference at one time.** Let `w₁, w₂ ∈ Hˢ`, `s > d / 2 + 1`,
represent divergence-free real fields `U₁, U₂`, and let `w₁', w₂' ∈ H^{s-1}` represent
`-((Uᵢ·∇)Uᵢ + ∇qᵢ)` for differentiable `qᵢ`. Then, with `W = U₁ - U₂`, the `L²` inner product of
`w₁ - w₂` and `w₁' - w₂'` is `-∫ ⟪W, (W·∇)U₂⟫`. -/
theorem inner_inclusionLp_sub_eq_neg_integral_inner (hs : (finrank ℝ E : ℝ) / 2 + 1 < s)
    {w₁ w₂ : H^{s}(E, WithLp 2 (Complexification E))}
    {w₁' w₂' : H^{s - 1}(E, WithLp 2 (Complexification E))} {U₁ U₂ : E → E} {q₁ q₂ : E → ℝ}
    (hw₁ : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w₁ x =
      complexificationOfRealₗᵢ E (U₁ x))
    (hw₂ : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w₂ x =
      complexificationOfRealₗᵢ E (U₂ x))
    (hw₁' : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w₁' x =
      complexificationOfRealₗᵢ E (-(fderiv ℝ U₁ x (U₁ x) + ∇ q₁ x)))
    (hw₂' : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w₂' x =
      complexificationOfRealₗᵢ E (-(fderiv ℝ U₂ x (U₂ x) + ∇ q₂ x)))
    (hdiv₁ : ∀ x, LinearMap.trace ℝ E (fderiv ℝ U₁ x) = 0)
    (hdiv₂ : ∀ x, LinearMap.trace ℝ E (fderiv ℝ U₂ x) = 0)
    (hq₁ : Differentiable ℝ q₁) (hq₂ : Differentiable ℝ q₂) :
    ⟪BesselPotentialSpace.inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E)
        (by linarith)) (w₁ - w₂),
      BesselPotentialSpace.inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E)
        (by linarith)) (w₁' - w₂')⟫_ℂ =
      ((-∫ x, ⟪U₁ x - U₂ x, fderiv ℝ U₂ x (U₁ x - U₂ x)⟫_ℝ : ℝ) : ℂ) := by
  -- `(U₁·∇)U₁ - (U₂·∇)U₂ = (U₁·∇)W + (W·∇)U₂`; `⟪W, (U₁·∇)W⟫` integrates to zero as `U₁` is
  -- bounded and divergence-free, and so does `⟪W, ∇(q₁ - q₂)⟫` as `W` is divergence-free.
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hs₁ : (finrank ℝ E : ℝ) < 2 * (s - 1) := by linarith
  obtain ⟨hU₁, hsol₁⟩ := contDiff_and_isSolenoidalOn hs hw₁ hdiv₁
  obtain ⟨hU₂, hsol₂⟩ := contDiff_and_isSolenoidalOn hs hw₂ hdiv₂
  set W : E → E := U₁ - U₂
  have hDW (x : E) : fderiv ℝ W x = fderiv ℝ U₁ x - fderiv ℝ U₂ x :=
    fderiv_sub (hU₁.differentiable one_ne_zero x) (hU₂.differentiable one_ne_zero x)
  have hwW (x : E) : BesselPotentialSpace.toZeroAtInfty hs₀ (w₁ - w₂) x =
      complexificationOfRealₗᵢ E (W x) :=
    toZeroAtInfty_sub_eq_complexificationOfReal hs₀ hw₁ hw₂ x
  have hW2 : MemLp W 2 volume := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hwW
  have hW1 : ContDiff ℝ 1 W := hU₁.sub hU₂
  have hsolW : IsSolenoidalOn volume ⊤ W := hW1.contDiffOn.isSolenoidalOn_iff.2
    fun x _ ↦ by rw [hDW, ContinuousLinearMap.toLinearMap_sub, map_sub, hdiv₁, hdiv₂, sub_zero]
  obtain ⟨hB₁, htrans⟩ :=
    memLp_and_integral_inner_fderiv_apply_eq_zero hs hw₁ hwW hU₁ hsol₁ hW1 hsolW
  have hi {f : E → E} (hf : MemLp f 2 volume) : Integrable (fun x ↦ ⟪W x, f x⟫_ℝ) volume :=
    (memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hW2 hf)).congr
      (.of_forall fun x ↦ innerSL_apply_apply (𝕜 := ℝ) (W x) (f x))
  obtain ⟨hq₁1, hG₁⟩ := contDiff_and_memLp_gradient hs hw₁ hw₁' hU₁ hsol₁ hq₁
  obtain ⟨hq₂1, hG₂⟩ := contDiff_and_memLp_gradient hs hw₂ hw₂' hU₂ hsol₂ hq₂
  -- Square integrable gradients are orthogonal to the divergence-free field `W`.
  have hp {q : E → ℝ} (hq1 : ContDiff ℝ 1 q) (hG : MemLp (∇ q) 2 volume) :
      ∫ x, ⟪W x, ∇ q x⟫_ℝ = 0 :=
    hsolW.integral_inner_eq_zero_of_hasWeakFDerivOn (p := 2) (q := 2) ENNReal.ofNat_ne_top
      ENNReal.ofNat_ne_top hW2 (hasWeakFDerivOn_gradient_of_contDiffOn hq1.contDiffOn) hG
  have hpres : ∫ x, ⟪W x, ∇ q₁ x - ∇ q₂ x⟫_ℝ = 0 := by
    simp_rw [inner_sub_right]
    rw [integral_sub (hi hG₁) (hi hG₂), hp hq₁1 hG₁, hp hq₂1 hG₂, sub_zero]
  -- Assemble the three terms. The last one is integrable as the difference of integrable ones.
  set Φ : E → E := fun x ↦ -(fderiv ℝ U₁ x (U₁ x) + ∇ q₁ x) - -(fderiv ℝ U₂ x (U₂ x) + ∇ q₂ x)
  have hwΦ (x : E) : BesselPotentialSpace.toZeroAtInfty hs₁ (w₁' - w₂') x =
      complexificationOfRealₗᵢ E (Φ x) :=
    toZeroAtInfty_sub_eq_complexificationOfReal hs₁ hw₁' hw₂' x
  have hΦ (x : E) : ⟪W x, Φ x⟫_ℝ = -⟪W x, ∇ q₁ x - ∇ q₂ x⟫_ℝ - ⟪W x, fderiv ℝ W x (U₁ x)⟫_ℝ -
      ⟪W x, fderiv ℝ U₂ x (W x)⟫_ℝ := by
    rw [← inner_neg_right, ← inner_sub_right, ← inner_sub_right]
    congr 1
    simp only [Φ, hDW, W, Pi.sub_apply, sub_apply, map_sub]
    abel
  have hf₂ : Integrable (fun x ↦ -⟪W x, ∇ q₁ x - ∇ q₂ x⟫_ℝ) volume := (hi (hG₁.sub hG₂)).neg
  have hf₁ : Integrable (fun x ↦ -⟪W x, ∇ q₁ x - ∇ q₂ x⟫_ℝ - ⟪W x, fderiv ℝ W x (U₁ x)⟫_ℝ)
      volume := hf₂.sub (hi hB₁)
  have hf₃ : Integrable (fun x ↦ ⟪W x, fderiv ℝ U₂ x (W x)⟫_ℝ) volume :=
    (hf₁.sub (hi (memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₁ hwΦ))).congr
      (.of_forall fun x ↦ by simp only [Pi.sub_apply, hΦ]; ring)
  rw [inner_inclusionLp_eq_integral_inner hs₁
      (coeFn_inclusionLp_ae_eq_complexificationOfReal hs₀ hwW) hwΦ,
    integral_congr_ae (.of_forall hΦ), integral_sub hf₁ hf₃, integral_sub hf₂ (hi hB₁),
    integral_neg, hpres, htrans]
  simp only [neg_zero, sub_zero, zero_sub, W, Pi.sub_apply]

/-! ### The pressure at one time -/

/-- **The pressure of the convective term at one time.** If a divergence-free field `U` is
represented by `w ∈ Hˢ`, `s > d / 2 + 1`, then `Π(U ⊗ U)` has the weak gradient
`ℙ((U·∇)U) - (U·∇)U`. This is `ℙ div F = div F + ∇(ΠF)` for `F = U ⊗ U`, whose divergence in its
second index is `(U·∇)U + U div U = (U·∇)U`. -/
private theorem hasWeakFDerivOn_pressureOperator_rankOne (hs : (finrank ℝ E : ℝ) / 2 + 1 < s)
    {w : H^{s}(E, WithLp 2 (Complexification E))} {U : E → E}
    (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w x =
      complexificationOfRealₗᵢ E (U x))
    (hdiv : ∀ x, LinearMap.trace ℝ E (fderiv ℝ U x) = 0)
    (hF : MemLp (fun x ↦ rankOne ℝ (U x) (U x)) 2 volume)
    (hA2 : MemLp (fun x ↦ fderiv ℝ U x (U x)) 2 volume) :
    HasWeakFDerivOn volume ⊤
      (pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top (hF.toLp _)) fun x ↦
        innerSL ℝ ((lerayProjectionLp ENNReal.one_lt_two ENNReal.ofNat_ne_top (hA2.toLp _) -
          hA2.toLp _) x) := by
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  obtain ⟨hU1, hsol⟩ := contDiff_and_isSolenoidalOn hs hw hdiv
  have hD2 := memLp_two_fderiv hs hw hU1 hsol
  set M := ‖BesselPotentialSpace.toZeroAtInfty hs₀ w‖
  have hUM := norm_le_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hw
  set b := stdOrthonormalBasis ℝ E
  have hU (x : E) : DifferentiableAt ℝ U x := hU1.differentiable one_ne_zero x
  -- The derivatives of `U ⊗ U` along the basis are square integrable, as `U` is bounded.
  have hF1 : ContDiff ℝ 1 fun x ↦ rankOne ℝ (U x) (U x) :=
    (rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).isBoundedBilinearMap.contDiff.comp
      (hU1.prodMk hU1)
  have hFk (k : Fin (finrank ℝ E)) :
      MemLp (fun x ↦ fderiv ℝ (fun y ↦ rankOne ℝ (U y) (U y)) x (b k)) 2 volume := by
    refine hD2.of_le_mul (c := 2 * M)
      ((hF1.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    have hb : ‖fderiv ℝ U x (b k)‖ ≤ ‖fderiv ℝ U x‖ := by
      simpa [b.norm_eq_one k] using (fderiv ℝ U x).le_opNorm (b k)
    rw [(hU x).fderiv_rankOne_apply (hU x)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_rankOne, norm_rankOne]
    nlinarith [hUM x, norm_nonneg (U x), norm_nonneg (fderiv ℝ U x (b k))]
  refine hasWeakFDerivOn_pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top b
    (F' := fun k ↦ (hFk k).toLp _)
    (fun k ↦ (((hF1.contDiffOn.hasWeakFDerivOn_fderiv : HasWeakFDerivOn volume ⊤ _ _)
      |>.hasWeakLineDerivOn (b k)).congr_ae (ae_restrict_of_ae hF.coeFn_toLp.symm)).congr_ae_deriv
        (ae_restrict_of_ae (hFk k).coeFn_toLp.symm)) ?_
  filter_upwards [hA2.coeFn_toLp, ae_all_iff.2 fun k ↦ (hFk k).coeFn_toLp] with x h₁ h₂
  simp only [h₁, h₂, (hU x).sum_fderiv_rankOne_self_apply b, hdiv x, zero_smul, add_zero]

/-- **The pressure gradient at one time, from the Leray projection.** In the setting of
`inner_inclusionLp_eq_zero`, if moreover `-((U·∇)U + ∇q)` is divergence-free, then
`ℙ((U·∇)U) - (U·∇)U = ∇q`. -/
private theorem lerayProjection_sub_ae_eq_gradient (hs : (finrank ℝ E : ℝ) / 2 + 1 < s)
    {w : H^{s}(E, WithLp 2 (Complexification E))}
    {w' : H^{s - 1}(E, WithLp 2 (Complexification E))} {U : E → E} {q : E → ℝ}
    (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w x =
      complexificationOfRealₗᵢ E (U x))
    (hw' : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w' x =
      complexificationOfRealₗᵢ E (-(fderiv ℝ U x (U x) + ∇ q x)))
    (hU1 : ContDiff ℝ 1 U) (hsol : IsSolenoidalOn volume ⊤ U) (hq : Differentiable ℝ q)
    (hsol' : IsSolenoidalOn volume ⊤ fun x ↦ -(fderiv ℝ U x (U x) + ∇ q x))
    (hA2 : MemLp (fun x ↦ fderiv ℝ U x (U x)) 2 volume) :
    ⇑(lerayProjectionLp ENNReal.one_lt_two ENNReal.ofNat_ne_top (hA2.toLp _) - hA2.toLp _)
      =ᵐ[volume] ∇ q := by
  obtain ⟨hq1, hG2⟩ := contDiff_and_memLp_gradient hs hw hw' hU1 hsol hq
  have hW2 : MemLp (fun x ↦ -(fderiv ℝ U x (U x) + ∇ q x)) 2 volume := (hA2.add hG2).neg
  -- `(U·∇)U = -W - ∇q`, where `W` is solenoidal and `∇q` is a gradient.
  have hsplit : hA2.toLp _ = -hW2.toLp _ - hG2.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [hA2.coeFn_toLp, hW2.coeFn_toLp, hG2.coeFn_toLp,
      Lp.coeFn_sub (-hW2.toLp _) (hG2.toLp _), Lp.coeFn_neg (hW2.toLp _)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, Pi.sub_apply, h₅, Pi.neg_apply, h₂, h₃]
    abel
  have hW : lerayProjection volume (hW2.toLp _) = hW2.toLp _ :=
    lerayProjection_eq_self_iff.2 <| mem_solenoidalLp_iff.2 <|
      hsol'.congr_ae (ae_restrict_of_ae hW2.coeFn_toLp.symm)
  have hG : lerayProjection volume (hG2.toLp _) = 0 := by
    rw [← lerayProjectionLp_two]
    refine HasWeakFDerivOn.lerayProjectionLp_eq_zero _ _ <|
      (hasWeakFDerivOn_gradient_of_contDiffOn hq1.contDiffOn).congr_ae_deriv <|
        ae_restrict_of_ae (hG2.coeFn_toLp.mono fun x hx ↦ by simp only [hx])
  rw [lerayProjectionLp_two, hsplit, map_sub, map_neg, hW, hG, sub_zero, sub_sub_cancel]
  exact hG2.coeFn_toLp

/-- **The pressure at one time.** In the setting of `inner_inclusionLp_eq_zero`, if moreover
`-((U·∇)U + ∇q)` is divergence-free, then `q` is `Π(U ⊗ U)` up to an additive constant. -/
private theorem exists_ae_eq_pressureOperator_add_of_isSolenoidalOn
    (hs : (finrank ℝ E : ℝ) / 2 + 1 < s)
    {w : H^{s}(E, WithLp 2 (Complexification E))}
    {w' : H^{s - 1}(E, WithLp 2 (Complexification E))} {U : E → E} {q : E → ℝ}
    (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w x =
      complexificationOfRealₗᵢ E (U x))
    (hw' : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w' x =
      complexificationOfRealₗᵢ E (-(fderiv ℝ U x (U x) + ∇ q x)))
    (hdiv : ∀ x, LinearMap.trace ℝ E (fderiv ℝ U x) = 0) (hq : Differentiable ℝ q)
    (hsol' : IsSolenoidalOn volume ⊤ fun x ↦ -(fderiv ℝ U x (U x) + ∇ q x))
    (hF : MemLp (fun x ↦ rankOne ℝ (U x) (U x)) 2 volume) :
    ∃ c : ℝ, ∀ᵐ x, q x =
      pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top (hF.toLp _) x + c := by
  obtain ⟨hU1, hsol⟩ := contDiff_and_isSolenoidalOn hs hw hdiv
  obtain ⟨hA2, -⟩ := memLp_and_integral_inner_fderiv_apply_eq_zero hs hw hw hU1 hsol hU1 hsol
  obtain ⟨hq1, -⟩ := contDiff_and_memLp_gradient hs hw hw' hU1 hsol hq
  -- `Π(U ⊗ U)` and `q` have the same weak gradient `∇q`, so their difference is constant.
  have hpres := (hasWeakFDerivOn_pressureOperator_rankOne hs hw hdiv hF hA2).congr_ae_deriv
    (W := fun x ↦ innerSL ℝ (∇ q x)) (ae_restrict_of_ae
      ((lerayProjection_sub_ae_eq_gradient hs hw hw' hU1 hsol hq hsol' hA2).mono fun x hx ↦ by
        simp only [hx]))
  have h0 := ((hasWeakFDerivOn_gradient_of_contDiffOn hq1.contDiffOn).sub hpres).congr_ae_deriv
    (W := 0) (.of_forall fun x ↦ by simp)
  obtain ⟨c, hc⟩ := h0.exists_ae_eq_const (by simpa using isPreconnected_univ)
  rw [Opens.coe_top, Measure.restrict_univ] at hc
  exact ⟨c, hc.mono fun x hx ↦ by rw [Pi.sub_apply] at hx; linarith⟩

/-- **The pressure Poisson equation at one time.** In the setting of `inner_inclusionLp_eq_zero`,
if moreover `-((U·∇)U + ∇q)` is divergence-free, then `-Δq = tr ((∇U)²)` in distributions. -/
private theorem integral_laplacian_mul_eq_of_isSolenoidalOn (hs : (finrank ℝ E : ℝ) / 2 + 1 < s)
    {w : H^{s}(E, WithLp 2 (Complexification E))}
    {w' : H^{s - 1}(E, WithLp 2 (Complexification E))} {U : E → E} {q : E → ℝ}
    (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w x =
      complexificationOfRealₗᵢ E (U x))
    (hw' : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w' x =
      complexificationOfRealₗᵢ E (-(fderiv ℝ U x (U x) + ∇ q x)))
    (hdiv : ∀ x, LinearMap.trace ℝ E (fderiv ℝ U x) = 0) (hq : Differentiable ℝ q)
    (hsol' : IsSolenoidalOn volume ⊤ fun x ↦ -(fderiv ℝ U x (U x) + ∇ q x))
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * q x =
      -∫ x, (φ : E → ℝ) x * LinearMap.trace ℝ E (fderiv ℝ U x * fderiv ℝ U x : E →L[ℝ] E) := by
  obtain ⟨hU1, hsol⟩ := contDiff_and_isSolenoidalOn hs hw hdiv
  obtain ⟨hA2, -⟩ := memLp_and_integral_inner_fderiv_apply_eq_zero hs hw hw hU1 hsol hU1 hsol
  obtain ⟨hq1, hG2⟩ := contDiff_and_memLp_gradient hs hw hw' hU1 hsol hq
  have hW2 : MemLp (fun x ↦ -(fderiv ℝ U x (U x) + ∇ q x)) 2 volume := (hA2.add hG2).neg
  -- `Δq = -div ∇q = div W + div ((U·∇)U)`, and `W` is solenoidal.
  have hW : ∫ x, ⟪∇ (φ : E → ℝ) x, -(fderiv ℝ U x (U x) + ∇ q x)⟫_ℝ = 0 := by
    simpa only [real_inner_comm] using (isSolenoidalOn_iff.1 hsol').2 φ
  have hint (g : E → E) (hg : MemLp g 2 volume) :
      Integrable (fun x ↦ ⟪∇ (φ : E → ℝ) x, g x⟫_ℝ) volume := by
    simpa using TestFunction.integrable_inner
      ((hg.locallyIntegrable one_le_two).locallyIntegrableOn _) (TestFunction.gradientCLM φ)
  have hq' := (hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) hq1.contDiffOn
    (Ω := ⊤)).integral_laplacian_smul_eq_neg_integral_inner φ
  have hsplit : ∫ x, ⟪∇ (φ : E → ℝ) x, ∇ q x⟫_ℝ =
      -((∫ x, ⟪∇ (φ : E → ℝ) x, -(fderiv ℝ U x (U x) + ∇ q x)⟫_ℝ) +
        ∫ x, ⟪∇ (φ : E → ℝ) x, fderiv ℝ U x (U x)⟫_ℝ) := by
    rw [← integral_add (hint _ hW2) (hint _ hA2), ← integral_neg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [inner_neg_right, inner_add_right]
    ring
  simp only [smul_eq_mul] at hq'
  rw [hq', hsplit, hW, hU1.integral_inner_gradient_fderiv_apply_eq_neg_integral_mul_trace hdiv φ]
  ring

namespace IsEulerHsSolution

variable {hs : (finrank ℝ E : ℝ) / 2 + 1 < s} {a b : ℝ} {u : ℝ → E → E} {p : ℝ → E → ℝ}

/-- An `Hˢ` solution on `[a, b]` restricts to an `Hˢ` solution on every subinterval. -/
theorem mono (h : IsEulerHsSolution hs a b u p) {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    IsEulerHsSolution hs a' b' u p := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  obtain ⟨w, w', hw, hw', hd, hu, heq⟩ := h.exists_hasDerivWithinAt
  exact ⟨⟨w, w', hw.mono hsub, hw'.mono hsub, fun t ht ↦ (hd t (hsub ht)).mono hsub,
      fun t ht ↦ hu t (hsub ht), fun t ht ↦ heq t (hsub ht)⟩,
    fun t ht ↦ h.trace_fderiv_eq_zero t (hsub ht), fun t ht ↦ h.differentiable t (hsub ht)⟩

/-- **`Hˢ` solutions are smooth in space**: at every time, the velocity is `Cᵏ` for
`k < s - d / 2`, in particular `C¹`. -/
theorem contDiff (h : IsEulerHsSolution hs a b u p) {k : ℕ} (hk : finrank ℝ E + 2 * k < 2 * s)
    {t : ℝ} (ht : t ∈ Icc a b) : ContDiff ℝ k (u t) := by
  obtain ⟨w, -, -, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  exact contDiff_of_toZeroAtInfty_eq_complexificationOfReal _ hk (hu t ht)

/-- The velocity of an `Hˢ` solution is differentiable in space at every time. -/
theorem differentiable_velocity (h : IsEulerHsSolution hs a b u p) :
    ∀ t ∈ Icc a b, Differentiable ℝ (u t) := fun _ ht ↦
  (h.contDiff (k := 1) (by push_cast; linarith) ht).differentiable one_ne_zero

/-- **The momentum equation holds pointwise**: `∂ₜu + (u·∇)u + ∇p = 0` at every point of
`[a, b] × E`, with the time derivative taken within `[a, b]`. -/
theorem hasDerivWithinAt (h : IsEulerHsSolution hs a b u p) {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    HasDerivWithinAt (u · x) (-(fderiv ℝ (u t) x (u t x) + ∇ (p t) x)) (Icc a b) t := by
  obtain ⟨w, w', -, -, hd, hu, heq⟩ := h.exists_hasDerivWithinAt
  have hs₁ : (finrank ℝ E : ℝ) < 2 * (s - 1) := by linarith
  -- Evaluate the real part of the continuous representative at `x`.
  let L : H^{s - 1}(E, WithLp 2 (Complexification E)) →L[ℝ] E :=
    complexificationReCLM E ∘L ((ZeroAtInftyContinuousMap.evalCLM ℂ x ∘L
      BesselPotentialSpace.toZeroAtInfty hs₁).restrictScalars ℝ)
  have hL (τ : ℝ) (hτ : τ ∈ Icc a b) :
      L (BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) (w τ)) = u τ x := by
    simp [L, BesselPotentialSpace.toZeroAtInfty_inclusion (hs := by linarith), hu τ hτ]
  have hL' : L (w' t) = -(fderiv ℝ (u t) x (u t x) + ∇ (p t) x) := by
    simp [L, heq t ht]
  rw [← hL']
  exact (L.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)).congr_of_mem
    (fun τ hτ ↦ (hL τ hτ).symm) ht

/-- The velocity of an `Hˢ` solution is continuous in time at every point. -/
theorem continuousOn_velocity (h : IsEulerHsSolution hs a b u p) (x : E) :
    ContinuousOn (u · x) (Icc a b) :=
  HasDerivWithinAt.continuousOn fun _ ht ↦ h.hasDerivWithinAt ht x

/-- The velocity of an `Hˢ` solution is square integrable at every time. -/
theorem memLp_two (h : IsEulerHsSolution hs a b u p) {t : ℝ} (ht : t ∈ Icc a b) :
    MemLp (u t) 2 volume := by
  obtain ⟨w, -, -, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  exact memLp_two_of_toZeroAtInfty_eq_complexificationOfReal (by linarith)
    (hu t ht)

/-- **Conservation of energy.** The `L²` norm of the velocity of an `Hˢ` solution of the Euler
equations is constant in time: `‖u t‖₂ = ‖u a‖₂` for `t ∈ [a, b]`. -/
theorem eLpNorm_eq (h : IsEulerHsSolution hs a b u p) {t : ℝ} (ht : t ∈ Icc a b) :
    eLpNorm (u t) 2 volume = eLpNorm (u a) 2 volume := by
  obtain ⟨w, w', -, -, hd, hu, heq⟩ := h.exists_hasDerivWithinAt
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have h₀ : (0 : ℝ) ≤ s - 1 := by linarith
  -- The path `g t = w t` in `L²` has derivative `w' t`.
  set g : ℝ → Lp (WithLp 2 (Complexification E)) 2 volume :=
    fun τ ↦ BesselPotentialSpace.inclusionLp (h₀.trans (sub_le_self s zero_le_one)) (w τ)
  have hg (τ : ℝ) (hτ : τ ∈ Icc a b) :
      HasDerivWithinAt g (BesselPotentialSpace.inclusionLp h₀ (w' τ)) (Icc a b) τ := by
    have := ((BesselPotentialSpace.inclusionLp (E := E) (G := WithLp 2 (Complexification E))
      (p := 2) h₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hd τ hτ)
    simpa [Function.comp_def, BesselPotentialSpace.inclusionLp_inclusion] using this
  -- Its squared norm has derivative `2 Re ⟪w, w'⟫ = 0`.
  have hφ (τ : ℝ) (hτ : τ ∈ Icc a b) :
      HasDerivWithinAt (fun τ ↦ ⟪g τ, g τ⟫_ℂ) 0 (Icc a b) τ := by
    have h0 : ⟪g τ, BesselPotentialSpace.inclusionLp h₀ (w' τ)⟫_ℂ = 0 :=
      inner_inclusionLp_eq_zero hs (hu τ hτ) (heq τ hτ) (h.trace_fderiv_eq_zero τ hτ)
        (h.differentiable τ hτ)
    simpa [h0, inner_eq_zero_symm.1 h0] using (hg τ hτ).inner ℂ (hg τ hτ)
  have hconst := constant_of_has_deriv_right_zero (fun τ hτ ↦ (hφ τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hφ τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hτ)) t ht
  have hnorm : ‖g t‖ = ‖g a‖ := by
    have := congrArg Complex.re hconst
    simp only [inner_self_eq_norm_sq_to_K] at this
    norm_cast at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  -- The `L²` norm of `g τ` is that of `u τ`.
  have heLp (τ : ℝ) (hτ : τ ∈ Icc a b) : eLpNorm (u τ) 2 volume = ‖g τ‖ₑ :=
    eLpNorm_eq_enorm_inclusionLp_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (hu τ hτ)
  rw [heLp t ht, heLp a (left_mem_Icc.2 (ht.1.trans ht.2)), ← ofReal_norm, ← ofReal_norm, hnorm]

/-! ### The pressure -/

/-- **The time derivative is divergence-free.** If `a < b`, then at every time `t ∈ [a, b]` the
field `∂ₜu = -((u·∇)u + ∇p)` is solenoidal (`TauCeti.IsEulerHsSolution.hasDerivWithinAt`). -/
theorem isSolenoidalOn_neg_fderiv_apply_add_gradient (h : IsEulerHsSolution hs a b u p)
    (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b) :
    IsSolenoidalOn volume ⊤ fun x ↦ -(fderiv ℝ (u t) x (u t x) + ∇ (p t) x) := by
  obtain ⟨w, w', -, -, hd, hu, heq⟩ := h.exists_hasDerivWithinAt
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hs₁ : (finrank ℝ E : ℝ) < 2 * (s - 1) := by linarith
  have h₀ : (0 : ℝ) ≤ s - 1 := by linarith
  refine isSolenoidalOn_iff.2 ⟨((memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₁
    (heq t ht)).locallyIntegrable one_le_two).locallyIntegrableOn _, fun φ ↦ ?_⟩
  -- The path `g τ = w τ` in `L²` has derivative `w' t`.
  set g : ℝ → Lp (WithLp 2 (Complexification E)) 2 volume :=
    fun τ ↦ BesselPotentialSpace.inclusionLp (h₀.trans (sub_le_self s zero_le_one)) (w τ)
  have hg : HasDerivWithinAt g (BesselPotentialSpace.inclusionLp h₀ (w' t)) (Icc a b) t := by
    have := ((BesselPotentialSpace.inclusionLp (E := E) (G := WithLp 2 (Complexification E))
      (p := 2) h₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
    simpa [Function.comp_def, BesselPotentialSpace.inclusionLp_inclusion] using this
  -- Pairing with the test gradient `∇φ` vanishes along the path.
  have hΦ : MemLp (fun x ↦ complexificationOfRealₗᵢ E (∇ (φ : E → ℝ) x)) 2 volume := by
    have hc := (complexificationOfRealₗᵢ E).continuous.comp (TestFunction.gradientCLM φ).continuous
    have hK := (TestFunction.gradientCLM φ).hasCompactSupport.comp_left
      (g := complexificationOfRealₗᵢ E) (map_zero _)
    rw [TestFunction.gradientCLM_apply] at hc hK
    exact hc.memLp_of_hasCompactSupport hK
  have hzero (τ : ℝ) (hτ : τ ∈ Icc a b) : ⟪hΦ.toLp _, g τ⟫_ℂ = 0 := by
    obtain ⟨-, hsol⟩ := contDiff_and_isSolenoidalOn hs (hu τ hτ) (h.trace_fderiv_eq_zero τ hτ)
    rw [inner_inclusionLp_eq_integral_inner hs₀ hΦ.coeFn_toLp (hu τ hτ)]
    simp only [real_inner_comm _ (∇ (φ : E → ℝ) _), (isSolenoidalOn_iff.1 hsol).2 φ,
      Complex.ofReal_zero]
  have hderiv := (uniqueDiffOn_Icc hab t ht).eq_deriv _ ((hasDerivWithinAt_const t _ _).inner ℂ hg)
    ((hasDerivWithinAt_const t (Icc a b) (0 : ℂ)).congr_of_mem (fun τ hτ ↦ hzero τ hτ) ht)
  simp only [inner_zero_left, add_zero] at hderiv
  rw [inner_inclusionLp_eq_integral_inner hs₁ hΦ.coeFn_toLp (heq t ht)] at hderiv
  simpa only [real_inner_comm _ (∇ (φ : E → ℝ) _)] using Complex.ofReal_eq_zero.1 hderiv

/-- The tensor `u ⊗ u` of the velocity of an `Hˢ` solution is square integrable at every time. -/
theorem memLp_two_rankOne (h : IsEulerHsSolution hs a b u p) {t : ℝ} (ht : t ∈ Icc a b) :
    MemLp (fun x ↦ rankOne ℝ (u t x) (u t x)) 2 volume := by
  obtain ⟨w, -, -, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hc : Continuous (u t) := (h.contDiff (k := 1) (by push_cast; linarith) ht).continuous
  refine (h.memLp_two ht).of_le_mul (c := ‖BesselPotentialSpace.toZeroAtInfty hs₀ (w t)‖)
    (((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).continuous.comp hc).clm_apply
      hc).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [norm_rankOne]
  gcongr
  exact norm_le_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (hu t ht) x

/-- **The pressure of an `Hˢ` solution is `Π(u ⊗ u)`, up to a constant.** If `a < b`, then at
every time `t ∈ [a, b]` the pressure `p t` agrees almost everywhere with `Π(u ⊗ u) + c` for a
constant `c`, where `Π = ∑ⱼₖ RⱼRₖ` is the pressure operator on any `L^q`, `1 < q < ∞`, that
contains `u ⊗ u`. The hypothesis `a < b` is needed: on a single instant the time derivative is
not determined by `u`. -/
theorem exists_ae_eq_pressureOperator_add (h : IsEulerHsSolution hs a b u p) (hab : a < b)
    {t : ℝ} (ht : t ∈ Icc a b) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq₁ : 1 < q) (hq : q ≠ ∞)
    {F : Lp (E →L[ℝ] E) q volume} (hF : F =ᵐ[volume] fun x ↦ rankOne ℝ (u t x) (u t x)) :
    ∃ c : ℝ, ∀ᵐ x, p t x = pressureOperator hq₁ hq F x + c := by
  obtain ⟨w, w', -, -, -, hu, heq⟩ := h.exists_hasDerivWithinAt
  have h2 := h.memLp_two_rankOne ht
  obtain ⟨c, hc⟩ := exists_ae_eq_pressureOperator_add_of_isSolenoidalOn hs (hu t ht) (heq t ht)
    (h.trace_fderiv_eq_zero t ht) (h.differentiable t ht)
    (h.isSolenoidalOn_neg_fderiv_apply_add_gradient hab ht) h2
  refine ⟨c, ?_⟩
  filter_upwards [hc, pressureOperator_ae_eq ENNReal.one_lt_two ENNReal.ofNat_ne_top hq₁ hq
    (h2.coeFn_toLp.trans hF.symm)] with x h₁ h₂
  rw [h₁, h₂]

/-- **The pressure of an `Hˢ` solution may be chosen as `Π(u ⊗ u)`.** If `a < b`, subtracting a
constant from the pressure at each time gives a pressure `p'` for which `(u, p')` is again an
`Hˢ` solution and `p' t = Π(u t ⊗ u t)` almost everywhere at every time `t ∈ [a, b]`, with the
pressure operator `Π` on any `L^q`, `1 < q < ∞`, that contains `u ⊗ u`. -/
theorem exists_isEulerHsSolution_ae_eq_pressureOperator (h : IsEulerHsSolution hs a b u p)
    (hab : a < b) :
    ∃ p' : ℝ → E → ℝ, IsEulerHsSolution hs a b u p' ∧
      (∀ t ∈ Icc a b, ∃ c : ℝ, ∀ x, p' t x = p t x - c) ∧
      ∀ t ∈ Icc a b, ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq₁ : 1 < q) (hq : q ≠ ∞)
        (F : Lp (E →L[ℝ] E) q volume), F =ᵐ[volume] (fun x ↦ rankOne ℝ (u t x) (u t x)) →
          p' t =ᵐ[volume] pressureOperator hq₁ hq F := by
  have hc (t : ℝ) (ht : t ∈ Icc a b) := h.exists_ae_eq_pressureOperator_add hab ht
    ENNReal.one_lt_two ENNReal.ofNat_ne_top (h.memLp_two_rankOne ht).coeFn_toLp
  choose! c hc using hc
  have hgrad (t : ℝ) (x : E) : ∇ (fun y ↦ p t y - c t) x = ∇ (p t) x := by
    simp [gradient, fderiv_sub_const]
  obtain ⟨hd, hdiv, hp⟩ := h
  refine ⟨fun t x ↦ p t x - c t, ⟨by simpa only [hgrad] using hd, hdiv,
    fun t ht ↦ (hp t ht).sub_const _⟩, fun t _ ↦ ⟨c t, fun _ ↦ rfl⟩,
    fun t ht q _ hq₁ hq F hF ↦ ?_⟩
  filter_upwards [hc t ht, pressureOperator_ae_eq ENNReal.one_lt_two ENNReal.ofNat_ne_top hq₁ hq
    ((MemLp.coeFn_toLp _).trans hF.symm)] with x h₁ h₂
  rw [← h₂, h₁, add_sub_cancel_right]

/-- **The pressure Poisson equation for `Hˢ` solutions.** If `a < b`, then at every time
`t ∈ [a, b]` the pressure solves `-Δp = tr ((∇u)²)` in distributions:
`∫ Δφ p = -∫ φ tr ((∇u)²)` for every test function `φ`. The velocity is only `C¹` in space, so this
is the weak form of `TauCeti.neg_laplacian_eq_trace_fderiv_mul_fderiv`. -/
theorem integral_laplacian_mul_eq_neg_integral_mul_trace (h : IsEulerHsSolution hs a b u p)
    (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * p t x =
      -∫ x, (φ : E → ℝ) x *
        LinearMap.trace ℝ E (fderiv ℝ (u t) x * fderiv ℝ (u t) x : E →L[ℝ] E) := by
  obtain ⟨w, w', -, -, -, hu, heq⟩ := h.exists_hasDerivWithinAt
  exact integral_laplacian_mul_eq_of_isSolenoidalOn hs (hu t ht) (heq t ht)
    (h.trace_fderiv_eq_zero t ht) (h.differentiable t ht)
    (h.isSolenoidalOn_neg_fderiv_apply_add_gradient hab ht) φ

/-! ### Stability and uniqueness -/

/-- The gradient of the velocity of an `Hˢ` solution is bounded at every time. -/
theorem memLp_top_fderiv (h : IsEulerHsSolution hs a b u p) {t : ℝ} (ht : t ∈ Icc a b) :
    MemLp (fderiv ℝ (u t)) ∞ volume := by
  obtain ⟨w, -, -, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  exact memLp_top_fderiv_of_toZeroAtInfty_eq_complexificationOfReal hs (hu t ht)

/-- **The sup norm of the gradient is continuous in time.** For an `Hˢ` solution of the Euler
equations, `t ↦ ‖∇u(t)‖_∞` is continuous on `[a, b]`. -/
theorem continuousOn_lpNorm_fderiv (h : IsEulerHsSolution hs a b u p) :
    ContinuousOn (fun t ↦ lpNorm (fderiv ℝ (u t)) ∞ volume) (Icc a b) := by
  obtain ⟨w, -, hw, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  exact continuousOn_lpNorm_fderiv_of_toZeroAtInfty_eq_complexificationOfReal hs hw hu

/-- **`L²` stability of `Hˢ` solutions.** If `u` and `v` are `Hˢ` solutions of the Euler
equations on `[a, b]`, with pressures `p` and `q`, then for every `t ∈ [a, b]`
`‖u(t) - v(t)‖₂ ≤ ‖u(a) - v(a)‖₂ exp (∫ₐᵗ ‖∇v‖_∞)`. -/
theorem eLpNorm_sub_le {v : ℝ → E → E} {q : ℝ → E → ℝ} (hu : IsEulerHsSolution hs a b u p)
    (hv : IsEulerHsSolution hs a b v q) {t : ℝ} (ht : t ∈ Icc a b) :
    eLpNorm (u t - v t) 2 volume ≤ eLpNorm (u a - v a) 2 volume *
      ENNReal.ofReal (Real.exp (∫ τ in a..t, lpNorm (fderiv ℝ (v τ)) ∞ volume)) := by
  -- It suffices to argue on `[a, t]`.
  replace hu := hu.mono le_rfl ht.2
  replace hv := hv.mono le_rfl ht.2
  obtain ⟨w₁, w₁', -, -, hd₁, hu₁, heq₁⟩ := hu.exists_hasDerivWithinAt
  obtain ⟨w₂, w₂', -, -, hd₂, hv₂, heq₂⟩ := hv.exists_hasDerivWithinAt
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have h₀ : (0 : ℝ) ≤ s - 1 := by linarith
  obtain ⟨ha, ht⟩ : a ∈ Icc a t ∧ t ∈ Icc a t := ⟨left_mem_Icc.2 ht.1, right_mem_Icc.2 ht.1⟩
  have hrep (τ : ℝ) (hτ : τ ∈ Icc a t) (x : E) :
      BesselPotentialSpace.toZeroAtInfty hs₀ (w₁ τ - w₂ τ) x =
        complexificationOfRealₗᵢ E ((u τ - v τ) x) :=
    toZeroAtInfty_sub_eq_complexificationOfReal hs₀ (hu₁ τ hτ) (hv₂ τ hτ) x
  -- The difference `g = w₁ - w₂` in `L²` has derivative `g' = w₁' - w₂'`.
  set g : ℝ → Lp (WithLp 2 (Complexification E)) 2 volume := fun τ ↦
    BesselPotentialSpace.inclusionLp (h₀.trans (sub_le_self s zero_le_one)) (w₁ τ - w₂ τ)
  set g' : ℝ → Lp (WithLp 2 (Complexification E)) 2 volume := fun τ ↦
    BesselPotentialSpace.inclusionLp h₀ (w₁' τ - w₂' τ)
  have hg (τ : ℝ) (hτ : τ ∈ Icc a t) : HasDerivWithinAt g (g' τ) (Icc a t) τ := by
    have := ((BesselPotentialSpace.inclusionLp (E := E) (G := WithLp 2 (Complexification E))
      (p := 2) h₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt τ
        ((hd₁ τ hτ).sub (hd₂ τ hτ))
    simpa [g, g', Function.comp_def, BesselPotentialSpace.inclusionLp_inclusion] using this
  -- `‖g‖²` has derivative `2 Re ⟪g, g'⟫ ≤ 2 ‖∇v‖_∞ ‖g‖²`.
  have hφ (τ : ℝ) (hτ : τ ∈ Icc a t) :
      HasDerivWithinAt (fun τ ↦ ‖g τ‖ ^ 2) (2 * (⟪g τ, g' τ⟫_ℂ).re) (Icc a t) τ := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt τ ((hg τ hτ).inner ℂ (hg τ hτ))
    convert this using 1
    · exact funext fun σ ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (g σ)).symm
    · rw [Complex.reCLM_apply, Complex.add_re, ← inner_conj_symm (g' τ) (g τ), Complex.conj_re]
      ring
  have hle (τ : ℝ) (hτ : τ ∈ Icc a t) :
      2 * (⟪g τ, g' τ⟫_ℂ).re ≤ 2 * lpNorm (fderiv ℝ (v τ)) ∞ volume * ‖g τ‖ ^ 2 := by
    rw [inner_inclusionLp_sub_eq_neg_integral_inner hs (hu₁ τ hτ) (hv₂ τ hτ) (heq₁ τ hτ)
      (heq₂ τ hτ) (hu.trace_fderiv_eq_zero τ hτ) (hv.trace_fderiv_eq_zero τ hτ)
      (hu.differentiable τ hτ) (hv.differentiable τ hτ), Complex.ofReal_re,
      ← inner_self_eq_norm_sq (𝕜 := ℂ),
      inner_inclusionLp_eq_integral_inner hs₀
        (coeFn_inclusionLp_ae_eq_complexificationOfReal hs₀ (hrep τ hτ)) (hrep τ hτ)]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, Pi.sub_apply, real_inner_self_eq_norm_sq]
    linarith [neg_le_abs (∫ x, ⟪u τ x - v τ x, fderiv ℝ (v τ) x (u τ x - v τ x)⟫_ℝ),
      abs_integral_inner_apply_le (W := fun x ↦ u τ x - v τ x)
        ((hu.memLp_two hτ).sub (hv.memLp_two hτ)) (hv.memLp_top_fderiv hτ)]
  -- Grönwall's inequality: `‖g t‖² ≤ ‖g a‖² exp (2 ∫ₐᵗ ‖∇v‖_∞)`.
  have hK := hv.continuousOn_lpNorm_fderiv.const_mul 2
  have hgron := le_mul_exp_integral_of_deriv_le_mul ht.1 (fun τ hτ ↦ (hφ τ hτ).continuousWithinAt)
    (hK.mono Ioo_subset_Icc_self) (hK.intervalIntegrable_of_Icc ht.1)
    (fun τ hτ ↦ (hφ τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
    (fun τ hτ ↦ hle τ (Ioo_subset_Icc_self hτ))
  rw [eLpNorm_eq_enorm_inclusionLp_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (hrep t ht),
    eLpNorm_eq_enorm_inclusionLp_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (hrep a ha),
    ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal <|
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  simpa only [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat, intervalIntegral.integral_const_mul]
    using hgron

/-- **Uniqueness of `Hˢ` solutions.** Two `Hˢ` solutions of the Euler equations on `[a, b]` with
the same velocity at time `a` have the same velocity at every time of `[a, b]`. -/
theorem eqOn {v : ℝ → E → E} {q : ℝ → E → ℝ} (hu : IsEulerHsSolution hs a b u p)
    (hv : IsEulerHsSolution hs a b v q) (h : u a = v a) : EqOn u v (Icc a b) := by
  intro t ht
  have hc {w : ℝ → E → E} {r : ℝ → E → ℝ} (hw : IsEulerHsSolution hs a b w r) :
      Continuous (w t) :=
    (hw.contDiff (k := 0) (by push_cast; linarith) ht).continuous
  have h0 : eLpNorm (u t - v t) 2 volume = 0 :=
    le_antisymm (by simpa [h] using hu.eLpNorm_sub_le hv ht) bot_le
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h0
  exact ((hc hu).ae_eq_iff_eq volume (hc hv)).1 ((sub_ae_eq_zero _ _).1 h0)

/-- **Uniqueness of the pressure gradient.** Two `Hˢ` solutions of the Euler equations on
`[a, b]`, `a < b`, with the same velocity at time `a` have the same pressure gradient at every
time of `[a, b]`. -/
theorem eqOn_gradient {v : ℝ → E → E} {q : ℝ → E → ℝ} (hu : IsEulerHsSolution hs a b u p)
    (hv : IsEulerHsSolution hs a b v q) (hab : a < b) (h : u a = v a) :
    EqOn (fun t ↦ ∇ (p t)) (fun t ↦ ∇ (q t)) (Icc a b) := by
  intro t ht
  have huv := hu.eqOn hv h
  funext x
  have h₂ := (hv.hasDerivWithinAt ht x).congr (fun τ hτ ↦ congrFun (huv hτ) x)
    (congrFun (huv ht) x)
  have := (uniqueDiffOn_Icc hab t ht).eq_deriv _ (hu.hasDerivWithinAt ht x) h₂
  rw [huv ht] at this
  simpa using this

end IsEulerHsSolution

end TauCeti
