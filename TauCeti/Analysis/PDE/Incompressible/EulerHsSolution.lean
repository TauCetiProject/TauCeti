/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Sobolev.BesselPotential.Complexification
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.PDE.Incompressible.PressureOperator
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.PDE.Incompressible.Annihilator
import TauCeti.Analysis.PDE.Incompressible.Convective.Basic
import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Divergence
import TauCeti.Analysis.PDE.Incompressible.LogGradientEstimate
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.Analysis.Sobolev.WeakDeriv.Connected
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Topology.Algebra.Module.Trace
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# `Hˢ` solutions of the Euler equations: energy and pressure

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
* `TauCeti.IsEulerHsSolution.hasDerivWithinAt`: the momentum equation holds pointwise.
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

## References

* T. Kato, *Nonstationary flows of viscous and ideal fluids in `ℝ³`*, J. Funct. Anal. 9 (1972),
  296–305.
* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 1 (the pressure Poisson equation) and Chapter 3 (energy methods and conservation
  of energy).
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
  memLp_two_of_toZeroAtInfty_eq_complexificationOfReal)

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

/-- **The convective term at one time.** If a divergence-free `C¹` field `U` is represented by
`w ∈ Hˢ`, `s > d / 2 + 1`, then `(U·∇)U` is square integrable and orthogonal to `U` in `L²`. -/
private theorem memLp_and_integral_inner_fderiv_apply_self_eq_zero
    (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) {w : H^{s}(E, WithLp 2 (Complexification E))} {U : E → E}
    (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w x =
      complexificationOfRealₗᵢ E (U x))
    (hU1 : ContDiff ℝ 1 U) (hsol : IsSolenoidalOn volume ⊤ U) :
    MemLp (fun x ↦ fderiv ℝ U x (U x)) 2 volume ∧ ∫ x, ⟪U x, fderiv ℝ U x (U x)⟫_ℝ = 0 := by
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  -- `U` is bounded and square integrable, and so is its derivative.
  have hU2 : MemLp U 2 volume := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hw
  set M := ‖BesselPotentialSpace.toZeroAtInfty hs₀ w‖
  have hUM (x : E) : ‖U x‖ ≤ M := by
    simpa [hw] using ZeroAtInftyContinuousMap.norm_coe_le_norm
      (BesselPotentialSpace.toZeroAtInfty hs₀ w) x
  have hD2 := memLp_two_fderiv hs hw hU1 hsol
  refine ⟨hD2.of_le_mul ((hU1.continuous_fderiv one_ne_zero).clm_apply
      hU1.continuous).aestronglyMeasurable <| .of_forall fun x ↦
    ((fderiv ℝ U x).le_opNorm (U x)).trans <| by rw [mul_comm]; gcongr; exact hUM x, ?_⟩
  -- The convective term is orthogonal to `U` because `U` is bounded and divergence-free.
  simpa only [real_inner_comm (fderiv ℝ U _ (U _))] using
    hsol.integral_inner_apply_self_eq_zero_of_memLp_top hU1.contDiffOn.hasWeakFDerivOn_fderiv
      (memLp_top_of_bound hU1.continuous.aestronglyMeasurable M (.of_forall hUM)) hU2 hD2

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
  obtain ⟨hA2, -⟩ := memLp_and_integral_inner_fderiv_apply_self_eq_zero hs hw hU1 hsol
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
  have hU1 : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (by push_cast; linarith) hw
  have hU2 : MemLp U 2 volume := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hw
  have hsol : IsSolenoidalOn volume ⊤ U := hU1.contDiffOn.isSolenoidalOn_iff.2 fun x _ ↦ hdiv x
  set A : E → E := fun x ↦ fderiv ℝ U x (U x)
  obtain ⟨hA2, hconv⟩ := memLp_and_integral_inner_fderiv_apply_self_eq_zero hs hw hU1 hsol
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
  rw [L2.inner_def]
  calc ∫ x, ⟪(BesselPotentialSpace.inclusionLp _ w : E → WithLp 2 (Complexification E)) x,
        (BesselPotentialSpace.inclusionLp _ w' : E → WithLp 2 (Complexification E)) x⟫_ℂ
      = ∫ x, ((⟪U x, V x⟫_ℝ : ℝ) : ℂ) := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_inclusionLp_ae_eq_complexificationOfReal hs₀ hw,
          coeFn_inclusionLp_ae_eq_complexificationOfReal (U := V) hs₁ hw']
          with x hx hx'
        rw [hx, hx', inner_complexificationOfRealₗᵢ]
    _ = 0 := by rw [integral_complex_ofReal, hint, Complex.ofReal_zero]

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
  have hU1 : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (by push_cast; linarith) hw
  have hD2 := memLp_two_fderiv hs hw hU1 (hU1.contDiffOn.isSolenoidalOn_iff.2 fun x _ ↦ hdiv x)
  set M := ‖BesselPotentialSpace.toZeroAtInfty hs₀ w‖
  have hUM (x : E) : ‖U x‖ ≤ M := by
    simpa [hw] using ZeroAtInftyContinuousMap.norm_coe_le_norm
      (BesselPotentialSpace.toZeroAtInfty hs₀ w) x
  set b := stdOrthonormalBasis ℝ E
  -- `D(U ⊗ U) v = U ⊗ DU v + DU v ⊗ U`, and the divergence of `U ⊗ U` is `(U·∇)U`.
  have hFd (x v : E) : fderiv ℝ (fun y ↦ rankOne ℝ (U y) (U y)) x v =
      rankOne ℝ (U x) (fderiv ℝ U x v) + rankOne ℝ (fderiv ℝ U x v) (U x) := by
    rw [((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).hasFDerivAt_of_bilinear
      (hU1.differentiable one_ne_zero x).hasFDerivAt
      (hU1.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    simp
  have hdivF (x : E) :
      ∑ k, fderiv ℝ (fun y ↦ rankOne ℝ (U y) (U y)) x (b k) (b k) = fderiv ℝ U x (U x) := by
    have htr : ∑ k, ⟪fderiv ℝ U x (b k), b k⟫_ℝ = 0 := by
      rw [← hdiv x, LinearMap.trace_eq_sum_inner _ b]
      exact Finset.sum_congr rfl fun k _ ↦ real_inner_comm _ _
    calc ∑ k, fderiv ℝ (fun y ↦ rankOne ℝ (U y) (U y)) x (b k) (b k)
        = (∑ k, ⟪fderiv ℝ U x (b k), b k⟫_ℝ) • U x +
            fderiv ℝ U x (∑ k, ⟪b k, U x⟫_ℝ • b k) := by
          simp only [hFd, add_apply, rankOne_apply, Finset.sum_add_distrib, Finset.sum_smul,
            map_sum, map_smul, real_inner_comm (U x)]
      _ = fderiv ℝ U x (U x) := by rw [htr, zero_smul, zero_add, b.sum_repr']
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
    rw [hFd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_rankOne, norm_rankOne]
    nlinarith [hUM x, norm_nonneg (U x), norm_nonneg (fderiv ℝ U x (b k))]
  refine hasWeakFDerivOn_pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top b
    (F' := fun k ↦ (hFk k).toLp _)
    (fun k ↦ (((hF1.contDiffOn.hasWeakFDerivOn_fderiv : HasWeakFDerivOn volume ⊤ _ _)
      |>.hasWeakLineDerivOn (b k)).congr_ae (ae_restrict_of_ae hF.coeFn_toLp.symm)).congr_ae_deriv
        (ae_restrict_of_ae (hFk k).coeFn_toLp.symm)) ?_
  filter_upwards [hA2.coeFn_toLp, ae_all_iff.2 fun k ↦ (hFk k).coeFn_toLp] with x h₁ h₂
  simp only [h₁, h₂]
  exact (hdivF x).symm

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
  have hU1 : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal (by linarith) (by push_cast; linarith) hw
  have hsol : IsSolenoidalOn volume ⊤ U := hU1.contDiffOn.isSolenoidalOn_iff.2 fun x _ ↦ hdiv x
  obtain ⟨hA2, -⟩ := memLp_and_integral_inner_fderiv_apply_self_eq_zero hs hw hU1 hsol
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
  have hU1 : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal (by linarith) (by push_cast; linarith) hw
  have hsol : IsSolenoidalOn volume ⊤ U := hU1.contDiffOn.isSolenoidalOn_iff.2 fun x _ ↦ hdiv x
  obtain ⟨hA2, -⟩ := memLp_and_integral_inner_fderiv_apply_self_eq_zero hs hw hU1 hsol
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
field `∂ₜu = -((u·∇)u + ∇p)` is solenoidal (`TauCeti.IsEulerHsSolution.hasDerivWithinAt`): in
`L²` it is the derivative of a path of divergence-free fields. -/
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
  -- In `L²`, `∇φ` pairs with an element of `Hʳ` represented by a real field `U` as with `U`.
  have hpair {r : ℝ} (hr : (finrank ℝ E : ℝ) < 2 * r)
      {v : H^{r}(E, WithLp 2 (Complexification E))} {U : E → E}
      (hv : ∀ x, BesselPotentialSpace.toZeroAtInfty hr v x = complexificationOfRealₗᵢ E (U x)) :
      ⟪hΦ.toLp _, BesselPotentialSpace.inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul hr) v⟫_ℂ =
        ((∫ x, ⟪∇ (φ : E → ℝ) x, U x⟫_ℝ : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hΦ.coeFn_toLp, coeFn_inclusionLp_ae_eq_complexificationOfReal hr hv]
      with x h₁ h₂
    rw [h₁, h₂, inner_complexificationOfRealₗᵢ]
  have hzero (τ : ℝ) (hτ : τ ∈ Icc a b) : ⟪hΦ.toLp _, g τ⟫_ℂ = 0 := by
    have hU1 : ContDiff ℝ 1 (u τ) := h.contDiff (by push_cast; linarith) hτ
    have hsol : IsSolenoidalOn volume ⊤ (u τ) :=
      hU1.contDiffOn.isSolenoidalOn_iff.2 fun x _ ↦ h.trace_fderiv_eq_zero τ hτ x
    rw [hpair hs₀ (hu τ hτ)]
    simp only [real_inner_comm _ (∇ (φ : E → ℝ) _), (isSolenoidalOn_iff.1 hsol).2 φ,
      Complex.ofReal_zero]
  have hderiv := (uniqueDiffOn_Icc hab t ht).eq_deriv _ ((hasDerivWithinAt_const t _ _).inner ℂ hg)
    ((hasDerivWithinAt_const t (Icc a b) (0 : ℂ)).congr_of_mem (fun τ hτ ↦ hzero τ hτ) ht)
  simp only [inner_zero_left, add_zero] at hderiv
  rw [hpair hs₁ (heq t ht)] at hderiv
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
  simpa [hu t ht] using ZeroAtInftyContinuousMap.norm_coe_le_norm
    (BesselPotentialSpace.toZeroAtInfty hs₀ (w t)) x

/-- **The pressure of an `Hˢ` solution is `Π(u ⊗ u)`, up to a constant.** If `a < b`, then at
every time `t ∈ [a, b]` the pressure `p t` agrees almost everywhere with `Π(u ⊗ u) + c` for a
constant `c`, where `Π = ∑ⱼₖ RⱼRₖ` is the pressure operator on any `L^q`, `1 < q < ∞`, that
contains `u ⊗ u`.

Applying the Leray projection to the momentum equation `∂ₜu + div (u ⊗ u) + ∇p = 0` removes the
gradient `∇p` and keeps the divergence-free `∂ₜu`, so `∇p = ℙ div (u ⊗ u) - div (u ⊗ u)`, which is
`∇Π(u ⊗ u)` (`TauCeti.hasWeakFDerivOn_pressureOperator`). The hypothesis `a < b` is needed: on a
single instant the time derivative is not determined by `u`. -/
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
    ∃ p' : ℝ → E → ℝ, IsEulerHsSolution hs a b u p' ∧ ∀ t ∈ Icc a b, ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)]
      (hq₁ : 1 < q) (hq : q ≠ ∞) (F : Lp (E →L[ℝ] E) q volume),
        F =ᵐ[volume] (fun x ↦ rankOne ℝ (u t x) (u t x)) →
          p' t =ᵐ[volume] pressureOperator hq₁ hq F := by
  have hc (t : ℝ) (ht : t ∈ Icc a b) := h.exists_ae_eq_pressureOperator_add hab ht
    ENNReal.one_lt_two ENNReal.ofNat_ne_top (h.memLp_two_rankOne ht).coeFn_toLp
  choose! c hc using hc
  have hgrad (t : ℝ) (x : E) : ∇ (fun y ↦ p t y - c t) x = ∇ (p t) x := by
    simp [gradient, fderiv_sub_const]
  obtain ⟨hd, hdiv, hp⟩ := h
  refine ⟨fun t x ↦ p t x - c t, ⟨by simpa only [hgrad] using hd, hdiv,
    fun t ht ↦ (hp t ht).sub_const _⟩, fun t ht q _ hq₁ hq F hF ↦ ?_⟩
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

end IsEulerHsSolution

end TauCeti
