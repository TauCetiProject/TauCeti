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
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.PDE.Incompressible.Annihilator
import TauCeti.Analysis.PDE.Incompressible.Convective.Basic
import TauCeti.Analysis.PDE.Incompressible.LogGradientEstimate
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# `Hˢ` solutions of the Euler equations: conservation of energy and uniqueness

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

## Main declarations

* `TauCeti.IsEulerHsSolution`: `Hˢ` solutions of the Euler equations.
* `TauCeti.IsEulerHsSolution.mono`: restriction to a smaller time interval.
* `TauCeti.IsEulerHsSolution.contDiff`: `u t` is `Cᵏ` in space for `k < s - d / 2`.
* `TauCeti.IsEulerHsSolution.hasDerivWithinAt`: the momentum equation holds pointwise.
* `TauCeti.IsEulerHsSolution.memLp_two`: `u t` is square integrable.
* `TauCeti.IsEulerHsSolution.eLpNorm_eq`: **conservation of energy**, `‖u t‖₂ = ‖u a‖₂`.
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
  2002, Chapter 3 (energy methods, conservation of energy, and the `L²` estimate for the
  difference of two solutions).
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and Navier–Stokes
  Equations: An Introduction*, American Mathematical Society, 2022, Chapter 2.
-/

public section

noncomputable section

open MeasureTheory Module Set WithLp
open scoped BesselPotentialSpace ENNReal Gradient InnerProductSpace
open BesselPotentialSpace (contDiff_of_toZeroAtInfty_eq_complexificationOfReal
  coeFn_inclusionLp_ae_eq_complexificationOfReal
  eLpNorm_eq_enorm_inclusionLp_of_toZeroAtInfty_eq_complexificationOfReal
  exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal
  inner_inclusionLp_of_toZeroAtInfty_eq_complexificationOfReal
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

/-! ### The energy identity at one time -/

/-- **The gradient at one time.** If a divergence-free `C¹` field `U` is represented by `w ∈ Hˢ`,
`s > d / 2 + 1`, then its gradient is square integrable. -/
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
  have hdistr : w.toDistr = ((complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp Uℓ :
      Lp (WithLp 2 (Complexification E)) 2 volume) := by
    refine ((BesselPotentialSpace.inclusionLp_eq_iff
      (nonneg_of_finrank_lt_two_mul hs₀)).1 (Lp.ext ?_)).symm
    filter_upwards [coeFn_inclusionLp_ae_eq_complexificationOfReal hs₀ hw, hUℓ,
      ContinuousLinearMap.coeFn_compLp (complexificationOfRealₗᵢ E).toContinuousLinearMap Uℓ]
      with x hx hx' hx''
    simp [hx, hx'', hx']
  -- The Beale–Kato–Majda estimate puts the gradient in `L²`.
  obtain ⟨C, -, hC⟩ := exists_lpNorm_weakFDeriv_top_le_mul_posLog hs
  exact (hC hdistr (hsol.congr_ae (ae_restrict_of_ae hUℓ.symm))
    (hU1.contDiffOn.hasWeakFDerivOn_fderiv.congr_ae (ae_restrict_of_ae hUℓ.symm))).1

/-- **The transport term at one time.** Let `U` and `W` be divergence-free real fields represented
by elements of `Hˢ`, `s > d / 2 + 1`. Then `(U·∇)W` is square integrable and orthogonal to `W` in
`L²`. -/
private theorem memLp_and_integral_inner_fderiv_apply_eq_zero
    (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) {w w₀ : H^{s}(E, WithLp 2 (Complexification E))}
    {U W : E → E}
    (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w x =
      complexificationOfRealₗᵢ E (U x))
    (hw₀ : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w₀ x =
      complexificationOfRealₗᵢ E (W x))
    (hU : IsSolenoidalOn volume ⊤ U) (hW : IsSolenoidalOn volume ⊤ W) :
    MemLp (fun x ↦ fderiv ℝ W x (U x)) 2 volume ∧ ∫ x, ⟪W x, fderiv ℝ W x (U x)⟫_ℝ = 0 := by
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hU1 : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (by push_cast; linarith) hw
  have hW1 : ContDiff ℝ 1 W :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (by push_cast; linarith) hw₀
  have hW2 : MemLp W 2 volume := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hw₀
  have hDW2 : MemLp (fderiv ℝ W) 2 volume := memLp_two_fderiv hs hw₀ hW1 hW
  -- `U` is bounded.
  set M := ‖BesselPotentialSpace.toZeroAtInfty hs₀ w‖
  have hUM (x : E) : ‖U x‖ ≤ M := by
    simpa [hw] using ZeroAtInftyContinuousMap.norm_coe_le_norm
      (BesselPotentialSpace.toZeroAtInfty hs₀ w) x
  refine ⟨hDW2.of_le_mul ((hW1.continuous_fderiv one_ne_zero).clm_apply
      hU1.continuous).aestronglyMeasurable <| .of_forall fun x ↦
    ((fderiv ℝ W x).le_opNorm (U x)).trans <| by rw [mul_comm]; gcongr; exact hUM x, ?_⟩
  simpa only [real_inner_comm (fderiv ℝ W _ (U _))] using
    hU.integral_inner_apply_self_eq_zero_of_memLp_top hW1.contDiffOn.hasWeakFDerivOn_fderiv
      (memLp_top_of_bound hU1.continuous.aestronglyMeasurable M (.of_forall hUM)) hW2 hDW2

/-- **The pressure gradient at one time.** If `U` is the divergence-free real field represented by
`w ∈ Hˢ`, `s > d / 2 + 1`, and `w' ∈ H^{s-1}` represents `-((U·∇)U + ∇q)` for a differentiable
`q`, then `∇q` is square integrable and orthogonal in `L²` to every square integrable
divergence-free field. -/
private theorem memLp_gradient_and_integral_inner_gradient_eq_zero
    (hs : (finrank ℝ E : ℝ) / 2 + 1 < s)
    {w : H^{s}(E, WithLp 2 (Complexification E))}
    {w' : H^{s - 1}(E, WithLp 2 (Complexification E))} {U : E → E} {q : E → ℝ}
    (hw : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w x =
      complexificationOfRealₗᵢ E (U x))
    (hw' : ∀ x, BesselPotentialSpace.toZeroAtInfty (by linarith) w' x =
      complexificationOfRealₗᵢ E (-(fderiv ℝ U x (U x) + ∇ q x)))
    (hU : IsSolenoidalOn volume ⊤ U) (hq : Differentiable ℝ q) :
    MemLp (∇ q) 2 volume ∧ ∀ {W : E → E}, IsSolenoidalOn volume ⊤ W → MemLp W 2 volume →
      ∫ x, ⟪W x, ∇ q x⟫_ℝ = 0 := by
  have hs₁ : (finrank ℝ E : ℝ) < 2 * (s - 1) := by linarith
  have hU1 : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal (by linarith) (by push_cast; linarith) hw
  obtain ⟨hA2, -⟩ := memLp_and_integral_inner_fderiv_apply_eq_zero hs hw hw hU hU
  -- `V = -((U·∇)U + ∇q)` is the continuous square integrable real field represented by `w'`.
  set V : E → E := fun x ↦ complexificationReCLM E (BesselPotentialSpace.toZeroAtInfty hs₁ w' x)
  have hV (x : E) : V x = -(fderiv ℝ U x (U x) + ∇ q x) := by
    simp only [V, hw', complexificationReCLM_complexificationOfRealₗᵢ]
  have hVc : Continuous V :=
    (complexificationReCLM E).continuous.comp (BesselPotentialSpace.toZeroAtInfty hs₁ w').continuous
  have hV2 : MemLp V 2 volume :=
    memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₁ fun x ↦ by rw [hV, hw']
  have hG : ∇ q = fun x ↦ -V x - fderiv ℝ U x (U x) := funext fun x ↦ by rw [hV]; abel
  have hG2 : MemLp (∇ q) 2 volume := hG ▸ hV2.neg.sub hA2
  -- `q` is `C¹`, so `∇q` is its weak gradient.
  have hfderiv : fderiv ℝ q = fun x ↦ innerSL ℝ (∇ q x) := by
    ext x y
    simp [inner_gradient_left]
  have hq1 : ContDiff ℝ 1 q := by
    refine contDiff_one_iff_fderiv.2 ⟨hq, ?_⟩
    rw [hfderiv, hG]
    exact (innerSL ℝ).continuous.comp (hVc.neg.sub
      ((hU1.continuous_fderiv one_ne_zero).clm_apply hU1.continuous))
  exact ⟨hG2, fun hW hW2 ↦ hW.integral_inner_eq_zero_of_hasWeakFDerivOn (p := 2) (q := 2)
    ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top hW2 (hfderiv ▸ hq1.contDiffOn.hasWeakFDerivOn_fderiv)
    hG2⟩

/-- **The energy identity for a difference at one time.** Let `w₁, w₂ ∈ Hˢ`, `s > d / 2 + 1`,
represent divergence-free real fields `U₁, U₂`, and let `w₁', w₂' ∈ H^{s-1}` represent
`-((Uᵢ·∇)Uᵢ + ∇qᵢ)` for differentiable `qᵢ`. Then, with `W = U₁ - U₂`, the `L²` inner product of
`w₁ - w₂` and `w₁' - w₂'` is `-∫ ⟪W, (W·∇)U₂⟫`. -/
private theorem inner_inclusionLp_sub_eq (hs : (finrank ℝ E : ℝ) / 2 + 1 < s)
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
  -- Write `(U₁·∇)U₁ - (U₂·∇)U₂ = (U₁·∇)W + (W·∇)U₂`. The transport term `⟪W, (U₁·∇)W⟫`
  -- integrates to zero because `U₁` is bounded and divergence-free, and the pressure term because
  -- `∇(q₁ - q₂)` is a square integrable gradient and `W` is divergence-free.
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hU₁ : ContDiff ℝ 1 U₁ :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (by push_cast; linarith) hw₁
  have hU₂ : ContDiff ℝ 1 U₂ :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (by push_cast; linarith) hw₂
  have hsol₁ : IsSolenoidalOn volume ⊤ U₁ := hU₁.contDiffOn.isSolenoidalOn_iff.2 fun x _ ↦ hdiv₁ x
  have hsol₂ : IsSolenoidalOn volume ⊤ U₂ := hU₂.contDiffOn.isSolenoidalOn_iff.2 fun x _ ↦ hdiv₂ x
  set W : E → E := U₁ - U₂
  have hDW (x : E) : fderiv ℝ W x = fderiv ℝ U₁ x - fderiv ℝ U₂ x :=
    fderiv_sub (hU₁.differentiable one_ne_zero x) (hU₂.differentiable one_ne_zero x)
  have hwW (x : E) : BesselPotentialSpace.toZeroAtInfty hs₀ (w₁ - w₂) x =
      complexificationOfRealₗᵢ E (W x) := by
    rw [map_sub, sub_apply, hw₁, hw₂, ← map_sub]
    rfl
  have hW2 : MemLp W 2 volume := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hwW
  have hW1 : ContDiff ℝ 1 W := hU₁.sub hU₂
  have hsolW : IsSolenoidalOn volume ⊤ W := hW1.contDiffOn.isSolenoidalOn_iff.2
    fun x _ ↦ by rw [hDW, ContinuousLinearMap.toLinearMap_sub, map_sub, hdiv₁, hdiv₂, sub_zero]
  obtain ⟨hB₁, htrans⟩ := memLp_and_integral_inner_fderiv_apply_eq_zero hs hw₁ hwW hsol₁ hsolW
  -- `∇U₂` is bounded, so `(W·∇)U₂` is square integrable.
  obtain ⟨C, -, hC⟩ :=
    exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal (X := E) (s := s)
      (by linarith)
  have hB₂ : MemLp (fun x ↦ fderiv ℝ U₂ x (W x)) 2 volume := hW2.of_le_mul
    ((hU₂.continuous_fderiv one_ne_zero).clm_apply hW1.continuous).aestronglyMeasurable
    <| .of_forall fun x ↦ ((fderiv ℝ U₂ x).le_opNorm (W x)).trans <| by gcongr; exact hC hw₂ x
  have hi {f : E → E} (hf : MemLp f 2 volume) : Integrable (fun x ↦ ⟪W x, f x⟫_ℝ) volume :=
    (memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hW2 hf)).congr
      (.of_forall fun x ↦ innerSL_apply_apply (𝕜 := ℝ) (W x) (f x))
  -- The pressure gradients are orthogonal to `W`.
  obtain ⟨hG₁, hp₁⟩ := memLp_gradient_and_integral_inner_gradient_eq_zero hs hw₁ hw₁' hsol₁ hq₁
  obtain ⟨hG₂, hp₂⟩ := memLp_gradient_and_integral_inner_gradient_eq_zero hs hw₂ hw₂' hsol₂ hq₂
  have hpres : ∫ x, ⟪W x, ∇ q₁ x - ∇ q₂ x⟫_ℝ = 0 := by
    simp_rw [inner_sub_right]
    rw [integral_sub (hi hG₁) (hi hG₂), hp₁ hsolW hW2, hp₂ hsolW hW2, sub_zero]
  -- Assemble the three terms.
  set Φ : E → E := fun x ↦ -(fderiv ℝ U₁ x (U₁ x) + ∇ q₁ x) - -(fderiv ℝ U₂ x (U₂ x) + ∇ q₂ x)
  have hwΦ (x : E) : BesselPotentialSpace.toZeroAtInfty (by linarith) (w₁' - w₂') x =
      complexificationOfRealₗᵢ E (Φ x) := by
    rw [map_sub, sub_apply, hw₁', hw₂', ← map_sub]
  have hΦ (x : E) : ⟪W x, Φ x⟫_ℝ = -⟪W x, ∇ q₁ x - ∇ q₂ x⟫_ℝ - ⟪W x, fderiv ℝ W x (U₁ x)⟫_ℝ -
      ⟪W x, fderiv ℝ U₂ x (W x)⟫_ℝ := by
    rw [← inner_neg_right, ← inner_sub_right, ← inner_sub_right]
    congr 1
    simp only [Φ, hDW, W, Pi.sub_apply, sub_apply, map_sub]
    abel
  have hf₂ : Integrable (fun x ↦ -⟪W x, ∇ q₁ x - ∇ q₂ x⟫_ℝ) volume := (hi (hG₁.sub hG₂)).neg
  have hf₁ : Integrable (fun x ↦ -⟪W x, ∇ q₁ x - ∇ q₂ x⟫_ℝ - ⟪W x, fderiv ℝ W x (U₁ x)⟫_ℝ)
      volume := hf₂.sub (hi hB₁)
  rw [inner_inclusionLp_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (by linarith) hwW hwΦ,
    integral_congr_ae (.of_forall hΦ), integral_sub hf₁ (hi hB₂), integral_sub hf₂ (hi hB₁),
    integral_neg, hpres, htrans, neg_zero, sub_zero, zero_sub]
  rfl

/-- **The energy inequality for a difference at one time.** In the setting of
`inner_inclusionLp_sub_eq`, `Re ⟪w₁ - w₂, w₁' - w₂'⟫ ≤ ‖∇U₂‖_∞ ‖w₁ - w₂‖²` in `L²`. -/
private theorem re_inner_inclusionLp_sub_le (hs : (finrank ℝ E : ℝ) / 2 + 1 < s)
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
    (⟪BesselPotentialSpace.inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E)
        (by linarith)) (w₁ - w₂),
      BesselPotentialSpace.inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E)
        (by linarith)) (w₁' - w₂')⟫_ℂ).re ≤
      lpNorm (fderiv ℝ U₂) ∞ volume * ‖BesselPotentialSpace.inclusionLp (p := 2)
        (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (w₁ - w₂)‖ ^ 2 := by
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hU₁ : ContDiff ℝ 1 U₁ :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (by push_cast; linarith) hw₁
  have hU₂ : ContDiff ℝ 1 U₂ :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (by push_cast; linarith) hw₂
  set W : E → E := U₁ - U₂
  have hwW (x : E) : BesselPotentialSpace.toZeroAtInfty hs₀ (w₁ - w₂) x =
      complexificationOfRealₗᵢ E (W x) := by
    rw [map_sub, sub_apply, hw₁, hw₂, ← map_sub]
    rfl
  have hW2 : MemLp W 2 volume := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hwW
  -- `∇U₂` is bounded, so `(W·∇)U₂` is square integrable.
  obtain ⟨C, -, hC⟩ :=
    exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal (X := E) (s := s)
      (by linarith)
  have hD := ae_le_lpNorm_exponent_top (memLp_top_of_bound (μ := volume)
    (hU₂.continuous_fderiv one_ne_zero).aestronglyMeasurable _ (.of_forall (hC hw₂)))
  have hDW : MemLp (fun x ↦ fderiv ℝ U₂ x (W x)) 2 volume :=
    hW2.of_le_mul ((hU₂.continuous_fderiv one_ne_zero).clm_apply
      (hU₁.continuous.sub hU₂.continuous)).aestronglyMeasurable <|
        hD.mono fun x hx ↦ ((fderiv ℝ U₂ x).le_opNorm _).trans (by gcongr)
  have hi {f : E → E} (hf : MemLp f 2 volume) : Integrable (fun x ↦ ⟪W x, f x⟫_ℝ) volume :=
    (memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hW2 hf)).congr
      (.of_forall fun x ↦ innerSL_apply_apply (𝕜 := ℝ) _ _)
  -- Both sides are integrals over `E`: `-∫ ⟪W, (W·∇)U₂⟫ ≤ ‖∇U₂‖_∞ ∫ ‖W‖²`.
  rw [inner_inclusionLp_sub_eq hs hw₁ hw₂ hw₁' hw₂' hdiv₁ hdiv₂ hq₁ hq₂, Complex.ofReal_re,
    ← inner_self_eq_norm_sq (𝕜 := ℂ),
    inner_inclusionLp_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hs₀ hwW hwW,
    RCLike.re_to_complex, Complex.ofReal_re, ← integral_neg, ← integral_const_mul]
  refine integral_mono_ae (hi hDW).neg ((hi hW2).const_mul _) ?_
  filter_upwards [hD] with x hx
  rw [real_inner_self_eq_norm_sq]
  calc -⟪U₁ x - U₂ x, fderiv ℝ U₂ x (U₁ x - U₂ x)⟫_ℝ
      ≤ ‖U₁ x - U₂ x‖ * ‖fderiv ℝ U₂ x (U₁ x - U₂ x)‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖U₁ x - U₂ x‖ * (lpNorm (fderiv ℝ U₂) ∞ volume * ‖U₁ x - U₂ x‖) := by
        gcongr
        exact ((fderiv ℝ U₂ x).le_opNorm _).trans (by gcongr)
    _ = lpNorm (fderiv ℝ U₂) ∞ volume * ‖U₁ x - U₂ x‖ ^ 2 := by ring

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
    have h0 : ⟪g τ, BesselPotentialSpace.inclusionLp h₀ (w' τ)⟫_ℂ = 0 := by
      simpa using inner_inclusionLp_sub_eq hs (w₂ := 0) (w₂' := 0) (U₂ := fun _ ↦ 0)
        (q₂ := fun _ ↦ 0) (hu τ hτ) (fun x ↦ by simp) (heq τ hτ) (fun x ↦ by simp)
        (h.trace_fderiv_eq_zero τ hτ) (fun x ↦ by simp) (h.differentiable τ hτ)
        (differentiable_const 0)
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

/-- The gradient of the velocity of an `Hˢ` solution is bounded at every time. -/
theorem memLp_top_fderiv (h : IsEulerHsSolution hs a b u p) {t : ℝ} (ht : t ∈ Icc a b) :
    MemLp (fderiv ℝ (u t)) ∞ volume := by
  obtain ⟨w, -, -, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  obtain ⟨C, -, hC⟩ := exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal (X := E)
    (s := s) (by linarith)
  exact memLp_top_of_bound ((h.contDiff (k := 1) (by push_cast; linarith) ht).continuous_fderiv
    one_ne_zero).aestronglyMeasurable _ (.of_forall (hC (hu t ht)))

/-- **The sup norm of the gradient is continuous in time.** For an `Hˢ` solution of the Euler
equations, `t ↦ ‖∇u(t)‖_∞` is continuous on `[a, b]`. -/
theorem continuousOn_lpNorm_fderiv (h : IsEulerHsSolution hs a b u p) :
    ContinuousOn (fun t ↦ lpNorm (fderiv ℝ (u t)) ∞ volume) (Icc a b) := by
  obtain ⟨w, -, hw, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  obtain ⟨C, hC₀, hC⟩ := exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal
    (X := E) (s := s) (by linarith)
  have hd {t : ℝ} (ht : t ∈ Icc a b) : Differentiable ℝ (u t) :=
    (h.contDiff (k := 1) (by push_cast; linarith) ht).differentiable one_ne_zero
  -- The gradients at two times differ by at most `C` times the distance of the `Hˢ` paths.
  have hdist {t t' : ℝ} (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) :
      lpNorm (fderiv ℝ (u t) - fderiv ℝ (u t')) ∞ volume ≤ C * ‖w t - w t'‖ := by
    have hrep (x : E) : BesselPotentialSpace.toZeroAtInfty (by linarith) (w t - w t') x =
        complexificationOfRealₗᵢ E ((u t - u t') x) := by
      rw [map_sub, sub_apply, hu t ht, hu t' ht', ← map_sub]
      rfl
    refine (lpNorm_mono_real (memLp_top_const (C * ‖w t - w t'‖)) fun x ↦ ?_).trans ?_
    · rw [Pi.sub_apply, ← fderiv_sub (hd ht x) (hd ht' x)]
      exact hC hrep x
    · rw [lpNorm_const ENNReal.top_ne_zero (NeZero.ne _), ENNReal.toReal_top, inv_zero,
        Real.rpow_zero, mul_one, Real.norm_of_nonneg (mul_nonneg hC₀ (norm_nonneg _))]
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
  set K : ℝ → ℝ := fun τ ↦ lpNorm (fderiv ℝ (v τ)) ∞ volume
  have hrep (τ : ℝ) (hτ : τ ∈ Icc a t) (x : E) :
      BesselPotentialSpace.toZeroAtInfty hs₀ (w₁ τ - w₂ τ) x =
        complexificationOfRealₗᵢ E ((u τ - v τ) x) := by
    rw [map_sub, sub_apply, hu₁ τ hτ, hv₂ τ hτ, ← map_sub]
    rfl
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
      2 * (⟪g τ, g' τ⟫_ℂ).re ≤ 2 * K τ * ‖g τ‖ ^ 2 := by
    have := re_inner_inclusionLp_sub_le hs (hu₁ τ hτ) (hv₂ τ hτ) (heq₁ τ hτ) (heq₂ τ hτ)
      (hu.trace_fderiv_eq_zero τ hτ) (hv.trace_fderiv_eq_zero τ hτ) (hu.differentiable τ hτ)
      (hv.differentiable τ hτ)
    simp only [g, g', K] at this ⊢
    linarith
  -- Grönwall's inequality: `‖g t‖² ≤ ‖g a‖² exp (2 ∫ₐᵗ ‖∇v‖_∞)`.
  have hK : ContinuousOn (fun τ ↦ 2 * K τ) (Icc a t) :=
    continuousOn_const.mul hv.continuousOn_lpNorm_fderiv
  have hgron := le_mul_exp_integral_of_deriv_le_mul ht.1 (fun τ hτ ↦ (hφ τ hτ).continuousWithinAt)
    (hK.mono Ioo_subset_Icc_self) (hK.intervalIntegrable_of_Icc ht.1)
    (fun τ hτ ↦ (hφ τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
    (fun τ hτ ↦ hle τ (Ioo_subset_Icc_self hτ))
  rw [eLpNorm_eq_enorm_inclusionLp_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (hrep t ht),
    eLpNorm_eq_enorm_inclusionLp_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (hrep a ha),
    ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal <|
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rwa [mul_pow, sq (Real.exp _), ← Real.exp_add, ← two_mul, ← intervalIntegral.integral_const_mul]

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
