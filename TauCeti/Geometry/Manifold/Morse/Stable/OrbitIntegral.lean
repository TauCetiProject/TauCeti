/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Local.Basic
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.ModelTransport
public import TauCeti.Geometry.Manifold.DeRham.Period
public import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive.Basic
public import TauCeti.Dynamics.Flow.ConnectingOrbit
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integrals of one-forms along the orbits of a pseudo-gradient

Let `X` be a pseudo-gradient adapted to a Morse function `f` on a compact manifold. Every orbit
`s ↦ Φ_s y` of `X` converges to a critical point `q` as `s → ∞` and to a critical point `p` as
`s → -∞`, so it is a trajectory from `p` to `q`. This file integrates a smooth `1`-form `φ` along
it: the **orbit integral** (`TauCeti.IsAdaptedPseudoGradient.orbitIntegral`) is

`∫_{-∞}^{∞} φ(Φ_s y)(X(Φ_s y)) ds`,

the integral of `φ` over the trajectory through `y`, oriented in the direction of `X`. These are
the integrals over the unstable manifolds of the critical points of index `1` that enter the
Witten integration map of Helffer and Sjöstrand.

**Exponential decay.** The integrand converges, since it decays exponentially at both ends. Near
`q`, in a Morse chart in which `X` is the linear field `z ↦ (-wᵢ zᵢ)ᵢ` with weights `wᵢ = ±1`, the
orbit eventually follows the linear flow, and its coordinates of negative weight vanish since it
tends to `q`; so its coordinates are `e^{-s} z` for a fixed `z`. A function `G` differentiable at
`q` with `G q = 0` is `O(‖z‖)` near `q` in these coordinates, so `G (Φ_s y) = O(e^{-s})` as
`s → ∞` (`TauCeti.IsAdaptedPseudoGradient.isBigO_comp_flow_atTop`). Reversing the flow gives
`G (Φ_s y) = O(e^{s})` as `s → -∞` when `y` lies on the unstable manifold of a critical point
(`TauCeti.IsAdaptedPseudoGradient.isBigO_comp_flow_atBot`). The integrand is such a function
`G = φ(·)(X ·)`, which vanishes at the critical points, where `X` does. Hence it is integrable
(`TauCeti.IsAdaptedPseudoGradient.integrable_orbitIntegrand`), and the orbit integral is linear
in `φ` (`TauCeti.IsAdaptedPseudoGradient.orbitIntegralₗ`).

**Closed forms.** When `φ` is closed, the orbit integral is the integral of `φ` along the homotopy
class of the path from `p` to `q` traced by the trajectory, so it only depends on that class
(`TauCeti.IsAdaptedPseudoGradient.orbitIntegral_eq_pathClassIntegral`).

**The fundamental theorem of calculus.** For the differential of a function `ψ`, the orbit integral
is the difference `ψ(q) - ψ(p)` of the values at the ends of the trajectory
(`TauCeti.IsAdaptedPseudoGradient.orbitIntegral_mextDerivₗ`). For a smooth function `φ ≥ 0`
positive at a regular point `y` of `f`, the orbit integral of `φ df` through `y` is negative, since
`f` decreases along `X`
(`TauCeti.IsAdaptedPseudoGradient.orbitIntegral_funSMulₗ_mextDerivₗ_lt_zero`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `orbitIntegral`: the integral of a `1`-form along the orbit of a point.
* `orbitIntegralₗ`: the same, as a linear map on smooth `1`-forms.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `isBigO_comp_flow_atTop`, `isBigO_comp_flow_atBot`: a function differentiable at a critical
  point and vanishing there decays exponentially along the orbits converging to it.
* `integrable_orbitIntegrand`: a smooth `1`-form evaluated on the velocity of an orbit is
  integrable over the line.
* `orbitIntegral_flow`: the orbit integral is the same at all points of an orbit.
* `orbitIntegral_eq_zero_of_forall_apply_flow_eq_zero`: the orbit integral of a `1`-form vanishes
  along an orbit on which the form vanishes.
* `intervalIntegral_orbitIntegrand`: over a bounded time interval, the integral of the integrand is
  the line integral of the form along the orbit.
* `orbitIntegral_eq_pathClassIntegral`: the orbit integral of a closed form is its integral along
  the homotopy class of the path traced by the trajectory.
* `orbitIntegral_mextDerivₗ`: the orbit integral of an exact form `dψ` along a trajectory from `p`
  to `q` is `ψ(q) - ψ(p)`.
* `intervalIntegral_orbitIntegrand_of_isPrimitiveOn`,
  `integral_Ioi_orbitIntegrand_of_isPrimitiveOn`, `integral_Iic_orbitIntegrand_of_isPrimitiveOn`:
  the local version, for a piece of an orbit inside the domain of a primitive `g` of `φ`, with
  `hasDerivAt_comp_flow_of_isPrimitiveOn` computing the derivative of `g` along the orbit.
* `orbitIntegral_funSMulₗ_mextDerivₗ_lt_zero`: the orbit integral of `φ df`, for a smooth
  `φ ≥ 0` positive at a regular point of `f`, is negative there.

## References

* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (integration
  over the unstable manifolds).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.1 (the flow near a critical point).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### Exponential decay along an orbit -/

section Decay

variable {hX : IsAdaptedPseudoGradient f X} {c y : M} {G : M → ℝ}

/-- **Exponential decay near the end of an orbit.** If `y` lies on the stable manifold of `c` and
`G` is differentiable at `c` with `G c = 0`, then `G (Φ_s y) = O(e^{-s})` as `s → ∞`. -/
theorem isBigO_comp_flow_atTop (hy : y ∈ hX.flow.stableSet c)
    (hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) G c) (hGc : G c = 0) :
    (fun s ↦ G (hX.flow s y)) =O[atTop] fun s ↦ Real.exp (-s) := by
  obtain ⟨φ, hφ⟩ := hX.exists_morseChart c (hX.mfderiv_eq_zero_of_mem_stableSet hy)
  obtain ⟨ρ, hρ, hcontr⟩ := hX.exists_forall_coord_flow_eq_exp_smul φ hφ
  obtain ⟨T, hT, hTρ⟩ :=
    ((Flow.mem_stableSet.1 hy).eventually (φ.eventually_mem_source_norm_coord_lt hρ)).exists
  set z := φ.coord (φ.toChart (hX.flow T y))
  -- After the time `T` the orbit has coordinates `e^{-u} z`.
  have hflow (u : ℝ) (hu : 0 ≤ u) :
      hX.flow (u + T) y = φ.toChart.symm (φ.coord.symm (Real.exp (-u) • z)) := by
    obtain ⟨hsrc, hcoord⟩ := hcontr _ ((Flow.apply_mem_stableSet_iff _ _).2 hy) hT hTρ u hu
    rw [Flow.map_add, ← hcoord, φ.toChart_symm_coord_symm_coord hsrc]
  -- In the chart, `G` vanishes at the centre and is differentiable there, so it is `O(‖w‖)`.
  set H : (Fin (Module.finrank ℝ E) → ℝ) → ℝ := fun w ↦ G (φ.toChart.symm (φ.coord.symm w))
  have h0 : (0 : E) ∈ φ.toChart.target := φ.apply_self ▸ φ.toChart.map_source φ.mem_source
  have hH : DifferentiableAt ℝ H 0 := by
    have hs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm (φ.coord.symm 0) := by
      rw [map_zero]
      exact (contMDiffAt_symm_of_mem_maximalAtlas φ.mem_maximalAtlas h0).mdifferentiableAt
        (by simp)
    have hGs : DifferentiableAt ℝ (G ∘ φ.toChart.symm) (φ.coord.symm 0) := by
      rw [← mdifferentiableAt_iff_differentiableAt]
      exact (φ.toChart_symm_coord_symm_zero ▸ hG).comp _ hs
    exact hGs.comp 0 (LinearEquiv.toContinuousLinearEquiv φ.coord.symm).differentiableAt
  have hH0 : H 0 = 0 := by simp only [H, φ.toChart_symm_coord_symm_zero, hGc]
  have hO : H =O[𝓝 0] fun w ↦ w := by simpa [hH0] using hH.isBigO_sub
  have hz : Tendsto (fun u : ℝ ↦ Real.exp (-u) • z) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const z
  have hzO : (fun u : ℝ ↦ Real.exp (-u) • z) =O[atTop] fun u ↦ Real.exp (-u) :=
    IsBigO.of_bound ‖z‖ (Eventually.of_forall fun u ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm])
  have hshift : (fun u ↦ G (hX.flow (u + T) y)) =O[atTop] fun u ↦ Real.exp (-u) := by
    refine IsBigO.congr' ((hO.comp_tendsto hz).trans hzO) ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 0] with u hu
    simp only [Function.comp_apply, H, hflow u hu]
  -- Shift the time back by `T`.
  have h := hshift.comp_tendsto (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
  refine (h.congr' (Eventually.of_forall fun s ↦ ?_) EventuallyEq.rfl).trans
    (IsBigO.of_bound (Real.exp T) (Eventually.of_forall fun s ↦ ?_))
  · simp
  · simp only [Function.comp_apply, id_eq, neg_add_rev, neg_neg, Real.exp_add]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_comm]

/-- **Exponential decay near the start of an orbit.** If `y` lies on the unstable manifold of `c`
and `G` is differentiable at `c` with `G c = 0`, then `G (Φ_s y) = O(e^{s})` as `s → -∞`. -/
theorem isBigO_comp_flow_atBot (hf : IsMorse 𝓘(ℝ, E) f) (hy : y ∈ hX.flow.unstableSet c)
    (hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) G c) (hGc : G c = 0) :
    (fun s ↦ G (hX.flow s y)) =O[atBot] fun s ↦ Real.exp s := by
  rw [hX.unstableSet_eq_stableSet_neg hf] at hy
  have h := (isBigO_comp_flow_atTop (hX := hX.neg hf) hy hG hGc).comp_tendsto
    tendsto_neg_atBot_atTop
  simpa [Function.comp_def, hX.neg_flow hf] using h

end Decay

/-! ### The orbit integral -/

variable (hX : IsAdaptedPseudoGradient f X)

/-- The **integrand of the orbit integral**: the `1`-form `φ` evaluated, at the point `Φ_s y` of the
orbit of `y`, on the velocity `X (Φ_s y)` of the orbit. -/
def orbitIntegrand (φ : SmoothForm 𝓘(ℝ, E) M ℝ 1) (y : M) (s : ℝ) : ℝ :=
  φ.val (hX.flow s y) fun _ ↦ X (hX.flow s y)

/-- The **orbit integral** of a `1`-form `φ` through `y`: the integral of `φ` over the trajectory
of `X` through `y`, oriented in the direction of `X`,
`∫_{-∞}^{∞} φ(Φ_s y)(X(Φ_s y)) ds`. For a Morse function the integrand is integrable
(`TauCeti.IsAdaptedPseudoGradient.integrable_orbitIntegrand`). -/
def orbitIntegral (φ : SmoothForm 𝓘(ℝ, E) M ℝ 1) (y : M) : ℝ :=
  ∫ s, hX.orbitIntegrand φ y s

variable {hX}

/-- The orbit integrand at time `s` is `φ` evaluated, at `Φ_s y`, on `X (Φ_s y)`. -/
@[simp]
theorem orbitIntegrand_apply (φ : SmoothForm 𝓘(ℝ, E) M ℝ 1) (y : M) (s : ℝ) :
    hX.orbitIntegrand φ y s = φ.val (hX.flow s y) fun _ ↦ X (hX.flow s y) :=
  (rfl)

/-- The orbit integral is the integral of the orbit integrand. -/
theorem orbitIntegral_def (φ : SmoothForm 𝓘(ℝ, E) M ℝ 1) (y : M) :
    hX.orbitIntegral φ y = ∫ s, hX.orbitIntegrand φ y s :=
  (rfl)

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
/-- Evaluated on the vector field `X`, a smooth `1`-form is a function differentiable everywhere. -/
private theorem mdifferentiableAt_apply (hX : IsAdaptedPseudoGradient f X)
    (φ : SmoothForm 𝓘(ℝ, E) M ℝ 1) (z : M) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun x ↦ φ.val x fun _ ↦ X x) z :=
  φ.mdifferentiableAt_apply_vectorField fun _ ↦ (hX.contMDiff z).mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
/-- A `1`-form evaluated on `X` vanishes at the critical points, where `X` does. -/
private theorem apply_eq_zero_of_mfderiv_eq_zero (hX : IsAdaptedPseudoGradient f X)
    (φ : SmoothForm 𝓘(ℝ, E) M ℝ 1) {z : M} (hz : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0) :
    (φ.val z fun _ ↦ X z) = 0 := by
  rw [hX.eq_zero_of_mfderiv_eq_zero hz]
  exact (φ.val z).map_coord_zero 0 rfl

/-- Starting an orbit at `Φ_t y` instead of `y` shifts the orbit integrand by the time `t`. -/
theorem orbitIntegrand_flow (φ : SmoothForm 𝓘(ℝ, E) M ℝ 1) (t : ℝ) (y : M) (s : ℝ) :
    hX.orbitIntegrand φ (hX.flow t y) s = hX.orbitIntegrand φ y (s + t) := by
  rw [orbitIntegrand_apply, orbitIntegrand_apply, hX.flow.map_add]

/-- **The orbit integral depends only on the orbit**: it is the same at `y` and at `Φ_t y`. -/
@[simp]
theorem orbitIntegral_flow (φ : SmoothForm 𝓘(ℝ, E) M ℝ 1) (t : ℝ) (y : M) :
    hX.orbitIntegral φ (hX.flow t y) = hX.orbitIntegral φ y := by
  simp only [orbitIntegral_def, orbitIntegrand_flow]
  exact integral_add_right_eq_self _ t

/-- The orbit integral of a `1`-form vanishes along every orbit on which the form vanishes. -/
theorem orbitIntegral_eq_zero_of_forall_apply_flow_eq_zero {φ : SmoothForm 𝓘(ℝ, E) M ℝ 1} {y : M}
    (hy : ∀ s, φ.val (hX.flow s y) = 0) :
    hX.orbitIntegral φ y = 0 := by
  rw [orbitIntegral_def]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)).trans (integral_zero ℝ ℝ)
  simp [orbitIntegrand_apply, hy s]

/-- The orbit integrand is continuous. -/
theorem continuous_orbitIntegrand (φ : SmoothForm 𝓘(ℝ, E) M ℝ 1) (y : M) :
    Continuous (hX.orbitIntegrand φ y) :=
  continuous_iff_continuousAt.2 fun s ↦
    (mdifferentiableAt_apply hX φ _).continuousAt.comp
      (hX.isMIntegralCurve_flow y s).continuousAt

/-- **The orbit integrand is integrable.** For a Morse function, a smooth `1`-form evaluated on
the velocity of an orbit is integrable over the line. -/
theorem integrable_orbitIntegrand (hf : IsMorse 𝓘(ℝ, E) f) (φ : SmoothForm 𝓘(ℝ, E) M ℝ 1)
    (y : M) : Integrable (hX.orbitIntegrand φ y) := by
  obtain ⟨p, hp, hpy⟩ := hX.exists_tendsto_atBot y
  obtain ⟨q, hq, hqy⟩ := hX.exists_tendsto_atTop y
  refine (continuous_orbitIntegrand φ y).locallyIntegrable.integrable_of_isBigO_atBot_atTop
    (isBigO_comp_flow_atBot hf (Flow.mem_unstableSet.2 hpy) (mdifferentiableAt_apply hX φ p)
      (apply_eq_zero_of_mfderiv_eq_zero hX φ hp))
    ⟨Iic 0, Iic_mem_atBot 0, integrableOn_exp_Iic 0⟩
    (isBigO_comp_flow_atTop (Flow.mem_stableSet.2 hqy) (mdifferentiableAt_apply hX φ q)
      (apply_eq_zero_of_mfderiv_eq_zero hX φ hq))
    ⟨Ioi 0, Ioi_mem_atTop 0, by simpa using exp_neg_integrableOn_Ioi 0 one_pos⟩

variable (hX) in
/-- The **orbit integral as a linear map** on smooth `1`-forms, for a Morse function, where the
integrands are integrable (`TauCeti.IsAdaptedPseudoGradient.integrable_orbitIntegrand`). -/
def orbitIntegralₗ (hf : IsMorse 𝓘(ℝ, E) f) (y : M) : SmoothForm 𝓘(ℝ, E) M ℝ 1 →ₗ[ℝ] ℝ where
  toFun φ := hX.orbitIntegral φ y
  map_add' φ ψ := by
    rw [orbitIntegral, orbitIntegral, orbitIntegral, ← integral_add
      (integrable_orbitIntegrand hf φ y) (integrable_orbitIntegrand hf ψ y)]
    simp only [orbitIntegrand_apply, Submodule.coe_add, Pi.add_apply,
      add_apply]
  map_smul' a φ := by
    rw [orbitIntegral, orbitIntegral, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    simp only [orbitIntegrand_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_apply, smul_eq_mul]

/-- The linear map `TauCeti.IsAdaptedPseudoGradient.orbitIntegralₗ` is the orbit integral. -/
@[simp]
theorem orbitIntegralₗ_apply (hf : IsMorse 𝓘(ℝ, E) f) (y : M) (φ : SmoothForm 𝓘(ℝ, E) M ℝ 1) :
    hX.orbitIntegralₗ hf y φ = hX.orbitIntegral φ y :=
  (rfl)

/-- Over a bounded time interval, the integral of the orbit integrand of `φ` through `y` is the line
integral of `φ` along the orbit `s ↦ Φ_s y`, whose velocity is `X`. -/
theorem intervalIntegral_orbitIntegrand (φ : SmoothForm 𝓘(ℝ, E) M ℝ 1) (y : M) (a b : ℝ) :
    ∫ s in a..b, hX.orbitIntegrand φ y s =
      pathIntegral (φ : RoughForm 𝓘(ℝ, E) M ℝ 1) (fun s ↦ hX.flow s y) a b := by
  have hvel (s : ℝ) : Manifold.curveVelocity 𝓘(ℝ, E) (fun s ↦ hX.flow s y) s = X (hX.flow s y) := by
    rw [Manifold.curveVelocity_apply, ((hX.isMIntegralCurve_flow y) s).mfderiv]
    exact one_smul ℝ _
  simp only [pathIntegral_def, orbitIntegrand_apply, hvel]

/-- **The orbit integral of a closed form is the integral along the path class of the orbit.** For a
Morse function and a point `y` on a trajectory from `p` to `q`, the orbit integral through `y` of a
closed `1`-form `φ` is the integral of `φ` along the homotopy class of the path from `p` to `q`
traced by the trajectory. So it only depends on that homotopy class. -/
theorem orbitIntegral_eq_pathClassIntegral (hf : IsMorse 𝓘(ℝ, E) f)
    {φ : SmoothForm 𝓘(ℝ, E) M ℝ 1} (hφ : φ ∈ closedForms 𝓘(ℝ, E) M 1) {p q y : M}
    (hp : y ∈ hX.flow.unstableSet p) (hq : y ∈ hX.flow.stableSet q) :
    hX.orbitIntegral φ y =
      pathClassIntegral (φ : RoughForm 𝓘(ℝ, E) M ℝ 1) (.mk (Flow.connectingPath hp hq)) := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 fun s ↦ hX.flow s y :=
    (hX.contMDiff_flow_uncurry.comp (contMDiff_id.prodMk contMDiff_const)).of_le (by simp)
  refine tendsto_nhds_unique
    (intervalIntegral_tendsto_integral (integrable_orbitIntegrand hf φ y) tendsto_neg_atTop_atBot
      tendsto_id) ?_
  simp only [intervalIntegral_orbitIntegrand]
  exact tendsto_pathIntegral_pathClassIntegral (φ.isSmoothForm.of_le (by simp))
    ((mem_closedForms _ φ).1 hφ) hγ (Flow.connectingPath_apply_sigmoid hp hq)
    tendsto_neg_atTop_atBot tendsto_id

/-- **The fundamental theorem of calculus along a trajectory.** For a Morse function and a point
`y` on a trajectory from `p` to `q`, the orbit integral of the differential `dψ` of a function `ψ`
is the difference `ψ(q) - ψ(p)` of its values at the ends of the trajectory. -/
theorem orbitIntegral_mextDerivₗ (hf : IsMorse 𝓘(ℝ, E) f) (ψ : SmoothForm 𝓘(ℝ, E) M ℝ 0)
    {p q y : M} (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
    hX.orbitIntegral (mextDerivₗ 𝓘(ℝ, E) 0 ψ) y = ψ.val q 0 - ψ.val p 0 := by
  rw [orbitIntegral_eq_pathClassIntegral hf (mextDerivₗ_mem_closedForms _ 0 ψ) hy.1 hy.2,
    mextDerivₗ_apply, pathClassIntegral_mextDeriv (ψ.isSmoothForm.of_le (by simp))]

/-- Along an orbit inside an open set on which `φ` has a primitive `g`, the derivative of `g` is
the orbit integrand of `φ`. -/
theorem hasDerivAt_comp_flow_of_isPrimitiveOn {φ : SmoothForm 𝓘(ℝ, E) M ℝ 1} {g : M → ℝ}
    {U : Set M} (hg : IsPrimitiveOn φ.val g U) {y : M} {s : ℝ} (hs : hX.flow s y ∈ U) :
    HasDerivAt (fun s ↦ g (hX.flow s y)) (hX.orbitIntegrand φ y s) s := by
  have h := Manifold.hasDerivAt_comp_curve (γ := fun s ↦ hX.flow s y)
    ((hg.mdifferentiableOn _ hs).mdifferentiableAt (hg.isOpen.mem_nhds hs))
    (hX.isMIntegralCurve_flow y s)
  rwa [orbitIntegrand_apply, ← hg.mextDeriv_eq _ hs, mextDeriv_ofFunction]

/-- Between two times during which an orbit stays where `φ` has a primitive `g`, the integral of
`φ` along the orbit is the change of `g`. -/
theorem intervalIntegral_orbitIntegrand_of_isPrimitiveOn {φ : SmoothForm 𝓘(ℝ, E) M ℝ 1}
    {g : M → ℝ} {U : Set M} (hg : IsPrimitiveOn φ.val g U) {y : M} {a b : ℝ}
    (hU : ∀ s ∈ uIcc a b, hX.flow s y ∈ U) :
    ∫ s in a..b, hX.orbitIntegrand φ y s = g (hX.flow b y) - g (hX.flow a y) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hasDerivAt_comp_flow_of_isPrimitiveOn hg (hU s hs))
    ((continuous_orbitIntegrand φ y).intervalIntegrable a b)

/-- If the forward orbit of a point `y` of `W^s(q)` stays where `φ` has a primitive `g`, the
integral of `φ` along it is `g(q) - g(y)`. -/
theorem integral_Ioi_orbitIntegrand_of_isPrimitiveOn (hf : IsMorse 𝓘(ℝ, E) f)
    {φ : SmoothForm 𝓘(ℝ, E) M ℝ 1} {g : M → ℝ} {U : Set M} (hg : IsPrimitiveOn φ.val g U)
    {q y : M} (hq : q ∈ U) (hy : y ∈ hX.flow.stableSet q) (hU : ∀ s, 0 ≤ s → hX.flow s y ∈ U) :
    ∫ s in Ioi 0, hX.orbitIntegrand φ y s = g q - g y := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s (hs : 0 ≤ s) ↦ hasDerivAt_comp_flow_of_isPrimitiveOn hg (hU s hs))
    (integrable_orbitIntegrand hf φ y).integrableOn
    (((hg.mdifferentiableOn _ hq).mdifferentiableAt
      (hg.isOpen.mem_nhds hq)).continuousAt.tendsto.comp (Flow.mem_stableSet.1 hy))
  simpa only [Flow.map_zero_apply] using h

/-- If the backward orbit of a point `y` of `W^u(p)` stays where `φ` has a primitive `g`, the
integral of `φ` along it is `g(y) - g(p)`. -/
theorem integral_Iic_orbitIntegrand_of_isPrimitiveOn (hf : IsMorse 𝓘(ℝ, E) f)
    {φ : SmoothForm 𝓘(ℝ, E) M ℝ 1} {g : M → ℝ} {U : Set M} (hg : IsPrimitiveOn φ.val g U)
    {p y : M} (hp : p ∈ U) (hy : y ∈ hX.flow.unstableSet p) (hU : ∀ s, s ≤ 0 → hX.flow s y ∈ U) :
    ∫ s in Iic 0, hX.orbitIntegrand φ y s = g y - g p := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun s (hs : s ≤ 0) ↦ hasDerivAt_comp_flow_of_isPrimitiveOn hg (hU s hs))
    (integrable_orbitIntegrand hf φ y).integrableOn
    (((hg.mdifferentiableOn _ hp).mdifferentiableAt
      (hg.isOpen.mem_nhds hp)).continuousAt.tendsto.comp (Flow.mem_unstableSet.1 hy))
  simpa only [Flow.map_zero_apply] using h

/-- **The orbit integral of `φ df` is negative.** For a smooth function `φ ≥ 0` which is positive
at a regular point `y` of `f`, the orbit integral of the `1`-form `φ df` through `y` is negative:
its integrand `φ df(X)` is nowhere positive, as `f` decreases along `X`, and negative at `y`. -/
theorem orbitIntegral_funSMulₗ_mextDerivₗ_lt_zero {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hX : IsAdaptedPseudoGradient (⇑f) X} (hf : IsMorse 𝓘(ℝ, E) f)
    {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hφ : ∀ z, 0 ≤ φ z) {y : M} (hφy : 0 < φ y)
    (hy : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) :
    hX.orbitIntegral (SmoothForm.funSMulₗ φ (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f))) y <
      0 := by
  set ψ : SmoothForm 𝓘(ℝ, E) M ℝ 1 :=
    SmoothForm.funSMulₗ φ (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f))
  -- The integrand is `φ df(X)` along the orbit.
  have hψ (s : ℝ) : hX.orbitIntegrand ψ y s =
      φ (hX.flow s y) * mvfderiv 𝓘(ℝ, E) f (hX.flow s y) (X (hX.flow s y)) := by
    have hv : (fun _ : Fin 1 ↦ X (hX.flow s y)) = ![X (hX.flow s y)] :=
      funext fun i ↦ by fin_cases i; rfl
    simp only [orbitIntegrand_apply, ψ, SmoothForm.coe_funSMulₗ, _root_.smul_apply, hv,
      mextDerivₗ_zero_apply, smul_eq_mul]
    simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  have hnn : 0 ≤ fun s ↦ -hX.orbitIntegrand ψ y s := fun s ↦ by
    simp only [Pi.zero_apply]
    rw [hψ, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (hφ _) (hX.mvfderiv_apply_nonpos _)
  have h0 : (0 : ℝ) ∈ Function.support fun s ↦ -hX.orbitIntegrand ψ y s := by
    rw [Function.mem_support, hψ, Flow.map_zero_apply, neg_ne_zero]
    exact (mul_neg_of_pos_of_neg hφy (hX.mvfderiv_apply_lt_zero y hy)).ne
  have hpos := (integral_pos_iff_support_of_nonneg hnn (integrable_orbitIntegrand hf ψ y).neg).2
    ((continuous_orbitIntegrand ψ y).neg.isOpen_support.measure_pos volume ⟨0, h0⟩)
  rw [integral_neg, neg_pos] at hpos
  rwa [orbitIntegral_def]

end IsAdaptedPseudoGradient

end TauCeti
