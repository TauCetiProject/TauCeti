/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Uniqueness
public import TauCeti.Analysis.Sobolev.Homogeneous.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp

/-!
# Energy-class solutions of semilinear wave and Klein–Gordon equations

On a finite-dimensional real inner product space `E` of dimension `d`, consider the semilinear
wave equation (for `m = 0`) or Klein–Gordon equation (for `m > 0`)

`∂ₜ²u - Δu + m²u + μ|u|^{p-1}u = 0`,

for complex-valued `u`, with `μ = 1` (defocusing) or `μ = -1` (focusing). Its solutions in the
energy space `H¹ × L²` are pairs `(u, v)` of curves in `L²(E, ℂ)` on a time interval `[0, T)`
(`TauCeti.IsNLWSolution`):

* `u` is differentiable in `L²` with derivative `v`, and `v` is continuous in `L²`;
* `u` is continuous with values in `H¹`: its homogeneous Sobolev seminorm
  `‖∇u(t)‖₂ = |u(t)|_{\dot H^1}` (`MeasureTheory.Lp.eHomogeneousSobolevNorm`) is finite and
  continuous in `t`, which together with the continuity of `u` in `L²` is continuity in `H¹`;
* in dimension `d ≥ 3`, `u` lies in the space-time Lebesgue space `L^q([0, T') × E)` for every
  `T' < T`, where `q = 2(d + 1)/(d - 2)` (`TauCeti.NLW.strichartzExponent`), the diagonal
  Strichartz exponent at the regularity of the energy, which makes up Kapitanski's uniqueness class;
* the velocity satisfies the equation against Schwartz functions: for every `φ ∈ 𝓢(E, ℂ)`,

  `⟪φ, v(t)⟫ = ⟪φ, v(0)⟫ + ∫₀ᵗ (⟪Δφ, u(s)⟫ - m²⟪φ, u(s)⟫ - ∫ ⟪φ(x), N(u(s, x))⟫ dx) ds`,

  where `N(z) = μ|z|^{p-1}z` is the power nonlinearity (`TauCeti.NLW.powerNonlinearity`).

When the forcing `G(t) = -m²u(t) - μ|u(t)|^{p-1}u(t)` is a continuous curve in `L²`, the last
condition says exactly that `u` is given by Duhamel's formula

`u(t) = cos(tD) u(0) + D⁻¹ sin(tD) v(0) + ∫₀ᵗ D⁻¹ sin((t - s)D) G(s) ds`

on `[0, T)` (`TauCeti.isNLWSolution_iff_eqOn_waveDuhamelSolution`). This is the equivalence
between energy solutions and the integral equation in the case of continuous `L²` forcing, which
holds for instance when `u` is continuous in `L^{2p}`; in general the nonlinearity need not lie in
`L²`. It rests on the velocity form of the weak wave equation,
`TauCeti.eqOn_waveDuhamelSolution_iff_inner_toLp_eq`, and so on the uniqueness of weak solutions
of the linear wave equation. In particular energy solutions of the free wave equation are free
waves
(`TauCeti.IsNLWSolution.eqOn_waveCosPropagator_add_waveSinPropagator`).

Throughout, `D = √(-Δ)` is the Fourier multiplier `2π|ξ|` of the wave equation, so `cos(tD)` and
`D⁻¹ sin(tD)` are `TauCeti.waveCosPropagator` and `TauCeti.waveSinPropagator`, even for the
Klein–Gordon equation: the mass term `-m²u` is part of the forcing `G`, not absorbed into the
propagator of `√(m² - Δ)`.

## Main declarations

* `TauCeti.NLW.powerNonlinearity μ p`: the nonlinearity `z ↦ μ|z|^{p-1}z`, with
  `|μ|z|^{p-1}z| = |μ||z|^p` (`TauCeti.NLW.norm_powerNonlinearity`).
* `TauCeti.NLW.strichartzExponent E`: the exponent `2(d + 1)/(d - 2)`, which is `8` in dimension
  three (`TauCeti.NLW.strichartzExponent_eq_eight`).
* `TauCeti.IsNLWSolution μ m p T u v`: `(u, v)` is an energy-class solution on `[0, T)`; it
  restricts to every shorter interval (`TauCeti.IsNLWSolution.mono`).
* `TauCeti.isNLWSolution_iff_eqOn_waveDuhamelSolution`: for continuous `L²` forcing, the energy
  solutions are the energy-class curves given by Duhamel's formula.

## References

* J. Ginibre and G. Velo, The global Cauchy problem for the non linear Klein-Gordon equation – II,
  *Ann. Inst. H. Poincaré Anal. Non Linéaire* 6 (1989), 15–35, Corollary 2.1: the equation in the
  sense of distributions is equivalent to Duhamel's formula.
* L. Kapitanski, Global and unique weak solutions of nonlinear wave equations, *Math. Res. Lett.* 1
  (1994), 211–223, Theorem 1: the uniqueness class `C(H¹) ∩ C¹(L²) ∩ L^{2(d+1)/(d-2)}_{t,x}`.
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 3.2, Definition 3.4: strong `H¹ × L²` solutions.
-/

public section

noncomputable section

open scoped FourierTransform ComplexInnerProductSpace ENNReal SchwartzMap Laplacian
open MeasureTheory Set Module

namespace TauCeti

namespace NLW

/-! ### The power nonlinearity -/

/-- The **power nonlinearity** `μ|z|^{p-1}z` of the semilinear wave equation. For `μ > 0` it is
defocusing and for `μ < 0` focusing. -/
def powerNonlinearity (μ p : ℝ) (z : ℂ) : ℂ :=
  ((μ * ‖z‖ ^ (p - 1) : ℝ) : ℂ) * z

theorem powerNonlinearity_def (μ p : ℝ) (z : ℂ) :
    powerNonlinearity μ p z = ((μ * ‖z‖ ^ (p - 1) : ℝ) : ℂ) * z :=
  (rfl)

@[simp]
theorem powerNonlinearity_zero (μ p : ℝ) : powerNonlinearity μ p 0 = 0 := by
  simp [powerNonlinearity_def]

/-- With vanishing coupling `μ = 0` the power nonlinearity vanishes. -/
@[simp]
theorem powerNonlinearity_zero_left (p : ℝ) (z : ℂ) : powerNonlinearity 0 p z = 0 := by
  simp [powerNonlinearity_def]

/-- `|μ|z|^{p-1}z| = |μ||z|^p`, for every power `p ≠ 0`. -/
theorem norm_powerNonlinearity (μ : ℝ) {p : ℝ} (hp : p ≠ 0) (z : ℂ) :
    ‖powerNonlinearity μ p z‖ = |μ| * ‖z‖ ^ p := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Real.zero_rpow hp]
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  simp [powerNonlinearity_def, Real.rpow_sub_one hz',
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  field_simp

/-! ### The space-time exponent of the energy class -/

section Exponent

variable (E : Type*) [AddCommGroup E] [Module ℝ E]

/-- The exponent `2(d + 1)/(d - 2)` of the space-time Lebesgue norm `L^q([0, T) × E)` of the
energy class, in dimension `d = finrank ℝ E ≥ 3`. It is the diagonal exponent `q = r` of the
Strichartz estimates for the wave equation at the regularity `d/2 - (d + 1)/q = 1` of the
energy. -/
def strichartzExponent : ℝ :=
  2 * (finrank ℝ E + 1) / (finrank ℝ E - 2)

theorem strichartzExponent_def :
    strichartzExponent E = 2 * (finrank ℝ E + 1) / (finrank ℝ E - 2) :=
  (rfl)

variable {E} in
/-- In dimension three the space-time exponent of the energy class is `8`: energy solutions lie
in `L⁸_{t,x}`. -/
theorem strichartzExponent_eq_eight (hd : finrank ℝ E = 3) : strichartzExponent E = 8 := by
  rw [strichartzExponent_def, hd]
  norm_num

end Exponent

end NLW

open NLW

/-! ### Energy-class solutions -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `(u, v)` is an **energy-class solution** of the semilinear wave equation
`∂ₜ²u - Δu + m²u + μ|u|^{p-1}u = 0` on the time interval `[0, T)`, with position `u` and velocity
`v`:

* within `[0, T)`, `u` has derivative `v` in `L²`, and `v` is continuous in `L²`;
* `u` is continuous with values in `H¹`: the homogeneous Sobolev seminorm `|u(t)|_{\dot H^1}`,
  the `L²` norm of the gradient, is finite and continuous in `t ∈ [0, T)`;
* in dimension `d ≥ 3`, `∫_0^{T'} ∫_E |u(t, x)|^q dx dt < ∞` for every `T' < T`, with
  `q = 2(d + 1)/(d - 2)` (`TauCeti.NLW.strichartzExponent`);
* for every Schwartz function `φ` and `t ∈ [0, T)`,
  `⟪φ, v(t)⟫ = ⟪φ, v(0)⟫ + ∫₀ᵗ (⟪Δφ, u(s)⟫ - m²⟪φ, u(s)⟫ - ∫ ⟪φ(x), N(u(s, x))⟫ dx) ds`,
  where `N(z) = μ|z|^{p-1}z` (`TauCeti.NLW.powerNonlinearity`).

The inner integral over `E` is a Bochner integral, which is `0` where `⟪φ, μ|u(s)|^{p-1}u(s)⟫` is
not integrable. For `u(s) ∈ H¹` and powers `p` up to the energy-critical power `(d + 2)/(d - 2)`
it converges, by Sobolev's embedding. -/
structure IsNLWSolution (μ m p T : ℝ) (u v : ℝ → Lp ℂ 2 (volume : Measure E)) : Prop where
  hasDerivWithinAt : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (v t) (Ico 0 T) t
  continuousOn_velocity : ContinuousOn v (Ico 0 T)
  eHomogeneousSobolevNorm_ne_top : ∀ t ∈ Ico 0 T, Lp.eHomogeneousSobolevNorm (u t) 1 ≠ ∞
  continuousOn_eHomogeneousSobolevNorm :
    ContinuousOn (fun t ↦ (Lp.eHomogeneousSobolevNorm (u t) 1).toReal) (Ico 0 T)
  lintegral_lt_top : 3 ≤ finrank ℝ E → ∀ T' < T,
    ∫⁻ t in Ico 0 T', ∫⁻ x, ‖(u t : E → ℂ) x‖ₑ ^ strichartzExponent E < ∞
  inner_toLp_eq : ∀ φ : 𝓢(E, ℂ), ∀ t ∈ Ico 0 T, ⟪φ.toLp 2, v t⟫ = ⟪φ.toLp 2, v 0⟫ +
    ∫ s in (0 : ℝ)..t, (⟪(Δ φ).toLp 2, u s⟫ - ((m ^ 2 : ℝ) : ℂ) * ⟪φ.toLp 2, u s⟫ -
      ∫ x, ⟪φ x, powerNonlinearity μ p ((u s : E → ℂ) x)⟫)

variable {μ m p T : ℝ} {u v : ℝ → Lp ℂ 2 (volume : Measure E)}

/-- An energy-class solution on `[0, T)` is one on `[0, T')` for every `T' ≤ T`. -/
theorem IsNLWSolution.mono (hu : IsNLWSolution μ m p T u v) {T' : ℝ} (hT : T' ≤ T) :
    IsNLWSolution μ m p T' u v := by
  have hsub : Ico 0 T' ⊆ Ico 0 T := Ico_subset_Ico_right hT
  exact
    { hasDerivWithinAt := fun t ht ↦ (hu.hasDerivWithinAt t (hsub ht)).mono hsub
      continuousOn_velocity := hu.continuousOn_velocity.mono hsub
      eHomogeneousSobolevNorm_ne_top := fun t ht ↦ hu.eHomogeneousSobolevNorm_ne_top t (hsub ht)
      continuousOn_eHomogeneousSobolevNorm := hu.continuousOn_eHomogeneousSobolevNorm.mono hsub
      lintegral_lt_top := fun hd T'' hT'' ↦ hu.lintegral_lt_top hd T'' (hT''.trans_le hT)
      inner_toLp_eq := fun φ t ht ↦ hu.inner_toLp_eq φ t (hsub ht) }

/-- If `g ∈ L²` is the function `-m²w - μ|w|^{p-1}w`, then the lower-order terms of the weak
formulation, tested against a Schwartz function `φ`, are `⟪φ, g⟫`. The integral of
`⟪φ, μ|w|^{p-1}w⟫` converges, since it is the difference of those of `⟪φ, -m²w⟫` and `⟪φ, g⟫`. -/
private theorem neg_mul_inner_toLp_sub_integral_inner_powerNonlinearity
    {w g : Lp ℂ 2 (volume : Measure E)}
    (hg : (g : E → ℂ) =ᵐ[volume] fun x ↦ -((m ^ 2 : ℝ) : ℂ) * w x - powerNonlinearity μ p (w x))
    (φ : 𝓢(E, ℂ)) :
    -((m ^ 2 : ℝ) : ℂ) * ⟪φ.toLp 2, w⟫ - ∫ x, ⟪φ x, powerNonlinearity μ p (w x)⟫ =
      ⟪φ.toLp 2, g⟫ := by
  have hint (f : Lp ℂ 2 (volume : Measure E)) : Integrable fun x ↦ ⟪φ x, f x⟫ :=
    (L2.integrable_inner (φ.toLp 2) f).congr
      (by filter_upwards [φ.coeFn_toLp two_ne_zero volume] with x hx; rw [hx])
  have hN : ∫ x, ⟪φ x, powerNonlinearity μ p (w x)⟫ =
      ∫ x, (-((m ^ 2 : ℝ) : ℂ) * ⟪φ x, w x⟫ - ⟪φ x, g x⟫) := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    have : powerNonlinearity μ p (w x) = -((m ^ 2 : ℝ) : ℂ) * w x - g x := by
      rw [hx]
      ring
    rw [this, inner_sub_right, ← smul_eq_mul, inner_smul_right]
  rw [← SchwartzMap.integral_inner_eq_inner_toLp φ w,
    ← SchwartzMap.integral_inner_eq_inner_toLp φ g, hN,
    integral_sub ((hint w).const_mul _) (hint g), integral_const_mul]
  ring

/-- For continuous forcing `G = -m²u - μ|u|^{p-1}u` in `L²`, the last clause of
`TauCeti.IsNLWSolution` says exactly that `u` is given by Duhamel's formula on `[0, T)`. -/
private theorem forall_inner_toLp_eq_iff_eqOn_waveDuhamelSolution
    {G : ℝ → Lp ℂ 2 (volume : Measure E)} (hG : Continuous G)
    (hGu : ∀ t ∈ Ico 0 T, (G t : E → ℂ) =ᵐ[volume]
      fun x ↦ -((m ^ 2 : ℝ) : ℂ) * (u t : E → ℂ) x - powerNonlinearity μ p ((u t : E → ℂ) x))
    (hu : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (v t) (Ico 0 T) t) :
    (∀ φ : 𝓢(E, ℂ), ∀ t ∈ Ico 0 T, ⟪φ.toLp 2, v t⟫ = ⟪φ.toLp 2, v 0⟫ +
      ∫ s in (0 : ℝ)..t, (⟪(Δ φ).toLp 2, u s⟫ - ((m ^ 2 : ℝ) : ℂ) * ⟪φ.toLp 2, u s⟫ -
        ∫ x, ⟪φ x, powerNonlinearity μ p ((u s : E → ℂ) x)⟫)) ↔
      EqOn u (waveDuhamelSolution ℂ (u 0) (v 0) G) (Ico 0 T) := by
  rcases le_or_gt T 0 with hT | hT
  · simp [Ico_eq_empty_of_le hT]
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  rw [eqOn_waveDuhamelSolution_iff_inner_toLp_eq hG h0 hu]
  refine forall_congr' fun φ ↦ forall₂_congr fun t ht ↦ iff_of_eq ?_
  congr 2
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [← neg_mul_inner_toLp_sub_integral_inner_powerNonlinearity
    (hGu s (Set.OrdConnected.uIcc_subset inferInstance h0 ht hs)) φ]
  ring

/-- **Energy solutions satisfy Duhamel's formula**, for continuous forcing in `L²`. If `(u, v)` is
an energy-class solution on `[0, T)` and the forcing `-m²u(t) - μ|u(t)|^{p-1}u(t)` is, at every
`t ∈ [0, T)`, the value `G(t)` of a continuous curve `G` in `L²`, then on `[0, T)`

`u(t) = cos(tD) u(0) + D⁻¹ sin(tD) v(0) + ∫₀ᵗ D⁻¹ sin((t - s)D) G(s) ds`,

where `D = √(-Δ)` (`TauCeti.waveCosPropagator`, `TauCeti.waveSinPropagator`). -/
theorem IsNLWSolution.eqOn_waveDuhamelSolution (hu : IsNLWSolution μ m p T u v)
    {G : ℝ → Lp ℂ 2 (volume : Measure E)} (hG : Continuous G)
    (hGu : ∀ t ∈ Ico 0 T, (G t : E → ℂ) =ᵐ[volume]
      fun x ↦ -((m ^ 2 : ℝ) : ℂ) * (u t : E → ℂ) x - powerNonlinearity μ p ((u t : E → ℂ) x)) :
    EqOn u (waveDuhamelSolution ℂ (u 0) (v 0) G) (Ico 0 T) :=
  (forall_inner_toLp_eq_iff_eqOn_waveDuhamelSolution hG hGu hu.hasDerivWithinAt).1
    hu.inner_toLp_eq

/-- **Energy solutions are the solutions of Duhamel's formula**, for continuous forcing in `L²`.
Let `(u, v)` be an energy-class curve on `[0, T)`: `u` has derivative `v` in `L²`, `v` is
continuous, `u` is continuous with values in `H¹`, and in dimension `d ≥ 3` it lies in
`L^{2(d+1)/(d-2)}([0, T') × E)` for every `T' < T`. If the forcing
`-m²u(t) - μ|u(t)|^{p-1}u(t)` is, at every `t ∈ [0, T)`, the value `G(t)` of a continuous curve `G`
in `L²`, then `(u, v)` is an energy-class solution of
`∂ₜ²u - Δu + m²u + μ|u|^{p-1}u = 0` on `[0, T)` if and only if, on `[0, T)`,

`u(t) = cos(tD) u(0) + D⁻¹ sin(tD) v(0) + ∫₀ᵗ D⁻¹ sin((t - s)D) G(s) ds`,

where `D = √(-Δ)` (`TauCeti.waveCosPropagator`, `TauCeti.waveSinPropagator`). -/
theorem isNLWSolution_iff_eqOn_waveDuhamelSolution {G : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hG : Continuous G)
    (hGu : ∀ t ∈ Ico 0 T, (G t : E → ℂ) =ᵐ[volume]
      fun x ↦ -((m ^ 2 : ℝ) : ℂ) * (u t : E → ℂ) x - powerNonlinearity μ p ((u t : E → ℂ) x))
    (hu : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (v t) (Ico 0 T) t) (hv : ContinuousOn v (Ico 0 T))
    (hH : ∀ t ∈ Ico 0 T, Lp.eHomogeneousSobolevNorm (u t) 1 ≠ ∞)
    (hHc : ContinuousOn (fun t ↦ (Lp.eHomogeneousSobolevNorm (u t) 1).toReal) (Ico 0 T))
    (hL : 3 ≤ finrank ℝ E → ∀ T' < T,
      ∫⁻ t in Ico 0 T', ∫⁻ x, ‖(u t : E → ℂ) x‖ₑ ^ strichartzExponent E < ∞) :
    IsNLWSolution μ m p T u v ↔ EqOn u (waveDuhamelSolution ℂ (u 0) (v 0) G) (Ico 0 T) :=
  ⟨fun hsol ↦ hsol.eqOn_waveDuhamelSolution hG hGu, fun heq ↦
    ⟨hu, hv, hH, hHc, hL, (forall_inner_toLp_eq_iff_eqOn_waveDuhamelSolution hG hGu hu).2 heq⟩⟩

/-- **Energy solutions of the free wave equation are free waves.** For `m = 0` and `μ = 0`, an
energy-class solution on `[0, T)` is `u(t) = cos(tD) u(0) + D⁻¹ sin(tD) v(0)` there, where
`D = √(-Δ)`. -/
theorem IsNLWSolution.eqOn_waveCosPropagator_add_waveSinPropagator
    (hu : IsNLWSolution 0 0 p T u v) :
    EqOn u (fun t ↦ waveCosPropagator ℂ t (u 0) + waveSinPropagator ℂ t (v 0)) (Ico 0 T) := by
  intro t ht
  rw [hu.eqOn_waveDuhamelSolution (G := 0) continuous_zero (fun _ _ ↦ ?_) ht,
    waveDuhamelSolution_zero_forcing]
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx
  rw [Pi.zero_apply, hx]
  simp

end TauCeti
