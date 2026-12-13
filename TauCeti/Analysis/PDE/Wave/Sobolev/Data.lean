/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Strichartz.HomogeneousSobolev
public import TauCeti.Analysis.PDE.Wave.Propagator
import TauCeti.Analysis.Fourier.Bernstein
import TauCeti.Analysis.PDE.Strichartz.HomogeneousBesov
import TauCeti.Analysis.PDE.Wave.MixedNorm
import TauCeti.Analysis.PDE.Wave.Sobolev.Strichartz
import TauCeti.Analysis.PDE.Wave.TimeExponentTwo

/-!
# Wave evolutions of data in homogeneous Sobolev spaces

On a nontrivial real inner product space `E` of dimension `n`, let `D = √(-Δ)` and let `Pⱼ`,
`j ∈ ℤ`, be the homogeneous Littlewood–Paley blocks built from a bump function `φ`. The free wave
equation `∂ₜ²u = Δu` with data `u(0) = f` and `∂ₜu(0) = g` in `L²` is solved by
`u(t) = cos(tD) f + D⁻¹ sin(tD) g` (`TauCeti.waveCosPropagator`, `TauCeti.waveSinPropagator`). For a
wave-admissible pair `(q, r)` with `r < ∞` and scaling-critical regularity `γ`, it satisfies the
Strichartz estimate with the norms of the data in the homogeneous Sobolev spaces `\dot H^γ` and
`\dot H^{γ - 1}`, in their Littlewood–Paley form
(`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum_sq_rpow` and its companions).

This file treats data in these Sobolev spaces themselves, `\dot H^γ = \dot B^γ_{2,2}`
(`TauCeti.HomogeneousBesovSpace`), which are spaces of tempered distributions modulo those with
spectrum at the origin, not of `L²` functions; for `γ ≠ 0` they contain data that are not `L²`
functions (through their low frequencies for `γ > 0`, their high frequencies for `γ < 0`), so
`cos(tD)` and `D⁻¹ sin(tD)` have no a priori meaning on them. For
`f ∈ \dot H^γ` and `g ∈ \dot H^{γ - 1}` the file considers the dyadic series

`∑ⱼ cos(tD) Pⱼ f` and `∑ⱼ D⁻¹ sin(tD) Pⱼ g`,

whose pieces are the evolutions of the `L²` blocks of the data, and shows that these series
converge in `L^q_t L^r_x` along the finite sets of scales, to some `U : ℝ → L^r`, with

`‖U‖_{L^q_t L^r_x} ≤ C ‖f‖_{\dot H^γ}`, respectively `‖U‖_{L^q_t L^r_x} ≤ C ‖g‖_{\dot H^{γ - 1}}`,

and `C` independent of the data. When the data are `L²` functions, the limit agrees with
`cos(tD) f`, respectively `D⁻¹ sin(tD) g`, for almost every `t`, so it extends the `L²` solution of
the free wave equation. This holds at the wave-admissible pairs with `2 < q < ∞` and `r < ∞`
(`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveCosPropagator_block_sq`,
`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveSinPropagator_block_sq`), at the pairs
`(∞, r)` with `2 ≤ r < ∞` and `γ = n / 2 - n / r`
(`ContDiffBump.exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveCosPropagator_block_sq` and its
`D⁻¹ sin(tD)` counterpart), and in dimension `n ≥ 4` at the pairs `(2, r)` from the endpoint on,
with `r < ∞` and `γ = n / 2 - n / r - 1 / 2`
(`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveCosPropagator_block_sq_of_le_endpoint`
and its `D⁻¹ sin(tD)` counterpart).

At the pairs `(∞, r)` with `2 ≤ r < ∞` the series converge at every time, not only in mixed norm:
they converge in `L^r` uniformly in `t`, to continuous `U : ℝ → L^r`. The `cos(tD)` evolution of
`f ∈ \dot H^γ`, `γ = n / 2 - n / r`, attains its datum, `U(0) = ∑ⱼ Pⱼ f` in `L^r`, so that
`U(t) → ∑ⱼ Pⱼ f` in `L^r` as `t → 0`
(`ContDiffBump.exists_continuous_tendsto_iSup_eLpNorm_sub_sum_waveCosPropagator_block_sq`). The
`D⁻¹ sin(tD)` evolution of `g ∈ \dot H^{γ - 1}` has `U(0) = 0`
(`ContDiffBump.exists_continuous_tendsto_iSup_eLpNorm_sub_sum_waveSinPropagator_block_sq`), and
since `γ - 1 < n / 2` it attains the velocity `g` in the sense of distributions: for every Schwartz
function `ψ`, `t ↦ ∫ ψ(x) U(t)(x) dx` is differentiable at `0` with derivative the value at `ψ` of
the realisation of `g`
(`ContDiffBump.hasDerivAt_integral_mul_of_tendsto_sum_waveSinPropagator_block`).

These are the counterparts for `\dot B^γ_{2,2}` of the dyadic series for data in `\dot B^γ_{2,1}`
of `TauCeti.Analysis.PDE.Wave.BesovData`. Since `\dot B^γ_{2,1}` is contained in
`\dot B^γ_{2,2}`, the data here are more general, at the price of `r < ∞`, where the
Littlewood–Paley square function is bounded, and, at the pairs with `q < ∞`, of convergence in
mixed norm only. The pairs `(q, ∞)` are not covered: there the Besov space `\dot B^γ_{2,1}` is the
right space for the data, and the bound with `\dot H^{n/2}` at `(∞, ∞)` is false
(`TauCeti.not_exists_eLpNorm_top_eLpNorm_top_waveCosPropagator_add_waveSinPropagator_le`, in the
plane).

## The argument

The square-sum estimates for `L²` data
(`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum_sq_rpow`,
`ContDiffBump.exists_eLpNorm_top_eLpNorm_waveCosPropagator_le_tsum_sq_rpow`,
`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum_sq_rpow_of_le_endpoint` and their
`D⁻¹ sin(tD)` counterparts) are the hypothesis of the general convergence theorem for dyadic
series with `\dot H^σ` data,
`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow`, and both
propagators are strongly continuous in `t`. For the continuity at the pairs `(∞, r)`, the
frequency-localized estimates at every time
(`ContDiffBump.exists_eLpNorm_waveCosPropagator_littlewoodPaley_le` and its `D⁻¹ sin(tD)`
counterpart) give the square-sum estimates at every time
(`ContDiffBump.exists_forall_eLpNorm_le_tsum_sq_rpow_of_littlewoodPaley_le`), which make the series
converge uniformly in `t`
(`ContDiffBump.exists_continuous_tendsto_iSup_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow`);
each block evolves continuously in `L^r` by Bernstein's inequality
(`ContDiffBump.tendsto_eLpNorm_fourierMultiplierCLM_littlewoodPaley_sub`).

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.6 and its proof.
* M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. 120 (1998), Section 6.
-/

public section

open Filter MeasureTheory Topology TauCeti
open scoped ENNReal NNReal

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (φ : ContDiffBump (0 : E)) {r : ℝ≥0∞}

/-! ### The pairs `(q, r)` with `2 < q < ∞` -/

section Admissible

variable {q : ℝ≥0}

/-- **`cos(tD)` on data in `\dot H^γ`.** Let `(q, r)` be wave-admissible,
`2 / q + (n - 1) / r ≤ (n - 1) / 2`, with `2 < q < ∞` and `r < ∞`, and let
`γ = n / 2 - n / r - 1 / q`. There is `C` such that for every `f ∈ \dot H^γ = \dot B^γ_{2,2}` the
dyadic series `∑ⱼ cos(tD) Pⱼ f` converges in `L^q_t L^r_x` to some `U : ℝ → L^r`, with
`‖U‖_{L^q_t L^r_x} ≤ C ‖f‖_{\dot H^γ}`, and `U(t) = cos(tD) f` for almost every `t` when `f` is an
`L²` function. -/
theorem exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveCosPropagator_block_sq [Fact (1 ≤ r)]
    (hq : 2 < q) (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveCosPropagator ℂ t (f.block j))) r volume) q volume)
            atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q volume ≤ C * ‖f‖ₑ ∧
        ∀ f₀ : Lp ℂ 2 (volume : Measure E), f.toDistr = f₀ →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(waveCosPropagator ℂ t f₀) :=
  φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow
    (by exact_mod_cast one_le_two.trans hq.le) _ _
    (fun x ↦ (continuous_waveCosPropagator_apply x).aestronglyMeasurable)
    (φ.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum_sq_rpow hq hqr hr)

/-- **`D⁻¹ sin(tD)` on data in `\dot H^{γ - 1}`.** Under the hypotheses of
`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveCosPropagator_block_sq`, there is `C`
such that for every `g ∈ \dot H^{γ - 1} = \dot B^{γ - 1}_{2,2}` the dyadic series
`∑ⱼ D⁻¹ sin(tD) Pⱼ g` converges in `L^q_t L^r_x` to some `U : ℝ → L^r`, with
`‖U‖_{L^q_t L^r_x} ≤ C ‖g‖_{\dot H^{γ - 1}}`, and `U(t) = D⁻¹ sin(tD) g` for almost every `t` when
`g` is an `L²` function. -/
theorem exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveSinPropagator_block_sq [Fact (1 ≤ r)]
    (hq : 2 < q) (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ g : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1) 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveSinPropagator ℂ t (g.block j))) r volume) q volume)
            atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q volume ≤ C * ‖g‖ₑ ∧
        ∀ g₀ : Lp ℂ 2 (volume : Measure E), g.toDistr = g₀ →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(waveSinPropagator ℂ t g₀) :=
  φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow
    (by exact_mod_cast one_le_two.trans hq.le) _ _
    (fun x ↦ (continuous_waveSinPropagator_apply x).aestronglyMeasurable)
    (φ.exists_eLpNorm_eLpNorm_waveSinPropagator_le_tsum_sq_rpow hq hqr hr)

end Admissible

/-! ### The pairs `(∞, r)` -/

/-- **`cos(tD)` on data in `\dot H^γ` at the pairs `(∞, r)`.** Let `2 ≤ r < ∞` and
`γ = n / 2 - n / r`. There is `C` such that for every `f ∈ \dot H^γ = \dot B^γ_{2,2}` the dyadic
series `∑ⱼ cos(tD) Pⱼ f` converges in `L^∞_t L^r_x` to some `U : ℝ → L^r`, with
`‖U‖_{L^∞_t L^r_x} ≤ C ‖f‖_{\dot H^γ}`, and `U(t) = cos(tD) f` for almost every `t` when `f` is an
`L²` function. At `r = 2` this is the energy bound with `γ = 0`. -/
theorem exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveCosPropagator_block_sq (hr2 : 2 ≤ r)
    (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal) 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveCosPropagator ℂ t (f.block j))) r volume) ∞ volume)
            atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) ∞ volume ≤ C * ‖f‖ₑ ∧
        ∀ f₀ : Lp ℂ 2 (volume : Measure E), f.toDistr = f₀ →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(waveCosPropagator ℂ t f₀) :=
  have : Fact (1 ≤ r) := ⟨one_le_two.trans hr2⟩
  φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow le_top _ _
    (fun x ↦ (continuous_waveCosPropagator_apply x).aestronglyMeasurable)
    (φ.exists_eLpNorm_top_eLpNorm_waveCosPropagator_le_tsum_sq_rpow hr2 hr)

/-- **`D⁻¹ sin(tD)` on data in `\dot H^{γ - 1}` at the pairs `(∞, r)`.** Let `2 ≤ r < ∞` and
`γ = n / 2 - n / r`. There is `C` such that for every `g ∈ \dot H^{γ - 1} = \dot B^{γ - 1}_{2,2}`
the dyadic series `∑ⱼ D⁻¹ sin(tD) Pⱼ g` converges in `L^∞_t L^r_x` to some `U : ℝ → L^r`, with
`‖U‖_{L^∞_t L^r_x} ≤ C ‖g‖_{\dot H^{γ - 1}}`, and `U(t) = D⁻¹ sin(tD) g` for almost every `t` when
`g` is an `L²` function. -/
theorem exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveSinPropagator_block_sq (hr2 : 2 ≤ r)
    (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ g : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - 1) 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveSinPropagator ℂ t (g.block j))) r volume) ∞ volume)
            atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) ∞ volume ≤ C * ‖g‖ₑ ∧
        ∀ g₀ : Lp ℂ 2 (volume : Measure E), g.toDistr = g₀ →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(waveSinPropagator ℂ t g₀) :=
  have : Fact (1 ≤ r) := ⟨one_le_two.trans hr2⟩
  φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow le_top _ _
    (fun x ↦ (continuous_waveSinPropagator_apply x).aestronglyMeasurable)
    (φ.exists_eLpNorm_top_eLpNorm_waveSinPropagator_le_tsum_sq_rpow hr2 hr)

/-! ### Continuity in time and the initial data

At the pairs `(∞, r)` with `r < ∞` the square-sum estimates hold at every time, not only at almost
every time, and the evolutions are continuous in time for the `L^r` distance. -/

/-- **`cos(tD)` on data in `\dot H^γ`, continuously in time, attaining the datum.** Let
`2 ≤ r < ∞` and `γ = n / 2 - n / r`. There is `C` such that for every
`f ∈ \dot H^γ = \dot B^γ_{2,2}` the dyadic series `∑ⱼ cos(tD) Pⱼ f` converges in `L^r`, uniformly
in `t`, to a continuous `U : ℝ → L^r` with `‖U(t)‖_r ≤ C ‖f‖_{\dot H^γ}` for every `t`, and `U(0)`
is the sum `∑ⱼ Pⱼ f` of the blocks of `f` in `L^r`. So `U(t) → ∑ⱼ Pⱼ f` in `L^r` as `t → 0`: the
evolution attains its initial datum. -/
theorem exists_continuous_tendsto_iSup_eLpNorm_sub_sum_waveCosPropagator_block_sq
    [Fact (1 ≤ r)] (hr2 : 2 ≤ r) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal) 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E), Continuous U ∧
        Tendsto (fun s : Finset ℤ ↦ ⨆ t,
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveCosPropagator ℂ t (f.block j))) r volume) atTop
            (𝓝 0) ∧
        (∀ t, ‖U t‖ₑ ≤ C * ‖f‖ₑ) ∧
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (⇑(U 0) - ⇑(∑ j ∈ s, f.block j)) r volume) atTop
          (𝓝 0) := by
  obtain ⟨C, hC⟩ :=
    φ.exists_continuous_tendsto_iSup_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow _
      (fun t ↦ waveCosPropagator ℂ t)
      (φ.exists_forall_eLpNorm_le_tsum_sq_rpow_of_littlewoodPaley_le hr2 hr _ _
        (fun t n x ↦ (fourierMultiplierCLM_waveCosPropagator_apply t n x).symm)
        (φ.exists_eLpNorm_waveCosPropagator_littlewoodPaley_le hr2))
      fun j m hm x t₀ ↦ by
        simpa only [← fourierMultiplierCLM_waveCosPropagator_apply] using
          φ.tendsto_eLpNorm_fourierMultiplierCLM_littlewoodPaley_sub hr2 hm
            (continuous_waveCosPropagator_apply x) t₀
  refine ⟨C, fun f ↦ ?_⟩
  obtain ⟨U, hU, hunif, hle⟩ := hC f
  -- At `t = 0` the pieces are the blocks themselves.
  refine ⟨U, hU, hunif, hle, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hunif
    (fun _ ↦ zero_le) fun s ↦ le_iSup_of_le 0 (le_of_eq ?_)⟩
  simp [waveCosPropagator_zero]

/-- **`D⁻¹ sin(tD)` on data in `\dot H^{γ - 1}`, continuously in time.** Let `2 ≤ r < ∞` and
`γ = n / 2 - n / r`. There is `C` such that for every `g ∈ \dot H^{γ - 1} = \dot B^{γ - 1}_{2,2}`
the dyadic series `∑ⱼ D⁻¹ sin(tD) Pⱼ g` converges in `L^r`, uniformly in `t`, to a continuous
`U : ℝ → L^r` with `‖U(t)‖_r ≤ C ‖g‖_{\dot H^{γ - 1}}` for every `t`, and `U(0) = 0`. Since
`γ - 1 < n / 2`, `U` also attains the velocity `g` in the sense of distributions
(`ContDiffBump.hasDerivAt_integral_mul_of_tendsto_sum_waveSinPropagator_block`). -/
theorem exists_continuous_tendsto_iSup_eLpNorm_sub_sum_waveSinPropagator_block_sq
    [Fact (1 ≤ r)] (hr2 : 2 ≤ r) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ g : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - 1) 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E), Continuous U ∧
        Tendsto (fun s : Finset ℤ ↦ ⨆ t,
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveSinPropagator ℂ t (g.block j))) r volume) atTop
            (𝓝 0) ∧
        (∀ t, ‖U t‖ₑ ≤ C * ‖g‖ₑ) ∧ U 0 = 0 := by
  obtain ⟨C, hC⟩ :=
    φ.exists_continuous_tendsto_iSup_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow _
      (fun t ↦ waveSinPropagator ℂ t)
      (φ.exists_forall_eLpNorm_le_tsum_sq_rpow_of_littlewoodPaley_le hr2 hr _ _
        (fun t n x ↦ (fourierMultiplierCLM_waveSinPropagator_apply t n x).symm)
        (φ.exists_eLpNorm_waveSinPropagator_littlewoodPaley_le hr2))
      fun j m hm x t₀ ↦ by
        simpa only [← fourierMultiplierCLM_waveSinPropagator_apply] using
          φ.tendsto_eLpNorm_fourierMultiplierCLM_littlewoodPaley_sub hr2 hm
            (continuous_waveSinPropagator_apply x) t₀
  refine ⟨C, fun g ↦ ?_⟩
  obtain ⟨U, hU, hunif, hle⟩ := hC g
  refine ⟨U, hU, hunif, hle, ?_⟩
  -- At `t = 0` every partial sum vanishes, so the uniform convergence forces `‖U(0)‖_r = 0`.
  have h0 : Tendsto (fun _ : Finset ℤ ↦ ‖U 0‖ₑ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hunif (fun _ ↦ zero_le)
      fun s ↦ le_iSup_of_le 0 (le_of_eq ?_)
  · exact eNorm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h0)
  simp only [waveSinPropagator_zero, zero_apply, Finset.sum_const_zero, Lp.eNorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx
  rw [Pi.sub_apply, hx, Pi.zero_apply, sub_zero]

/-! ### The pairs `(2, r)` -/

omit [Nontrivial E] in
/-- **`cos(tD)` on data in `\dot H^γ` at the pairs `(2, r)`.** Let `E` have dimension `n ≥ 4`,
let `1 + (n - 1) / r ≤ (n - 1) / 2` with `r < ∞`, the endpoint exponent included, and let
`γ = n / 2 - n / r - 1 / 2`. There is `C` such that for every `f ∈ \dot H^γ = \dot B^γ_{2,2}` the
dyadic series `∑ⱼ cos(tD) Pⱼ f` converges in `L²_t L^r_x` to some `U : ℝ → L^r`, with
`‖U‖_{L²_t L^r_x} ≤ C ‖f‖_{\dot H^γ}`, and `U(t) = cos(tD) f` for almost every `t` when `f` is an
`L²` function. -/
theorem exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveCosPropagator_block_sq_of_le_endpoint
    [Fact (1 ≤ r)] (hn : 3 < Module.finrank ℝ E)
    (hr : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤ ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hr_top : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - 2⁻¹) 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveCosPropagator ℂ t (f.block j))) r volume) 2 volume)
            atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) 2 volume ≤ C * ‖f‖ₑ ∧
        ∀ f₀ : Lp ℂ 2 (volume : Measure E), f.toDistr = f₀ →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(waveCosPropagator ℂ t f₀) :=
  φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow one_le_two _ _
    (fun x ↦ (continuous_waveCosPropagator_apply x).aestronglyMeasurable)
    (φ.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum_sq_rpow_of_le_endpoint hn hr hr_top)

omit [Nontrivial E] in
/-- **`D⁻¹ sin(tD)` on data in `\dot H^{γ - 1}` at the pairs `(2, r)`.** Under the hypotheses of
`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveCosPropagator_block_sq_of_le_endpoint`,
there is `C` such that for every `g ∈ \dot H^{γ - 1} = \dot B^{γ - 1}_{2,2}` the dyadic series
`∑ⱼ D⁻¹ sin(tD) Pⱼ g` converges in `L²_t L^r_x` to some `U : ℝ → L^r`, with
`‖U‖_{L²_t L^r_x} ≤ C ‖g‖_{\dot H^{γ - 1}}`, and `U(t) = D⁻¹ sin(tD) g` for almost every `t` when
`g` is an `L²` function. -/
theorem exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveSinPropagator_block_sq_of_le_endpoint
    [Fact (1 ≤ r)] (hn : 3 < Module.finrank ℝ E)
    (hr : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤ ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hr_top : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ g : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - 2⁻¹ - 1) 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveSinPropagator ℂ t (g.block j))) r volume) 2 volume)
            atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) 2 volume ≤ C * ‖g‖ₑ ∧
        ∀ g₀ : Lp ℂ 2 (volume : Measure E), g.toDistr = g₀ →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(waveSinPropagator ℂ t g₀) :=
  φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow one_le_two _ _
    (fun x ↦ (continuous_waveSinPropagator_apply x).aestronglyMeasurable)
    (φ.exists_eLpNorm_eLpNorm_waveSinPropagator_le_tsum_sq_rpow_of_le_endpoint hn hr hr_top)

end ContDiffBump
