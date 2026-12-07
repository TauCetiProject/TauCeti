/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.HomogeneousSobolev
public import TauCeti.Analysis.PDE.Wave.TimeExponentTwo
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.PDE.Wave.Sobolev.Strichartz
import TauCeti.MeasureTheory.Function.Lp.MixedNorm

/-!
# Strichartz estimates for the wave equation with the homogeneous Sobolev seminorm

On a nontrivial finite-dimensional real inner product space `E` of dimension `n`, let `D = √(-Δ)`,
let `W₊(t) = exp(itD)` be the half-wave propagator (`TauCeti.halfWavePropagator`) and
`W₋(t) = W₊(-t)`. Let `(q, r)` be wave-admissible, `2 / q + (n - 1) / r ≤ (n - 1) / 2`, with
`2 ≤ q ≤ ∞` and `r < ∞`, and let `γ = n / 2 - n / r - 1 / q` be its scaling-critical regularity.
This file proves the **Strichartz estimates on the whole time line with data in `\dot H^γ`**,
measured by the Fourier-side seminorm `|f|_{\dot H^γ} = ‖ ‖2πξ‖^γ 𝓕 f ‖_{L²}`
(`MeasureTheory.Lp.eHomogeneousSobolevNorm`): for all `f, g ∈ L²(E)`,

* `‖W±(t) f‖_{L^q_t L^r_x} ≤ C |f|_{\dot H^γ}`;
* `‖cos(tD) f + D⁻¹ sin(tD) g‖_{L^q_t L^r_x} ≤ C (|f|_{\dot H^γ} + |g|_{\dot H^{γ - 1}})` for the
  solution of the free wave equation `∂ₜ²u = Δu` with `u(0) = f` and `∂ₜu(0) = g`;
* the same bound on every interval of times containing `0` for every strong solution of the free
  equation, with `f = u(0)` and `g = ∂ₜu(0)`, and a constant independent of the interval.

For `2 ≤ q < ∞` these are
`TauCeti.exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm` and its companions,
and for the pairs `(∞, r)`, `2 ≤ r < ∞`, where `γ = n / 2 - n / r`, they are the `top` versions,
such as `TauCeti.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm`. At
`q = 2` admissibility forces `n ≥ 4`, and the pairs `(2, r)` include the Keel–Tao endpoint
`r = 2 (n - 1) / (n - 3)`; in dimension `4` this is the pair `(2, 6)` with `γ = 5 / 6`
(`TauCeti.exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm_of_finrank_eq_four`).
At the energy pair `(∞, 2)` the regularity is `γ = 0`, and
`|f|_{\dot H^0} = ‖f‖₂`. These are the estimates of Tao, Theorem 2.6, for finite `r`. No
constant depends on `f` or `g`; the seminorms may be infinite, in which case the bounds are void.
At `r = ∞` the Besov estimates of `TauCeti.Analysis.PDE.Wave.HomogeneousStrichartz` remain the
statement, since `\dot H^{n/2}` is not contained in `L^∞`.

## The argument

The same estimates with the Littlewood–Paley form `(∑ⱼ 2^{2jγ} ‖Pⱼ f‖₂²)^{1/2}` of the norm on the
right are `TauCeti.Analysis.PDE.Wave.Sobolev.Strichartz` and, at `q = 2`,
`TauCeti.Analysis.PDE.Wave.TimeExponentTwo`, for the cutoffs of any bump function. By Plancherel's
theorem that form is bounded by `C |f|_{\dot H^γ}`
(`ContDiffBump.exists_tsum_sq_rpow_le_mul_eHomogeneousSobolevNorm`), since the cutoff at scale
`2^j` lives where `2π‖ξ‖ ≈ 2^j`.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.6.
* M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. 120 (1998), Section 6.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {q : ℝ≥0} {r : ℝ≥0∞}

/-- A bound by the Littlewood–Paley form of the `\dot H^s` norm, for the cutoffs of a bump function
`φ`, is a bound by the seminorm `|f|_{\dot H^s}`. -/
private theorem exists_le_mul_eHomogeneousSobolevNorm_of_le_tsum_sq_rpow
    {X : Lp ℂ 2 (volume : Measure E) → ℝ≥0∞} {s : ℝ} (φ : ContDiffBump (0 : E))
    (h : ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f, X f ≤ C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) *
        ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) :
    ∃ C : ℝ≥0, ∀ f, X f ≤ C * Lp.eHomogeneousSobolevNorm f s := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C₁, hC₁⟩ := φ.exists_tsum_sq_rpow_le_mul_eHomogeneousSobolevNorm (F := ℂ) s
  have hm (j : ℤ) := (φ.memLp_ofReal_littlewoodPaley j ∞).coeFn_toLp
  refine ⟨C * C₁, fun f ↦ (hC _ hm f).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact hC₁ _ hm f

/-- The two-datum form of `exists_le_mul_eHomogeneousSobolevNorm_of_le_tsum_sq_rpow`: a bound by
the sum of the Littlewood–Paley forms of the `\dot H^s` and `\dot H^{s'}` norms of two data is a
bound by `|f|_{\dot H^s} + |g|_{\dot H^{s'}}`. -/
private theorem exists_le_mul_eHomogeneousSobolevNorm_add_of_le_tsum_sq_rpow
    {X : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E) → ℝ≥0∞} {s s' : ℝ}
    (φ : ContDiffBump (0 : E))
    (h : ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f g, X f g ≤ C * ((∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) *
          ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) +
        (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s') *
          ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ) ^ 2) ^ (2⁻¹ : ℝ))) :
    ∃ C : ℝ≥0, ∀ f g, X f g ≤
      C * (Lp.eHomogeneousSobolevNorm f s + Lp.eHomogeneousSobolevNorm g s') := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C₁, hC₁⟩ := φ.exists_tsum_sq_rpow_le_mul_eHomogeneousSobolevNorm (F := ℂ) s
  obtain ⟨C₂, hC₂⟩ := φ.exists_tsum_sq_rpow_le_mul_eHomogeneousSobolevNorm (F := ℂ) s'
  have hm (j : ℤ) := (φ.memLp_ofReal_littlewoodPaley j ∞).coeFn_toLp
  refine ⟨C * (C₁ + C₂), fun f g ↦ (hC _ hm f g).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  calc _ ≤ C₁ * Lp.eHomogeneousSobolevNorm f s + C₂ * Lp.eHomogeneousSobolevNorm g s' :=
        add_le_add (hC₁ _ hm f) (hC₂ _ hm g)
    _ ≤ (C₁ + C₂ : ℝ≥0) * Lp.eHomogeneousSobolevNorm f s +
          (C₁ + C₂ : ℝ≥0) * Lp.eHomogeneousSobolevNorm g s' := by
        gcongr
        exacts [le_self_add, le_add_self]
    _ = _ := (mul_add _ _ _).symm

/-- The bump function equal to `1` on the unit ball and supported in the ball of radius `2`, used
to transfer the Littlewood–Paley form of the estimates. -/
private def bump : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩

/-! ### Pairs with finite time exponent -/

/-- **The Strichartz estimate for the half-wave propagator with the `\dot H^γ` seminorm.** Let `E`
be nontrivial of dimension `n`, let `(q, r)` be wave-admissible,
`2 / q + (n - 1) / r ≤ (n - 1) / 2`, with `2 ≤ q < ∞` and `r < ∞`, and let
`γ = n / 2 - n / r - 1 / q`. There is `C` such that for every `f ∈ L²(E)`,

`‖W₊(t) f‖_{L^q_t L^r_x} ≤ C |f|_{\dot H^γ}`. -/
theorem exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm [Nontrivial E]
    (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t f) r volume) q volume ≤
        C * Lp.eHomogeneousSobolevNorm f ((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) := by
  rcases hq.lt_or_eq with hq | rfl
  · exact exists_le_mul_eHomogeneousSobolevNorm_of_le_tsum_sq_rpow bump
      (bump.exists_eLpNorm_eLpNorm_halfWavePropagator_le_tsum_sq_rpow hq hqr hr)
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, fun _ ↦ by simp [eLpNorm_exponent_zero, AEEqFun.aestronglyMeasurable]⟩
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, div_self (two_ne_zero (α := ℝ))] at hqr ⊢
  have hn : 3 < Module.finrank ℝ E := by
    exact_mod_cast three_lt_of_le_endpoint_of_ne_top (Nat.one_le_cast.2 Module.finrank_pos) hr0
      hr hqr
  exact exists_le_mul_eHomogeneousSobolevNorm_of_le_tsum_sq_rpow bump
    (bump.exists_eLpNorm_eLpNorm_halfWavePropagator_le_tsum_sq_rpow_of_le_endpoint hn hqr hr)

/-- **The Strichartz estimate for the backward half-wave propagator with the `\dot H^γ`
seminorm.** Under the hypotheses of
`TauCeti.exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm`, for
`W₋(t) = W₊(-t)` there is `C` such that for every `f ∈ L²(E)`,

`‖W₊(-t) f‖_{L^q_t L^r_x} ≤ C |f|_{\dot H^γ}`. -/
theorem exists_eLpNorm_eLpNorm_halfWavePropagator_neg_le_eHomogeneousSobolevNorm [Nontrivial E]
    (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ (-t) f) r volume) q volume ≤
        C * Lp.eHomogeneousSobolevNorm f ((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm hq hqr hr
  exact ⟨C, fun f ↦ ((continuous_phasePropagator_apply _ f).aestronglyMeasurable
    |>.eLpNorm_eLpNorm_comp_neg).trans_le (hC f)⟩

/-- **The Strichartz estimate for the free wave equation with the `\dot H^γ × \dot H^{γ - 1}`
seminorms.** Under the hypotheses of
`TauCeti.exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm`, there is `C` such
that for all `f, g ∈ L²(E)`, the solution `u(t) = cos(tD) f + D⁻¹ sin(tD) g` of `∂ₜ²u = Δu` with
`u(0) = f` and `∂ₜu(0) = g` satisfies

`‖u‖_{L^q_t L^r_x} ≤ C (|f|_{\dot H^γ} + |g|_{\dot H^{γ - 1}})`. -/
theorem exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_eHomogeneousSobolevNorm
    [Nontrivial E] (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f g : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t f + waveSinPropagator ℂ t g) r volume) q
          volume ≤
        C * (Lp.eHomogeneousSobolevNorm f ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) +
          Lp.eHomogeneousSobolevNorm g ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1)) :=
  exists_le_mul_eHomogeneousSobolevNorm_add_of_le_tsum_sq_rpow bump
    (bump.exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_sq_rpow_of_two_le
      hq hqr hr)

/-- **The Strichartz estimate for strong solutions of the free wave equation with the
`\dot H^γ × \dot H^{γ - 1}` seminorms.** Under the hypotheses of
`TauCeti.exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm`, there is `C` such
that for every interval `I` containing `0`, every strong solution `u` of `∂ₜ²u = Δu` on `I`, with
velocity `u'`, satisfies

`‖u‖_{L^q(I; L^r_x)} ≤ C (|u(0)|_{\dot H^γ} + |u'(0)|_{\dot H^{γ - 1}})`. -/
theorem exists_eLpNorm_eLpNorm_le_eHomogeneousSobolevNorm_of_isWaveSolutionOn [Nontrivial E]
    (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (s : Set ℝ) [s.OrdConnected], 0 ∈ s →
      ∀ u u' u'' : ℝ → Lp ℂ 2 (volume : Measure E), IsWaveSolutionOn u u' u'' 0 s →
        eLpNorm (fun t ↦ eLpNorm (u t) r volume) q (volume.restrict s) ≤
          C * (Lp.eHomogeneousSobolevNorm (u 0) ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) +
            Lp.eHomogeneousSobolevNorm (u' 0) ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1)) := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_eHomogeneousSobolevNorm hq
      hqr hr
  exact ⟨C, fun s _ h0 u u' u'' hu ↦ (hu.eLpNorm_eLpNorm_restrict_le h0).trans (hC _ _)⟩

/-! ### The pairs `(∞, r)` -/

/-- **The Strichartz estimate for the half-wave propagator at the pairs `(∞, r)` with the
`\dot H^γ` seminorm.** Let `E` be nontrivial of dimension `n`, let `2 ≤ r < ∞` and let
`γ = n / 2 - n / r`. There is `C` such that for every `f ∈ L²(E)`,

`‖W₊(t) f‖_{L^∞_t L^r_x} ≤ C |f|_{\dot H^γ}`. -/
theorem exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm [Nontrivial E]
    (hr2 : 2 ≤ r) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t f) r volume) ∞ volume ≤
        C * Lp.eHomogeneousSobolevNorm f ((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r⁻¹).toReal) :=
  exists_le_mul_eHomogeneousSobolevNorm_of_le_tsum_sq_rpow bump
    (bump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum_sq_rpow hr2 hr)

/-- **The Strichartz estimate for the backward half-wave propagator at the pairs `(∞, r)` with the
`\dot H^γ` seminorm.** Under the hypotheses of
`TauCeti.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm`, for
`W₋(t) = W₊(-t)` there is `C` such that for every `f ∈ L²(E)`,

`‖W₊(-t) f‖_{L^∞_t L^r_x} ≤ C |f|_{\dot H^γ}`. -/
theorem exists_eLpNorm_top_eLpNorm_halfWavePropagator_neg_le_eHomogeneousSobolevNorm
    [Nontrivial E] (hr2 : 2 ≤ r) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ (-t) f) r volume) ∞ volume ≤
        C * Lp.eHomogeneousSobolevNorm f ((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r⁻¹).toReal) :=
  exists_le_mul_eHomogeneousSobolevNorm_of_le_tsum_sq_rpow bump
    (bump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_neg_le_tsum_sq_rpow hr2 hr)

/-- **The Strichartz estimate for the free wave equation at the pairs `(∞, r)` with the
`\dot H^γ × \dot H^{γ - 1}` seminorms.** Under the hypotheses of
`TauCeti.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm`, there is `C`
such that for all `f, g ∈ L²(E)`, the solution `u(t) = cos(tD) f + D⁻¹ sin(tD) g` of `∂ₜ²u = Δu`
with `u(0) = f` and `∂ₜu(0) = g` satisfies

`‖u‖_{L^∞_t L^r_x} ≤ C (|f|_{\dot H^γ} + |g|_{\dot H^{γ - 1}})`. -/
theorem
    exists_eLpNorm_top_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_eHomogeneousSobolevNorm
    [Nontrivial E] (hr2 : 2 ≤ r) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f g : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t f + waveSinPropagator ℂ t g) r volume) ∞
          volume ≤
        C * (Lp.eHomogeneousSobolevNorm f ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal) +
          Lp.eHomogeneousSobolevNorm g ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - 1)) :=
  exists_le_mul_eHomogeneousSobolevNorm_add_of_le_tsum_sq_rpow bump
    (bump.exists_eLpNorm_top_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_sq_rpow hr2
      hr)

/-- **The Strichartz estimate at the pairs `(∞, r)` for strong solutions of the free wave equation
with the `\dot H^γ × \dot H^{γ - 1}` seminorms.** Under the hypotheses of
`TauCeti.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm`, there is `C`
such that for every interval `I` containing `0`, every strong solution `u` of `∂ₜ²u = Δu` on `I`,
with velocity `u'`, satisfies

`‖u‖_{L^∞(I; L^r_x)} ≤ C (|u(0)|_{\dot H^γ} + |u'(0)|_{\dot H^{γ - 1}})`. -/
theorem exists_eLpNorm_top_eLpNorm_le_eHomogeneousSobolevNorm_of_isWaveSolutionOn [Nontrivial E]
    (hr2 : 2 ≤ r) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (s : Set ℝ) [s.OrdConnected], 0 ∈ s →
      ∀ u u' u'' : ℝ → Lp ℂ 2 (volume : Measure E), IsWaveSolutionOn u u' u'' 0 s →
        eLpNorm (fun t ↦ eLpNorm (u t) r volume) ∞ (volume.restrict s) ≤
          C * (Lp.eHomogeneousSobolevNorm (u 0) ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal) +
            Lp.eHomogeneousSobolevNorm (u' 0) ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - 1)) := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_top_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_eHomogeneousSobolevNorm
      (E := E) hr2 hr
  exact ⟨C, fun s _ h0 u u' u'' hu ↦ (hu.eLpNorm_eLpNorm_restrict_le h0).trans (hC _ _)⟩

/-! ### The endpoint pair in dimension four -/

/-- **The wave Strichartz estimate at the endpoint pair `(2, 6)` in dimension four.** For `n = 4`
the pair `(q, r) = (2, 6)` lies on the boundary of the wave-admissible region,
`2 / 2 + (4 - 1) / 6 = 3 / 2 = (4 - 1) / 2`, and `6 = 2 (n - 1) / (n - 3)` is the Keel–Tao endpoint
exponent; its scaling-critical regularity is `γ = 4 / 2 - 4 / 6 - 1 / 2 = 5 / 6`. So there is `C`
such that for every `f ∈ L²(E)`,

`‖W₊(t) f‖_{L²_t L⁶_x} ≤ C |f|_{\dot H^{5/6}}`.

This is the instance `n = 4`, `(q, r) = (2, 6)` of
`TauCeti.exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm`. -/
theorem exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm_of_finrank_eq_four
    (hE : Module.finrank ℝ E = 4) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t f) 6 volume) 2 volume ≤
        C * Lp.eHomogeneousSobolevNorm f (5 / 6) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  have h6 : ((6 : ℝ≥0∞)⁻¹).toReal = 6⁻¹ := by simp
  have h := exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm (E := E)
    (q := 2) (r := 6) le_rfl (by rw [hE, h6]; norm_num) (by simp)
  rwa [hE, h6, show ((4 : ℕ) : ℝ) / 2 - (4 : ℕ) * 6⁻¹ - ((2 : ℝ≥0) : ℝ)⁻¹ = 5 / 6 by norm_num,
    ENNReal.coe_ofNat] at h

end TauCeti
