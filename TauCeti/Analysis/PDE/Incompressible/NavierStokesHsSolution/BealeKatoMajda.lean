/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LogGradientEstimate
public import TauCeti.Analysis.PDE.Incompressible.NavierStokesHsSolution.Continuation
import TauCeti.Analysis.ODE.Gronwall.Majorant

/-!
# The Beale–Kato–Majda criterion

Let `s > d / 2 + 1`, where `d` is the dimension of `E`, and `s ≥ 2`. An `Hˢ` solution `u` of the
Navier–Stokes equations with viscosity `ν ≥ 0` (the Euler equations for `ν = 0`) on `[a, T)`
extends beyond `T` as soon as its vorticity `Ω = ∇u - (∇u)†` satisfies
`∫ₐᵀ ‖Ω(t)‖_∞ dt < ∞` (`TauCeti.exists_gt_isNavierStokesHsSolution_of_integrableOn_vorticity`, and
`TauCeti.exists_gt_isEulerHsSolution_of_integrableOn_vorticity` for the Euler equations).
Equivalently, if `T < ∞` is the maximal time of existence then `∫ₐᵀ ‖Ω(t)‖_∞ dt = ∞`. This
improves the continuation criterion `TauCeti.exists_gt_isNavierStokesHsSolution_of_integrableOn`,
which asks for `∫ₐᵀ ‖∇u(t)‖_∞ dt < ∞`: the vorticity is only the antisymmetric part of the
gradient.

The criterion rests on the double-exponential bound
(`TauCeti.exists_norm_le_exp_mul_exp_integral_vorticity_of_isNavierStokesHsSolution`)

`‖u(t)‖_{Hˢ} ≤ exp ((log⁺ ‖u(a)‖_{Hˢ} + K ((1 + ‖u(a)‖₂) (t - a) + ∫ₐᵗ ‖Ω‖_∞))
  exp (K ∫ₐᵗ ‖Ω‖_∞))`,

with `K` depending only on `s` and `E`. Its proof combines three facts.

* The `Hˢ` energy estimate `‖u(t)‖_{Hˢ} ≤ ‖u(a)‖_{Hˢ} exp (C ∫ₐᵗ ‖∇u‖_∞)`
  (`TauCeti.exists_norm_le_mul_exp_integral_of_isNavierStokesHsSolution`).
* The logarithmic estimate `‖∇u‖_∞ ≤ C (1 + ‖u‖₂ + ‖Ω‖_∞ (1 + log⁺ ‖u‖_{Hˢ}))`
  (`TauCeti.exists_lpNorm_fderiv_top_le_one_add_lpNorm_add_mul_posLog`).
* The energy inequality `‖u(t)‖₂ ≤ ‖u(a)‖₂` (`TauCeti.IsNavierStokesHsSolution.eLpNorm_le`).

Together they give `z(t) ≤ z(a) + K ∫ₐᵗ (1 + ‖u(a)‖₂ + ‖Ω‖_∞ (1 + z))` for `z = log⁺ ‖u‖_{Hˢ}`, and
Grönwall's inequality with the integrable kernel `K ‖Ω‖_∞`
(`TauCeti.le_mul_exp_integral_of_le_add_integral_mul`) bounds `z`. A bounded `Hˢ` norm on
`[a, T)` is enough for the continuation (`TauCeti.exists_gt_isNavierStokesHsSolution_of_norm_le`).

## Main declarations

* `TauCeti.IsNavierStokesHsSolution.continuousOn_lpNorm_vorticity`: `‖Ω(t)‖_∞` is continuous
  in `t`.
* `TauCeti.exists_norm_le_exp_mul_exp_integral_vorticity_of_isNavierStokesHsSolution`: the
  double-exponential bound.
* `TauCeti.exists_gt_isNavierStokesHsSolution_of_integrableOn_vorticity`: **the Beale–Kato–Majda
  criterion**.
* `TauCeti.exists_gt_isEulerHsSolution_of_integrableOn_vorticity`: the Beale–Kato–Majda criterion
  for the Euler equations.

## References

* J. T. Beale, T. Kato and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler
  equations*, Comm. Math. Phys. **94** (1984), 61–66.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Section 3.2.
* J. Bedrossian and V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations*, Graduate Studies in Math. **225**, AMS, 2022, Theorem 2.6.
-/

public section

noncomputable section

open MeasureTheory Module Filter Topology WithLp
open Set hiding inclusion
open scoped BesselPotentialSpace ENNReal Real

namespace TauCeti

open BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

local notation "E_ℂ" => WithLp 2 (Complexification E)

section Solution

variable {hs : (finrank ℝ E : ℝ) / 2 + 1 < s} {ν a b : ℝ} {u : ℝ → E → E} {p : ℝ → E → ℝ}

namespace IsNavierStokesHsSolution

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
  -- The vorticity at each time is bounded, by `2 C ‖w t‖`.
  have hmem (t : ℝ) (ht : t ∈ Icc a b) : MemLp (vorticity (u t)) ∞ volume := by
    have hc : Continuous (vorticity (u t)) := by
      simp_rw [funext (vorticity_eq_fderiv_sub_adjoint (u t))]
      have := (h.contDiff (k := 1) (by push_cast; linarith) ht).continuous_fderiv one_ne_zero
      exact this.sub (ContinuousLinearMap.adjoint.continuous.comp this)
    refine memLp_top_of_bound hc.aestronglyMeasurable (2 * (C * ‖w t‖)) (.of_forall fun x ↦ ?_)
    exact (norm_vorticity_le _ x).trans (by gcongr; exact hC (hu t ht) x)
  -- The vorticities at two times differ by at most `2 C` times the distance of the `Hˢ` paths.
  have hdist {t t' : ℝ} (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) :
      lpNorm (vorticity (u t) - vorticity (u t')) ∞ volume ≤ 2 * C * ‖w t - w t'‖ := by
    refine (lpNorm_mono_real (memLp_top_const (2 * C * ‖w t - w t'‖)) fun x ↦ ?_).trans ?_
    · rw [Pi.sub_apply, ← vorticity_sub (hd t ht x) (hd t' ht' x)]
      refine (norm_vorticity_le _ x).trans ?_
      rw [mul_assoc]
      gcongr
      exact hC (toZeroAtInfty_sub_eq_complexificationOfReal _ (hu t ht) (hu t' ht')) x
    · simp [lpNorm_const ENNReal.top_ne_zero (NeZero.ne _), abs_of_nonneg hC₀]
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t' ↦ 2 * C * ‖w t' - w t‖) (.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun t' ht' ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_sub_le_iff]
    constructor
    · linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := vorticity (u t')) (hmem t ht) le_top,
        hdist ht' ht]
    · rw [← norm_sub_rev]
      linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := vorticity (u t)) (hmem t' ht') le_top,
        hdist ht ht']
  · simpa using (((hw t ht).sub_const (w t)).norm.const_mul (2 * C))

end IsNavierStokesHsSolution

end Solution

/-- The `Hˢ` energy estimate in logarithmic form: along an `Hˢ` solution,
`log⁺ ‖w(τ)‖_{Hˢ} ≤ log⁺ ‖w(a)‖_{Hˢ} + ∫ₐ^τ C ‖∇u‖_∞`. -/
private theorem exists_posLog_norm_le_add_integral_of_isNavierStokesHsSolution
    (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) (hs2 : 2 ≤ s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν a b : ℝ} {w : ℝ → H^{s}(E, E_ℂ)} {u : ℝ → E → E} {p : ℝ → E → ℝ},
      0 ≤ ν → IsNavierStokesHsSolution hs ν a b u p →
      (∀ t ∈ Icc a b, ∀ x, toZeroAtInfty (by linarith) (w t) x =
        complexificationOfRealₗᵢ E (u t x)) →
      ∀ τ ∈ Icc a b, log⁺ ‖w τ‖ ≤
        log⁺ ‖w a‖ + ∫ r in a..τ, C * lpNorm (fderiv ℝ (u r)) ∞ volume := by
  obtain ⟨C, hC, hen⟩ := exists_norm_le_mul_exp_integral_of_isNavierStokesHsSolution hs hs2
  refine ⟨C, hC, fun {ν a b w u p} hν hu hw τ hτ ↦ ?_⟩
  rw [intervalIntegral.integral_const_mul]
  have hI : 0 ≤ C * ∫ r in a..τ, lpNorm (fderiv ℝ (u r)) ∞ volume :=
    mul_nonneg hC (intervalIntegral.integral_nonneg hτ.1 fun _ _ ↦ lpNorm_nonneg)
  refine (Real.posLog_le_posLog (by linarith [norm_nonneg (w τ)]) (hen hν hu hw τ hτ)).trans
    (Real.posLog_mul.trans_eq ?_)
  rw [Real.posLog_eq_log (x := Real.exp _)
    (by rw [abs_of_pos (Real.exp_pos _)]; exact Real.one_le_exp hI), Real.log_exp]

/-- The logarithmic estimate along an `Hˢ` solution, with `‖u(τ)‖₂ ≤ ‖u(a)‖₂` by the energy
inequality: `‖∇u(τ)‖_∞ ≤ C (1 + ‖u(a)‖₂ + ‖Ω(τ)‖_∞ (1 + log⁺ ‖w(τ)‖_{Hˢ}))`. -/
private theorem exists_lpNorm_fderiv_top_le_of_isNavierStokesHsSolution
    (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) (hs2 : 2 ≤ s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν a b : ℝ} {w : ℝ → H^{s}(E, E_ℂ)} {u : ℝ → E → E} {p : ℝ → E → ℝ},
      0 ≤ ν → IsNavierStokesHsSolution hs ν a b u p →
      (∀ t ∈ Icc a b, ∀ x, toZeroAtInfty (by linarith) (w t) x =
        complexificationOfRealₗᵢ E (u t x)) →
      ∀ τ ∈ Icc a b, lpNorm (fderiv ℝ (u τ)) ∞ volume ≤ C * (1 + lpNorm (u a) 2 volume +
        lpNorm (vorticity (u τ)) ∞ volume * (1 + log⁺ ‖w τ‖)) := by
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  obtain ⟨C, hC, hlog⟩ := exists_lpNorm_fderiv_top_le_one_add_lpNorm_add_mul_posLog hs
  refine ⟨C, hC, fun {ν a b w u p} hν hu hw τ hτ ↦ ?_⟩
  have hu₂ := hu.memLp_two hτ
  have hg := hlog hu₂ (toDistr_eq_compLp_toLp_of_toZeroAtInfty_eq_complexificationOfReal hs₀
    (hw τ hτ) hu₂) (hu.contDiff (k := 1) (by push_cast; linarith) hτ)
    (hu.trace_fderiv_eq_zero τ hτ)
  have hMτ : lpNorm (u τ) 2 volume ≤ lpNorm (u a) 2 volume :=
    ENNReal.toReal_mono (hu.memLp_two (left_mem_Icc.2 (hτ.1.trans hτ.2))).eLpNorm_ne_top
      (hu.eLpNorm_le hν hs2 hτ)
  exact hg.trans (by gcongr)

/-- **The double-exponential bound.** Let `s > d / 2 + 1`, `s ≥ 2`. There is `K ≥ 0`, depending
only on `s` and `E`, such that every `Hˢ` solution `u` of the Navier–Stokes equations on `[a, b]`
with viscosity `ν ≥ 0` (the Euler equations for `ν = 0`), with vorticity `Ω` and lift `w` to `Hˢ`,
satisfies for every `t ∈ [a, b]`

`‖w(t)‖_{Hˢ} ≤ exp ((log⁺ ‖w(a)‖_{Hˢ} + K ((1 + ‖u(a)‖₂) (t - a) + ∫ₐᵗ ‖Ω‖_∞))
  exp (K ∫ₐᵗ ‖Ω‖_∞))`. -/
theorem exists_norm_le_exp_mul_exp_integral_vorticity_of_isNavierStokesHsSolution
    (hs : (finrank ℝ E : ℝ) / 2 + 1 < s) (hs2 : 2 ≤ s) :
    ∃ K, 0 ≤ K ∧ ∀ {ν a b : ℝ} {w : ℝ → H^{s}(E, E_ℂ)} {u : ℝ → E → E} {p : ℝ → E → ℝ},
      0 ≤ ν → IsNavierStokesHsSolution hs ν a b u p →
      (∀ t ∈ Icc a b, ∀ x, toZeroAtInfty (by linarith) (w t) x =
        complexificationOfRealₗᵢ E (u t x)) →
      ∀ t ∈ Icc a b, ‖w t‖ ≤ Real.exp ((log⁺ ‖w a‖ + K * ((1 + lpNorm (u a) 2 volume) * (t - a) +
          ∫ τ in a..t, lpNorm (vorticity (u τ)) ∞ volume)) *
        Real.exp (K * ∫ τ in a..t, lpNorm (vorticity (u τ)) ∞ volume)) := by
  obtain ⟨C₁, hC₁, hen⟩ := exists_posLog_norm_le_add_integral_of_isNavierStokesHsSolution hs hs2
  obtain ⟨C₂, hC₂, hlog⟩ := exists_lpNorm_fderiv_top_le_of_isNavierStokesHsSolution hs hs2
  refine ⟨C₁ * C₂, by positivity, fun {ν a b w u p} hν hu hw t ht ↦ ?_⟩
  set K := C₁ * C₂
  set M := lpNorm (u a) 2 volume
  set g : ℝ → ℝ := fun τ ↦ lpNorm (fderiv ℝ (u τ)) ∞ volume
  set B : ℝ → ℝ := fun τ ↦ lpNorm (vorticity (u τ)) ∞ volume
  set z : ℝ → ℝ := fun τ ↦ log⁺ ‖w τ‖
  have hK : 0 ≤ K := by positivity
  have hM : 0 ≤ 1 + M := add_nonneg zero_le_one lpNorm_nonneg
  have hBc : ContinuousOn B (Icc a b) := hu.continuousOn_lpNorm_vorticity
  -- The logarithmic estimate along the solution gives
  -- `C₁ ‖∇u‖_∞ ≤ K (1 + ‖u(a)‖₂) + K ‖Ω‖_∞ + K ‖Ω‖_∞ z`.
  have hgB (τ : ℝ) (hτ : τ ∈ Icc a b) : C₁ * g τ ≤ (K * (1 + M) + K * B τ) + K * B τ * z τ :=
    calc C₁ * g τ ≤ C₁ * (C₂ * (1 + M + B τ * (1 + z τ))) :=
          mul_le_mul_of_nonneg_left (hlog hν hu hw τ hτ) hC₁
      _ = _ := by ring
  -- Grönwall's inequality through the majorant bounds `z(t)`, and `‖w(t)‖ ≤ exp z(t)`.
  have hgr := le_add_integral_mul_exp_integral_of_le_add_integral (u := z)
    (g := fun τ ↦ C₁ * g τ) (A := fun τ ↦ K * (1 + M) + K * B τ) (β := fun τ ↦ K * B τ)
    ((continuousOn_const.mul hu.continuousOn_lpNorm_fderiv).integrableOn_Icc)
    ((continuousOn_const.add (continuousOn_const.mul hBc)).integrableOn_Icc)
    ((continuousOn_const.mul hBc).integrableOn_Icc)
    (ae_of_all _ fun τ ↦ add_nonneg (mul_nonneg hK hM) (mul_nonneg hK lpNorm_nonneg))
    (ae_of_all _ fun τ ↦ mul_nonneg hK lpNorm_nonneg)
    (ae_restrict_of_forall_mem measurableSet_Icc hgB) (hen hν hu hw) ht
  have hBi : IntervalIntegrable B volume a t :=
    (hBc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  rw [intervalIntegral.integral_add intervalIntegrable_const (hBi.const_mul K),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hgr
  calc ‖w t‖ ≤ Real.exp (z t) := by
        simp only [z]
        rw [Real.posLog_eq_log_max_one (norm_nonneg _), Real.exp_log (by positivity)]
        exact le_max_right _ _
    _ ≤ _ := Real.exp_le_exp.2 (hgr.trans_eq (by ring))

variable {hs : (finrank ℝ E : ℝ) / 2 + 1 < s} {ν a : ℝ} {u : ℝ → E → E} {p : ℝ → E → ℝ}

/-- **The Beale–Kato–Majda criterion.** Let `s > d / 2 + 1`, `s ≥ 2` and `ν ≥ 0`. If `(u, p)` is
an `Hˢ` solution of the Navier–Stokes equations on `[a, T']` for every `T' < T` (the Euler equations
for `ν = 0`) and its vorticity `Ω` satisfies `∫ₐᵀ ‖Ω(t)‖_∞ dt < ∞`, then the solution extends beyond
`T`: there are `T'' > T` and an `Hˢ` solution `(v, q)` on `[a, T'']` whose velocity agrees with `u`
on `[a, T)`. -/
theorem exists_gt_isNavierStokesHsSolution_of_integrableOn_vorticity (hs2 : 2 ≤ s) (hν : 0 ≤ ν)
    {T : ℝ} (hu : ∀ T' < T, IsNavierStokesHsSolution hs ν a T' u p)
    (hint : IntegrableOn (fun t ↦ lpNorm (vorticity (u t)) ∞ volume) (Ico a T)) :
    ∃ T'' > T, ∃ (v : ℝ → E → E) (q : ℝ → E → ℝ),
      IsNavierStokesHsSolution hs ν a T'' v q ∧ EqOn u v (Ico a T) := by
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  obtain ⟨K, hK, hbound⟩ :=
    exists_norm_le_exp_mul_exp_integral_vorticity_of_isNavierStokesHsSolution hs hs2
  -- Lifts of the velocity to `Hˢ` at the times of `[a, T)`.
  have hlift (t : ℝ) (ht : t ∈ Ico a T) : ∃ y : H^{s}(E, E_ℂ), ∀ x,
      toZeroAtInfty hs₀ y x = complexificationOfRealₗᵢ E (u t x) := by
    obtain ⟨w, -, -, -, -, -, hw, -⟩ := (hu t ht.2).exists_hasDerivWithinAt
    exact ⟨w t, hw t ⟨ht.1, le_rfl⟩⟩
  choose! w hw using hlift
  -- The double-exponential bound holds on each `[a, t] ⊆ [a, T)`, uniformly in `t`.
  set I := ∫ t in Ico a T, lpNorm (vorticity (u t)) ∞ volume
  set M := lpNorm (u a) 2 volume
  refine exists_gt_isNavierStokesHsSolution_of_norm_le hs2 hν hu hw
    (M := Real.exp ((log⁺ ‖w a‖ + K * ((1 + M) * (T - a) + I)) * Real.exp (K * I)))
    fun t ht ↦ ?_
  have hsub : Icc a t ⊆ Ico a T := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  have hBt : ∫ τ in a..t, lpNorm (vorticity (u τ)) ∞ volume ≤ I := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact setIntegral_mono_set hint (ae_of_all _ fun τ ↦ lpNorm_nonneg)
      (ae_of_all _ fun τ hτ ↦ ⟨hτ.1.le, hτ.2.trans_lt ht.2⟩)
  have hM : 0 ≤ 1 + M := add_nonneg zero_le_one lpNorm_nonneg
  refine (hbound hν (hu t ht.2) (fun τ hτ ↦ hw τ (hsub hτ)) t ⟨ht.1, le_rfl⟩).trans ?_
  have htT : t - a ≤ T - a := by linarith [ht.2]
  have hta : 0 ≤ t - a := by linarith [ht.1]
  have hX : 0 ≤ log⁺ ‖w a‖ + K * ((1 + M) * (T - a) + I) := by
    have := Real.posLog_nonneg (x := ‖w a‖)
    have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ico fun τ _ ↦ lpNorm_nonneg
    have : 0 ≤ T - a := by linarith [ht.1, ht.2]
    positivity
  gcongr

/-- **The Beale–Kato–Majda criterion for the Euler equations.** Let `s > d / 2 + 1` and `s ≥ 2`.
If `(u, p)` is an `Hˢ` solution of the Euler equations on `[a, T']` for every `T' < T` and its
vorticity `Ω` satisfies `∫ₐᵀ ‖Ω(t)‖_∞ dt < ∞`, then there are `T'' > T` and an `Hˢ` solution
`(v, q)` of the Euler equations on `[a, T'']` whose velocity agrees with `u` on `[a, T)`. -/
theorem exists_gt_isEulerHsSolution_of_integrableOn_vorticity (hs2 : 2 ≤ s) {T : ℝ}
    (hu : ∀ T' < T, IsEulerHsSolution hs a T' u p)
    (hint : IntegrableOn (fun t ↦ lpNorm (vorticity (u t)) ∞ volume) (Ico a T)) :
    ∃ T'' > T, ∃ (v : ℝ → E → E) (q : ℝ → E → ℝ),
      IsEulerHsSolution hs a T'' v q ∧ EqOn u v (Ico a T) := by
  obtain ⟨T'', hT'', v, q, hv, huv⟩ := exists_gt_isNavierStokesHsSolution_of_integrableOn_vorticity
    hs2 le_rfl (fun T' hT' ↦ (hu T' hT').isNavierStokesHsSolution) hint
  exact ⟨T'', hT'', v, q, hv.isEulerHsSolution, huv⟩

end TauCeti
