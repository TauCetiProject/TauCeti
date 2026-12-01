/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- The dilation laws and `Mathlib.Analysis.Calculus.ContDiff.Defs` are imported publicly: between
-- them they supply every notion appearing in the statements below (`eLpNorm`, `fderiv`, `deriv`,
-- the Haar measure API and `ContDiff`).
public import TauCeti.Analysis.Sobolev.Dilation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
-- The remaining imports are private: they are used only to build the counterexample.
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Differentiation is unbounded in every `Lᵖ` seminorm

On a finite-dimensional real normed space `E` with an additive Haar measure, no inequality

`‖∂ᵥu‖_p ≤ C ‖u‖_p`

holds for all compactly supported smooth functions `u`, for any direction `v ≠ 0` and any exponent
`p ≠ 0`, including `p = 1` and `p = ∞`. So differentiation is not a bounded operator on any `Lᵖ`
space, and neither is the full derivative `u ↦ Du`, nor `d/dx` on the real line. By contrast,
Bernstein's inequality
(`TauCeti.exists_iteratedLineDerivOp_eq_and_norm_le_of_isVanishingOn_fourier`) bounds `‖∂ᵥu‖_p`
by `‖u‖_p` for `1 ≤ p ≤ ∞` when the Fourier transform of `u` vanishes outside a ball, with a
constant proportional to its radius `R`; the theorems here show that no bound survives `R → ∞`.

The obstruction is scaling, as for the failure of the Poincaré inequality on the whole space
(`TauCeti.not_exists_eLpNorm_le_const_mul_eLpNorm_fderiv`), in the opposite direction. Dilating
the variable by `r > 0` multiplies `‖u‖_p` by `r ^ (n / p)` and `‖∂ᵥu‖_p` by `r ^ (n / p - 1)`
(`MeasureTheory.Measure.eLpNorm_comp_inv_smul` and
`MeasureTheory.Measure.eLpNorm_fderiv_apply_comp_inv_smul`). Applied to the dilates of one fixed
bump function, a putative inequality gives `‖∂ᵥu‖_p ≤ C r ‖u‖_p` for every `r > 0`, and letting
`r → 0` makes `∂ᵥu` vanish, while a nonzero compactly supported function cannot be constant along
the lines parallel to `v`.

## Main declarations

* `TauCeti.not_exists_eLpNorm_fderiv_apply_le_const_mul_eLpNorm`: no constant `C` satisfies
  `‖∂ᵥu‖_p ≤ C ‖u‖_p` for all compactly supported `Cᵏ` functions `u`, for any order `k ≤ ∞`.
* `TauCeti.not_exists_eLpNorm_fderiv_le_const_mul_eLpNorm`: the same for the full derivative,
  `‖Du‖_p ≤ C ‖u‖_p`.
* `TauCeti.not_exists_eLpNorm_deriv_le_const_mul_eLpNorm`: on the real line, `d/dx` is unbounded
  in every `Lᵖ` seminorm.
-/

public section

namespace TauCeti

open Filter MeasureTheory Module Topology
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Testing a putative bound `‖∂ᵥu‖_p ≤ C ‖u‖_p` on the dilate of `w` by `r` and cancelling the
common factor `r ^ (n / p - 1)` leaves a bound on `w` itself that improves like `r`. -/
private theorem eLpNorm_fderiv_apply_le_ofReal_mul_of_forall {p : ℝ≥0∞} {k : ℕ∞} {v : E}
    {C : ℝ≥0}
    (hC : ∀ u : E → F, ContDiff ℝ k u → HasCompactSupport u →
      eLpNorm (fun x => fderiv ℝ u x v) p μ ≤ C * eLpNorm u p μ)
    {w : E → F} (hw : ContDiff ℝ k w) (hws : HasCompactSupport w) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x => fderiv ℝ w x v) p μ ≤ ENNReal.ofReal r * (C * eLpNorm w p μ) := by
  have h1 := hC (fun x => w (r⁻¹ • x))
    (hw.comp (ContDiff.const_smul r⁻¹ (contDiff_id (𝕜 := ℝ) (E := E))))
    (hws.comp_homeomorph (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))))
  rw [μ.eLpNorm_comp_inv_smul _ hr.ne' p, μ.eLpNorm_fderiv_apply_comp_inv_smul _ hr.ne' v p,
    abs_of_pos hr] at h1
  set s := ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / p.toReal - 1)) with hs_def
  have hs0 : s ≠ 0 := by
    rw [hs_def, Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hsplit : ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / p.toReal)) = s * ENNReal.ofReal r := by
    rw [hs_def, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add_one hr.ne', sub_add_cancel]
  rw [hsplit] at h1
  refine (ENNReal.mul_le_mul_iff_right hs0 ENNReal.ofReal_ne_top).1 (h1.trans (le_of_eq ?_))
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- A differentiable function whose derivative in the direction `v ≠ 0` vanishes everywhere is
constant along the lines parallel to `v`, so it cannot have compact support unless it vanishes.
Here `u` is the product of a bump function, equal to `1` at the origin, with a vector `e ≠ 0`. -/
private theorem exists_fderiv_apply_ne_zero {v : E} (hv : v ≠ 0) (φ : ContDiffBump (0 : E))
    {e : F} (he : e ≠ 0) : ∃ x, fderiv ℝ (fun y => φ y • e) x v ≠ 0 := by
  by_contra! h
  have hd : Differentiable ℝ fun y => φ y • e :=
    (φ.contDiff (n := 1)).differentiable one_ne_zero |>.smul_const e
  -- Along the line `t ↦ t • v` the derivative is `∂ᵥ(φ • e) (t • v) = 0`.
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (t • v) • e) 0 t := fun t => by
    have := (hd (t • v)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const v)
    simpa [h, Function.comp_def] using this
  have hconst := is_const_of_deriv_eq_zero (fun t => (hline t).differentiableAt)
    (fun t => (hline t).deriv) 0 (φ.rOut / ‖v‖)
  have hfar : φ ((φ.rOut / ‖v‖) • v) = 0 := φ.zero_of_le_dist <| by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (div_nonneg φ.rOut_pos.le (norm_nonneg v)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
  have h0 : φ 0 = 1 := φ.one_of_mem_closedBall (by simp [φ.rIn_pos.le])
  simp [hfar, h0, he] at hconst

/-- **Directional differentiation is unbounded in every `Lᵖ` seminorm.** For every direction
`v ≠ 0` and every exponent `p ≠ 0`, including `p = ∞`, there is no constant `C` with
`‖∂ᵥu‖_p ≤ C ‖u‖_p` for every compactly supported `Cᵏ` function `u : E → F`, where
`∂ᵥu x = Du x v`, for any order `k ≤ ∞`. In particular the inequality fails even when restricted
to smooth test functions. -/
theorem not_exists_eLpNorm_fderiv_apply_le_const_mul_eLpNorm [Nontrivial F] {v : E} (hv : v ≠ 0)
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) {k : ℕ∞} :
    ¬ ∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ k u → HasCompactSupport u →
      eLpNorm (fun x => fderiv ℝ u x v) p μ ≤ C * eLpNorm u p μ := by
  rintro ⟨C, hC⟩
  -- Fix the product `w` of one bump function and one nonzero vector.
  obtain ⟨e, he⟩ := exists_ne (0 : F)
  set φ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  set w : E → F := fun y => φ y • e
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := (φ.contDiff (n := ⊤)).smul (contDiff_const (c := e))
  have hws : HasCompactSupport w := φ.hasCompactSupport.smul_right
  -- It is continuous with compact support, hence of finite seminorm.
  have hW : eLpNorm w p μ ≠ ∞ :=
    (hw.continuous.memLp_of_hasCompactSupport (μ := μ) (p := p) hws).eLpNorm_lt_top.ne
  -- Letting `r → 0` in the bound for its dilates forces `∂ᵥw = 0` almost everywhere.
  have h0 : Tendsto (fun r : ℝ => ENNReal.ofReal r) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ)))
    rw [ENNReal.ofReal_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal r * (C * eLpNorm w p μ)) (𝓝[>] 0)
      (𝓝 (0 * (C * eLpNorm w p μ))) :=
    ENNReal.Tendsto.mul_const h0 (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top hW))
  have hle : eLpNorm (fun x => fderiv ℝ w x v) p μ ≤ 0 * (C * eLpNorm w p μ) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using
      eLpNorm_fderiv_apply_le_ofReal_mul_of_forall μ hC (hw.of_le (mod_cast le_top)) hws hr
  rw [zero_mul, nonpos_iff_eq_zero] at hle
  -- The directional derivative is continuous, so it vanishes everywhere, which is impossible.
  have hcont : Continuous fun x => fderiv ℝ w x v :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hzero : (fun x => fderiv ℝ w x v) = 0 :=
    (Continuous.ae_eq_iff_eq μ hcont continuous_const).1 ((eLpNorm_eq_zero_iff hp₀).1 hle)
  obtain ⟨x, hx⟩ := exists_fderiv_apply_ne_zero hv φ he
  exact hx (congrFun hzero x)

/-- **Differentiation is unbounded in every `Lᵖ` seminorm.** On a nontrivial space `E`, for every
exponent `p ≠ 0` there is no constant `C` with `‖Du‖_p ≤ C ‖u‖_p` for every compactly supported
`Cᵏ` function `u : E → F`, for any order `k ≤ ∞`. -/
theorem not_exists_eLpNorm_fderiv_le_const_mul_eLpNorm [Nontrivial E] [Nontrivial F] {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) {k : ℕ∞} :
    ¬ ∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ k u → HasCompactSupport u →
      eLpNorm (fderiv ℝ u) p μ ≤ C * eLpNorm u p μ := by
  rintro ⟨C, hC⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  -- It suffices to bound `‖∂ᵥu‖_p` for smooth `u`, whose directional derivatives are continuous.
  refine not_exists_eLpNorm_fderiv_apply_le_const_mul_eLpNorm μ hv hp₀ (F := F) (k := ⊤)
    ⟨‖v‖₊ * C, fun u hu hus => ?_⟩
  have hmeas : AEStronglyMeasurable (fun x => fderiv ℝ u x v) μ :=
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  -- `‖Du x v‖ ≤ ‖v‖ ‖Du x‖` pointwise.
  calc eLpNorm (fun x => fderiv ℝ u x v) p μ ≤ ‖v‖₊ • eLpNorm (fderiv ℝ u) p μ :=
        eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hmeas
          (Eventually.of_forall fun x => by
            rw [mul_comm]
            exact_mod_cast (fderiv ℝ u x).le_opNorm v) p
    _ ≤ ‖v‖₊ * (C * eLpNorm u p μ) := by
        rw [ENNReal.smul_def, smul_eq_mul]
        gcongr
        exact hC u (hu.of_le (mod_cast le_top)) hus
    _ = (↑(‖v‖₊ * C) : ℝ≥0∞) * eLpNorm u p μ := by
        rw [ENNReal.coe_mul, mul_assoc]

/-- **`d/dx` is unbounded in every `Lᵖ` seminorm.** On the real line with an additive Haar
measure, for every exponent `p ≠ 0` there is no constant `C` with `‖u'‖_p ≤ C ‖u‖_p` for every
compactly supported `Cᵏ` function `u : ℝ → F`, for any order `k ≤ ∞`. -/
theorem not_exists_eLpNorm_deriv_le_const_mul_eLpNorm (μ : Measure ℝ) [μ.IsAddHaarMeasure]
    [Nontrivial F] {p : ℝ≥0∞} (hp₀ : p ≠ 0) {k : ℕ∞} :
    ¬ ∃ C : ℝ≥0, ∀ u : ℝ → F, ContDiff ℝ k u → HasCompactSupport u →
      eLpNorm (deriv u) p μ ≤ C * eLpNorm u p μ := by
  simpa only [fderiv_apply_one_eq_deriv] using
    not_exists_eLpNorm_fderiv_apply_le_const_mul_eLpNorm μ (F := F) one_ne_zero hp₀ (k := k)

end TauCeti
