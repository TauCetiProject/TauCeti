/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Morse.CriticalPointContinuation
import TauCeti.Analysis.Calculus.Morse.LocalNormalForm
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# The fold normal form

Let `h (t, y)` be a smooth real function of a time `t` and a parameter `y ∈ E`, for a
finite-dimensional `E`, near a point `(0, y₀)` at which `h (·, y₀)` has a nondegenerate maximum
with value `0`: `h (0, y₀) = 0`, `∂ₜ h (0, y₀) = 0` and `∂ₜ² h (0, y₀) < 0`. This file describes the
zeros of `h` near `(0, y₀)` by square roots of a single smooth function of the parameter
(`TauCeti.exists_fold_normal_form`). There are smooth `Q (r, y)` and `a y`, with `Q` increasing in
`r` at `(0, y₀)`, such that near `(0, y₀)` the function `h (·, y)` is nonnegative exactly on the
interval from `Q (-√(a y), y)` to `Q (√(a y), y)` when `a y ≥ 0`, and negative everywhere when
`a y < 0`; its zeros are the two endpoints. In particular `a y ≥ 0` whenever `h (0, y) ≥ 0`.

This is how the exit time of a geodesic from a domain `{ρ ≥ 0}` with strictly convex boundary is
studied near a geodesic tangent to the boundary: there `h (t, y) = ρ (γ_y t)` along the geodesic
`γ_y` with initial data `y`, and the two roots are the exit time and minus the exit time of the
reversed geodesic.

## Implementation notes

The implicit function theorem gives the critical time `g y` of `h (·, y)` near `0`
(`TauCeti.exists_vertical_critical_section_of_contDiffOn`). The shifted family
`k (y, s) = h (s + g y, y)` is then critical along its zero section, and the parametric Morse lemma
(`TauCeti.exists_parametric_morse_chart_of_contDiffOn`) gives a fibred chart
`(y, s) ↦ (y, θ (y, s))` in which `k (y, s) = k (y, 0) - c y * θ (y, s) ^ 2`, with `c > 0`. With
`a y = k (y, 0) = h (g y, y)` and the inverse `χ (y, ·)` of `θ (y, ·)`, oriented to be increasing,
the roots are `Q (±√(a y), y)` for `Q (r, y) = g y + χ (y, r / √(c y))`.

## Main results

* `TauCeti.exists_fold_normal_form`: the zeros and the sign of a family of functions with a
  nondegenerate maximum, in terms of square roots of a smooth function of the parameter.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge Studies in Advanced Mathematics 204, Cambridge University Press, 2023,
  Lemma 3.2.10.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The parametric Morse lemma for a family `k (y, s)` of functions of one real variable, critical
along the zero section and with a nondegenerate maximum at `(y₀, 0)`: in a fibred chart
`ψ (y, s) = (y, θ (y, s))`, `k (y, s) = k (y, 0) - c y * θ (y, s) ^ 2` with `c` smooth near `y₀`
and `c y₀ > 0`. -/
private theorem exists_morse_chart_sub_mul_sq {k : E × ℝ → ℝ} {y₀ : E} {N : Set (E × ℝ)}
    (hN : N ∈ 𝓝 (y₀, 0)) (hk : ContDiffOn ℝ ∞ k N)
    (hcrit : ∀ᶠ y in 𝓝 y₀, deriv (fun s ↦ k (y, s)) 0 = 0)
    (h2 : deriv (deriv fun s ↦ k (y₀, s)) 0 < 0) :
    ∃ (ψ : OpenPartialHomeomorph (E × ℝ) (E × ℝ)) (c : E → ℝ) (U : Set E),
      (y₀, 0) ∈ ψ.source ∧ ψ (y₀, 0) = (y₀, 0) ∧ (∀ z, (ψ z).1 = z.1) ∧
      (∀ z ∈ ψ.target, (ψ.symm z).1 = z.1) ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      IsOpen U ∧ y₀ ∈ U ∧ ContDiffOn ℝ ∞ c U ∧ 0 < c y₀ ∧
      ∀ z ∈ ψ.source, k z = k (z.1, 0) - c z.1 * (ψ z).2 ^ 2 := by
  have hcrit' : ∀ᶠ y in 𝓝 y₀, fderiv ℝ (fun s ↦ k (y, s)) 0 = 0 :=
    hcrit.mono fun y hy ↦ by rw [← toSpanSingleton_deriv, hy]; simp
  have hH : (fderiv ℝ (fderiv ℝ fun s ↦ k (y₀, s)) 0).IsInvertible := by
    rw [isInvertible_fderiv_fderiv_iff_iteratedDeriv_two_ne_zero, iteratedDeriv_succ,
      iteratedDeriv_one]
    exact h2.ne
  obtain ⟨ψ, U, V, hU, -, hy₀U, h0V, hsource, hUVN, -, hψ1, hψ0, hψsymm1, hψ, hψsymm, hform⟩ :=
    exists_parametric_morse_chart_of_contDiffOn (n := ⊤) hN hk hcrit' hH (by simp)
  -- `c y` is minus half the second derivative of `k (y, ·)` at `0`.
  set c : E → ℝ := fun y ↦ -fderiv ℝ (fderiv ℝ fun s ↦ k (y, s)) 0 1 1 / 2 with hc_def
  have hUV : IsOpen (U ×ˢ V) := hsource ▸ ψ.open_source
  have hcU : ContDiffOn ℝ ∞ c U := fun y hy ↦ by
    have hky : ContDiffAt ℝ ∞ k (y, 0) :=
      hk.contDiffAt (mem_of_superset (hUV.mem_nhds ⟨hy, h0V⟩) hUVN)
    exact ((((contDiffAt_fderiv_fderiv_slice_right (n := ∞) hky).clm_apply
      contDiffAt_const).clm_apply contDiffAt_const).neg.div_const 2).contDiffWithinAt
  refine ⟨ψ, c, U, hsource ▸ ⟨hy₀U, h0V⟩, hψ0 y₀, hψ1, hψsymm1, hψ, hψsymm, hU, hy₀U, hcU, ?_,
    fun z hz ↦ ?_⟩
  · simp only [hc_def, fderiv_fderiv_apply_one_one]
    linarith
  · rw [hform z hz, fderiv_fderiv_apply_eq_smul_iteratedDeriv, hc_def]
    simp only [fderiv_fderiv_apply_eq_smul_iteratedDeriv, smul_eq_mul]
    ring

omit [FiniteDimensional ℝ E] in
/-- The fibre derivative of the inverse of a fibred chart `ψ` fixing `(y₀, 0)` is nonzero there. -/
private theorem fderiv_symm_apply_snd_ne_zero {ψ : OpenPartialHomeomorph (E × ℝ) (E × ℝ)} {y₀ : E}
    (h0s : (y₀, 0) ∈ ψ.source) (hψ0 : ψ (y₀, 0) = (y₀, 0))
    (hψsymm1 : ∀ z ∈ ψ.target, (ψ.symm z).1 = z.1) (hψ : ContDiffOn ℝ ∞ ψ ψ.source)
    (hψsymm : ContDiffOn ℝ ∞ ψ.symm ψ.target) :
    (fderiv ℝ ψ.symm (y₀, 0) (0, 1)).2 ≠ 0 := by
  have h0t : ((y₀, 0) : E × ℝ) ∈ ψ.target := hψ0 ▸ ψ.map_source h0s
  have hs0 : ψ.symm (y₀, 0) = (y₀, 0) := by simpa [hψ0] using ψ.left_inv h0s
  -- The fibre maps `θ = (ψ (y₀, ·)).2` and `φ = (ψ.symm (y₀, ·)).2` are inverse near `0`.
  have hφ := hasDerivAt_snd_slice_right
    ((hψsymm.contDiffAt (ψ.open_target.mem_nhds h0t)).differentiableAt (by simp))
  have hθ : HasDerivAt (fun t ↦ (ψ (y₀, t)).2) (fderiv ℝ ψ (y₀, 0) (0, 1)).2
      (ψ.symm (y₀, 0)).2 := by
    rw [hs0]
    exact hasDerivAt_snd_slice_right
      ((hψ.contDiffAt (ψ.open_source.mem_nhds h0s)).differentiableAt (by simp))
  have hid : ((fun t ↦ (ψ (y₀, t)).2) ∘ fun t ↦ (ψ.symm (y₀, t)).2) =ᶠ[𝓝 0] id := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (ψ.open_target.mem_nhds h0t)] with t (ht : ((y₀, t) : E × ℝ) ∈ ψ.target)
    have hpair : ((y₀, (ψ.symm (y₀, t)).2) : E × ℝ) = ψ.symm (y₀, t) :=
      Prod.ext (hψsymm1 _ ht).symm rfl
    rw [Function.comp_apply, hpair, ψ.right_inv ht, id]
  have h1 := (hθ.comp 0 hφ).unique ((hasDerivAt_id 0).congr_of_eventuallyEq hid)
  intro h
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

omit [FiniteDimensional ℝ E] in
/-- An orientation of the inverse of a fibred chart `ψ` fixing `(y₀, 0)`: a sign `σ = ±1` and a
product neighbourhood `U × (-δ, δ)` of `(y₀, 0)` on which `u ↦ (ψ.symm (y, σ u)).2` is defined and
has positive derivative. -/
private theorem exists_sign_mul_fderiv_symm_pos {ψ : OpenPartialHomeomorph (E × ℝ) (E × ℝ)}
    {y₀ : E} (h0s : (y₀, 0) ∈ ψ.source) (hψ0 : ψ (y₀, 0) = (y₀, 0))
    (hψsymm1 : ∀ z ∈ ψ.target, (ψ.symm z).1 = z.1) (hψ : ContDiffOn ℝ ∞ ψ ψ.source)
    (hψsymm : ContDiffOn ℝ ∞ ψ.symm ψ.target) :
    ∃ (σ δ : ℝ) (U : Set E), |σ| = 1 ∧ 0 < δ ∧ IsOpen U ∧ y₀ ∈ U ∧
      ∀ y ∈ U, ∀ u ∈ Ioo (-δ) δ, ((y, σ * u) : E × ℝ) ∈ ψ.target ∧
        0 < σ * (fderiv ℝ ψ.symm (y, σ * u) (0, 1)).2 := by
  set D : E × ℝ → ℝ := fun z ↦ (fderiv ℝ ψ.symm z (0, 1)).2
  set σ : ℝ := if 0 < D (y₀, 0) then 1 else -1 with hσ
  have hσD : 0 < σ * D (y₀, 0) := by
    rw [hσ]
    split_ifs with h
    · simpa using h
    · simpa using lt_of_le_of_ne (not_lt.1 h)
        (fderiv_symm_apply_snd_ne_zero h0s hψ0 hψsymm1 hψ hψsymm)
  have hσabs : |σ| = 1 := by rw [hσ]; split_ifs <;> norm_num
  have hDc : ContinuousOn (fun z ↦ σ * D z) ψ.target :=
    continuousOn_const.mul (continuous_snd.comp_continuousOn
      ((hψsymm.continuousOn_fderiv_of_isOpen ψ.open_target (by simp)).clm_apply
        continuousOn_const))
  obtain ⟨U, V, hU, hy₀U, hV, h0V, hUV⟩ := mem_nhds_prod_iff'.mp
    ((hDc.isOpen_inter_preimage ψ.open_target isOpen_Ioi).mem_nhds
      ⟨hψ0 ▸ ψ.map_source h0s, hσD⟩)
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV 0 h0V
  have hIoo : Ioo (-δ) δ ⊆ V := by simpa [Real.ball_eq_Ioo] using hδV
  refine ⟨σ, δ, U, hσabs, hδ, hU, hy₀U, fun y hy u hu ↦ hUV ⟨hy, hIoo ?_⟩⟩
  rw [mem_Ioo, ← abs_lt] at hu ⊢
  rwa [abs_mul, hσabs, one_mul]

/-- **The square normal form along a critical zero section.** A family `k (y, s)` of functions of
one real variable, smooth near `(y₀, 0)`, critical along the zero section and with a nondegenerate
maximum at `(y₀, 0)`, reads `k (y, χ (y, u)) = k (y, 0) - c y * u ^ 2` for a smooth `c > 0` and a
smooth family `χ (y, ·)` of increasing maps onto neighbourhoods of `0`, with `χ (y₀, 0) = 0`. -/
private theorem exists_sq_normal_form {k : E × ℝ → ℝ} {y₀ : E} {N : Set (E × ℝ)}
    (hN : N ∈ 𝓝 (y₀, 0)) (hk : ContDiffOn ℝ ∞ k N)
    (hcrit : ∀ᶠ y in 𝓝 y₀, deriv (fun s ↦ k (y, s)) 0 = 0)
    (h2 : deriv (deriv fun s ↦ k (y₀, s)) 0 < 0) :
    ∃ (χ : E × ℝ → ℝ) (c : E → ℝ) (Y : Set E) (δ : ℝ), IsOpen Y ∧ y₀ ∈ Y ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ c Y ∧ (∀ y ∈ Y, 0 < c y) ∧ ContDiffOn ℝ ∞ χ (Y ×ˢ Ioo (-δ) δ) ∧
      χ (y₀, 0) = 0 ∧ (∀ y ∈ Y, ∀ u ∈ Ioo (-δ) δ, 0 < deriv (fun u ↦ χ (y, u)) u) ∧
      (∀ y ∈ Y, ∀ u ∈ Ioo (-δ) δ, k (y, χ (y, u)) = k (y, 0) - c y * u ^ 2) ∧
      ∀ᶠ z in 𝓝 (y₀, 0), ∃ u ∈ Ioo (-δ) δ, χ (z.1, u) = z.2 := by
  obtain ⟨ψ, c, U, h0s, hψ0, hψ1, hψsymm1, hψ, hψsymm, hU, hy₀U, hcU, hc0, hform⟩ :=
    exists_morse_chart_sub_mul_sq hN hk hcrit h2
  obtain ⟨σ, δ, U', hσabs, hδ, hU', hy₀U', hmem⟩ :=
    exists_sign_mul_fderiv_symm_pos h0s hψ0 hψsymm1 hψ hψsymm
  set Y := U' ∩ (U ∩ c ⁻¹' Ioi 0)
  have hY : IsOpen Y := hU'.inter (hcU.continuousOn.isOpen_inter_preimage hU isOpen_Ioi)
  have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσabs, one_mul]
  refine ⟨fun z ↦ (ψ.symm (z.1, σ * z.2)).2, c, Y, δ, hY, ⟨hy₀U', hy₀U, hc0⟩, hδ,
    hcU.mono fun y hy ↦ hy.2.1, fun y hy ↦ hy.2.2, ?_, ?_, fun y hy u hu ↦ ?_,
    fun y hy u hu ↦ ?_, ?_⟩
  · exact contDiff_snd.comp_contDiffOn (hψsymm.comp
      (contDiffOn_fst.prodMk (contDiffOn_const.mul contDiffOn_snd))
      fun z hz ↦ (hmem z.1 hz.1.1 z.2 hz.2).1)
  · simpa [hψ0] using congrArg Prod.snd (ψ.left_inv h0s)
  · -- The derivative is `σ` times the fibre derivative of `ψ.symm` at `(y, σ u)`, positive by
    -- the choice of `σ`.
    have hd := (hasDerivAt_snd_slice_right ((hψsymm.contDiffAt
      (ψ.open_target.mem_nhds (hmem y hy.1 u hu).1)).differentiableAt (by simp))).comp u
      ((hasDerivAt_id u).const_mul σ)
    have hd' : HasDerivAt (fun u ↦ (ψ.symm (y, σ * u)).2)
        ((fderiv ℝ ψ.symm (y, σ * u) (0, 1)).2 * σ) u := by
      simpa [Function.comp_def] using hd
    beta_reduce
    rw [hd'.deriv, mul_comm]
    exact (hmem y hy.1 u hu).2
  · have hw := (hmem y hy.1 u hu).1
    have hpair : ((y, (ψ.symm (y, σ * u)).2) : E × ℝ) = ψ.symm (y, σ * u) :=
      Prod.ext (hψsymm1 _ hw).symm rfl
    beta_reduce
    rw [hpair, hform _ (ψ.map_target hw), ψ.right_inv hw, hψsymm1 _ hw, mul_pow,
      ← sq_abs σ, hσabs]
    ring
  · -- Near `(y₀, 0)`, `u = σ θ` recovers the point from its chart image.
    have hθ : ContinuousAt (fun z ↦ (ψ z).2) (y₀, 0) :=
      continuous_snd.continuousAt.comp (ψ.continuousAt h0s)
    have hθ0 : Ioo (-δ) δ ∈ 𝓝 ((ψ (y₀, 0)).2) := by
      rw [hψ0]
      exact Ioo_mem_nhds (by linarith) hδ
    filter_upwards [ψ.open_source.mem_nhds h0s, hθ.preimage_mem_nhds hθ0]
      with z hzs (hzθ : (ψ z).2 ∈ Ioo (-δ) δ)
    refine ⟨σ * (ψ z).2, ?_, ?_⟩
    · rw [mem_Ioo, ← abs_lt] at hzθ ⊢
      rwa [abs_mul, hσabs, one_mul]
    have hpair : ((z.1, (ψ z).2) : E × ℝ) = ψ z := Prod.ext (hψ1 z).symm rfl
    rw [← mul_assoc, hσσ, one_mul, hpair, ψ.left_inv hzs]

/-- The sign of `a - c u²`, for `c > 0`, read through a strictly increasing `φ`: it is nonnegative
exactly when `a ≥ 0` and `φ u` lies between `φ (-(√a / √c))` and `φ (√a / √c)`. -/
private theorem nonneg_sub_mul_sq_iff {φ : ℝ → ℝ} {δ a c u : ℝ}
    (hφ : StrictMonoOn φ (Ioo (-δ) δ)) (hc : 0 < c) (hu : u ∈ Ioo (-δ) δ) (hr : √a / √c < δ) :
    0 ≤ a - c * u ^ 2 ↔ 0 ≤ a ∧ φ (-(√a / √c)) ≤ φ u ∧ φ u ≤ φ (√a / √c) := by
  have hr0 : 0 ≤ √a / √c := by positivity
  have habs (ha : 0 ≤ a) : |u| ≤ √a / √c ↔ c * u ^ 2 ≤ a := by
    rw [← Real.sqrt_div' _ hc.le, ← Real.sqrt_sq_eq_abs, Real.sqrt_le_sqrt_iff (by positivity),
      le_div_iff₀ hc, mul_comm]
  rw [hφ.le_iff_le ⟨by linarith, by linarith⟩ hu, hφ.le_iff_le hu ⟨by linarith, hr⟩, ← abs_le]
  constructor
  · intro h
    have ha : 0 ≤ a := by nlinarith [mul_nonneg hc.le (sq_nonneg u)]
    exact ⟨ha, (habs ha).2 (by linarith)⟩
  · rintro ⟨ha, h⟩
    linarith [(habs ha).1 h]

/-- The zeros of `a - c u²`, for `c > 0`, read through a strictly increasing `φ`: it vanishes
exactly when `a ≥ 0` and `φ u` is `φ (√a / √c)` or `φ (-(√a / √c))`. -/
private theorem sub_mul_sq_eq_zero_iff {φ : ℝ → ℝ} {δ a c u : ℝ}
    (hφ : StrictMonoOn φ (Ioo (-δ) δ)) (hc : 0 < c) (hu : u ∈ Ioo (-δ) δ) (hr : √a / √c < δ) :
    a - c * u ^ 2 = 0 ↔ 0 ≤ a ∧ (φ u = φ (√a / √c) ∨ φ u = φ (-(√a / √c))) := by
  have hr0 : 0 ≤ √a / √c := by positivity
  rw [hφ.injOn.eq_iff hu ⟨by linarith, hr⟩, hφ.injOn.eq_iff hu ⟨by linarith, by linarith⟩,
    ← sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · intro h
    have ha : 0 ≤ a := by nlinarith [mul_nonneg hc.le (sq_nonneg u)]
    refine ⟨ha, ?_⟩
    rw [div_pow, Real.sq_sqrt ha, Real.sq_sqrt hc.le, eq_div_iff hc.ne']
    linarith
  · rintro ⟨ha, h⟩
    rw [h, div_pow, Real.sq_sqrt ha, Real.sq_sqrt hc.le, mul_div_cancel₀ _ hc.ne', sub_self]

/-- The data of the fold normal form of `h`: the critical time `g y` of `h (·, y)`, and the square
normal form `h (g y + χ (y, u), y) = h (g y, y) - c y * u ^ 2` of `h` around it. -/
private theorem exists_fold_data {h : ℝ × E → ℝ} {y₀ : E} {W : Set (ℝ × E)} (hW : W ∈ 𝓝 (0, y₀))
    (hh : ContDiffOn ℝ ∞ h W) (h1 : deriv (fun t ↦ h (t, y₀)) 0 = 0)
    (h2 : deriv (deriv fun t ↦ h (t, y₀)) 0 < 0) :
    ∃ (g : E → ℝ) (χ : E × ℝ → ℝ) (c : E → ℝ) (Y : Set E) (δ : ℝ), IsOpen Y ∧ y₀ ∈ Y ∧
      0 < δ ∧ g y₀ = 0 ∧ ContDiffOn ℝ ∞ g Y ∧ ContDiffOn ℝ ∞ (fun y ↦ h (g y, y)) Y ∧
      ContDiffOn ℝ ∞ c Y ∧ (∀ y ∈ Y, 0 < c y) ∧ ContDiffOn ℝ ∞ χ (Y ×ˢ Ioo (-δ) δ) ∧
      χ (y₀, 0) = 0 ∧ (∀ y ∈ Y, ∀ u ∈ Ioo (-δ) δ, 0 < deriv (fun u ↦ χ (y, u)) u) ∧
      (∀ y ∈ Y, ∀ u ∈ Ioo (-δ) δ, h (g y + χ (y, u), y) = h (g y, y) - c y * u ^ 2) ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ), y₀), ∃ u ∈ Ioo (-δ) δ, g z.2 + χ (z.2, u) = z.1 := by
  -- The critical time `g`, by the implicit function theorem for `∂ₜ h`.
  set W' := (fun z : E × ℝ ↦ (z.2, z.1)) ⁻¹' W
  have hW' : W' ∈ 𝓝 (y₀, 0) :=
    (continuous_snd.prodMk continuous_fst).continuousAt.preimage_mem_nhds hW
  have hf : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ h (z.2, z.1)) W' :=
    hh.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (mapsTo_preimage _ _)
  have hH : (fderiv ℝ (fderiv ℝ fun t ↦ h (t, y₀)) 0).IsInvertible := by
    rw [isInvertible_fderiv_fderiv_iff_iteratedDeriv_two_ne_zero, iteratedDeriv_succ,
      iteratedDeriv_one]
    exact h2.ne
  obtain ⟨g, U, hU, hy₀U, hg0, hg, hgW, hgcrit, -⟩ :=
    exists_vertical_critical_section_of_contDiffOn (n := ∞) hW' hf
      (by rw [← toSpanSingleton_deriv, h1]; simp) hH (by simp)
  have hgc : ContinuousAt g y₀ := hg.continuousOn.continuousAt (hU.mem_nhds hy₀U)
  -- The family `k (y, s) = h (s + g y, y)`, critical along its zero section.
  set T : E × ℝ → E × ℝ := fun z ↦ (z.1, z.2 + g z.1)
  have hT : ContDiffOn ℝ ∞ T (U ×ˢ univ) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.add (hg.comp contDiffOn_fst fun z hz ↦ hz.1))
  have hN : U ×ˢ univ ∩ T ⁻¹' W' ∈ 𝓝 (y₀, 0) := by
    have hUu : U ×ˢ univ ∈ 𝓝 ((y₀, 0) : E × ℝ) :=
      (hU.prod isOpen_univ).mem_nhds ⟨hy₀U, mem_univ _⟩
    refine inter_mem hUu ((hT.continuousOn.continuousAt hUu).preimage_mem_nhds ?_)
    simpa [T, hg0] using hW'
  have hkcrit : ∀ᶠ y in 𝓝 y₀, deriv (fun s ↦ h (s + g y, y)) 0 = 0 := by
    filter_upwards [hU.mem_nhds hy₀U] with y hy
    have hshift := deriv_comp_add_const (fun t ↦ h (t, y)) (g y) 0
    rw [zero_add] at hshift
    rw [hshift, ← fderiv_apply_one_eq_deriv, hgcrit y hy]
    rfl
  obtain ⟨χ, c, Y, δ, hY, hy₀Y, hδ, hc, hcpos, hχ, hχ0, hχ', hform, hsurj⟩ :=
    exists_sq_normal_form (k := fun z ↦ h (z.2 + g z.1, z.1)) hN
      (hf.comp (hT.mono inter_subset_left) fun z hz ↦ hz.2) hkcrit (by simpa [hg0] using h2)
  have hYU : Y ∩ U ⊆ Y := inter_subset_left
  refine ⟨g, χ, c, Y ∩ U, δ, hY.inter hU, ⟨hy₀Y, hy₀U⟩, hδ, hg0, hg.mono inter_subset_right,
    (hh.comp (hg.prodMk contDiffOn_id) fun y hy ↦ hgW y hy).mono inter_subset_right, hc.mono hYU,
    fun y hy ↦ hcpos y hy.1, hχ.mono (prod_mono hYU subset_rfl), hχ0, fun y hy ↦ hχ' y hy.1,
    fun y hy u hu ↦ ?_, ?_⟩
  · simpa [add_comm] using hform y hy.1 u hu
  · -- Pull the surjectivity back along `(t, y) ↦ (y, t - g y)`.
    have hR : Tendsto (fun z : ℝ × E ↦ (z.2, z.1 - g z.2)) (𝓝 (0, y₀)) (𝓝 (y₀, 0)) := by
      simpa [hg0] using (continuousAt_snd.prodMk
        (continuousAt_fst.sub (hgc.comp continuousAt_snd))).tendsto (x := ((0 : ℝ), y₀))
    filter_upwards [hR.eventually hsurj] with z ⟨u, hu, hzu⟩
    exact ⟨u, hu, by rw [hzu]; ring⟩

omit [FiniteDimensional ℝ E] in
/-- The function `(r, y) ↦ g y + χ (y, r / √(c y))` is smooth near `(0, y₀)`. -/
private theorem exists_contDiffOn_add_div_sqrt {g c : E → ℝ} {χ : E × ℝ → ℝ} {Y : Set E} {y₀ : E}
    {δ : ℝ} (hY : Y ∈ 𝓝 y₀) (hδ : 0 < δ) (hg : ContDiffOn ℝ ∞ g Y) (hc : ContDiffOn ℝ ∞ c Y)
    (hcpos : ∀ y ∈ Y, 0 < c y) (hχ : ContDiffOn ℝ ∞ χ (Y ×ˢ Ioo (-δ) δ)) :
    ∃ O ∈ 𝓝 ((0 : ℝ), y₀), ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ g z.2 + χ (z.2, z.1 / √(c z.2))) O := by
  set O := Prod.snd ⁻¹' Y ∩ (fun z : ℝ × E ↦ z.1 / √(c z.2)) ⁻¹' Ioo (-δ) δ
  have hq : ContinuousAt (fun z : ℝ × E ↦ z.1 / √(c z.2)) (0, y₀) :=
    continuousAt_fst.div ((hc.continuousOn.continuousAt hY).comp continuousAt_snd).sqrt
      (Real.sqrt_pos.2 (hcpos y₀ (mem_of_mem_nhds hY))).ne'
  refine ⟨O, inter_mem (continuousAt_snd.preimage_mem_nhds hY)
    (hq.preimage_mem_nhds (by simpa using Ioo_mem_nhds (neg_neg_iff_pos.2 hδ) hδ)), ?_⟩
  have hsq : ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ √(c z.2)) O :=
    (hc.comp contDiffOn_snd fun z (hz : z ∈ O) ↦ hz.1).sqrt
      fun z (hz : z ∈ O) ↦ (hcpos z.2 hz.1).ne'
  exact (hg.comp contDiffOn_snd fun z (hz : z ∈ O) ↦ hz.1).add (hχ.comp (contDiffOn_snd.prodMk
    (contDiffOn_fst.div hsq fun z (hz : z ∈ O) ↦ (Real.sqrt_pos.2 (hcpos z.2 hz.1)).ne'))
    fun z (hz : z ∈ O) ↦ ⟨hz.1, hz.2⟩)

/-- **The fold normal form.** Let `h (t, y)` be smooth near `(0, y₀)`, for a parameter `y` in a
finite-dimensional space, with `h (0, y₀) = 0`, `∂ₜ h (0, y₀) = 0` and `∂ₜ² h (0, y₀) < 0`. Then
there are `Q (r, y)` and `a y`, smooth near `(0, y₀)` and `y₀`, with `Q (0, y₀) = 0`,
`a y₀ = 0` and `∂ᵣ Q (0, y₀) > 0`, such that near `(0, y₀)`:
* `h (t, y) ≥ 0` exactly when `a y ≥ 0` and `Q (-√(a y), y) ≤ t ≤ Q (√(a y), y)`;
* `h (t, y) = 0` exactly when `a y ≥ 0` and `t` is `Q (√(a y), y)` or `Q (-√(a y), y)`.

In particular `a y ≥ 0` whenever `h (0, y) ≥ 0`, and `Q (-√(a y), y) ≤ Q (√(a y), y)` for `y`
near `y₀`. -/
theorem exists_fold_normal_form {h : ℝ × E → ℝ} {y₀ : E} {W : Set (ℝ × E)}
    (hW : W ∈ 𝓝 (0, y₀)) (hh : ContDiffOn ℝ ∞ h W) (h0 : h (0, y₀) = 0)
    (h1 : deriv (fun t ↦ h (t, y₀)) 0 = 0) (h2 : deriv (deriv fun t ↦ h (t, y₀)) 0 < 0) :
    ∃ (Q : ℝ × E → ℝ) (a : E → ℝ),
      (∃ O ∈ 𝓝 ((0 : ℝ), y₀), ContDiffOn ℝ ∞ Q O) ∧ (∃ Y ∈ 𝓝 y₀, ContDiffOn ℝ ∞ a Y) ∧
      Q (0, y₀) = 0 ∧ a y₀ = 0 ∧ 0 < deriv (fun r ↦ Q (r, y₀)) 0 ∧
      (∀ᶠ y in 𝓝 y₀, 0 ≤ h (0, y) → 0 ≤ a y) ∧
      (∀ᶠ y in 𝓝 y₀, Q (-√(a y), y) ≤ Q (√(a y), y)) ∧
      (∀ᶠ z in 𝓝 ((0 : ℝ), y₀),
        0 ≤ h z ↔ 0 ≤ a z.2 ∧ Q (-√(a z.2), z.2) ≤ z.1 ∧ z.1 ≤ Q (√(a z.2), z.2)) ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ), y₀),
        h z = 0 ↔ 0 ≤ a z.2 ∧ (z.1 = Q (√(a z.2), z.2) ∨ z.1 = Q (-√(a z.2), z.2)) := by
  obtain ⟨g, χ, c, Y, δ, hY, hy₀Y, hδ, hg0, hg, ha, hc, hcpos, hχ, hχ0, hχ', hform, hsurj⟩ :=
    exists_fold_data hW hh h1 h2
  set a : E → ℝ := fun y ↦ h (g y, y) with ha_def
  set Q : ℝ × E → ℝ := fun z ↦ g z.2 + χ (z.2, z.1 / √(c z.2)) with hQ_def
  have hYn : Y ∈ 𝓝 y₀ := hY.mem_nhds hy₀Y
  have ha0 : a y₀ = 0 := by simp [ha_def, hg0, h0]
  have hsc : 0 < √(c y₀) := Real.sqrt_pos.2 (hcpos y₀ hy₀Y)
  have hmono (y) (hy : y ∈ Y) : StrictMonoOn (fun u ↦ χ (y, u)) (Ioo (-δ) δ) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (hχ.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨hy, hu⟩)
      fun u hu ↦ hχ' y hy u (interior_subset hu)
  -- `√(a y) / √(c y)` is small near `y₀`, since `a y₀ = 0`.
  have hsmall : ∀ᶠ y in 𝓝 y₀, y ∈ Y ∧ √(a y) / √(c y) < δ := by
    have hr : ContinuousAt (fun y ↦ √(a y) / √(c y)) y₀ :=
      (ha.continuousOn.continuousAt hYn).sqrt.div (hc.continuousOn.continuousAt hYn).sqrt hsc.ne'
    filter_upwards [hYn, hr.eventually (gt_mem_nhds (by simpa [ha0] using hδ))] with y hy hyr
    exact ⟨hy, hyr⟩
  -- Near `(0, y₀)`, `h (t, y) = a y - c y * u ^ 2` for `t = g y + χ (y, u)`.
  have hsign : ∀ᶠ z in 𝓝 ((0 : ℝ), y₀),
      (0 ≤ h z ↔ 0 ≤ a z.2 ∧ Q (-√(a z.2), z.2) ≤ z.1 ∧ z.1 ≤ Q (√(a z.2), z.2)) ∧
      (h z = 0 ↔ 0 ≤ a z.2 ∧ (z.1 = Q (√(a z.2), z.2) ∨ z.1 = Q (-√(a z.2), z.2))) := by
    filter_upwards [continuousAt_snd.tendsto.eventually hsmall, hsurj]
      with ⟨t, y⟩ ⟨hy, hr⟩ ⟨u, hu, hzu⟩
    dsimp only at hy hr hzu ⊢
    subst hzu
    rw [hform y hy u hu]
    simp only [hQ_def, neg_div, add_le_add_iff_left, add_right_inj]
    exact ⟨nonneg_sub_mul_sq_iff (hmono y hy) (hcpos y hy) hu hr,
      sub_mul_sq_eq_zero_iff (hmono y hy) (hcpos y hy) hu hr⟩
  refine ⟨Q, a, exists_contDiffOn_add_div_sqrt hYn hδ hg hc hcpos hχ, ⟨Y, hYn, ha⟩,
    by simp [hQ_def, hg0, hχ0], ha0, ?_, ?_, ?_, hsign.mono fun z hz ↦ hz.1,
    hsign.mono fun z hz ↦ hz.2⟩
  · -- `∂ᵣ Q (0, y₀) = ∂ᵤ χ (y₀, 0) / √(c y₀)`.
    have hχd := hχ' y₀ hy₀Y 0 ⟨neg_neg_iff_pos.2 hδ, hδ⟩
    have hd := ((differentiableAt_of_deriv_ne_zero hχd.ne').hasDerivAt.comp_of_eq 0
      ((hasDerivAt_id' (0 : ℝ)).div_const (√(c y₀))) (zero_div _).symm).const_add (g y₀)
    have hQd : HasDerivAt (fun r ↦ Q (r, y₀)) (deriv (fun u ↦ χ (y₀, u)) 0 * (1 / √(c y₀))) 0 :=
      by simpa only [hQ_def, Function.comp_def] using hd
    rw [hQd.deriv]
    exact mul_pos hχd (one_div_pos.2 hsc)
  · filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hsign] with y hy h0y
    exact (hy.1.1 h0y).1
  · filter_upwards [hsmall] with y ⟨hy, hr⟩
    have hr0 : 0 ≤ √(a y) / √(c y) := by positivity
    simp only [hQ_def, neg_div, add_le_add_iff_left]
    exact (hmono y hy).monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hr⟩ (by linarith)

end TauCeti
