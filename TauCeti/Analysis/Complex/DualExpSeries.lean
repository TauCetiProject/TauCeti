/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Series of exponentials of linear forms

Let `ℓ i` be linear forms on a finite-dimensional complex normed space `E` and `c i` vectors in a
complex Banach space, indexed by an arbitrary type. If the series `∑ i, exp (ℓ i y) • c i`
converges absolutely at every point `y` near `x`, then it is dominated near `x` by a summable
series of constants. Indeed `‖exp (ℓ i y) • c i‖ = exp (re (ℓ i y)) * ‖c i‖`, and on a simplex the
real-linear function `re ∘ ℓ i` is at most its value at some vertex, so the sum of the norms of
the terms at the finitely many vertices bounds the `i`-th term on the whole simplex. No
condition on the exponents is needed. Hence the sum is holomorphic near `x` and can be
differentiated termwise, also along curves in `E` that are complex-differentiable at the point of
evaluation.

The products of two intertwining operators of a vertex operator algebra have matrix coefficients
of the form `∑ i, c i * z₁ ^ a i * z₂ ^ b i` on `0 < ‖z₂‖ < ‖z₁‖`, with complex exponents. In the
logarithmic coordinates `u = log z₁`, `v = log z₂` the terms are `exp (a i * u + b i * v) * c i` on
`re v < re u`. At `z₁ = 1 + t`, `z₂ = 1` with `0 < t` they become `(1 + t) ^ a i * c i`.

## Main results

* `Filter.Eventually.exists_summable_bound_cexp_smul`: absolute convergence near a point
  gives a summable bound for the terms that is uniform near the point.
* `Filter.Eventually.hasFDerivAt_tsum_cexp_smul`, `HasDerivAt.tsum_cexp_comp_smul`: termwise
  differentiation of `∑ i, exp (ℓ i y) • c i`, and of its composition with a curve that is
  complex-differentiable at the point of evaluation.
* `TauCeti.hasDerivAt_tsum_cexp_add_smul_of_re_lt`: termwise differentiation of
  `∑ i, exp (a i * u + b i * v) • c i` along two functions `u`, `v` that are complex-differentiable
  at a point where `re v < re u`.
* `TauCeti.differentiableOn_of_hasSum_mul_cexp`: a series `∑ i, a i * exp (l i * z)` converging on
  an open set has a holomorphic sum there; for example `∑ n, aₙ e^{-nz}` on a half-plane of
  convergence.
* `TauCeti.hasDerivAt_tsum_cpow_smul`: termwise differentiation of `∑ i, z ^ a i • c i` on the
  slit plane, for the principal branch of the powers.
* `TauCeti.hasDerivAt_tsum_one_add_cpow_smul`, `TauCeti.hasDerivAt_tsum_one_add_ofReal_cpow_smul`:
  the series `∑ i, (1 + z) ^ a i • c i` at complex `z` with `1 < ‖1 + z‖` and `1 + z` in the slit
  plane, and at real `t > 0`.

## Provenance

The domination argument is adapted from `FusionImpliesPivotal/ExponentialBox.lean` in Kim
Morrison's `fusion-implies-pivotal` project, where it is proved for two variables using the corners
of a box.
-/

public section

open Complex Filter Set Topology

namespace TauCeti

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {c : ι → F}

/-- If a series `∑ i, exp (ℓ i y) • c i` of exponentials of real-linear maps `ℓ i : E → ℂ` on a
finite-dimensional space converges absolutely at every `y` near `x`, then near `x` its terms are
bounded by a summable family of constants. -/
theorem _root_.Filter.Eventually.exists_summable_bound_cexp_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ℓ : ι → E →ₗ[ℝ] ℂ} {x : E}
    (h : ∀ᶠ y in 𝓝 x, Summable fun i ↦ ‖cexp (ℓ i y) • c i‖) :
    ∃ u : ι → ℝ, Summable u ∧ ∀ᶠ y in 𝓝 x, ∀ i, ‖cexp (ℓ i y) • c i‖ ≤ u i := by
  obtain ⟨b, hxb, hb⟩ := exists_mem_interior_convexHull_affineBasis h
  refine ⟨fun i ↦ ∑ j, ‖cexp (ℓ i (b j)) • c i‖,
    summable_sum fun j _ ↦ hb (subset_convexHull ℝ _ (mem_range_self j)), ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hxb] with y hy i
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := ((reLm ∘ₗ ℓ i).convexOn convex_univ).exists_ge_of_mem_convexHull
    (subset_univ _) hy
  refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ ‖cexp (ℓ i (b j)) • c i‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j))
  simp only [norm_smul, norm_exp]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hj) (norm_nonneg _)

private theorem hasFDerivAt_cexp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ℓ : E →L[ℂ] ℂ) (c : F) (x : E) :
    HasFDerivAt (fun y ↦ cexp (ℓ y) • c) (ℓ.smulRight (cexp (ℓ x) • c)) x := by
  refine (ℓ.hasFDerivAt.cexp.smul_const c).congr_fderiv ?_
  ext v
  simp [smul_smul, mul_comm]

section Deriv

variable [CompleteSpace F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {ℓ : ι → E →L[ℂ] ℂ}

/-- If `∑ i, exp (ℓ i y) • c i` converges absolutely at every `y` near `x`, then the series of
Fréchet derivatives of its terms at `x` converges absolutely, and its sum is the Fréchet derivative
of the sum at `x`. -/
theorem _root_.Filter.Eventually.hasFDerivAt_tsum_cexp_smul {x : E}
    (h : ∀ᶠ y in 𝓝 x, Summable fun i ↦ ‖cexp (ℓ i y) • c i‖) :
    (Summable fun i ↦ ‖(ℓ i).smulRight (cexp (ℓ i x) • c i)‖) ∧
      HasFDerivAt (fun y ↦ ∑' i, cexp (ℓ i y) • c i)
        (∑' i, (ℓ i).smulRight (cexp (ℓ i x) • c i)) x := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  obtain ⟨u, hu, hle⟩ :=
    h.exists_summable_bound_cexp_smul (ℓ := fun i ↦ (ℓ i).toLinearMap.restrictScalars ℝ)
  obtain ⟨U, hUle, hU, hxU⟩ := eventually_nhds_iff.mp hle
  have hd (i : ι) : DifferentiableOn ℂ (fun y ↦ cexp (ℓ i y) • c i) U := fun y _ ↦
    (hasFDerivAt_cexp_smul (ℓ i) (c i) y).differentiableAt.differentiableWithinAt
  have hle' (i : ι) (y : E) (hy : y ∈ U) : ‖cexp (ℓ i y) • c i‖ ≤ u i := hUle y hy i
  simp only [← fun i ↦ (hasFDerivAt_cexp_smul (ℓ i) (c i) x).fderiv]
  exact ⟨hu.summable_norm_fderiv_of_norm_le hd hU hle' hxU,
    hu.hasFDerivAt_tsum_of_norm_le hd hU hle' hxU⟩

/-- If `∑ i, exp (ℓ i y) • c i` converges absolutely at every `y` near `γ z`, and the curve `γ` has
derivative `γ'` at `z`, then `∑ i, exp (ℓ i (γ w)) • c i` can be differentiated termwise at
`w = z`, and the series of derivatives converges absolutely. -/
theorem _root_.HasDerivAt.tsum_cexp_comp_smul {γ : ℂ → E} {γ' : E} {z : ℂ} (hγ : HasDerivAt γ γ' z)
    (h : ∀ᶠ y in 𝓝 (γ z), Summable fun i ↦ ‖cexp (ℓ i y) • c i‖) :
    (Summable fun i ↦ ‖(ℓ i γ' * cexp (ℓ i (γ z))) • c i‖) ∧
      HasDerivAt (fun w ↦ ∑' i, cexp (ℓ i (γ w)) • c i)
        (∑' i, (ℓ i γ' * cexp (ℓ i (γ z))) • c i) z := by
  obtain ⟨hs, hd⟩ := h.hasFDerivAt_tsum_cexp_smul
  refine ⟨(hs.mul_right ‖γ'‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_, ?_⟩
  · simpa [smul_smul] using ((ℓ i).smulRight (cexp (ℓ i (γ z)) • c i)).le_opNorm γ'
  · refine (hd.comp_hasDerivAt z hγ).congr_deriv ?_
    simpa [smul_smul] using (ContinuousLinearMap.apply ℂ F γ').map_tsum hs.of_norm

/-- **Products in logarithmic coordinates.** If `∑ i, exp (a i * u + b i * v) • c i` converges
absolutely whenever `re v < re u`, and `f`, `g` are complex-differentiable at `z` with
`re (g z) < re (f z)`, then `∑ i, exp (a i * f w + b i * g w) • c i` can be differentiated termwise
at `w = z`, and the series of derivatives converges absolutely. -/
theorem hasDerivAt_tsum_cexp_add_smul_of_re_lt {a b : ι → ℂ}
    (h : ∀ u v : ℂ, v.re < u.re → Summable fun i ↦ ‖cexp (a i * u + b i * v) • c i‖)
    {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z)
    (hlt : (g z).re < (f z).re) :
    (Summable fun i ↦ ‖((a i * f' + b i * g') * cexp (a i * f z + b i * g z)) • c i‖) ∧
      HasDerivAt (fun w ↦ ∑' i, cexp (a i * f w + b i * g w) • c i)
        (∑' i, ((a i * f' + b i * g') * cexp (a i * f z + b i * g z)) • c i) z := by
  have hU : ∀ᶠ p : ℂ × ℂ in 𝓝 (f z, g z), p.2.re < p.1.re :=
    (isOpen_lt (continuous_re.comp continuous_snd) (continuous_re.comp continuous_fst)).mem_nhds hlt
  simpa using (hf.prodMk hg).tsum_cexp_comp_smul (c := c)
    (ℓ := fun i ↦ a i • ContinuousLinearMap.fst ℂ ℂ ℂ + b i • ContinuousLinearMap.snd ℂ ℂ ℂ)
    (hU.mono fun p hp ↦ by simpa using h p.1 p.2 hp)

/-- **Holomorphy of exponential series.** If `f z = ∑ i, a i * exp (l i * z)` at every point `z`
of an open set `U`, then `f` is holomorphic on `U`. No condition on the exponents `l i` is needed.
For example, a series `∑ n, aₙ e^{-nz}` is holomorphic on any open half-plane `σ < re z` where it
converges (take `l n = -n` and rewrite with `Complex.exp_natCast_mul`). -/
theorem differentiableOn_of_hasSum_mul_cexp {a l : ι → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : ∀ z ∈ U, HasSum (fun i ↦ a i * cexp (l i * z)) (f z)) :
    DifferentiableOn ℂ f U := by
  have hterm (i : ι) (w : ℂ) :
      cexp ((l i • ContinuousLinearMap.id ℂ ℂ) w) • a i = a i * cexp (l i * w) := by
    rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  intro z hz
  -- A convergent series of complex numbers converges absolutely, so absolute convergence on the
  -- open set `U` makes the series termwise differentiable at `z`.
  have key := (hasDerivAt_id z).tsum_cexp_comp_smul (c := a)
    (ℓ := fun i ↦ l i • ContinuousLinearMap.id ℂ ℂ) <| by
      filter_upwards [hU.mem_nhds hz] with w hw
      simpa only [id, hterm] using summable_norm_iff.2 (hf w hw).summable
  refine (key.2.congr_of_eventuallyEq ?_).differentiableAt.differentiableWithinAt
  filter_upwards [hU.mem_nhds hz] with w hw
  simpa only [id, hterm] using (hf w hw).tsum_eq.symm

/-- If the series `∑ i, z ^ a i • c i` of principal powers with complex exponents converges
absolutely at every `z` near a point `z₀` of the slit plane, then it can be differentiated termwise
at `z₀`, and the series of derivatives converges absolutely. -/
theorem hasDerivAt_tsum_cpow_smul {a : ι → ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ slitPlane)
    (h : ∀ᶠ z in 𝓝 z₀, Summable fun i ↦ ‖z ^ a i • c i‖) :
    (Summable fun i ↦ ‖(a i * z₀ ^ (a i - 1)) • c i‖) ∧
      HasDerivAt (fun z ↦ ∑' i, z ^ a i • c i) (∑' i, (a i * z₀ ^ (a i - 1)) • c i) z₀ := by
  have hz₀' : z₀ ≠ 0 := slitPlane_ne_zero hz₀
  have hexp : ∀ᶠ u in 𝓝 (log z₀), Summable fun i ↦ ‖cexp (a i * u) • c i‖ := by
    have h₁ : ∀ᶠ u in 𝓝 (log z₀), log (cexp u) = u :=
      expOpenPartialHomeomorph.eventually_left_inverse' hz₀
    have h₂ : Tendsto cexp (𝓝 (log z₀)) (𝓝 z₀) :=
      expOpenPartialHomeomorph.symm.tendsto_symm hz₀
    filter_upwards [h₁, h₂.eventually h] with u hu hs
    simpa [cpow_def_of_ne_zero (exp_ne_zero u), hu, mul_comm] using hs
  have key := (hasDerivAt_log hz₀).tsum_cexp_comp_smul (c := c)
    (ℓ := fun i ↦ a i • ContinuousLinearMap.id ℂ ℂ) hexp
  have hterm (i : ι) : a i * z₀⁻¹ * cexp (a i * log z₀) = a i * z₀ ^ (a i - 1) := by
    rw [cpow_sub _ _ hz₀', cpow_one, cpow_def_of_ne_zero hz₀', mul_comm (log z₀)]
    ring
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hterm] at key
  refine ⟨key.1, key.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_slitPlane.mem_nhds hz₀] with z hz
  simp only [cpow_def_of_ne_zero (slitPlane_ne_zero hz), mul_comm (log z)]

/-- **The product at `z₁ = 1 + z`, `z₂ = 1`.** If `∑ i, exp (a i * u) • c i` converges absolutely
whenever `0 < re u`, then `∑ i, (1 + z) ^ a i • c i` can be differentiated termwise at every `z`
with `1 < ‖1 + z‖` and `1 + z` in the slit plane, and the series of derivatives converges
absolutely. -/
theorem hasDerivAt_tsum_one_add_cpow_smul {a : ι → ℂ}
    (h : ∀ u : ℂ, 0 < u.re → Summable fun i ↦ ‖cexp (a i * u) • c i‖) {z : ℂ}
    (hz : 1 + z ∈ slitPlane) (hz1 : 1 < ‖1 + z‖) :
    (Summable fun i ↦ ‖(a i * (1 + z) ^ (a i - 1)) • c i‖) ∧
      HasDerivAt (fun w ↦ ∑' i, (1 + w) ^ a i • c i)
        (∑' i, (a i * (1 + z) ^ (a i - 1)) • c i) z := by
  refine (hasDerivAt_tsum_cpow_smul hz ?_).imp_right fun hd ↦ hd.comp_const_add 1 z
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz1] with w hw
  have hw0 : w ≠ 0 := norm_pos_iff.mp (one_pos.trans hw)
  simpa [cpow_def_of_ne_zero hw0, mul_comm] using
    h (log w) (by rw [log_re]; exact Real.log_pos hw)

/-- **The product at `z₁ = 1 + t`, `z₂ = 1` for real `t > 0`.** If `∑ i, exp (a i * u) • c i`
converges absolutely whenever `0 < re u`, then the function `t ↦ ∑ i, (1 + t) ^ a i • c i` of a real
variable can be differentiated termwise at every `t > 0`, and the series of derivatives converges
absolutely. -/
theorem hasDerivAt_tsum_one_add_ofReal_cpow_smul {a : ι → ℂ}
    (h : ∀ u : ℂ, 0 < u.re → Summable fun i ↦ ‖cexp (a i * u) • c i‖) {t : ℝ} (ht : 0 < t) :
    (Summable fun i ↦ ‖(a i * (1 + t : ℂ) ^ (a i - 1)) • c i‖) ∧
      HasDerivAt (fun s : ℝ ↦ ∑' i, (1 + s : ℂ) ^ a i • c i)
        (∑' i, (a i * (1 + t : ℂ) ^ (a i - 1)) • c i) t := by
  have h1 : (1 + t : ℂ) = ((1 + t : ℝ) : ℂ) := by push_cast; rfl
  refine (hasDerivAt_tsum_one_add_cpow_smul h (z := t) ?_ ?_).imp_right fun hd ↦ by
    simpa [Function.comp_def] using hd.scomp t ofRealCLM.hasDerivAt
  · rw [h1]
    exact ofReal_mem_slitPlane.mpr (by positivity)
  · rw [h1, norm_real, Real.norm_of_nonneg (by positivity)]
    linarith

end Deriv

end TauCeti
