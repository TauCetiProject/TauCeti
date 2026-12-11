/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.NumberTheory.LSeries.HurwitzZeta.OneHalf

/-!
# Mellin transforms of the theta constants and the Riemann zeta function

On the imaginary axis `τ = i x²` the theta constants are Mathlib's Hurwitz theta kernels:
`θ₃(0|it) = evenKernel 0 t`, `θ₂(0|it) = evenKernel (1/2) t` and `θ₄(0|it) = cosKernel (1/2) t`.
Their Mellin transforms are therefore completed Hurwitz zeta functions, and at `a = 0, 1/2` these
are multiples of `π^{-s/2} Γ(s/2) ζ(s)` (DLMF 20.10.1–20.10.3):

* `∫₀^∞ x^{s-1} θ₂(0|ix²) dx = (2^s - 1) π^{-s/2} Γ(s/2) ζ(s)` for `Re s > 1`;
* `∫₀^∞ x^{s-1} (θ₃(0|ix²) - 1) dx = π^{-s/2} Γ(s/2) ζ(s)` for `Re s > 1`;
* `∫₀^∞ x^{s-1} (1 - θ₄(0|ix²)) dx = (1 - 2^{1-s}) π^{-s/2} Γ(s/2) ζ(s)` for `Re s > 0`,
  `s ≠ 1`, and `∫₀^∞ (1 - θ₄(0|ix²)) dx = log 2`.

Each statement includes the absolute convergence of the integral, so the junk value `0` of a
divergent Bochner integral plays no role. At `s = 1` the right side of the third formula has a
removable singularity: Mathlib's `riemannZeta 1` is a junk value, and the formula would give `0`
instead of the limit `log 2`, which is therefore stated separately.

## Main results

* `TauCeti.jacobiThetaThree_zero_I_mul_ofReal`, `TauCeti.jacobiThetaTwo_zero_I_mul_ofReal`,
  `TauCeti.jacobiThetaFour_zero_I_mul_ofReal`: the theta constants on the imaginary axis as
  Hurwitz theta kernels.
* `TauCeti.mellin_jacobiThetaTwo`: the Mellin transform of `θ₂(0|ix²)` (DLMF 20.10.1).
* `TauCeti.mellin_jacobiThetaThree_sub_one`: the Mellin transform of `θ₃(0|ix²) - 1`
  (DLMF 20.10.2).
* `TauCeti.hasMellin_one_sub_jacobiThetaFour`: for `Re s > 0`, the Mellin transform of
  `1 - θ₄(0|ix²)` is `-completedCosZeta (1/2) s`.
* `TauCeti.mellin_one_sub_jacobiThetaFour`, `TauCeti.mellin_one_sub_jacobiThetaFour_one`: the
  Mellin transform of `1 - θ₄(0|ix²)` for `Re s > 0`, `s ≠ 1`, and its value `log 2` at `s = 1`
  (DLMF 20.10.3).

## References

* NIST *Digital Library of Mathematical Functions*, §20.10 (20.10.1–20.10.3).
* D. Mumford, *Tata Lectures on Theta I*, Ch. I §16, p. 85.
* E. M. Stein, R. Shakarchi, *Complex Analysis*, Ch. 6, Thms. 2.2–2.3, p. 170.
* B. Braams, `lean-DLMF`, `DLMF/Theta/Integrals.lean` <https://github.com/bjbraams/lean-DLMF>:
  the statements and the treatment of the point `s = 1`.
-/

public section

open Complex Filter Topology Set MeasureTheory HurwitzZeta
open scoped Real

namespace TauCeti

/-! ### The theta constants on the imaginary axis -/

/-- `θ₃(0|it) = ∑_{n ∈ ℤ} e^{-π n² t}` is Mathlib's even Hurwitz kernel `evenKernel 0 t`. -/
theorem jacobiThetaThree_zero_I_mul_ofReal (t : ℝ) :
    jacobiThetaThree 0 (I * t) = evenKernel 0 t := by
  simpa [jacobiThetaThree_def] using (evenKernel_def 0 t).symm

/-- `θ₂(0|it) = ∑_{n ∈ ℤ} e^{-π (n + 1/2)² t}` is Mathlib's even Hurwitz kernel
`evenKernel (1/2) t`. -/
theorem jacobiThetaTwo_zero_I_mul_ofReal (t : ℝ) :
    jacobiThetaTwo 0 (I * t) = evenKernel (1 / 2 : ℝ) t := by
  rw [evenKernel_def, jacobiThetaTwo_def, thetaMultiplier_def]
  congr 1
  · congr 1
    push_cast
    ring_nf
    rw [I_sq]
    ring
  · congr 1
    push_cast
    ring

/-- `θ₄(0|it) = ∑_{n ∈ ℤ} (-1)ⁿ e^{-π n² t}` is Mathlib's cosine Hurwitz kernel
`cosKernel (1/2) t`. -/
theorem jacobiThetaFour_zero_I_mul_ofReal (t : ℝ) :
    jacobiThetaFour 0 (I * t) = cosKernel (1 / 2 : ℝ) t := by
  rw [cosKernel_def, jacobiThetaFour_def, zero_div, zero_add]
  push_cast
  rfl

/-! ### `θ₂` and `θ₃` -/

/-- For `Re s > 1`, the point `s / 2` lies to the right of the parameter `k = 1/2` of the even
Hurwitz pair. -/
private theorem hurwitzEvenFEPair_k_lt_re (a : UnitAddCircle) {s : ℂ} (hs : 1 < s.re) :
    (hurwitzEvenFEPair a).k < (s / 2).re := by
  rw [div_ofNat_re]
  -- the parameter `k` of the even Hurwitz pair is `1 / 2`
  change (1 / 2 : ℝ) < s.re / 2
  linarith

/-- **The Mellin transform of `θ₃ - 1`** (DLMF 20.10.2): for `Re s > 1`, the integral
`∫₀^∞ x^{s-1} (θ₃(0|ix²) - 1) dx` converges absolutely and equals `π^{-s/2} Γ(s/2) ζ(s)`. -/
theorem mellin_jacobiThetaThree_sub_one {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (jacobiThetaThree 0 (I * x ^ 2) - 1))
        (Ioi 0) ∧
      mellin (fun x : ℝ ↦ jacobiThetaThree 0 (I * x ^ 2) - 1) s =
        (π : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s := by
  have hM := ((hurwitzEvenFEPair 0).hasMellin (hurwitzEvenFEPair_k_lt_re _ hs)).comp_sq
  have hf : (fun x : ℝ ↦ (hurwitzEvenFEPair 0).f (x ^ 2) - (hurwitzEvenFEPair 0).f₀) =
      fun x : ℝ ↦ jacobiThetaThree 0 (I * x ^ 2) - 1 := by
    funext x
    rw [← ofReal_pow, jacobiThetaThree_zero_I_mul_ofReal]
    simp [hurwitzEvenFEPair]
  rw [hf] at hM
  refine ⟨hM.1, hM.2.trans ?_⟩
  rw [← Gammaℝ_def, riemannZeta_def_of_ne_zero (by rintro rfl; norm_num at hs),
    mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by linarith)), ← completedHurwitzZetaEven_zero,
    completedHurwitzZetaEven, real_smul]
  push_cast
  ring

/-- **The Mellin transform of `θ₂`** (DLMF 20.10.1): for `Re s > 1`, the integral
`∫₀^∞ x^{s-1} θ₂(0|ix²) dx` converges absolutely and equals `(2^s - 1) π^{-s/2} Γ(s/2) ζ(s)`. -/
theorem mellin_jacobiThetaTwo {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * jacobiThetaTwo 0 (I * x ^ 2)) (Ioi 0) ∧
      mellin (fun x : ℝ ↦ jacobiThetaTwo 0 (I * x ^ 2)) s =
        (2 ^ s - 1) * (π : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s := by
  have hM :=
    ((hurwitzEvenFEPair (1 / 2 : ℝ)).hasMellin (hurwitzEvenFEPair_k_lt_re _ hs)).comp_sq
  have hf : (fun x : ℝ ↦ (hurwitzEvenFEPair (1 / 2 : ℝ)).f (x ^ 2) -
      (hurwitzEvenFEPair (1 / 2 : ℝ)).f₀) = fun x : ℝ ↦ jacobiThetaTwo 0 (I * x ^ 2) := by
    funext x
    rw [← ofReal_pow, jacobiThetaTwo_zero_I_mul_ofReal]
    simp only [hurwitzEvenFEPair, Function.comp_apply, one_half_ne_zero, ite_false, sub_zero]
  rw [hf] at hM
  refine ⟨hM.1, hM.2.trans ?_⟩
  rw [mul_assoc _ _ (Complex.Gamma _), ← Gammaℝ_def, mul_assoc, mul_comm _ (riemannZeta s),
    ← mul_assoc, ← hurwitzZetaEven_one_half (by rintro rfl; norm_num at hs),
    hurwitzZetaEven_def_of_ne_or_ne (Or.inl one_half_ne_zero),
    div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by linarith)), completedHurwitzZetaEven,
    real_smul]
  push_cast
  ring

/-! ### `θ₄` -/

/-- `1 - θ₄(0|it) = 1 - cosKernel (1/2) t` decays exponentially as `t → ∞`. -/
private theorem one_sub_cosKernel_isBigO :
    ∃ p : ℝ, 0 < p ∧ (fun t : ℝ ↦ 1 - (cosKernel (1 / 2 : ℝ) t : ℂ)) =O[atTop]
      fun t ↦ Real.exp (-p * t) := by
  obtain ⟨p, hp, h⟩ := isBigO_atTop_cosKernel_sub ((1 / 2 : ℝ) : UnitAddCircle)
  refine ⟨p, hp, ((Complex.isBigO_ofReal_left.mpr h).neg_left).congr_left fun t ↦ ?_⟩
  push_cast
  ring

/-- `1 - θ₄(0|it)` is bounded as `t → 0+`. -/
private theorem one_sub_cosKernel_isBigO_nhdsGT :
    (fun t : ℝ ↦ 1 - (cosKernel (1 / 2 : ℝ) t : ℂ)) =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
  have h : Tendsto (fun t : ℝ ↦ 1 - (cosKernel (1 / 2 : ℝ) t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((continuous_ofReal.tendsto 0).comp tendsto_cosKernel_one_half_nhdsGT_zero)
  simpa only [neg_zero, Real.rpow_zero] using h.isBigO_one ℝ

/-- `1 - θ₄(0|it)` is locally integrable on `(0, ∞)`. -/
private theorem locallyIntegrableOn_one_sub_cosKernel :
    LocallyIntegrableOn (fun t : ℝ ↦ 1 - (cosKernel (1 / 2 : ℝ) t : ℂ)) (Ioi 0) :=
  (continuousOn_const.sub (continuous_ofReal.comp_continuousOn
    (continuousOn_cosKernel _))).locallyIntegrableOn measurableSet_Ioi

/-- **The Mellin transform of `1 - θ₄` as a completed zeta function**: for `Re s > 0`, the
integral `∫₀^∞ x^{s-1} (1 - θ₄(0|ix²)) dx` converges absolutely and equals
`-completedCosZeta (1/2) s`. -/
theorem hasMellin_one_sub_jacobiThetaFour {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun x : ℝ ↦ 1 - jacobiThetaFour 0 (I * x ^ 2)) s
      (-completedCosZeta (1 / 2 : ℝ) s) := by
  set F : ℝ → ℂ := fun t ↦ 1 - (cosKernel (1 / 2 : ℝ) t : ℂ)
  obtain ⟨p, hp, htop⟩ := one_sub_cosKernel_isBigO
  have hconv {w : ℂ} (hw : 0 < w.re) : MellinConvergent F w :=
    mellinConvergent_of_isBigO_rpow_exp hp locallyIntegrableOn_one_sub_cosKernel htop
      one_sub_cosKernel_isBigO_nhdsGT hw
  have hdiff {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ (mellin F) w :=
    mellin_differentiableAt_of_isBigO_rpow_exp hp locallyIntegrableOn_one_sub_cosKernel htop
      one_sub_cosKernel_isBigO_nhdsGT hw
  have hre {w : ℂ} (hw : 0 < w.re) : 0 < (w / 2).re := by rw [div_ofNat_re]; linarith
  -- both sides are holomorphic on `Re w > 0`, so they agree there
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hf : AnalyticOnNhd ℂ (fun w ↦ mellin F (w / 2)) {w : ℂ | 0 < w.re} :=
    DifferentiableOn.analyticOnNhd (fun w hw ↦
      (DifferentiableAt.comp (g := mellin F) w (hdiff (hre hw))
        (by fun_prop)).differentiableWithinAt) hU
  have hg : AnalyticOnNhd ℂ (fun w ↦ -(2 * completedCosZeta (1 / 2 : ℝ) w))
      {w : ℂ | 0 < w.re} :=
    DifferentiableOn.analyticOnNhd (fun w hw ↦ ((differentiableAt_completedCosZeta _
      (by rintro rfl; simp at hw) (Or.inr one_half_ne_zero)).const_mul 2).neg
      |>.differentiableWithinAt) hU
  have heq : mellin F (s / 2) = -(2 * completedCosZeta (1 / 2 : ℝ) s) := by
    refine hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt 0).isPreconnected
      (z₀ := 2) (by norm_num) ?_ hs
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w hw
    -- for `Re w > 1` the transform is the completed cosine zeta function of the symmetric pair,
    -- whose parameter `k` is that of the even Hurwitz pair
    have hP := (hurwitzEvenFEPair (1 / 2 : ℝ)).symm.hasMellin
      (hurwitzEvenFEPair_k_lt_re ((1 / 2 : ℝ) : UnitAddCircle) hw)
    have hfun : F = fun t ↦ (-1 : ℂ) • ((hurwitzEvenFEPair (1 / 2 : ℝ)).symm.f t -
        (hurwitzEvenFEPair (1 / 2 : ℝ)).symm.f₀) := by
      funext t
      simp [F, WeakFEPair.symm, hurwitzEvenFEPair]
    rw [hfun, mellin_const_smul, hP.2, completedCosZeta, smul_eq_mul]
    ring
  have hM := (show HasMellin F (s / 2) (mellin F (s / 2)) from ⟨hconv (hre hs), rfl⟩).comp_sq
  have hfun : (fun x : ℝ ↦ F (x ^ 2)) = fun x : ℝ ↦ 1 - jacobiThetaFour 0 (I * x ^ 2) := by
    funext x
    rw [← ofReal_pow, jacobiThetaFour_zero_I_mul_ofReal]
  rw [hfun, heq, real_smul] at hM
  convert hM using 1
  push_cast
  ring

/-- **The Mellin transform of `1 - θ₄`** (DLMF 20.10.3): for `Re s > 0` and `s ≠ 1`, the
integral `∫₀^∞ x^{s-1} (1 - θ₄(0|ix²)) dx` converges absolutely and equals
`(1 - 2^{1-s}) π^{-s/2} Γ(s/2) ζ(s)`. At `s = 1` see `mellin_one_sub_jacobiThetaFour_one`. -/
theorem mellin_one_sub_jacobiThetaFour {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (1 - jacobiThetaFour 0 (I * x ^ 2)))
        (Ioi 0) ∧
      mellin (fun x : ℝ ↦ 1 - jacobiThetaFour 0 (I * x ^ 2)) s =
        (1 - 2 ^ (1 - s)) * (π : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s := by
  have hM := hasMellin_one_sub_jacobiThetaFour hs
  refine ⟨hM.1, hM.2.trans ?_⟩
  have hs0 : s ≠ 0 := by rintro rfl; exact lt_irrefl _ hs
  have h := cosZeta_one_half hs1
  rw [cosZeta, Function.update_of_ne hs0, div_eq_iff (Gammaℝ_ne_zero_of_re_pos hs)] at h
  rw [h, Gammaℝ_def]
  ring

/-- **The Mellin transform of `1 - θ₄` at `s = 1`** (DLMF 20.10.3 at its removable point):
`∫₀^∞ (1 - θ₄(0|ix²)) dx` converges absolutely and equals `log 2`. -/
theorem mellin_one_sub_jacobiThetaFour_one :
    IntegrableOn (fun x : ℝ ↦ 1 - jacobiThetaFour 0 (I * x ^ 2)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (1 - jacobiThetaFour 0 (I * x ^ 2)) = Real.log 2 := by
  obtain ⟨h1, h2⟩ := hasMellin_one_sub_jacobiThetaFour (s := 1) (by norm_num)
  simp only [MellinConvergent, mellin, sub_self, cpow_zero, one_smul] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  have h := cosZeta_one_half_one
  rw [cosZeta, Function.update_of_ne one_ne_zero, Gammaℝ_one, div_one] at h
  rw [h, neg_neg]

end TauCeti
