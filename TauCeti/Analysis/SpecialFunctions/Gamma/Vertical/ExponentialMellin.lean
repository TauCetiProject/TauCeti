/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.MellinTransform.StripBounds
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Exponential Mellin inversion

For `c > 0` and `Re w > 0`, the Cahen–Mellin integral is
`∫ Γ(c + i y) w^{-(c + i y)} dy = 2π e^{-w}`, with the principal power. For real `w > 0` this is
Mellin inversion for `Γ` (`Complex.integral_cpow_neg_mul_Gamma`). Since
`‖w^{-(c + i y)}‖ = ‖w‖^{-c} e^{y arg w}` and `|arg w| < π / 2`, the exponential decay of `Γ` on
vertical lines dominates the integrand locally uniformly in `w`, so the integral is holomorphic
on the right half-plane, and the identity theorem extends the formula from the positive reals.

Inserting this integral for `e^{-qx}` into a Mellin integral shows that multiplication by `e^{-qx}`,
`Re q > 0`, becomes, under the Mellin transform, convolution with `Γ(z) q^{-z}` along a vertical
line.

## Main results

* `Asymptotics.integrable_Gamma_mul_cpow_neg`: the Cahen–Mellin integrand is integrable for
  `Re w > 0` on every vertical line `Re s = c` avoiding the poles of `Γ`.
* `Asymptotics.integral_Gamma_mul_cpow_neg`: for `c > 0` the Cahen–Mellin integral equals
  `2π e^{-w}`.
* `MellinConvergent.mellin_exp_neg_mul_smul`: the Mellin transform of `e^{-qx} f(x)` at `w` is
  `(2π)⁻¹ ∫ Γ(w - z) q^{z - w} 𝓜f(z) ds` along a line `z = c + is`, `c < Re w`, on which the Mellin
  integral of `f` converges absolutely.
* `integrable_Gamma_sub_mul_cpow_smul_mellin`: the integrand of that formula is integrable.

## References

* [DLMF 5.2.1](https://dlmf.nist.gov/5.2.E1): Euler's integral, the Mellin transform of
  `e^{-t}`.
* [DLMF §2.5](https://dlmf.nist.gov/2.5): Mellin transform methods, which use this kernel.

The proof of the Cahen–Mellin integral is adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Gamma/Integrals/ExponentialMellin.lean`, which
goes through a Fourier–Laplace integral in `log w` on a horizontal strip instead of working on the
right half-plane.
-/

public section

open Set Filter MeasureTheory Topology
open scoped Real
open Complex

namespace Asymptotics

/-- If `|arg w| ≤ θ`, the Cahen–Mellin integrand is bounded by `‖w‖^{-c}` times
`‖Γ(c + i y) e^{θ |y|}‖`. -/
private lemma norm_Gamma_mul_cpow_neg_le {c θ : ℝ} {w : ℂ} (hθ : |w.arg| ≤ θ) (y : ℝ) :
    ‖Gamma (c + y * I) * w ^ (-((c : ℂ) + y * I))‖ ≤
      ‖w‖ ^ (-c) * ‖Gamma (c + y * I) * (Real.exp (θ * |y|) : ℂ)‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · -- `0 ^ s = 0` for `s ≠ 0`, and `Γ 0 = 0` takes care of `s = 0`
    rcases eq_or_ne ((c : ℂ) + y * I) 0 with h | h
    · simp [h]
    · rw [zero_cpow (neg_ne_zero.mpr h), mul_zero, norm_zero]
      positivity
  rw [norm_mul, norm_mul, norm_cpow_of_ne_zero hw, norm_real, Real.norm_of_nonneg (by positivity)]
  have hre : (-((c : ℂ) + y * I)).re = -c := by simp
  have him : (-((c : ℂ) + y * I)).im = -y := by simp
  rw [hre, him, div_eq_mul_inv, ← Real.exp_neg, mul_neg, neg_neg, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (norm_nonneg _)) (by positivity)
  calc w.arg * y ≤ |w.arg * y| := le_abs_self _
    _ = |w.arg| * |y| := abs_mul _ _
    _ ≤ θ * |y| := by gcongr

/-- On a line `Re s = c` avoiding the poles of `Γ`, `Γ(c + i y) e^{θ |y|}` is integrable for
`θ < π / 2`. -/
private lemma integrable_Gamma_mul_exp {c θ : ℝ} (hc : ∀ n : ℕ, c ≠ -n) (hθ : θ < π / 2) :
    Integrable fun y : ℝ ↦ Gamma (c + y * I) * (Real.exp (θ * |y|) : ℂ) := by
  simpa [VerticalIntegrable] using TauCeti.verticalIntegrable_Gamma_mul_exp_mul_abs_im hc hθ

/-- The Cahen–Mellin integrand `y ↦ Γ(c + i y) w^{-(c + i y)}` is continuous on a line
`Re s = c` avoiding the poles of `Γ`. -/
private lemma continuous_Gamma_mul_cpow_neg {c : ℝ} (hc : ∀ n : ℕ, c ≠ -n) (w : ℂ) :
    Continuous fun y : ℝ ↦ Gamma (c + y * I) * w ^ (-((c : ℂ) + y * I)) :=
  (continuous_Gamma_add_mul_I fun n ↦ by rw [ofReal_re]; exact hc n).mul
    ((by fun_prop : Continuous fun y : ℝ ↦ -((c : ℂ) + y * I)).const_cpow (Or.inr fun y h ↦
      -- the exponent has real part `-c ≠ 0`
      hc 0 (by simpa using congrArg re h)))

/-- The Cahen–Mellin integrand `y ↦ Γ(c + i y) w^{-(c + i y)}` is integrable for `Re w > 0` on
every line `Re s = c` avoiding the poles `0, -1, -2, …` of `Γ`. -/
theorem integrable_Gamma_mul_cpow_neg {c : ℝ} (hc : ∀ n : ℕ, c ≠ -n) {w : ℂ} (hw : 0 < w.re) :
    Integrable fun y : ℝ ↦ Gamma (c + y * I) * w ^ (-((c : ℂ) + y * I)) :=
  ((integrable_Gamma_mul_exp hc (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))).norm.const_mul
    (‖w‖ ^ (-c))).mono'
    (continuous_Gamma_mul_cpow_neg hc w).aestronglyMeasurable
    (Eventually.of_forall (norm_Gamma_mul_cpow_neg_le le_rfl))

/-- On a line `Re s = c` avoiding the poles of `Γ`, the Cahen–Mellin integral is holomorphic in
`w` on the right half-plane. -/
private lemma analyticOnNhd_integral_Gamma_mul_cpow_neg {c : ℝ} (hc : ∀ n : ℕ, c ≠ -n) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ ∫ y : ℝ, Gamma (c + y * I) * w ^ (-((c : ℂ) + y * I)))
      {w | 0 < w.re} := by
  refine TauCeti.analyticOnNhd_integral_of_dominated (isOpen_lt continuous_const continuous_re)
    (fun w _ ↦ (continuous_Gamma_mul_cpow_neg hc w).aestronglyMeasurable)
    (fun w₀ hw₀ ↦ ?_) (Eventually.of_forall fun y w hw ↦ ?_)
  · -- near `w₀`, `‖w₀‖ / 2 < ‖w‖ < 2 ‖w₀‖` and `|arg w| < θ` for a fixed `θ < π / 2`
    have hw₀' : 0 < ‖w₀‖ := norm_pos_iff.mpr (ne_zero_of_re_pos hw₀)
    have harg : |w₀.arg| < π / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw₀)
    set θ := (|w₀.arg| + π / 2) / 2
    have hnorm : ∀ᶠ w in 𝓝 w₀, ‖w‖ ∈ Ioo (1 / 2 * ‖w₀‖) (2 * ‖w₀‖) :=
      continuous_norm.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    have harg' : ∀ᶠ w in 𝓝 w₀, |w.arg| < θ :=
      (continuousAt_arg (mem_slitPlane_iff.mpr (Or.inl hw₀))).abs.eventually
        (gt_mem_nhds (by dsimp [θ]; linarith))
    refine ⟨_, hnorm.and harg', fun y ↦ max ((1 / 2) ^ (-c)) (2 ^ (-c)) * ‖w₀‖ ^ (-c) *
      ‖Gamma (c + y * I) * (Real.exp (θ * |y|) : ℂ)‖,
      (integrable_Gamma_mul_exp hc (by dsimp [θ]; linarith)).norm.const_mul _,
      Eventually.of_forall fun y w hw ↦ ?_⟩
    refine (norm_Gamma_mul_cpow_neg_le hw.2.le y).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg _))
    exact Real.rpow_le_max_mul_rpow (by norm_num) hw₀'.le hw.1.1.le hw.1.2.le (-c)
  · exact ((differentiableAt_id.cpow_const (mem_slitPlane_iff.mpr (Or.inl hw))).const_mul
      _).differentiableWithinAt

/-- **Exponential Mellin inversion** (the Cahen–Mellin integral). For `c > 0` and `Re w > 0`,
`y ↦ Γ(c + i y) w^{-(c + i y)}` is integrable and `∫ Γ(c + i y) w^{-(c + i y)} dy = 2π e^{-w}`,
with the principal power. -/
theorem integral_Gamma_mul_cpow_neg {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : 0 < w.re) :
    Integrable (fun y : ℝ ↦ Gamma (c + y * I) * w ^ (-((c : ℂ) + y * I))) ∧
      ∫ y : ℝ, Gamma (c + y * I) * w ^ (-((c : ℂ) + y * I)) = 2 * π * cexp (-w) := by
  have hc' : ∀ n : ℕ, c ≠ -n := fun n ↦ ((neg_nonpos.mpr n.cast_nonneg).trans_lt hc).ne'
  refine ⟨integrable_Gamma_mul_cpow_neg hc' hw, ?_⟩
  have hU : IsPreconnected {w : ℂ | 0 < w.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hg : AnalyticOnNhd ℂ (fun w : ℂ ↦ 2 * π * cexp (-w)) {w | 0 < w.re} :=
    (by fun_prop : Differentiable ℂ fun w : ℂ ↦ 2 * π * cexp (-w)).differentiableOn.analyticOnNhd
      (isOpen_lt continuous_const continuous_re)
  refine (analyticOnNhd_integral_Gamma_mul_cpow_neg hc').eqOn_of_preconnected_of_frequently_eq hg
    hU (z₀ := 1) (by simp) ?_ hw
  -- the formula holds on the positive reals, which accumulate at `1`
  have hreal : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
    simpa using Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (x := 1)
      fun _ _ ↦ by simp_all
  refine hreal.frequently (eventually_nhdsWithin_of_eventually_nhds
    ((lt_mem_nhds one_pos).mono fun x (hx : 0 < x) ↦ ?_)).frequently
  simp_rw [mul_comm (Gamma _)]
  rw [integral_cpow_neg_mul_Gamma hc hx, ofReal_exp, ofReal_neg]

end Asymptotics

/-! ### Multiplication by an exponential in the Mellin realization -/

/-- The Cahen–Mellin integral of `e^{-q}` along the line `Re z = c`, in the variable `w - z`. -/
private theorem integral_Gamma_sub_mul_cpow {c : ℝ} {w q : ℂ} (hc : c < w.re) (hq : 0 < q.re) :
    Integrable (fun s : ℝ ↦ Gamma (w - (c + s * I)) * q ^ ((c + s * I) - w)) ∧
      ∫ s : ℝ, Gamma (w - (c + s * I)) * q ^ ((c + s * I) - w) = 2 * π * cexp (-q) := by
  have h := Asymptotics.integral_Gamma_mul_cpow_neg (sub_pos.2 hc) hq
  set F : ℝ → ℂ := fun y ↦ Gamma (((w.re - c : ℝ) : ℂ) + y * I) *
    q ^ (-(((w.re - c : ℝ) : ℂ) + y * I)) with hF
  have hs (s : ℝ) : Gamma (w - (c + s * I)) * q ^ ((c + s * I) - w) = F (w.im - s) := by
    have hs : w - (c + s * I) = ((w.re - c : ℝ) : ℂ) + ((w.im - s : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    simp only [hF, ← hs, neg_sub]
  simp only [hs]
  exact ⟨h.1.comp_sub_left w.im, (integral_sub_left_eq_self F volume w.im).trans h.2⟩

namespace MellinConvergent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E} {c : ℝ}

/-- If the Mellin integral of `f` converges absolutely on the line `Re z = c` and `K` is integrable
on that line, then `K(s) x^{c + is - 1} f(x)` is integrable on `(0, ∞) × ℝ`. -/
private theorem integrable_smul_cpow_smul (hf : MellinConvergent f c) {K : ℝ → ℂ}
    (hK : Integrable K) :
    Integrable (fun p : ℝ × ℝ ↦ K p.2 • ((p.1 : ℂ) ^ (c + p.2 * I - 1 : ℂ) • f p.1))
      ((volume.restrict (Ioi 0)).prod volume) := by
  have h : Integrable (fun p : ℝ × ℝ ↦ K p.2 • ((p.1 : ℂ) ^ ((c : ℂ) - 1) • f p.1))
      ((volume.restrict (Ioi 0)).prod volume) := (hK.smul_prod hf).swap
  have hm : Measurable fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (p.2 * I) := by fun_prop
  have hpos : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi 0)).prod volume, 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  -- the factor `x^{is}` has modulus one
  refine (h.bdd_smul 1 hm.aestronglyMeasurable (hpos.mono fun p hp ↦ ?_)).congr
    (hpos.mono fun p hp ↦ ?_)
  · simp [norm_cpow_eq_rpow_re_of_pos hp]
  · simp only [Pi.smul_apply']
    rw [smul_comm (K p.2), smul_smul ((p.1 : ℂ) ^ (p.2 * I)),
      ← cpow_add _ _ (ofReal_ne_zero.2 hp.ne'), smul_comm (K p.2),
      show p.2 * I + ((c : ℂ) - 1) = c + p.2 * I - 1 by ring]

/-- The Mellin transform at `c + is`, with a scalar factor inside the integral. -/
private theorem smul_mellin_eq_integral (k z : ℂ) :
    k • mellin f z = ∫ x in Ioi (0 : ℝ), k • ((x : ℂ) ^ (z - 1) • f x) := by
  rw [mellin, integral_smul]

/-- For `Re q > 0` and `c < Re w` the integrand `Γ(w - z) q^{z - w} 𝓜f(z)` of
`MellinConvergent.mellin_exp_neg_mul_smul` is integrable on the line `Re z = c`. This holds for
every `f`: if the Mellin integral of `f` does not converge absolutely on that line, then it has the
value `0` there. -/
theorem _root_.integrable_Gamma_sub_mul_cpow_smul_mellin (f : ℝ → E) {w q : ℂ} (hc : c < w.re)
    (hq : 0 < q.re) :
    Integrable fun s : ℝ ↦ (Gamma (w - (c + s * I)) * q ^ ((c + s * I) - w)) •
      mellin f (c + s * I) := by
  by_cases hf : MellinConvergent f c
  · simp only [smul_mellin_eq_integral]
    exact (hf.integrable_smul_cpow_smul (integral_Gamma_sub_mul_cpow hc hq).1).integral_prod_right
  -- absolute convergence of the Mellin integral depends on the real part only
  have hf' (s : ℝ) : ¬MellinConvergent f (c + s * I) := fun hs ↦ hf <| by
    have h := MellinConvergent.cpow_smul.2 hs
    simpa using MellinConvergent.cpow_smul.1 (h.of_re_mem_Icc h (s := c - s * I) (by simp))
  refine (integrable_zero ℝ E volume).congr (.of_forall fun s ↦ ?_)
  have h₀ : mellin f (c + s * I) = 0 := integral_undef (hf' s)
  simp [h₀]

/-- **Multiplication by `e^{-qx}` in the Mellin realization.** If the Mellin integral of `f`
converges absolutely on the line `Re z = c`, then for `Re q > 0` and `c < Re w` the Mellin transform
of `e^{-qx} f(x)` at `w` is `(2π)⁻¹ ∫ Γ(w - z) q^{z - w} 𝓜f(z) ds`, `z = c + is`, with the principal
power. -/
theorem mellin_exp_neg_mul_smul (hf : MellinConvergent f c) {w q : ℂ} (hc : c < w.re)
    (hq : 0 < q.re) :
    mellin (fun x : ℝ ↦ cexp (-(q * x)) • f x) w = (2 * π : ℂ)⁻¹ •
      ∫ s : ℝ, (Gamma (w - (c + s * I)) * q ^ ((c + s * I) - w)) • mellin f (c + s * I) := by
  by_cases hE : CompleteSpace E
  swap
  · -- without completeness every Bochner integral is `0`
    simp [mellin, integral_of_not_completeSpace hE]
  simp only [smul_mellin_eq_integral]
  rw [← integral_integral_swap
      (hf.integrable_smul_cpow_smul (integral_Gamma_sub_mul_cpow hc hq).1),
    ← integral_smul, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hqx : 0 < (q * x).re := by simpa using mul_pos hq hx
  have hpi : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  -- the factor `x ^ (c + i s - 1)` is absorbed in the power of `q x`
  have hpow (s : ℝ) : (Gamma (w - (c + s * I)) * q ^ ((c + s * I) - w)) •
      ((x : ℂ) ^ ((c : ℂ) + s * I - 1) • f x) =
      (Gamma (w - (c + s * I)) * (q * x) ^ ((c + s * I) - w)) • ((x : ℂ) ^ (w - 1) • f x) := by
    rw [mul_ofReal_cpow _ hx.le, smul_smul, smul_smul,
      show (c : ℂ) + s * I - 1 = ((c + s * I) - w) + (w - 1) by ring, cpow_add _ _ hx0]
    congr 1
    ring
  simp only [hpow]
  rw [integral_smul_const, (integral_Gamma_sub_mul_cpow hc hqx).2, smul_smul, smul_smul, smul_smul,
    ← mul_assoc, inv_mul_cancel₀ hpi, one_mul, mul_comm]

end MellinConvergent
