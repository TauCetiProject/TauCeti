/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.Deriv.WeightedSquare
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Total curvature estimates for periodic curves

The squared curvature `q` can be differentiable even when the curvature vanishes. For a positive
regularization parameter `ε`, the regularized curvature is `√(q + ε²)`. Its integral against
arclength differs from the total curvature by at most `ε` times the length. The correction
to Morgan–Tian's curve shortening estimates uses this inequality after integration in time.
The differentiation of the regularized integral uses joint `C¹` regularity of squared curvature,
while the spatial flux uses `C²` regularity of each spatial slice.

Write `T(u)` for total curvature and `L(u)` for length. The squared curvature evolution bound,
gradient bound, speed equation and Ricci lower bound `-K` are supplied as hypotheses.

## Main declarations

* `TauCeti.deriv_regularizedTotalCurvature_le`: at an interior time the derivative of the
  regularized total curvature is bounded by `(A + K)` times that curvature plus `A * L`.
* `TauCeti.sub_totalCurvature_le_integral`: `T(t) - T(s) ≤ ∫ u in s..t, (A + K) * T(u) + A * L(u)`.
* `TauCeti.totalCurvature_le_mul_exp`: if `0 ≤ A + K`, then
  `T(t) ≤ (T(s) + A * (∫ u in s..t, L(u))) * exp ((A + K) * (t - s))`.

## References

* J. Morgan and G. Tian, *Correction to Section 19.2 of Ricci Flow and the Poincaré
  Conjecture*, Lemma 0.4, <https://arxiv.org/abs/1512.00699v1>.
* Lean source formalizations: <https://github.com/frenzymath/lean-eval-submissions> and
  <https://github.com/frenzymath/PoincareConjecture>.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

public section

namespace TauCeti

private theorem density_bound {q ε v d r p A K : ℝ} (hq : 0 ≤ q)
    (hv : 0 ≤ v) (hr : -K ≤ r) (hd : d ≤ p + (√q) ^ 3 + A * (√(q + ε ^ 2) + 1)) :
    d * v + √(q + ε ^ 2) * (-(r + q) * v) ≤
      (p + (A + K) * √(q + ε ^ 2) + A) * v := by
  have hr' := mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg (q + ε ^ 2))
  have hq' := mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε) : q ≤ q + ε ^ 2)) hq
  have hcube : (√q) ^ 3 = √q * q := by rw [pow_succ, Real.sq_sqrt hq, mul_comm]
  have hrhs : d - √(q + ε ^ 2) * (r + q) ≤ p + (A + K) * √(q + ε ^ 2) + A := by
    rw [hcube] at hd
    nlinarith only [hr', hq', hd]
  calc
    _ = (d - √(q + ε ^ 2) * (r + q)) * v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hrhs hv

private theorem continuousOn_intervalIntegral_slice {f : ℝ → ℝ → ℝ} {p : ℝ} {S : Set ℝ}
    (hp : 0 ≤ p) (hf : ContinuousOn (Function.uncurry f) (S ×ˢ Icc 0 p)) :
    ContinuousOn (fun t ↦ ∫ x in 0..p, f t x) S :=
  continuousOn_parametric_intervalIntegral_of_continuousOn (by simpa only [uIcc_of_le hp] using hf)

private theorem regularized_error_bounds {q ε : ℝ} (hq : 0 ≤ q) :
    let f := √(q + ε ^ 2)
    q ^ 2 ≤ f * (√q) ^ 3 ∧ q + √q ≤ f * (f + 1) := by
  have hf := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε) : q ≤ q + ε ^ 2)
  refine ⟨?_, ?_⟩
  · calc
      _ = ((√q) ^ 2) ^ 2 := by rw [Real.sq_sqrt hq]
      _ = √q * (√q) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hf (pow_nonneg (Real.sqrt_nonneg _) _)
  · have hsquare := Real.sq_sqrt (add_nonneg hq (sq_nonneg ε))
    nlinarith only [hf, hsquare, sq_nonneg ε]

private theorem deriv_regularizedCurvature_le {q v : ℝ → ℝ → ℝ} {s t u x ε A N : ℝ}
    (hu : u ∈ Ioo s t) (hε : 0 < ε) (hA : 0 ≤ A)
    (hq₀ : ∀ w ∈ Ioo s t, ∀ y, 0 ≤ q w y) (hv₀ : 0 < v u x)
    (hq : ContDiffOn ℝ 1 (Function.uncurry q) (Ioo s t ×ˢ (univ : Set ℝ)))
    (hqs : ContDiff ℝ 2 (q u))
    (hv : ContDiff ℝ 1 (v u)) (hN : 0 ≤ N)
    (hgradient : (deriv (q u) x / v u x / 2) ^ 2 ≤ N * q u x)
    (hevolution : deriv (fun w ↦ q w x) u ≤
      deriv (fun y ↦ deriv (q u) y / v u y) x / v u x - 2 * N +
        2 * (q u x) ^ 2 + 2 * A * (q u x + √(q u x))) :
    let f : ℝ → ℝ → ℝ := fun w y ↦ √(q w y + ε ^ 2)
    deriv (fun w ↦ f w x) u ≤ deriv (fun y ↦ deriv (f u) y / v u y) x / v u x +
      (√(q u x)) ^ 3 + A * (f u x + 1) := by
  let f : ℝ → ℝ → ℝ := fun w y ↦ √(q w y + ε ^ 2)
  have hpos {w : ℝ} (hw : w ∈ Ioo s t) (y : ℝ) : 0 < q w y + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (hq₀ w hw y) (sq_pos_of_pos hε)
  have hf₀ : 0 < f u x := Real.sqrt_pos_of_pos (hpos hu x)
  have hfs : ContDiff ℝ 2 (f u) :=
    (hqs.add contDiff_const).sqrt fun y ↦ (hpos hu y).ne'
  have hsq {w : ℝ} (hw : w ∈ Ioo s t) (y : ℝ) : f w y ^ 2 = q w y + ε ^ 2 :=
    Real.sq_sqrt (hpos hw y).le
  have hqeq : q u = fun y ↦ f u y ^ 2 - ε ^ 2 := by
    funext y
    rw [hsq hu y, add_sub_cancel_right]
  have hspace : deriv (q u) x = 2 * f u x * deriv (f u) x := by
    have hs := (((hqs.differentiable (by norm_num) x).hasDerivAt).add_const (ε ^ 2)).sqrt
      (hpos hu x).ne'
    rw [mul_comm (2 * f u x)]
    exact ((eq_div_iff (mul_ne_zero two_ne_zero hf₀.ne')).mp hs.deriv).symm
  have hmem : (u, x) ∈ Ioo s t ×ˢ (univ : Set ℝ) := ⟨hu, mem_univ x⟩
  have hqd : HasDerivAt (fun w ↦ q w x) (timeFDeriv (Function.uncurry q) u x) u :=
    hasDerivAt_parameterCurve
    ((hq.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by norm_num))
  have htime : deriv (fun w ↦ q w x) u = 2 * f u x * deriv (fun w ↦ f w x) u := by
    have ht := ((hqd.add_const (ε ^ 2)).sqrt (hpos hu x).ne').deriv
    rw [hqd.deriv, mul_comm (2 * f u x)]
    exact ((eq_div_iff (mul_ne_zero two_ne_zero hf₀.ne')).mp ht).symm
  have hgrad : (deriv (f u) x / v u x) ^ 2 ≤ N := by
    rw [hspace] at hgradient
    have hmul : (2 * f u x * deriv (f u) x / v u x / 2) ^ 2 =
        (deriv (f u) x / v u x) ^ 2 * f u x ^ 2 := by ring
    rw [hmul] at hgradient
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hf₀)
    exact hgradient.trans (mul_le_mul_of_nonneg_left
      (by rw [hsq hu x]; exact le_add_of_nonneg_right (sq_nonneg ε)) hN)
  obtain ⟨hquartic, hlinear⟩ := regularized_error_bounds (ε := ε)
    (hq₀ u hu x)
  have herr := mul_le_mul_of_nonneg_left hlinear hA
  have hsecond : deriv (fun y ↦ deriv (q u) y / v u y) x / v u x =
      2 * (deriv (f u) x / v u x) ^ 2 +
        2 * f u x * (deriv (fun y ↦ deriv (f u) y / v u y) x / v u x) := by
    conv_lhs => rw [hqeq]
    exact deriv_div_deriv_div_sq_sub_const
      (Filter.Eventually.of_forall (hfs.differentiable (by norm_num)))
      (hfs.deriv'.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x) hv₀.ne'
  rw [htime, hsecond] at hevolution
  -- Name the positive regularization before multiplying the desired inequality by it.
  change deriv (fun w ↦ f w x) u ≤ _
  apply le_of_mul_le_mul_left _ hf₀
  nlinarith only [hevolution, hgrad, hquartic, herr]

private theorem deriv_regularizedTotalCurvature_le_of_pointwise {q v r : ℝ → ℝ → ℝ}
    {s t u p ε A K : ℝ} (hp : 0 ≤ p) (hε : 0 < ε) (hu : u ∈ Ioo s t)
    (hq₀ : ∀ w ∈ Ioo s t, ∀ x, 0 ≤ q w x) (hv₀ : ∀ x, 0 < v u x)
    (hq₁ : ContDiffOn ℝ 1 (Function.uncurry q) (Ioo s t ×ˢ (univ : Set ℝ)))
    (hq₂ : ContDiff ℝ 2 (q u))
    (hv₁ : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo s t ×ˢ (univ : Set ℝ)))
    (hperiod_q : Function.Periodic (q u) p) (hperiod_v : Function.Periodic (v u) p)
    (hRic : ∀ x ∈ Icc 0 p, -K ≤ r u x)
    (hspeed : ∀ x ∈ Icc 0 p,
      HasDerivAt (fun w ↦ v w x) (-(r u x + q u x) * v u x) u)
    (hpoint : ∀ x ∈ Icc 0 p,
      let f : ℝ → ℝ → ℝ := fun w y ↦ √(q w y + ε ^ 2)
      deriv (fun w ↦ f w x) u ≤
        (deriv (fun y ↦ deriv (f u) y / v u y) x / v u x) +
          (√(q u x)) ^ 3 + A * (f u x + 1)) :
    let R : ℝ → ℝ := fun w ↦ ∫ x in 0..p, √(q w x + ε ^ 2) * v w x
    DifferentiableAt ℝ R u ∧ deriv R u ≤ (A + K) * R u + A * ∫ x in 0..p, v u x := by
  let F : ℝ → ℝ → ℝ := fun w x ↦ √(q w x + ε ^ 2)
  let U : Set (ℝ × ℝ) := Ioo s t ×ˢ univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hF : ContDiffOn ℝ 1 (Function.uncurry F) U :=
    (hq₁.add contDiffOn_const).sqrt fun z hz ↦
      (add_pos_of_nonneg_of_pos (hq₀ z.1 hz.1 z.2) (sq_pos_of_pos hε)).ne'
  have hprod : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ F z.1 z.2 * v z.1 z.2) U := hF.mul hv₁
  have hsub : {u} ×ˢ uIcc 0 p ⊆ U := fun ⟨w, x⟩ ⟨hw, _⟩ ↦
    ⟨(mem_singleton_iff.mp hw) ▸ hu, mem_univ x⟩
  obtain ⟨hdi, hd⟩ := hasDerivAt_intervalIntegral_of_contDiffOn hU hprod hsub
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  let P : ℝ → ℝ := fun x ↦ deriv (F u) x / v u x
  have hFs : ContDiff ℝ 2 (F u) := (hq₂.add contDiff_const).sqrt fun x ↦
    (add_pos_of_nonneg_of_pos (hq₀ u hu x) (sq_pos_of_pos hε)).ne'
  have hvs : ContDiff ℝ 1 (v u) := hv₁.comp_contDiff (contDiff_prodMk_right u)
    fun _ ↦ ⟨hu, mem_univ _⟩
  have hperF : Function.Periodic (F u) p := hperiod_q.comp (fun z ↦ √(z + ε ^ 2))
  have hPs : ContDiff ℝ 1 P := hFs.deriv'.div hvs (fun x ↦ (hv₀ x).ne')
  have hPi := hPs.continuous_deriv_one.intervalIntegrable (μ := volume) 0 p
  have hperP : Function.Periodic P p := hperF.deriv.div hperiod_v
  have hflux : (∫ x in 0..p, deriv P x) = 0 := by
    simpa only [zero_add] using hperP.intervalIntegral_deriv_eq_zero (a := 0)
      hPs.continuous.continuousOn (fun x _ ↦ hPs.differentiable_one x)
      (by simpa only [zero_add] using hPi)
  have hRi : IntervalIntegrable (fun x ↦ F u x * v u x) volume 0 p :=
    (hFs.continuous.mul hvs.continuous).intervalIntegrable 0 p
  have hLi := hvs.continuous.intervalIntegrable (μ := volume) 0 p
  calc
    _ ≤ ∫ x in 0..p, deriv P x + (A + K) * (F u x * v u x) + A * v u x := by
      apply intervalIntegral.integral_mono_on hp hdi
        ((hPi.add (hRi.const_mul (A + K))).add (hLi.const_mul A))
      intro x hx
      have hmem : (u, x) ∈ U := ⟨hu, mem_univ x⟩
      have hf := (hF.contDiffAt (hU.mem_nhds hmem)).differentiableAt one_ne_zero
      have hm := timeFDeriv_uncurry_mul (f := F) (g := v) hf
        ((hprod.contDiffAt (hU.mem_nhds hmem)).differentiableAt one_ne_zero) (hspeed x hx)
      rw [← (hasDerivAt_parameterCurve hf).deriv] at hm
      simp only [timeFDeriv_apply, Function.uncurry] at hm
      have hz := density_bound (hq₀ u hu x) (hv₀ x).le (hRic x hx) (hpoint x hx)
      calc
        _ = deriv (fun w ↦ F w x) u * v u x + F u x * (-(r u x + q u x) * v u x) := hm
        _ ≤ (deriv P x / v u x + (A + K) * F u x + A) * v u x := hz
        _ = _ := by
          rw [add_mul, add_mul, div_mul_cancel₀ _ (hv₀ x).ne']
          ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hPi.add (hRi.const_mul (A + K))) (hLi.const_mul A),
        intervalIntegral.integral_add hPi (hRi.const_mul (A + K)), hflux, zero_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- At an interior time, the derivative of the regularized total curvature of a periodic curve
is bounded by `(A + K)` times the regularized total curvature plus `A` times its length. The
gradient bound and the evolution equations for squared curvature and speed are the geometric
inputs. -/
theorem deriv_regularizedTotalCurvature_le {q v r N : ℝ → ℝ → ℝ}
    {s t u p ε A K : ℝ} (hp : 0 ≤ p) (hε : 0 < ε) (hu : u ∈ Ioo s t) (hA : 0 ≤ A)
    (hq₀ : ∀ w ∈ Ioo s t, ∀ x, 0 ≤ q w x) (hv₀ : ∀ x, 0 < v u x)
    (hq₁ : ContDiffOn ℝ 1 (Function.uncurry q) (Ioo s t ×ˢ (univ : Set ℝ)))
    (hq₂ : ContDiff ℝ 2 (q u))
    (hv₁ : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo s t ×ˢ (univ : Set ℝ)))
    (hperiod_q : Function.Periodic (q u) p) (hperiod_v : Function.Periodic (v u) p)
    (hRic : ∀ x ∈ Icc 0 p, -K ≤ r u x)
    (hspeed : ∀ x ∈ Icc 0 p,
      HasDerivAt (fun w ↦ v w x) (-(r u x + q u x) * v u x) u)
    (hN : ∀ x ∈ Icc 0 p, 0 ≤ N u x)
    (hgradient : ∀ x ∈ Icc 0 p, (deriv (q u) x / v u x / 2) ^ 2 ≤ N u x * q u x)
    (hevolution : ∀ x ∈ Icc 0 p,
      deriv (fun w ↦ q w x) u ≤
        deriv (fun y ↦ deriv (q u) y / v u y) x / v u x - 2 * N u x +
          2 * (q u x) ^ 2 + 2 * A * (q u x + √(q u x))) :
    let R : ℝ → ℝ := fun w ↦ ∫ x in 0..p, √(q w x + ε ^ 2) * v w x
    DifferentiableAt ℝ R u ∧ deriv R u ≤ (A + K) * R u + A * ∫ x in 0..p, v u x := by
  have hvs : ContDiff ℝ 1 (v u) := hv₁.comp_contDiff (contDiff_prodMk_right u)
    fun _ ↦ ⟨hu, mem_univ _⟩
  exact deriv_regularizedTotalCurvature_le_of_pointwise hp hε hu hq₀ hv₀ hq₁ hq₂ hv₁
    hperiod_q hperiod_v hRic hspeed fun x hx ↦
      deriv_regularizedCurvature_le hu hε hA hq₀ (hv₀ x) hq₁ hq₂ hvs (hN x hx)
        (hgradient x hx) (hevolution x hx)

private theorem speed_nonneg_on_Icc {v : ℝ → ℝ → ℝ} {s t p : ℝ} (hst : s < t)
    (hv : ContinuousOn (Function.uncurry v) (Icc s t ×ˢ Icc 0 p))
    (hv₀ : ∀ u ∈ Ioo s t, ∀ x, 0 < v u x) {u x : ℝ}
    (hu : u ∈ Icc s t) (hx : x ∈ Icc 0 p) : 0 ≤ v u x := by
  have hcl : closure (Ioo s t) = Icc s t := closure_Ioo hst.ne
  exact le_on_closure (fun w hw ↦ (hv₀ w hw x).le) continuousOn_const
    (hcl.symm ▸ hv.uncurry_right x hx) (hcl.symm ▸ hu)

/-- The increase in total curvature along a periodic curve is bounded by the integrals of its
total curvature and length, as in Morgan and Tian's corrected curve shortening estimate.
Here `q` is squared curvature, `v` is speed, `r` is tangential Ricci curvature, `p` is the
parameter period, and `N` is the squared normal derivative of the curvature vector. The evolution
and gradient bounds for `q`, together with the speed equation, are the geometric inputs.
No time derivative of the unregularized total curvature is required. -/
theorem sub_totalCurvature_le_integral {q v r N : ℝ → ℝ → ℝ} {s t p A K : ℝ}
    (hst : s ≤ t) (hp : 0 ≤ p) (hA : 0 ≤ A)
    (hq : ContinuousOn (Function.uncurry q) (Icc s t ×ˢ Icc 0 p))
    (hv : ContinuousOn (Function.uncurry v) (Icc s t ×ˢ Icc 0 p))
    (hq₀ : ∀ u ∈ Ioo s t, ∀ x, 0 ≤ q u x) (hv₀ : ∀ u ∈ Ioo s t, ∀ x, 0 < v u x)
    (hq₁ : ContDiffOn ℝ 1 (Function.uncurry q) (Ioo s t ×ˢ (univ : Set ℝ)))
    (hq₂ : ∀ u ∈ Ioo s t, ContDiff ℝ 2 (q u))
    (hv₁ : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo s t ×ˢ (univ : Set ℝ)))
    (hperiod_q : ∀ u ∈ Ioo s t, Function.Periodic (q u) p)
    (hperiod_v : ∀ u ∈ Ioo s t, Function.Periodic (v u) p)
    (hRic : ∀ u ∈ Ioo s t, ∀ x ∈ Icc 0 p, -K ≤ r u x)
    (hspeed : ∀ u ∈ Ioo s t, ∀ x ∈ Icc 0 p,
      HasDerivAt (fun w ↦ v w x) (-(r u x + q u x) * v u x) u)
    (hN : ∀ u ∈ Ioo s t, ∀ x ∈ Icc 0 p, 0 ≤ N u x)
    (hgradient : ∀ u ∈ Ioo s t, ∀ x ∈ Icc 0 p,
      (deriv (q u) x / v u x / 2) ^ 2 ≤ N u x * q u x)
    (hevolution : ∀ u ∈ Ioo s t, ∀ x ∈ Icc 0 p,
      deriv (fun w ↦ q w x) u ≤
        deriv (fun y ↦ deriv (q u) y / v u y) x / v u x - 2 * N u x +
          2 * (q u x) ^ 2 + 2 * A * (q u x + √(q u x))) :
    (∫ x in 0..p, √(q t x) * v t x) - (∫ x in 0..p, √(q s x) * v s x) ≤
      ∫ u in s..t,
        (A + K) * (∫ x in 0..p, √(q u x) * v u x) + A * (∫ x in 0..p, v u x) := by
  rcases hst.eq_or_lt with rfl | hst'
  · simp
  let T : ℝ → ℝ := fun u ↦ ∫ x in 0..p, √(q u x) * v u x
  let L : ℝ → ℝ := fun u ↦ ∫ x in 0..p, v u x
  let R : ℝ → ℝ → ℝ := fun ε u ↦ ∫ x in 0..p, √(q u x + ε ^ 2) * v u x
  have hLc : ContinuousOn L (Icc s t) := continuousOn_intervalIntegral_slice hp hv
  have hRc (ε : ℝ) : ContinuousOn (R ε) (Icc s t) :=
    continuousOn_intervalIntegral_slice hp ((hq.add continuousOn_const).sqrt.mul hv)
  refine intervalIntegral.sub_le_integral_of_regularized_deriv_le (T := T) (L := L)
    (D := fun ε u ↦ deriv (R ε) u) hst
    hLc.integrableOn_Icc
    (fun ε _ ↦ hRc ε)
    (fun ε hε u hu ↦ intervalIntegral.integral_sqrt_mul_bounds hp hε.le
      (hq.uncurry_left u hu) ((hv.uncurry_left u hu).intervalIntegrable_of_Icc hp)
      (ae_restrict_of_forall_mem measurableSet_Icc
        fun _ hx ↦ speed_nonneg_on_Icc hst' hv hv₀ hu hx)) ?_
  intro ε hε u hu
  obtain ⟨hd, hle⟩ := deriv_regularizedTotalCurvature_le hp hε hu hA hq₀ (hv₀ u hu)
    hq₁ (hq₂ u hu) hv₁ (hperiod_q u hu) (hperiod_v u hu) (hRic u hu) (hspeed u hu)
    (hN u hu) (hgradient u hu) (hevolution u hu)
  exact ⟨hd.hasDerivAt.hasDerivWithinAt, hle⟩

/-- A length-dependent exponential bound on total curvature for the same periodic curve data as
`sub_totalCurvature_le_integral`. The accumulated length on the whole time interval contributes
to the coefficient in front of the exponential. -/
theorem totalCurvature_le_mul_exp {q v r N : ℝ → ℝ → ℝ} {s t p A K : ℝ}
    (hst : s ≤ t) (hp : 0 ≤ p) (hA : 0 ≤ A) (hAK : 0 ≤ A + K)
    (hq : ContinuousOn (Function.uncurry q) (Icc s t ×ˢ Icc 0 p))
    (hv : ContinuousOn (Function.uncurry v) (Icc s t ×ˢ Icc 0 p))
    (hq₀ : ∀ u ∈ Ioo s t, ∀ x, 0 ≤ q u x) (hv₀ : ∀ u ∈ Ioo s t, ∀ x, 0 < v u x)
    (hq₁ : ContDiffOn ℝ 1 (Function.uncurry q) (Ioo s t ×ˢ (univ : Set ℝ)))
    (hq₂ : ∀ u ∈ Ioo s t, ContDiff ℝ 2 (q u))
    (hv₁ : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo s t ×ˢ (univ : Set ℝ)))
    (hperiod_q : ∀ u ∈ Ioo s t, Function.Periodic (q u) p)
    (hperiod_v : ∀ u ∈ Ioo s t, Function.Periodic (v u) p)
    (hRic : ∀ u ∈ Ioo s t, ∀ x ∈ Icc 0 p, -K ≤ r u x)
    (hspeed : ∀ u ∈ Ioo s t, ∀ x ∈ Icc 0 p,
      HasDerivAt (fun w ↦ v w x) (-(r u x + q u x) * v u x) u)
    (hN : ∀ u ∈ Ioo s t, ∀ x ∈ Icc 0 p, 0 ≤ N u x)
    (hgradient : ∀ u ∈ Ioo s t, ∀ x ∈ Icc 0 p,
      (deriv (q u) x / v u x / 2) ^ 2 ≤ N u x * q u x)
    (hevolution : ∀ u ∈ Ioo s t, ∀ x ∈ Icc 0 p,
      deriv (fun w ↦ q w x) u ≤
        deriv (fun y ↦ deriv (q u) y / v u y) x / v u x - 2 * N u x +
          2 * (q u x) ^ 2 + 2 * A * (q u x + √(q u x))) :
    (∫ x in 0..p, √(q t x) * v t x) ≤
      ((∫ x in 0..p, √(q s x) * v s x) + A * (∫ u in s..t, ∫ x in 0..p, v u x)) *
        Real.exp ((A + K) * (t - s)) := by
  rcases hst.eq_or_lt with rfl | hst'
  · simp
  let T : ℝ → ℝ := fun u ↦ ∫ x in 0..p, √(q u x) * v u x
  let L : ℝ → ℝ := fun u ↦ ∫ x in 0..p, v u x
  have hTc : ContinuousOn T (Icc s t) := continuousOn_intervalIntegral_slice hp (hq.sqrt.mul hv)
  have hLc : ContinuousOn L (Icc s t) := continuousOn_intervalIntegral_slice hp hv
  have hL₀ : ∀ᵐ u ∂volume.restrict (Ioc s t), 0 ≤ L u :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
      intervalIntegral.integral_nonneg hp
        (fun _ hx ↦ speed_nonneg_on_Icc hst' hv hv₀ (Ioc_subset_Icc_self hu) hx)
  have hbound (u : ℝ) (hu : u ∈ Icc s t) :
      T u ≤ (T s + A * ∫ w in s..t, L w) + (A + K) * ∫ w in s..u, T w := by
    have hc : Icc s u ⊆ Icc s t := Icc_subset_Icc_right hu.2
    have ho : Ioo s u ⊆ Ioo s t := Ioo_subset_Ioo_right hu.2
    have hI : T u - T s ≤ ∫ w in s..u, (A + K) * T w + A * L w :=
      sub_totalCurvature_le_integral hu.1 hp hA
        (hq.mono (Set.prod_mono hc Subset.rfl)) (hv.mono (Set.prod_mono hc Subset.rfl))
        (fun w hw ↦ hq₀ w (ho hw)) (fun w hw ↦ hv₀ w (ho hw))
        (hq₁.mono (Set.prod_mono ho Subset.rfl)) (fun w hw ↦ hq₂ w (ho hw))
        (hv₁.mono (Set.prod_mono ho Subset.rfl))
        (fun w hw ↦ hperiod_q w (ho hw)) (fun w hw ↦ hperiod_v w (ho hw))
        (fun w hw ↦ hRic w (ho hw)) (fun w hw ↦ hspeed w (ho hw)) (fun w hw ↦ hN w (ho hw))
        (fun w hw ↦ hgradient w (ho hw)) (fun w hw ↦ hevolution w (ho hw))
    have hTi := (hTc.mono hc).intervalIntegrable_of_Icc (μ := volume) hu.1
    have hLi := (hLc.mono hc).intervalIntegrable_of_Icc (μ := volume) hu.1
    rw [intervalIntegral.integral_add (hTi.const_mul (A + K)) (hLi.const_mul A),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI
    have hlength := intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2 hL₀
      (hLc.intervalIntegrable_of_Icc hst)
    linarith only [hI, mul_le_mul_of_nonneg_left hlength hA]
  exact le_mul_exp_of_le_add_mul_integral hTc.integrableOn_Icc hAK
    (ae_restrict_of_forall_mem measurableSet_Icc hbound) ⟨hst, le_rfl⟩ (hbound t ⟨hst, le_rfl⟩)

end TauCeti
