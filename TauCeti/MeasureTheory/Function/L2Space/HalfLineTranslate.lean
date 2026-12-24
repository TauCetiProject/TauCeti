/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Asymptotics.SuperexponentialDecay
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Translates of superexponentially decaying functions in `L²(0, ∞)`

For a superexponentially decaying function `f : ℝ → ℝ` every translate `x ↦ f (x + t)` is
square-integrable on `(0, ∞)`. This file studies the curve `t ↦ f(· + t)` in the Hilbert space
`L²(0, ∞)`, `TauCeti.tailTranslate`. An integral operator with a kernel of the form
`∫₀^∞ f (x + t) f (y + t) dt`, such as the Airy kernel, is an integral of rank-one operators along
this curve, and the differential equation of `f` becomes one for the curve.

## Main definitions

* `TauCeti.tailTranslate f t`: the class of `x ↦ f (x + t)` in `L²(0, ∞)`.

## Main results

* `TauCeti.SuperexponentialDecay.inner_tailTranslate_tailTranslate`: the inner product of two
  translates is `∫₀^∞ f (x + s) g (x + t) dx`.
* `TauCeti.SuperexponentialDecay.exists_norm_tailTranslate_le`: the norm of the translate by `t`
  is `O(e^{-kt})` for every `k`.
* `TauCeti.SuperexponentialDecay.hasDerivAt_tailTranslate`: the curve `t ↦ f(· + t)` has derivative
  `t ↦ f'(· + t)` in `L²(0, ∞)`.
* `TauCeti.SuperexponentialDecay.memLp_tailTranslate`,
  `TauCeti.SuperexponentialDecay.tendsto_tailTranslate`: the curve is square-integrable on
  every half-line and tends to `0` at `∞`.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace TauCeti

variable {f f' f'' g : ℝ → ℝ} {s t : ℝ}

/-- The exponential `x ↦ e^{-x}` is square-integrable on every half-line `(s, ∞)`. -/
private theorem memLp_exp_neg (s : ℝ) :
    MemLp (fun x : ℝ ↦ Real.exp (-x)) 2 (volume.restrict (Ioi s)) := by
  simpa using memLp_exp_neg_mul_Ioi one_pos s 2 two_ne_zero

open Classical in
/-- The translate `x ↦ f (x + t)` as an element of `L²(0, ∞)`; it is `0` when the translate is not
square-integrable on `(0, ∞)`. -/
noncomputable def tailTranslate (f : ℝ → ℝ) (t : ℝ) : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  if h : MemLp (fun x ↦ f (x + t)) 2 (volume.restrict (Ioi 0)) then h.toLp _ else 0

namespace SuperexponentialDecay

/-- The translate of a superexponentially decaying function is the class of `x ↦ f (x + t)`. -/
theorem tailTranslate_eq_toLp (hf : SuperexponentialDecay f) (t : ℝ) :
    tailTranslate f t = ((hf.comp_add_const t).memLp 0 two_ne_zero).toLp _ :=
  dite_eq_left _

/-- The translate of a superexponentially decaying function is `x ↦ f (x + t)` almost
everywhere. -/
theorem coeFn_tailTranslate (hf : SuperexponentialDecay f) (t : ℝ) :
    tailTranslate f t =ᵐ[volume.restrict (Ioi 0)] fun x ↦ f (x + t) := by
  rw [hf.tailTranslate_eq_toLp]
  exact MemLp.coeFn_toLp _

/-- Pairing with a translate integrates against it. -/
theorem inner_tailTranslate (hf : SuperexponentialDecay f) (t : ℝ)
    (h : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ⟪tailTranslate f t, h⟫ = ∫ x in Ioi 0, f (x + t) * h x := by
  rw [L2.inner_def]
  refine integral_congr_ae ((hf.coeFn_tailTranslate t).mono fun x hx ↦ ?_)
  simp [hx, mul_comm]

/-- The inner product of two translates. -/
theorem inner_tailTranslate_tailTranslate (hf : SuperexponentialDecay f)
    (hg : SuperexponentialDecay g) (s t : ℝ) :
    ⟪tailTranslate f s, tailTranslate g t⟫ = ∫ x in Ioi 0, f (x + s) * g (x + t) := by
  rw [hf.inner_tailTranslate]
  exact integral_congr_ae ((hg.coeFn_tailTranslate t).mono fun x hx ↦ by simp only [hx])

/-- The norm of the translate by `t` is `O(e^{-kt})` on every half-line, for every `k`. -/
theorem exists_norm_tailTranslate_le (hf : SuperexponentialDecay f) (k s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t, s ≤ t → ‖tailTranslate f t‖ ≤ C * Real.exp (-(k * t)) := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_abs_le (|k| + 1) s
  let e : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) := (memLp_exp_neg 0).toLp _
  refine ⟨C * Real.exp (-((|k| + 1 - k) * s)) * ‖e‖, by positivity, fun t ht ↦ ?_⟩
  have hk : 0 ≤ |k| + 1 - k := by linarith [le_abs_self k]
  rw [mul_right_comm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hf.coeFn_tailTranslate t, (memLp_exp_neg 0).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioi] with x h1 h2 hx
  rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  refine (hC (x + t) (by linarith [mem_Ioi.1 hx])).trans ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  gcongr
  nlinarith [mul_nonneg hk (sub_nonneg.2 ht), mul_nonneg (abs_nonneg k) (mem_Ioi.1 hx).le]

/-- The first-order Taylor remainder of `f` at `y` is at most `M u² / 2` if `|f''| ≤ M` on
`[y - |u|, y + |u|]`. -/
private theorem abs_sub_sub_mul_le (h : ∀ x, HasDerivAt f (f' x) x)
    (h' : ∀ x, HasDerivAt f' (f'' x) x) {M y u : ℝ}
    (hM : ∀ z ∈ Icc (y - |u|) (y + |u|), |f'' z| ≤ M) :
    |f (y + u) - f y - u * f' y| ≤ M * u ^ 2 / 2 := by
  have hy : y ∈ Icc (y - |u|) (y + |u|) := by simp
  have hyu : y + u ∈ Icc (y - |u|) (y + |u|) :=
    ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
  have h1 (z : ℝ) (hz : z ∈ Icc (y - |u|) (y + |u|)) : ‖f' z - f' y‖ ≤ M * |z - y| ^ 1 := by
    simpa using norm_image_sub_le_of_norm_deriv_le_mul_abs_sub_pow (n := 0)
      (fun z _ ↦ (h' z).hasDerivWithinAt) (by simpa using hM) hy hz
  have h2 := norm_image_sub_le_of_norm_deriv_le_mul_abs_sub_pow (f := fun z ↦ f z - z * f' y)
    (n := 1) (fun z _ ↦ ((h z).sub ((hasDerivAt_id z).mul_const (f' y))).hasDerivWithinAt)
    (by simpa using h1) hy hyu
  calc |f (y + u) - f y - u * f' y|
      = ‖f (y + u) - (y + u) * f' y - (f y - y * f' y)‖ := by
        rw [Real.norm_eq_abs]
        congr 1
        ring
    _ ≤ M * |y + u - y| ^ (1 + 1) / ((1 : ℕ) + 1) := h2
    _ = M * u ^ 2 / 2 := by
        rw [add_sub_cancel_left, one_add_one_eq_two, sq_abs]
        norm_num

/-- The first-order Taylor remainder of the curve `t ↦ f(· + t)` in `L²(0, ∞)` is quadratic. -/
private theorem exists_norm_tailTranslate_add_sub_sub_le (hf : SuperexponentialDecay f)
    (hf' : SuperexponentialDecay f') (hf'' : SuperexponentialDecay f'')
    (h : ∀ x, HasDerivAt f (f' x) x) (h' : ∀ x, HasDerivAt f' (f'' x) x) (t : ℝ) :
    ∃ C, ∀ u, |u| ≤ 1 →
      ‖tailTranslate f (t + u) - tailTranslate f t - u • tailTranslate f' t‖ ≤ C * u ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := hf''.exists_abs_le 1 (t - 1)
  let e : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) := (memLp_exp_neg 0).toLp _
  refine ⟨C * Real.exp (1 - t) / 2 * ‖e‖, fun u hu ↦ ?_⟩
  rw [mul_right_comm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hf.coeFn_tailTranslate t, hf.coeFn_tailTranslate (t + u),
    hf'.coeFn_tailTranslate t, (memLp_exp_neg 0).coeFn_toLp,
    Lp.coeFn_sub (tailTranslate f (t + u) - tailTranslate f t) (u • tailTranslate f' t),
    Lp.coeFn_sub (tailTranslate f (t + u)) (tailTranslate f t),
    Lp.coeFn_smul u (tailTranslate f' t), ae_restrict_mem measurableSet_Ioi]
    with x h1 h2 h3 h4 h5 h6 h7 hx
  rw [h5, Pi.sub_apply, h6, Pi.sub_apply, h7, Pi.smul_apply, h1, h2, h3, h4, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.abs_exp, smul_eq_mul, ← add_assoc]
  refine (abs_sub_sub_mul_le h h' (M := C * Real.exp (1 - t) * Real.exp (-x))
    fun z hz ↦ ?_).trans_eq (by ring)
  have hx0 : 0 < x := hx
  refine (hC z (by linarith [hz.left])).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  linarith [hz.left]

/-- **Translation of a `C²` function is differentiable in `L²(0, ∞)`.** If `f` has derivatives `f'`
and `f''` and all three decay superexponentially, then the curve `t ↦ f(· + t)` in `L²(0, ∞)` has
derivative `f'(· + t)`. -/
theorem hasDerivAt_tailTranslate (hf : SuperexponentialDecay f) (hf' : SuperexponentialDecay f')
    (hf'' : SuperexponentialDecay f'') (h : ∀ x, HasDerivAt f (f' x) x)
    (h' : ∀ x, HasDerivAt f' (f'' x) x) (t : ℝ) :
    HasDerivAt (tailTranslate f) (tailTranslate f' t) t := by
  obtain ⟨C, hC⟩ := exists_norm_tailTranslate_add_sub_sub_le hf hf' hf'' h h' t
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO (g := fun u : ℝ ↦ u ^ 2) (.of_bound C ?_)
    (by simpa using (isLittleO_pow_id (𝕜 := ℝ) one_lt_two))
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with u hu
  simpa using hC u (by simpa using hu)

/-- A continuous curve of translates of a superexponentially decaying function is square-integrable
on every half-line. -/
theorem memLp_tailTranslate (hf : SuperexponentialDecay f) (hc : Continuous (tailTranslate f))
    (s : ℝ) : MemLp (tailTranslate f) 2 (volume.restrict (Ioi s)) := by
  obtain ⟨C, -, hC⟩ := hf.exists_norm_tailTranslate_le 1 s
  refine ((memLp_exp_neg s).const_mul C).mono hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (by simpa using hC t (le_of_lt ht) : _ ≤ _).trans (le_abs_self _)

/-- The translates of a superexponentially decaying function tend to `0` in `L²(0, ∞)`. -/
theorem tendsto_tailTranslate (hf : SuperexponentialDecay f) :
    Tendsto (tailTranslate f) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := hf.exists_norm_tailTranslate_le 1 0
  refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono hC) ?_
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C

end SuperexponentialDecay

end TauCeti
