/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Topology.Order.Interval.Basic

/-!
# Second-order Taylor expansions

A map `f` between real normed spaces which is `C³` at `x` has the second-order Taylor expansion

  `f x' = f x + Df(x) (x' - x) + ½ D²f(x) (x' - x) (x' - x) + O(‖x' - x‖ ^ 3)`.

More generally, the expansion holds whenever `f` is twice differentiable near `x` and its second
derivative is Lipschitz at `x`, i.e. `D²f(x') - D²f(x) = O(‖x' - x‖)`. The remainder vanishes at
`x`, and since the second derivative is symmetric its derivative is
`Df(x') - Df(x) - D²f(x) (x' - x) = O(‖x' - x‖ ^ 2)`, so the estimate is two applications of the
mean value inequality.

If `f` is only differentiable near `x` and its derivative is differentiable at `x`, the same
argument, with the derivative of the remainder now `o(‖x' - x‖)`, gives the expansion with
remainder `o(‖x' - x‖ ^ 2)`; in particular, this holds for a map which is only `C²` at `x`.

Let `u` be a real function on a real inner product space `E`. A second-order Taylor expansion of
`u` at `x` is an expansion

  `u x' = u x + ⟪y, x' - x⟫ + ⟪A (x' - x), x' - x⟫ / 2 + o(‖x' - x‖ ^ 2)`

with `y : E` and an operator `A : E →L[ℝ] E`. Only the quadratic form of `A` is determined by `u`,
so `A` is unique once it is required to be symmetric: two symmetric second-order terms differ by a
symmetric operator whose quadratic form is `o(‖x' - x‖ ^ 2)`, hence zero along every line through
`x`, and a symmetric operator with vanishing quadratic form is zero. No differentiability of `u`
beyond the expansion itself is assumed, so the statement applies to the Alexandrov Hessian of a
convex function.

## Main statements

* `TauCeti.isLittleO_sub_taylor_two_of_hasFDerivAt` — the second-order Taylor expansion, with
  Peano remainder, of a map that is differentiable near the point and whose derivative is
  differentiable at the point.
* `TauCeti.isBigO_sub_taylor_two_of_hasFDerivAt` — the second-order Taylor expansion, with cubic
  remainder, of a twice differentiable map whose second derivative is Lipschitz at the point.
* `ContDiffAt.isBigO_sub_taylor_two` — the second-order Taylor expansion of a `C³` map, with
  cubic remainder.
* `ContDiffAt.isLittleO_sub_taylor_two` — the second-order Taylor expansion of a `C²` map, with
  Peano remainder `o(‖x' - x‖ ^ 2)`.
* `Convex.isLittleO_sub_taylor_two` — the same expansion for a function of a real variable on a
  convex set, also at an end point of the set.
* `HasDerivWithinAt.isLittleO_const_add_sub` — the first-order expansion at the left end point of
  an interval, along positive increments.
* `TauCeti.eq_of_isSymmetric_of_isLittleO` — the symmetric second-order term of a Taylor
  expansion is unique.
-/

public section

namespace TauCeti

open Filter Asymptotics Function
open scoped Topology InnerProductSpace

section Existence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a symmetric bilinear `S`, the second-order Taylor remainder
`x' ↦ f x' - f x - f' x (x' - x) - ½ S (x' - x) (x' - x)` has derivative
`f' y - f' x - S (y - x)` at every point `y` where `f` has derivative `f' y`. -/
private theorem hasFDerivAt_sub_taylor_two {f : E → F} {f' : E → E →L[ℝ] F}
    {S : E →L[ℝ] E →L[ℝ] F} {x y : E} (hS : ∀ v w, S v w = S w v)
    (hy : HasFDerivAt f (f' y) y) :
    HasFDerivAt (fun x' ↦ f x' - f x - f' x (x' - x) - (2⁻¹ : ℝ) • S (x' - x) (x' - x))
      (f' y - f' x - S (y - x)) y := by
  have hq := (S.hasFDerivAt_inv_two_smul_apply_self_of_symm hS (y - x)).comp y
    ((hasFDerivAt_id y).sub_const x)
  rw [ContinuousLinearMap.comp_id] at hq
  exact (((hy.sub_const (f x)).sub
    ((f' x).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x))).sub hq).congr_fderiv
      (by ext v; simp)

/-- **The second-order Taylor expansion with Peano remainder.** If `f` has derivative `f'` near
`x` and `f'` has derivative `f''` at `x`, then
`f x' = f x + f' x (x' - x) + ½ f'' (x' - x) (x' - x) + o(‖x' - x‖ ^ 2)`. -/
theorem isLittleO_sub_taylor_two_of_hasFDerivAt {f : E → F} {f' : E → E →L[ℝ] F}
    {f'' : E →L[ℝ] E →L[ℝ] F} {x : E} (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f (f' y) y)
    (hf' : HasFDerivAt f' f'' x) :
    (fun x' ↦ f x' - f x - f' x (x' - x) - (2⁻¹ : ℝ) • f'' (x' - x) (x' - x))
      =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf
  have hsymm : ∀ v w, f'' v w = f'' w v := second_derivative_symmetric_of_eventually hf hf'
  -- The derivative of the remainder is `f' y - f' x - f'' (y - x) = o(‖y - x‖)`.
  have hh : (fun y ↦ f' y - f' x - f'' (y - x)) =o[𝓝[Metric.ball x r] x]
      fun y ↦ ‖y - x‖ ^ 1 := by
    rw [Metric.isOpen_ball.nhdsWithin_eq (Metric.mem_ball_self hr)]
    simpa using hf'.isLittleO.norm_right
  have h := (convex_ball x r).isLittleO_pow_succ (Metric.mem_ball_self hr)
    (fun y hy ↦ (hasFDerivAt_sub_taylor_two hsymm (hball y hy)).hasFDerivWithinAt) hh
  rw [Metric.isOpen_ball.nhdsWithin_eq (Metric.mem_ball_self hr)] at h
  simpa using h

/-- If a real function and its derivative vanish at zero, the quotient by the square tends
to half the second derivative as the argument tends to zero through nonzero values. -/
theorem _root_.HasDerivAt.tendsto_div_sq_nhdsNE {f d : ℝ → ℝ} {a : ℝ}
    (hd : HasDerivAt d (2 * a) 0) (hf : ∀ᶠ t in 𝓝 0, HasDerivAt f (d t) t)
    (hf0 : f 0 = 0) (hd0 : d 0 = 0) :
    Tendsto (fun t => f t / t ^ 2) (𝓝[≠] 0) (𝓝 a) := by
  have hsq (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t)
  have hdlim : Tendsto (fun t => d t / t) (𝓝[≠] 0) (𝓝 (2 * a)) := by
    simpa only [zero_add, hd0, sub_zero, smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero
  have hquot : Tendsto (fun t => d t / (2 * t)) (𝓝[≠] 0) (𝓝 a) := by
    simpa only [div_div, mul_comm _ (2 : ℝ), mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      using hdlim.div_const 2
  refine HasDerivAt.lhopital_zero_nhdsNE (hf.filter_mono nhdsWithin_le_nhds)
    (.of_forall hsq) ?_ ?_ ?_ hquot
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) (by simpa using ht)
  · simpa only [hf0] using hf.self_of_nhds.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · simpa only [zero_pow (by decide : 2 ≠ 0)] using
      (hsq 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- **The second-order Taylor expansion with cubic remainder.** If `f` has derivative `f'` and
`f'` has derivative `f''` near `x`, and `f''` is Lipschitz at `x` in the sense that
`f'' y - f'' x = O(‖y - x‖)`, then
`f x' = f x + f' x (x' - x) + ½ f'' x (x' - x) (x' - x) + O(‖x' - x‖ ^ 3)`. -/
theorem isBigO_sub_taylor_two_of_hasFDerivAt {f : E → F} {f' : E → E →L[ℝ] F}
    {f'' : E → E →L[ℝ] E →L[ℝ] F} {x : E} (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f (f' y) y)
    (hf' : ∀ᶠ y in 𝓝 x, HasFDerivAt f' (f'' y) y)
    (hf'' : (fun y ↦ f'' y - f'' x) =O[𝓝 x] fun y ↦ y - x) :
    (fun x' ↦ f x' - f x - f' x (x' - x) - (2⁻¹ : ℝ) • f'' x (x' - x) (x' - x))
      =O[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 3 := by
  let S := f'' x
  have hsymm : ∀ v w, S v w = S w v :=
    second_derivative_symmetric_of_eventually hf hf'.self_of_nhds
  have hS : ∀ y, HasFDerivAt (fun y ↦ S (y - x)) S y := fun y ↦
    S.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
  -- The derivative of the remainder, `f' y - f' x - f'' x (y - x)`, is `O(‖y - x‖ ^ 2)`.
  let h : E → E →L[ℝ] F := fun y ↦ f' y - f' x - S (y - x)
  have hh' : ∀ᶠ y in 𝓝 x, HasFDerivAt h (f'' y - S) y := by
    filter_upwards [hf'] with y hy
    exact (hy.sub_const (f' x)).sub (hS y)
  have hh : h =O[𝓝 x] fun y ↦ ‖y - x‖ ^ ((1 : ℝ) + 1) := by
    refine isBigO_norm_rpow_add_one_of_fderiv_of_apply_eq_zero zero_le_one
      (hh'.mono fun y hy ↦ hy.differentiableAt) ?_ (by simp [h])
    refine (hf''.congr' (hh'.mono fun y hy ↦ hy.fderiv.symm) EventuallyEq.rfl).trans ?_
    simpa using (isBigO_refl (fun y : E ↦ y - x) (𝓝 x)).norm_right
  -- The remainder vanishes at `x` and has derivative `h`.
  let g : E → F := fun y ↦ f y - f x - f' x (y - x) - (2⁻¹ : ℝ) • S (y - x) (y - x)
  have hg' : ∀ᶠ y in 𝓝 x, HasFDerivAt g (h y) y :=
    hf.mono fun y hy ↦ hasFDerivAt_sub_taylor_two hsymm hy
  have hg : g =O[𝓝 x] fun y ↦ ‖y - x‖ ^ ((1 : ℝ) + 1 + 1) := by
    refine isBigO_norm_rpow_add_one_of_fderiv_of_apply_eq_zero (by norm_num)
      (hg'.mono fun y hy ↦ hy.differentiableAt) ?_ (by simp [g])
    exact hh.congr' (hg'.mono fun y hy ↦ hy.fderiv.symm) EventuallyEq.rfl
  exact hg.congr' EventuallyEq.rfl (.of_forall fun y ↦ by norm_num)

/-- **The second-order Taylor expansion of a `C³` map.** If `f` is `C³` at `x`, then
`f x' = f x + Df(x) (x' - x) + ½ D²f(x) (x' - x) (x' - x) + O(‖x' - x‖ ^ 3)`. -/
theorem _root_.ContDiffAt.isBigO_sub_taylor_two {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    (fun x' ↦ f x' - f x - fderiv ℝ f x (x' - x) -
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) x (x' - x) (x' - x))
      =O[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 3 := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 f y := hf.eventually (by simp)
  refine isBigO_sub_taylor_two_of_hasFDerivAt (hev.mono fun y hy ↦
    (hy.differentiableAt (by norm_num)).hasFDerivAt) (hev.mono fun y hy ↦
      ((hy.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt) ?_
  exact (((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt (by norm_num)).isBigO_sub

/-- **The second-order Taylor expansion of a `C²` map with Peano remainder.** If `f` is `C²` at
`x`, then `f x' = f x + Df(x) (x' - x) + ½ D²f(x) (x' - x) (x' - x) + o(‖x' - x‖ ^ 2)`. -/
theorem _root_.ContDiffAt.isLittleO_sub_taylor_two {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    (fun x' ↦ f x' - f x - fderiv ℝ f x (x' - x) -
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) x (x' - x) (x' - x))
      =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2 :=
  isLittleO_sub_taylor_two_of_hasFDerivAt
    ((hf.eventually (by simp)).mono fun y hy ↦ (hy.differentiableAt (by norm_num)).hasFDerivAt)
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt

end Existence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The symmetric second-order term of a Taylor expansion is unique.** If the real function `u`
has the second-order expansions
`u x' = u x + ⟪y, x' - x⟫ + ⟪A (x' - x), x' - x⟫ / 2 + o(‖x' - x‖ ^ 2)` and the same with `B`, and
`A` and `B` are symmetric, then `A = B`. -/
theorem eq_of_isSymmetric_of_isLittleO {u : E → ℝ} {x y : E} {A B : E →L[ℝ] E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hTA : (fun x' => u x' - u x - ⟪y, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
      =o[𝓝 x] fun x' => ‖x' - x‖ ^ 2)
    (hTB : (fun x' => u x' - u x - ⟪y, x' - x⟫_ℝ - ⟪B (x' - x), x' - x⟫_ℝ / 2)
      =o[𝓝 x] fun x' => ‖x' - x‖ ^ 2) :
    A = B := by
  -- The quadratic form of `A - B` is `o(‖x' - x‖ ^ 2)`. Restricted to the line through `x` in a
  -- direction `v` it is `t ^ 2 ⟪(A - B) v, v⟫`, so it vanishes, and a symmetric operator with
  -- vanishing quadratic form is zero.
  have hD : (fun x' => ⟪(A - B) (x' - x), x' - x⟫_ℝ) =o[𝓝 x] fun x' => ‖x' - x‖ ^ 2 := by
    refine ((hTB.sub hTA).const_mul_left 2).congr_left fun x' => ?_
    simp only [sub_apply, inner_sub_left]
    ring
  have hq : ∀ v, ⟪(A - B) v, v⟫_ℝ = 0 := fun v => by
    have hlim : Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) :=
      (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
    have h := ((hD.comp_tendsto hlim).mul_isBigO (isBigO_refl (fun t : ℝ => (t ^ 2)⁻¹) _))
    refine (isLittleO_const_const_iff (c := ‖v‖ ^ 2)).1 (h.congr' ?_ ?_)
    all_goals
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      simp only [comp_apply, add_sub_cancel_left, map_smul, real_inner_smul_left,
        real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp
  have h := (hA.sub hB).inner_map_self_eq_zero.1 (by simpa using hq)
  exact sub_eq_zero.1 (ContinuousLinearMap.coe_injective (by simpa using h))

/-- **The second order expansion of a curve on a convex set.** Let `f` have the derivative `f'` on a
convex set `s` of real numbers, within `s`, and let `f'` have the derivative `v` at `x₀ ∈ s` within
`s`. Then `f x = f x₀ + (x - x₀) • f' x₀ + ((x - x₀) ^ 2 / 2) • v + o((x - x₀) ^ 2)` as `x` tends to
`x₀` in `s`. The point `x₀` may be an end point of `s`. -/
theorem _root_.Convex.isLittleO_sub_taylor_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {v : E} {s : Set ℝ} {x₀ : ℝ} (hs : Convex ℝ s) (hx₀ : x₀ ∈ s)
    (hf : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x) (hv : HasDerivWithinAt f' v s x₀) :
    (fun x ↦ f x - (f x₀ + (x - x₀) • f' x₀ + ((x - x₀) ^ 2 / 2) • v))
      =o[𝓝[s] x₀] fun x ↦ (x - x₀) ^ 2 := by
  have hG (x : ℝ) (hx : x ∈ s) : HasDerivWithinAt
      (fun x ↦ f x - (x - x₀) • f' x₀ - ((x - x₀) ^ 2 / 2) • v)
      (f' x - f' x₀ - (x - x₀) • v) s x := by
    have h1 : HasDerivWithinAt (fun x : ℝ ↦ x - x₀) 1 s x := (hasDerivWithinAt_id x _).sub_const x₀
    refine (((hf x hx).sub (h1.smul_const _)).sub
      (((h1.pow 2).div_const 2).smul_const v)).congr_deriv ?_
    norm_num
  refine (hs.isLittleO_pow_succ_real hx₀ hG
    (by simpa using hasDerivWithinAt_iff_isLittleO.1 hv) (n := 1)).congr_left fun x ↦ ?_
  simp only [sub_self, zero_smul]
  module

/-- The first order expansion at the left end point of an interval, along increments `h → 0⁺`. -/
theorem _root_.HasDerivWithinAt.isLittleO_const_add_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {v : E} {a b : ℝ} (hv : HasDerivWithinAt f v (Set.Icc a b) a)
    (hab : a < b) : (fun h ↦ f (a + h) - f a - h • v) =o[𝓝[>] 0] fun h : ℝ ↦ h := by
  simpa [Function.comp_def] using
    (hasDerivWithinAt_iff_isLittleO.1 hv).comp_tendsto (tendsto_const_add_nhdsGT_nhdsWithin_Icc hab)

end TauCeti
