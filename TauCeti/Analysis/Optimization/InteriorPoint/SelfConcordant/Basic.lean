/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Convex.Strong

/-!
# Self-concordant functions

A convex `C³` function `f` on an open set `U` of a real normed space is *self-concordant* when its
third derivative is bounded by the `3 / 2` power of its second derivative along every direction:

`|D³f(x)[v, v, v]| ≤ 2 (D²f(x)[v, v]) ^ (3 / 2)` for every `x ∈ U` and every `v`.

Both sides scale like `|v| ^ 3`, and the inequality is unchanged under affine changes of variables,
which is what makes Newton's method on such functions behave independently of the coordinates.
The constant `2` is a normalization: it makes `-log` on `(0, ∞)` satisfy the inequality with
equality. Self-concordance does not include the barrier property (that `f` tends to infinity at
the frontier of `U`); results that need it assume it separately.

The second and third derivatives are Mathlib's iterated `fderiv`. Since `Real.rpow` sends a
negative base to a junk value, convexity is part of the definition: it makes the second derivative
nonnegative in every direction (`SelfConcordantOn.fderiv_fderiv_self_nonneg`), so the power on the
right is the genuine one.

`SelfConcordantOn.abs_fderiv_fderiv_fderiv_le` expresses the defining bound using nested
Fréchet derivatives. The second derivative is converted by `iteratedFDeriv_two_apply` on the
constant tuple `fun _ ↦ v`, without smoothness or domain membership assumptions.

On the real line the condition need only be checked in the direction `1`: a convex `C³` function
`f` on an open `U ⊆ ℝ` is self-concordant exactly when `|f''' x| ≤ 2 (f'' x) ^ (3 / 2)` on `U`.

## Main definitions

* `TauCeti.SelfConcordantOn f U`: `f` is self-concordant on `U`.

## Main results

* `TauCeti.SelfConcordantOn.differentiableAt_fderiv_fderiv`: the second derivative of a
  self-concordant function is differentiable on its domain.
* `TauCeti.SelfConcordantOn.fderiv_fderiv_self_nonneg`: the second derivative of a
  self-concordant function is nonnegative in every direction;
  `TauCeti.SelfConcordantOn.iteratedFDeriv_two_self_nonneg` is the `iteratedFDeriv` form.
* `TauCeti.SelfConcordantOn.mono`: self-concordance restricts to open convex subsets.
* `TauCeti.selfConcordantOn_iff_abs_deriv_deriv_deriv_le`: on the real line, self-concordance is
  `|f'''| ≤ 2 f'' ^ (3 / 2)`.
* `IsOpen.selfConcordantOn_of_forall_exists_eqOn`: on an open interval, self-concordance is a
  local property.
* `TauCeti.selfConcordantOn_of_fderiv_fderiv_fderiv_eq_zero`: a convex `C³` function with
  vanishing third derivative is self-concordant; `ContinuousLinearMap.selfConcordantOn_add_const`
  treats affine functions.
* `TauCeti.selfConcordantOn_neg_log`: `-log` is self-concordant on `(0, ∞)`.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, §9.6,
  (9.41) and the definition along lines on p. 498.
* A. Nemirovski, *Interior Point Polynomial Time Methods in Convex Programming*, lecture notes,
  1996, Definition 2.0.1 and (2.1).
* Yu. Nesterov and A. Nemirovski, *Interior-Point Polynomial Algorithms in Convex Programming*,
  SIAM, 1994.
-/

public section

open Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function is self-concordant on `U` if `U` is open, the function is convex and three times
continuously differentiable on `U`, and the absolute third directional derivative is at most twice
the second directional derivative to the power `3 / 2` at each point of `U` in every direction.
This is the inequality of Boyd–Vandenberghe, *Convex Optimization*, (9.41), applied along lines.
No boundary growth condition is imposed. -/
structure SelfConcordantOn (f : E → ℝ) (U : Set E) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ 3 f U
  convexOn : ConvexOn ℝ U f
  abs_third_le : ∀ x ∈ U, ∀ v : E,
    |iteratedFDeriv ℝ 3 f x (fun _ ↦ v)| ≤
      2 * iteratedFDeriv ℝ 2 f x (fun _ ↦ v) ^ ((3 : ℝ) / 2)

/-- The self-concordance inequality at a point of `U`, expressed using nested Fréchet
derivatives in a single direction. -/
theorem SelfConcordantOn.abs_fderiv_fderiv_fderiv_le {f : E → ℝ} {U : Set E}
    (hf : SelfConcordantOn f U) {x : E} (hx : x ∈ U) (v : E) :
    |fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v v v| ≤
      2 * fderiv ℝ (fderiv ℝ f) x v v ^ ((3 : ℝ) / 2) := by
  simpa only [iteratedFDeriv_three_apply, iteratedFDeriv_two_apply] using hf.abs_third_le x hx v

namespace SelfConcordantOn

variable {f : E → ℝ} {U : Set E}

/-- The domain of a self-concordant function is convex. -/
theorem convex (hf : SelfConcordantOn f U) : Convex ℝ U :=
  hf.convexOn.1

/-- The second derivative of a self-concordant function is differentiable on its domain. -/
theorem differentiableAt_fderiv_fderiv (hf : SelfConcordantOn f U) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
  (((hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds hx)).fderiv_right (m := 2)
    (by norm_num)).hasFDerivAt_fderiv le_rfl).differentiableAt

/-- The second derivative of a self-concordant function is nonnegative in every direction. -/
theorem fderiv_fderiv_self_nonneg (hf : SelfConcordantOn f U) {x : E} (hx : x ∈ U) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v :=
  hf.convexOn.fderiv_fderiv_self_nonneg (hf.isOpen.mem_nhds hx)
    ((hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds hx)).eventually_differentiableAt (by norm_num)) v

/-- The second derivative of a self-concordant function is symmetric at every point of its
domain, since the function is `C³` there. -/
theorem isSymmSndFDerivAt (hf : SelfConcordantOn f U) {x : E} (hx : x ∈ U) :
    IsSymmSndFDerivAt ℝ f x :=
  (hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds hx)).isSymmSndFDerivAt
    (by norm_num [minSmoothness_of_isRCLikeNormedField])

/-- The second iterated derivative of a self-concordant function is nonnegative on the diagonal
`(v, v)`, for every direction `v`. This is `fderiv_fderiv_self_nonneg` in the `iteratedFDeriv`
form of the field `abs_third_le`; use it to bound that field, and use `fderiv_fderiv_self_nonneg`
for nested `fderiv` terms. -/
theorem iteratedFDeriv_two_self_nonneg (hf : SelfConcordantOn f U) {x : E} (hx : x ∈ U) (v : E) :
    0 ≤ iteratedFDeriv ℝ 2 f x (fun _ ↦ v) := by
  rw [iteratedFDeriv_two_apply]
  exact hf.fderiv_fderiv_self_nonneg hx v

/-- A self-concordant function is self-concordant on every open convex subset of its domain. -/
theorem mono {V : Set E} (hf : SelfConcordantOn f U) (hV : IsOpen V) (hVc : Convex ℝ V)
    (hVU : V ⊆ U) : SelfConcordantOn f V where
  isOpen := hV
  contDiffOn := hf.contDiffOn.mono hVU
  convexOn := hf.convexOn.subset hVU hVc
  abs_third_le x hx v := hf.abs_third_le x (hVU hx) v

end SelfConcordantOn

/-- **Self-concordance on the real line.** A function `f` on an open set `U ⊆ ℝ` is
self-concordant exactly when it is `C³` and convex on `U` and `|f''' x| ≤ 2 (f'' x) ^ (3 / 2)` for
every `x ∈ U`. -/
theorem selfConcordantOn_iff_abs_deriv_deriv_deriv_le {f : ℝ → ℝ} {U : Set ℝ} :
    SelfConcordantOn f U ↔ IsOpen U ∧ ContDiffOn ℝ 3 f U ∧ ConvexOn ℝ U f ∧
      ∀ x ∈ U, |deriv (deriv (deriv f)) x| ≤ 2 * deriv (deriv f) x ^ ((3 : ℝ) / 2) := by
  refine ⟨fun hf => ⟨hf.isOpen, hf.contDiffOn, hf.convexOn, fun x hx => ?_⟩,
    fun ⟨hU, hcont, hconv, h⟩ => ⟨hU, hcont, hconv, fun x hx v => ?_⟩⟩
  · have h1 := hf.abs_fderiv_fderiv_fderiv_le hx 1
    rwa [fderiv_fderiv_fderiv_apply_one_one_one, fderiv_fderiv_apply_one_one] at h1
  simp only [iteratedFDeriv_three_apply, iteratedFDeriv_two_apply]
  -- The second derivative at `x` is nonnegative by convexity.
  have hb : 0 ≤ deriv (deriv f) x := by
    simpa only [fderiv_fderiv_apply_one_one] using hconv.fderiv_fderiv_self_nonneg (hU.mem_nhds hx)
      ((hcont.contDiffAt (hU.mem_nhds hx)).eventually_differentiableAt (by norm_num)) 1
  -- Both sides scale like `|v| ^ 3`.
  have hv : (v * v) ^ ((3 : ℝ) / 2) = |v| ^ 3 := by
    rw [← abs_mul_abs_self, ← sq, ← Real.rpow_natCast_mul (abs_nonneg v)]
    norm_num
  rw [fderiv_fderiv_fderiv_apply_eq_smul_iteratedDeriv, fderiv_fderiv_apply_eq_smul_iteratedDeriv]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, smul_eq_mul,
    Real.mul_rpow (mul_self_nonneg v) hb, hv, abs_mul]
  nlinarith [h x hx, pow_nonneg (abs_nonneg v) 3]

/-- **Self-concordance on the real line is a local property.** A function `f` on an open interval
`U` is self-concordant on `U` if every `t₀ ∈ U` lies in a set `D` on which `f` agrees with a
function that is self-concordant on `D`. -/
theorem _root_.IsOpen.selfConcordantOn_of_forall_exists_eqOn {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U)
    (hUc : Convex ℝ U)
    (h : ∀ t₀ ∈ U, ∃ (G : ℝ → ℝ) (D : Set ℝ), SelfConcordantOn G D ∧ t₀ ∈ D ∧ EqOn f G D) :
    SelfConcordantOn f U := by
  -- At each point, `f` is `C³`, and its derivatives are those of the function `G`.
  have hloc (t₀ : ℝ) (ht₀ : t₀ ∈ U) : ContDiffAt ℝ 3 f t₀ ∧ 0 ≤ deriv (deriv f) t₀ ∧
      |deriv (deriv (deriv f)) t₀| ≤ 2 * deriv (deriv f) t₀ ^ ((3 : ℝ) / 2) := by
    obtain ⟨G, D, hG, ht, heq⟩ := h t₀ ht₀
    have hev : f =ᶠ[𝓝 t₀] G := heq.eventuallyEq_of_mem (hG.isOpen.mem_nhds ht)
    rw [hev.deriv.deriv_eq, hev.deriv.deriv.deriv_eq]
    refine ⟨(hG.contDiffOn.contDiffAt (hG.isOpen.mem_nhds ht)).congr_of_eventuallyEq hev, ?_,
      (selfConcordantOn_iff_abs_deriv_deriv_deriv_le.1 hG).2.2.2 t₀ ht⟩
    simpa only [fderiv_fderiv_apply_one_one] using hG.fderiv_fderiv_self_nonneg ht 1
  have hcd : ContDiffOn ℝ 3 f U := fun t ht ↦ (hloc t ht).1.contDiffWithinAt
  refine selfConcordantOn_iff_abs_deriv_deriv_deriv_le.2 ⟨hU, hcd, ?_, fun t ht ↦ (hloc t ht).2.2⟩
  exact convexOn_of_deriv2_nonneg' hUc (hcd.differentiableOn (by norm_num))
    ((ContDiffOn.deriv_of_isOpen hcd hU (m := 2) (by norm_num)).differentiableOn (by norm_num))
    fun t ht ↦ by simpa using (hloc t ht).2.1

/-- A convex `C³` function with vanishing third derivative on an open set is self-concordant
there. Affine functions and convex quadratic functions are examples. -/
theorem selfConcordantOn_of_fderiv_fderiv_fderiv_eq_zero {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) (hconv : ConvexOn ℝ U f)
    (h3 : ∀ x ∈ U, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x = 0) : SelfConcordantOn f U where
  isOpen := hU
  contDiffOn := hf
  convexOn := hconv
  abs_third_le x hx v := by
    have hnonneg := hconv.fderiv_fderiv_self_nonneg (hU.mem_nhds hx)
      ((hf.contDiffAt (hU.mem_nhds hx)).eventually_differentiableAt (by norm_num)) v
    simpa [iteratedFDeriv_three_apply, iteratedFDeriv_two_apply, h3 x hx] using
      Real.rpow_nonneg hnonneg ((3 : ℝ) / 2)

/-- An affine function `x ↦ ℓ x + c` is self-concordant on every open convex set. -/
theorem _root_.ContinuousLinearMap.selfConcordantOn_add_const (ℓ : E →L[ℝ] ℝ) (c : ℝ)
    {U : Set E} (hU : IsOpen U) (hUc : Convex ℝ U) : SelfConcordantOn (fun x => ℓ x + c) U := by
  refine selfConcordantOn_of_fderiv_fderiv_fderiv_eq_zero hU (by fun_prop)
    ((ℓ.toLinearMap.convexOn hUc).add_const c) fun x _ => ?_
  have h1 : fderiv ℝ (fun x => ℓ x + c) = fun _ => ℓ := by
    ext1 y
    rw [fderiv_add_const, ℓ.fderiv]
  simp [h1]

/-- **`-log` is self-concordant** on `(0, ∞)`, with equality in the defining inequality: its
second and third derivatives are `1 / x ^ 2` and `-2 / x ^ 3`. -/
theorem selfConcordantOn_neg_log : SelfConcordantOn (fun x : ℝ => -Real.log x) (Ioi 0) := by
  have h1 : deriv (fun x : ℝ => -Real.log x) = fun x => -x⁻¹ := by
    ext1 x
    rw [deriv.fun_neg, Real.deriv_log']
  have h2 : deriv (deriv fun x : ℝ => -Real.log x) = fun x => x ^ (-2 : ℤ) := by
    ext1 x
    rw [h1, deriv.fun_neg, deriv_inv]
    simp [zpow_neg]
  have h3 (x : ℝ) : deriv (deriv (deriv fun x : ℝ => -Real.log x)) x = -2 * x ^ (-3 : ℤ) := by
    rw [h2, deriv_zpow]
    norm_num
  refine selfConcordantOn_iff_abs_deriv_deriv_deriv_le.2 ⟨isOpen_Ioi,
    (Real.contDiffOn_log.neg).mono fun x hx => ne_of_gt hx,
    strictConcaveOn_log_Ioi.concaveOn.neg, fun x hx => ?_⟩
  have hx : 0 < x := mem_Ioi.1 hx
  -- As real powers of `x > 0`, `(x ^ (-2)) ^ (3 / 2) = x ^ (-3)`, so the bound is an equality.
  rw [h3, h2]
  simp only [← Real.rpow_intCast, ← Real.rpow_mul hx.le, abs_mul]
  norm_num [abs_of_pos hx]

end TauCeti
