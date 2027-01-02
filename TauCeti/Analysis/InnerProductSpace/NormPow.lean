/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Calculus.ContDiff.Homogeneous
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Module.Normalize.FDeriv
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Real powers of the norm

Mathlib computes the derivative of `x ↦ ‖x‖ ^ p` on the whole inner-product space when
`1 < p`.  Negative powers, which occur in the Newtonian kernel, are smooth only away from the
origin.  This file supplies the corresponding derivative, Hessian, and Laplacian formulas, together
with the Laplacian of the dipole-type product `x ↦ ⟪a, x⟫ ‖x‖^p`.  For an arbitrary
real exponent, and for `log ‖x‖`, the smoothness and `HasFDerivAt` statements assume `x ≠ 0`.  The
formulas for the values of `fderiv`, the gradient and the Hessian of `‖x‖ ^ p`, for the value of
`fderiv` of `log ‖x‖`, and for the Laplacians of `‖x‖ ^ p`, `log ‖x‖` and the dipole product hold at
the origin too, where Mathlib's convention gives the value `0` to a derivative that does not exist.
For an arbitrary real exponent the derivative of the radial field `‖x‖ ^ p • x` is stated away from
the origin (for `p ≥ 0` it is also given everywhere), and the Laplacians of general radial functions
are stated away from the origin.  The critical exponents give the functions
`‖x‖^(2 - dim E)` and
`⟪a, x⟫ ‖x‖^(-dim E)`, harmonic away from the origin, from which the Poisson kernel of a ball is
assembled. The logarithm of the norm, the limit of `(‖x‖ ^ p - 1) / p` as `p → 0`, has
derivative `‖x‖⁻² ⟨x, ·⟩` and Laplacian `(dim E - 2) / ‖x‖²`. From these
follow the gradient and the Laplacian of a radial function `w(log ‖x‖) - log ‖x‖`, the conformal
exponent of a rotationally symmetric metric written over flat space.

The Hessian is bounded by `‖x‖ ^ (p - 2)` in size and, for `p ≤ 3`, by `‖a - b‖ ‖b‖ ^ (p - 3)`
in its variation between points `a` and `b` with `2 ‖a - b‖ ≤ ‖b‖`.  For negative `p` these are
the size and smoothness estimates of a singular integral kernel.  For `2 < p ≤ 3` they make the
Hessian `(p - 2)`-Hölder on the whole space, and no better near the origin, where it vanishes: the
radial power `‖x‖ ^ (2 + α)` is a `C^{2,α}` function that is not `C^{2,β}` for `β > α`.

The first derivative proof adapts Mathlib's `hasFDerivAt_norm_rpow`, retaining its norm-square
chain-rule argument while replacing the global exponent hypothesis with the local condition
`x ≠ 0`.

For positive exponents, `contDiff_norm_rpow_of_lt` additionally gives global `Cᵏ` regularity
whenever `k < p`, including the behavior at the origin, on arbitrary real inner-product spaces.

## Main declarations

* `contDiffAt_norm_rpow_of_ne`: an arbitrary real power is smooth away from zero.
* `Polynomial.contDiff_eval_norm`: a polynomial in the norm, `x ↦ q (‖x‖)`, is `Cⁿ` when the
  coefficients of `q` of odd degree at most `n` vanish.
* `hasFDerivAt_norm_rpow_of_ne`: the derivative of an arbitrary real power away from zero.
* `fderiv_norm_rpow`: the value of `fderiv` for an arbitrary real power, at every point.
* `norm_fderiv_norm_rpow`: that derivative has norm `|p| ‖x‖ ^ (p - 1)`, unless `x = 0` and `p = 1`.
* `isBigO_fderiv_norm_rpow_cobounded`: that derivative is `O(‖x‖ ^ (p - 1))` at infinity.
* `gradient_norm_rpow`: the corresponding gradient `p ‖x‖ ^ (p - 2) x`.
* `hasFDerivAt_norm_rpow_smul_self`: for `r ≥ 0` the map `y ↦ ‖y‖ ^ r • y` is differentiable
  everywhere, including at the origin.
* `norm_fderiv_norm_rpow_smul_self_le`, `norm_norm_rpow_smul_self_sub_le`,
  `contDiff_norm_rpow_smul_self`: for `r ≥ 0` the radial field has derivative bounded by
  `(1 + r) ‖x‖ ^ r`, a difference bound using the maximum of the two norms, and global `C¹`
  regularity.
* `hasFDerivAt_norm_of_ne`: the derivative of the norm itself away from zero.
* `hasFDerivAt_norm_rpow_smul_self_of_ne`, `fderiv_norm_rpow_smul_self_of_ne`,
  `norm_rpow_smul_id_add_smulRight_le`, `trace_rpow_smul_id_add_smulRight`: the derivative of the
  radial field `x ↦ ‖x‖ ^ p • x` away from zero, its size `O(‖x‖ ^ p)`, and its trace
  `(dim E + p) ‖x‖ ^ p`.
* `hasFDerivAt_inv_norm_smul_self_of_ne`: the derivative of the unit radial field `x ↦ x / ‖x‖`
  away from zero.
* `continuous_norm_rpow_smul_self`: for `p > -1` the radial field is continuous at the origin.
* `norm_norm_rpow_smul_sub_le`: for `p ≤ 0` the radial field changes by `O(‖a - b‖ ‖b‖ ^ p)`
  between points `a` and `b` with `2 ‖a - b‖ ≤ ‖b‖`.
* `norm_fderiv_norm_rpow_neg_smul_self_sub_le`: for `s ≥ 0` the derivative of
  `x ↦ ‖x‖ ^ (-s) • x` changes by `O(‖a - b‖ ‖b‖ ^ (-s - 1))` between such points, via the
  estimates `norm_sq_smul_sub_smul_inner_smul_sub_le` and `norm_rpow_smul_sub_mul_add_le`.
* `DifferentiableAt.hasFDerivAt_comp_norm`, `ContDiff.comp_norm`: the derivative and the
  smoothness of a radial function `x ↦ ψ ‖x‖` when `ψ` vanishes near `0`.
* `DifferentiableAt.hasFDerivAt_comp_norm_sub_div`, `ContDiff.comp_norm_sub_div`: the same for a
  translated and rescaled radial function `z ↦ φ (‖z - x‖ / ρ)` when `φ` is constant near `0`.
* `differentiableAt_comp_norm_iff`: away from the origin, a radial function `x ↦ ψ ‖x‖` is
  differentiable exactly where `ψ` is differentiable at `‖x‖`.
* `iteratedFDeriv_two_norm_rpow_apply`: the Hessian of an arbitrary real power.
* `norm_iteratedFDeriv_two_norm_rpow_le`: the Hessian is `O(‖x‖ ^ (p - 2))`.
* `inv_norm_le_norm_fderiv_fderiv_norm`: the second derivative of the norm is at least `‖x‖⁻¹`
  in operator norm when a nonzero direction is orthogonal to `x`.
* `norm_iteratedFDeriv_two_norm_rpow_sub_le`: for `p ≤ 3`, the Hessian changes by
  `O(‖a - b‖ ‖b‖ ^ (p - 3))` between points `a` and `b` with `2 ‖a - b‖ ≤ ‖b‖`.
* `iteratedFDeriv_two_norm_rpow_zero`: for `p ≠ 2` the Hessian vanishes at the origin.
* `holderWith_iteratedFDeriv_two_norm_rpow_two_add`: for `0 < α ≤ 1` the Hessian of
  `‖x‖ ^ (2 + α)` is `α`-Hölder on the whole space.
* `iteratedFDeriv_two_norm_rpow_smul_apply`: along a ray the radial second derivative is
  `p (p - 1) t ^ (p - 2)`.
* `not_holderOnWith_iteratedFDeriv_two_norm_rpow`: for `p > 2` the Hessian is not `β`-Hölder near
  the origin for any `β > p - 2`.
* `contDiffAt_of_eventuallyEq_comp_log_norm_sub_log_norm`: if a `Cⁿ` function agrees near `y ≠ 0`
  with `w(log ‖z‖) - log ‖z‖`, then `w` is `Cⁿ` at `log ‖y‖`.
* `laplacian_norm_rpow`: the radial Laplacian formula
  `Δ ‖x‖^p = p (p + dim E - 2) ‖x‖^(p-2)`.
* `laplacian_add_proj_rpow`: the rank-one Hessian perturbation
  `Δ ‖x‖^α + b ‖x‖^(-2) D²(‖·‖^α)(x, x)`
  `= α ‖x‖^(α - 2) ((dim E + α - 2) + b (α - 1))`.
* `ContDiffAt.laplacian_comp_norm`: the Laplacian of a radial function,
  `Δ F(‖x‖) = F''(‖x‖) + (dim E - 1) F'(‖x‖) / ‖x‖` away from zero.
* `ContDiffAt.laplacian_comp_norm'`: the same for a radial function with values in a real normed
  space, for instance a complex-valued one.
* `laplacian_inner_mul_norm_rpow`: the dipole formula
  `Δ (⟪a, x⟫ ‖x‖^p) = p (p + dim E) ⟪a, x⟫ ‖x‖^(p-2)`.
* `harmonicAt_norm_rpow_two_sub_finrank`, `harmonicAt_inner_mul_norm_rpow_neg_finrank`: the
  harmonic radial and dipole powers.
* `harmonicOnNhd_norm_sub_rpow_two_sub_finrank`: the radial power with a pole at `a` is harmonic
  away from `a`.
* `hasFDerivAt_log_norm_of_ne`: the derivative of `x ↦ log ‖x‖` away from zero.
* `contDiffAt_log_norm_sub`: `x ↦ log ‖x - a‖` is smooth away from `a`.
* `fderiv_log_norm`, `norm_fderiv_log_norm`, `laplacian_log_norm`: the value of `fderiv` for
  `x ↦ log ‖x‖`, its norm, and the Laplacian, at every point.
* `norm_gradient_comp_log_norm_sub_log_norm`: the norm of the gradient of
  `x ↦ w(log ‖x‖) - log ‖x‖`.
* `laplacian_comp_log_norm_sub_log_norm`: the Laplacian of that function away from zero.
* `exists_contDiff_eq_comp_log_norm_sub_log_norm`: a smooth function on `E` equal to
  `w(log ‖x‖) - log ‖x‖` outside a ball around the origin.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace Laplacian Topology
open scoped RealInnerProductSpace ContDiff Gradient NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Hyperplane reflection identifies equal-radius jets without compactness of the sphere.
private theorem norm_iteratedFDeriv_eq_of_norm_eq
    (p : ℝ) (j : ℕ) {x y : E} (hxy : ‖x‖ = ‖y‖) :
    ‖iteratedFDeriv ℝ j (fun x : E ↦ ‖x‖ ^ p) x‖ =
      ‖iteratedFDeriv ℝ j (fun x : E ↦ ‖x‖ ^ p) y‖ := by
  let R := (ℝ ∙ (x - y))ᗮ.reflection
  have hcomp : (fun x : E ↦ ‖x‖ ^ p) ∘ R = (fun x : E ↦ ‖x‖ ^ p) := by
    funext z
    simp
  have h := R.norm_iteratedFDeriv_comp_right (fun x : E ↦ ‖x‖ ^ p) x j
  rw [hcomp, Submodule.reflection_sub hxy] at h
  exact h

/-- Every real power of the norm is smooth away from the origin. -/
theorem contDiffAt_norm_rpow_of_ne {n : WithTop ℕ∞} (p : ℝ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ n (fun y : E ↦ ‖y‖ ^ p) x :=
  (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.2 hx)

/-- Every real power of the norm whose exponent exceeds `k` is `Cᵏ`, including at zero,
on an arbitrary real inner-product space. -/
theorem contDiff_norm_rpow_of_lt {k : ℕ} {p : ℝ}
    (hp : (k : ℝ) < p) : ContDiff ℝ k (fun x : E ↦ ‖x‖ ^ p) := by
  have hf : ContDiffOn ℝ k (fun x : E ↦ ‖x‖ ^ p) {0}ᶜ := by
    intro x hx
    exact (contDiffAt_norm_rpow_of_ne p hx).contDiffWithinAt
  apply contDiff_of_iteratedFDeriv_norm_rpow_bound hf
    (by simp [Real.zero_rpow (lt_of_le_of_lt (Nat.cast_nonneg k) hp).ne']) hp
  intro j _
  by_cases hE : Subsingleton E
  · let := hE
    exact ⟨0, fun x hx ↦ (hx (Subsingleton.elim _ _)).elim⟩
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let e : E := ‖v‖⁻¹ • v
    have he : ‖e‖ = 1 := by simp [e, norm_smul, hv]
    refine ⟨‖iteratedFDeriv ℝ j (fun x : E ↦ ‖x‖ ^ p) e‖, fun x hx ↦ ?_⟩
    let θ : E := ‖x‖⁻¹ • x
    have hθ : ‖θ‖ = 1 := by simp [θ, norm_smul, hx]
    have hscale := norm_iteratedFDeriv_smul_of_homogeneous
      (f := fun x : E ↦ ‖x‖ ^ p) (p := p) (j := j)
      (fun t ht y ↦ by simp only [norm_smul, Real.norm_of_nonneg ht.le,
        Real.mul_rpow ht.le (norm_nonneg y), smul_eq_mul])
      (norm_pos_iff.mpr hx) (x := θ)
    have hnorm := norm_iteratedFDeriv_eq_of_norm_eq p j (hθ.trans he.symm)
    simpa only [θ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul,
      hnorm, mul_comm] using hscale.le

/-- A polynomial in the norm, `x ↦ q (‖x‖)`, is `Cⁿ` on a real inner product space when the
coefficients of `q` of odd degree at most `n` vanish: the even powers `‖x‖ ^ (2 * i)` are
polynomials in `‖x‖ ^ 2`, and an odd power `‖x‖ ^ j` with `n < j` is `Cⁿ`. -/
theorem _root_.Polynomial.contDiff_eval_norm {n : ℕ} {q : Polynomial ℝ}
    (hq : ∀ j ≤ n, Odd j → q.coeff j = 0) : ContDiff ℝ n fun x : E ↦ q.eval ‖x‖ := by
  simp_rw [Polynomial.eval_eq_sum_range]
  refine ContDiff.sum fun j _ ↦ ?_
  rcases Nat.even_or_odd j with ⟨i, rfl⟩ | hj
  · simp_rw [← two_mul, pow_mul]
    exact contDiff_const.mul ((contDiff_norm_sq ℝ).pow i)
  rcases le_or_gt j n with hjn | hjn
  · simp only [hq j hjn hj, zero_mul]
    exact contDiff_const
  · refine contDiff_const.mul ?_
    simpa only [Real.rpow_natCast] using
      contDiff_norm_rpow_of_lt (E := E) (k := n) (p := j) (by exact_mod_cast hjn)

/-- Away from the origin, the derivative of `x ↦ ‖x‖ ^ p` is
`p ‖x‖ ^ (p - 2) ⟨x, ·⟩`.  Unlike Mathlib's `hasFDerivAt_norm_rpow`, this local form
allows every real exponent. -/
theorem hasFDerivAt_norm_rpow_of_ne (p : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ p) ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x) x := by
  apply HasStrictFDerivAt.hasFDerivAt
  convert (hasStrictFDerivAt_norm_sq x).rpow_const (p := p / 2) (by simp [hx]) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

/-- The Fréchet derivative of an arbitrary real power of the norm. At the origin both sides are
`0`: the function is even, and `fderiv` is `0` where it is not differentiable. Unlike Mathlib's
`_root_.fderiv_norm_rpow`, this allows every real exponent. -/
protected theorem fderiv_norm_rpow (p : ℝ) (x : E) :
    fderiv ℝ (fun y : E ↦ ‖y‖ ^ p) x = (p * ‖x‖ ^ (p - 2)) • innerSL ℝ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [Function.Even.fderiv_zero fun y ↦ by simp only [norm_neg], map_zero, smul_zero]
  · exact (hasFDerivAt_norm_rpow_of_ne p hx).fderiv

/-- The gradient of `x ↦ ‖x‖ ^ p` is `p ‖x‖ ^ (p - 2) x`. At the origin both sides are `0`. -/
theorem gradient_norm_rpow [CompleteSpace E] (p : ℝ) (x : E) :
    ∇ (fun y : E ↦ ‖y‖ ^ p) x = (p * ‖x‖ ^ (p - 2)) • x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, TauCeti.fderiv_norm_rpow, smul_apply, innerSL_apply_apply,
    real_inner_smul_left, smul_eq_mul]

/-- The derivative of `x ↦ ‖x‖ ^ p` has norm `|p| ‖x‖ ^ (p - 1)`, except at the origin for
`p = 1`, where the left side is `0` and the right side is `1`. -/
theorem norm_fderiv_norm_rpow (p : ℝ) {x : E} (h : x ≠ 0 ∨ p ≠ 1) :
    ‖fderiv ℝ (fun y : E ↦ ‖y‖ ^ p) x‖ = |p| * ‖x‖ ^ (p - 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hp : p ≠ 1 := h.resolve_left (not_not_intro rfl)
    simp [TauCeti.fderiv_norm_rpow, Real.zero_rpow (sub_ne_zero.2 hp)]
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hp : p - 2 + 1 = p - 1 := by ring
  rw [TauCeti.fderiv_norm_rpow, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hx'.le _), mul_assoc, ← Real.rpow_add_one hx'.ne', hp]

/-- The derivative of `x ↦ ‖x‖ ^ p` is `O(‖x‖ ^ (p - 1))` as `‖x‖ → ∞`. -/
theorem isBigO_fderiv_norm_rpow_cobounded (p : ℝ) :
    (fun x : E ↦ fderiv ℝ (fun y : E ↦ ‖y‖ ^ p) x) =O[Bornology.cobounded E]
      fun x ↦ ‖x‖ ^ (p - 1) := by
  refine Asymptotics.IsBigO.of_bound |p| ?_
  filter_upwards [eventually_cobounded_le_norm 1] with x hx
  rw [norm_fderiv_norm_rpow _ (.inl (norm_pos_iff.1 (zero_lt_one.trans_le hx))),
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- The norm of `p ‖x‖ ^ (p - 2) ⟨x, ·⟩`, the value of `fderiv` for `x ↦ ‖x‖ ^ p`, is at most
`|p| ‖x‖ ^ (p - 1)`, with equality unless `x = 0` and `p = 1` (`norm_fderiv_norm_rpow`). -/
theorem norm_rpow_smul_innerSL_le (p : ℝ) (x : E) :
    ‖(p * ‖x‖ ^ (p - 2)) • innerSL ℝ x‖ ≤ |p| * ‖x‖ ^ (p - 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [map_zero, smul_zero, norm_zero]
    positivity
  · rw [← TauCeti.fderiv_norm_rpow p x, norm_fderiv_norm_rpow p (.inl hx)]

/-- Away from the origin, the derivative of the radial field `x ↦ ‖x‖ ^ p • x` is
`v ↦ ‖x‖ ^ p v + p ‖x‖ ^ (p - 2) ⟪x, v⟫ x`. -/
theorem hasFDerivAt_norm_rpow_smul_self_of_ne (p : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ p • y)
      (‖x‖ ^ p • ContinuousLinearMap.id ℝ E +
        ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x).smulRight x) x :=
  (hasFDerivAt_norm_rpow_of_ne p hx).smul (hasFDerivAt_id x)

/-- Away from the origin, the Fréchet derivative of the radial field `x ↦ ‖x‖ ^ p • x` is
`‖x‖ ^ p id + p ‖x‖ ^ (p - 2) ⟪x, ·⟫ x`. -/
theorem fderiv_norm_rpow_smul_self_of_ne (p : ℝ) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (fun y : E ↦ ‖y‖ ^ p • y) x =
      ‖x‖ ^ p • ContinuousLinearMap.id ℝ E + ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x).smulRight x :=
  (hasFDerivAt_norm_rpow_smul_self_of_ne p hx).fderiv

/-- Away from the origin, the derivative of the unit radial field `x ↦ x / ‖x‖` is
`v ↦ v / ‖x‖ - (⟪x, v⟫ / ‖x‖³) x`. This is the case `p = -1` of
`hasFDerivAt_norm_rpow_smul_self_of_ne`, with integer powers of the norm. -/
theorem hasFDerivAt_inv_norm_smul_self_of_ne {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖⁻¹ • y)
      (‖x‖⁻¹ • ContinuousLinearMap.id ℝ E - (‖x‖ ^ 3)⁻¹ • (innerSL ℝ x).smulRight x) x := by
  have h := hasFDerivAt_norm_rpow_smul_self_of_ne (-1) hx
  have h3 : ‖x‖ ^ (-1 - 2 : ℝ) = (‖x‖ ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (norm_nonneg _)]
    norm_num
  simp only [Real.rpow_neg_one, h3] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [sub_eq_add_neg, smul_smul]

/-- For `p > -1` the radial field `x ↦ ‖x‖ ^ p • x` is continuous, also at the origin, where it
vanishes. -/
theorem continuous_norm_rpow_smul_self {p : ℝ} (hp : -1 < p) :
    Continuous (fun x : E ↦ ‖x‖ ^ p • x) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hle : ∀ y : E, ‖‖y‖ ^ p • y‖ ≤ ‖y‖ ^ (p + 1) := fun y ↦ by
      rcases eq_or_ne y 0 with rfl | hy
      · simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
      · rw [norm_smul, Real.norm_of_nonneg (by positivity),
          Real.rpow_add_one (norm_ne_zero_iff.2 hy)]
    rw [ContinuousAt, smul_zero]
    refine squeeze_zero_norm hle ?_
    simpa [Real.zero_rpow (by linarith : p + 1 ≠ 0)] using
      ((continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p + 1)).tendsto (0 : E))
  · exact (hasFDerivAt_norm_rpow_smul_self_of_ne p hx).continuousAt

/-- The classical derivative `‖x‖ ^ p id + p ‖x‖ ^ (p - 2) ⟪x, ·⟫ x` of the radial field
`x ↦ ‖x‖ ^ p • x` away from the origin has norm at most `(1 + |p|) ‖x‖ ^ p`. -/
theorem norm_rpow_smul_id_add_smulRight_le (p : ℝ) (x : E) :
    ‖‖x‖ ^ p • ContinuousLinearMap.id ℝ E + ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x).smulRight x‖ ≤
      (1 + |p|) * ‖x‖ ^ p := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [norm_zero, map_zero, smul_zero]
    rcases eq_or_ne p 0 with rfl | hp
    · simpa using ContinuousLinearMap.norm_id_le
    · simp [Real.zero_rpow hp]
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  calc _ ≤ ‖x‖ ^ p * 1 + |p| * ‖x‖ ^ (p - 1) * ‖x‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          gcongr
          exact ContinuousLinearMap.norm_id_le
        · rw [ContinuousLinearMap.norm_smulRight_apply]
          gcongr
          exact norm_rpow_smul_innerSL_le p x
    _ = (1 + |p|) * ‖x‖ ^ p := by
        rw [mul_assoc, ← Real.rpow_add_one hx'.ne', sub_add_cancel]
        ring

/-- **Smoothness of the radial field `x ↦ ‖x‖ ^ p • x`** for `p ≤ 0`: if `2 ‖a - b‖ ≤ ‖b‖`, then

`‖‖a‖ ^ p • a - ‖b‖ ^ p • b‖ ≤ (1 + |p|) 2 ^ (-p) ‖a - b‖ ‖b‖ ^ p`.

For `p = -dim E` the field is a multiple of the gradient of the Newtonian kernel, and this is its
smoothness estimate as a singular kernel homogeneous of degree `1 - dim E`. -/
theorem norm_norm_rpow_smul_sub_le {p : ℝ} (hp : p ≤ 0) {a b : E} (hab : 2 * ‖a - b‖ ≤ ‖b‖) :
    ‖‖a‖ ^ p • a - ‖b‖ ^ p • b‖ ≤ (1 + |p|) * 2 ^ (-p) * ‖a - b‖ * ‖b‖ ^ p := by
  rcases eq_or_ne b 0 with rfl | hb
  · obtain rfl : a = 0 := by simpa using (le_div_iff₀' two_pos).2 hab
    simp
  have hbN : 0 < ‖b‖ := norm_pos_iff.mpr hb
  -- Every point of the segment from `b` to `a` has norm at least `‖b‖ / 2`.
  have hseg (z : E) (hz : z ∈ segment ℝ b a) : ‖b‖ / 2 ≤ ‖z‖ := by
    rw [segment_eq_image'] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have htd : ‖t • (a - b)‖ ≤ ‖a - b‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    linarith [norm_sub_le_norm_add b (t • (a - b))]
  have hne (z : E) (hz : z ∈ segment ℝ b a) : z ≠ 0 :=
    norm_pos_iff.mp ((half_pos hbN).trans_le (hseg z hz))
  have hbound (z : E) (hz : z ∈ segment ℝ b a) :
      ‖‖z‖ ^ p • ContinuousLinearMap.id ℝ E + ((p * ‖z‖ ^ (p - 2)) • innerSL ℝ z).smulRight z‖ ≤
        (1 + |p|) * 2 ^ (-p) * ‖b‖ ^ p := by
    refine (norm_rpow_smul_id_add_smulRight_le p z).trans ?_
    rw [mul_assoc]
    gcongr
    calc ‖z‖ ^ p ≤ (‖b‖ / 2) ^ p := Real.rpow_le_rpow_of_nonpos (by positivity) (hseg z hz) hp
      _ = 2 ^ (-p) * ‖b‖ ^ p := by
          rw [Real.div_rpow hbN.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
            mul_comm]
  have h := (convex_segment b a).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hasFDerivAt_norm_rpow_smul_self_of_ne p (hne z hz)).hasFDerivWithinAt) hbound
    (left_mem_segment ℝ b a) (right_mem_segment ℝ b a)
  linarith

/-- `‖(‖a‖² v - r ⟪a, v⟫ a) - (‖b‖² v - r ⟪b, v⟫ b)‖ ≤ (1 + r) ‖a - b‖ (‖a‖ + ‖b‖) ‖v‖` for
`r ≥ 0`. -/
theorem norm_sq_smul_sub_smul_inner_smul_sub_le {r : ℝ} (hr : 0 ≤ r) (a b v : E) :
    ‖(‖a‖ ^ 2 • v - r • (⟪a, v⟫_ℝ • a)) - (‖b‖ ^ 2 • v - r • (⟪b, v⟫_ℝ • b))‖ ≤
      (1 + r) * (‖a - b‖ * (‖a‖ + ‖b‖)) * ‖v‖ := by
  have h1 : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖), mul_comm]
    gcongr
    exact abs_norm_sub_norm_le a b
  have h2 : ‖⟪a, v⟫_ℝ • a - ⟪b, v⟫_ℝ • b‖ ≤ ‖a - b‖ * (‖a‖ + ‖b‖) * ‖v‖ := by
    have : ⟪a, v⟫_ℝ • a - ⟪b, v⟫_ℝ • b = ⟪a - b, v⟫_ℝ • a + ⟪b, v⟫_ℝ • (a - b) := by
      rw [inner_sub_left, sub_smul, smul_sub]
      abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h₁ := abs_real_inner_le_norm (a - b) v
    have h₂ := abs_real_inner_le_norm b v
    calc |⟪a - b, v⟫_ℝ| * ‖a‖ + |⟪b, v⟫_ℝ| * ‖a - b‖
        ≤ ‖a - b‖ * ‖v‖ * ‖a‖ + ‖b‖ * ‖v‖ * ‖a - b‖ := by gcongr
      _ = ‖a - b‖ * (‖a‖ + ‖b‖) * ‖v‖ := by ring
  calc _ = ‖(‖a‖ ^ 2 - ‖b‖ ^ 2) • v - r • (⟪a, v⟫_ℝ • a - ⟪b, v⟫_ℝ • b)‖ := by
        rw [sub_smul, smul_sub]
        congr 1
        abel
    _ ≤ |‖a‖ ^ 2 - ‖b‖ ^ 2| * ‖v‖ + r * (‖a - b‖ * (‖a‖ + ‖b‖) * ‖v‖) := by
        refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs]) ?_)
        rw [norm_smul, Real.norm_of_nonneg hr]
        gcongr
    _ ≤ ‖a - b‖ * (‖a‖ + ‖b‖) * ‖v‖ + r * (‖a - b‖ * (‖a‖ + ‖b‖) * ‖v‖) := by
        gcongr
    _ = (1 + r) * (‖a - b‖ * (‖a‖ + ‖b‖)) * ‖v‖ := by ring

/-- For the radial field `w(z) = ‖z‖ ^ (-s / 2 - 1) • z` with `s ≥ 0` and `2 ‖a - b‖ ≤ ‖b‖`,
`‖w(a) - w(b)‖ (‖w(a)‖ + ‖w(b)‖) ≤ (4 + s) 2 ^ (s + 1) ‖a - b‖ ‖b‖ ^ (-s - 1)`. This combines the
smoothness estimate `norm_norm_rpow_smul_sub_le` of `w` with its size `‖w(z)‖ = ‖z‖ ^ (-s / 2)` for
`z ≠ 0`. -/
theorem norm_rpow_smul_sub_mul_add_le {s : ℝ} (hs : 0 ≤ s) {a b : E}
    (hab : 2 * ‖a - b‖ ≤ ‖b‖) :
    ‖‖a‖ ^ (-s / 2 - 1) • a - ‖b‖ ^ (-s / 2 - 1) • b‖ *
        (‖‖a‖ ^ (-s / 2 - 1) • a‖ + ‖‖b‖ ^ (-s / 2 - 1) • b‖) ≤
      (4 + s) * 2 ^ (s + 1) * ‖a - b‖ * ‖b‖ ^ (-s - 1) := by
  rcases eq_or_ne b 0 with rfl | hb
  · obtain rfl : a = 0 := by simpa using (le_div_iff₀' two_pos).2 hab
    simp
  have hbN : 0 < ‖b‖ := norm_pos_iff.2 hb
  have haN : ‖b‖ / 2 ≤ ‖a‖ := by linarith [norm_sub_norm_le b a, norm_sub_rev a b]
  have ha : a ≠ 0 := norm_pos_iff.1 ((half_pos hbN).trans_le haN)
  set q : ℝ := -s / 2 - 1
  have hq0 : q ≤ 0 := by simp only [q]; linarith
  have hw (z : E) (hz : z ≠ 0) : ‖‖z‖ ^ q • z‖ = ‖z‖ ^ (-s / 2) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      ← Real.rpow_add_one (norm_ne_zero_iff.2 hz)]
    congr 1
    simp only [q]
    ring
  set P : ℝ := 2 ^ (s / 2) with hPdef
  have hP : 1 ≤ P := Real.one_le_rpow one_le_two (by positivity)
  have hwa : ‖‖a‖ ^ q • a‖ ≤ P * ‖b‖ ^ (-s / 2) := by
    rw [hw a ha]
    calc ‖a‖ ^ (-s / 2) ≤ (‖b‖ / 2) ^ (-s / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) haN (by linarith)
      _ = P * ‖b‖ ^ (-s / 2) := by
          rw [Real.div_rpow_eq_rpow_neg_mul_rpow hbN.le two_pos, neg_div, neg_neg]
  have hwab : ‖‖a‖ ^ q • a - ‖b‖ ^ q • b‖ ≤ (2 + s / 2) * (2 * P) * ‖a - b‖ * ‖b‖ ^ q := by
    have h := norm_norm_rpow_smul_sub_le hq0 hab
    have hq : 1 + |q| = 2 + s / 2 := by
      rw [abs_of_nonpos hq0]
      simp only [q]
      ring
    have hnegq : -q = 1 + s / 2 := by
      simp only [q]
      ring
    have h2q : (2 : ℝ) ^ (-q) = 2 * P := by
      rw [hnegq, Real.rpow_add two_pos, Real.rpow_one]
    rwa [hq, h2q] at h
  have hsum : ‖‖a‖ ^ q • a‖ + ‖‖b‖ ^ q • b‖ ≤ 2 * P * ‖b‖ ^ (-s / 2) := by
    have hB : 0 ≤ ‖b‖ ^ (-s / 2) := by positivity
    rw [hw b hb]
    nlinarith
  have hpow : ‖b‖ ^ q * ‖b‖ ^ (-s / 2) = ‖b‖ ^ (-s - 1) := by
    rw [← Real.rpow_add hbN]
    congr 1
    simp only [q]
    ring
  have hP2 : (2 : ℝ) ^ (s + 1) = 2 * P ^ 2 := by
    rw [hPdef, sq, ← Real.rpow_add two_pos, add_halves, Real.rpow_add_one two_ne_zero, mul_comm]
  calc _ ≤ (2 + s / 2) * (2 * P) * ‖a - b‖ * ‖b‖ ^ q * (2 * P * ‖b‖ ^ (-s / 2)) := by gcongr
    _ = (4 + s) * (2 * P ^ 2) * ‖a - b‖ * (‖b‖ ^ q * ‖b‖ ^ (-s / 2)) := by ring
    _ = _ := by rw [hpow, hP2]

/-- Writing `w = ‖z‖ ^ (-s / 2 - 1) • z`, the derivative of the radial field `x ↦ ‖x‖ ^ (-s) • x`
at `z ≠ 0` is `v ↦ ‖w‖² v - s ⟪w, v⟫ w`. -/
private theorem fderiv_norm_rpow_neg_smul_self_apply_eq_norm_sq_smul_sub (s : ℝ) {z : E}
    (hz : z ≠ 0) (v : E) :
    fderiv ℝ (fun x : E ↦ ‖x‖ ^ (-s) • x) z v =
      ‖‖z‖ ^ (-s / 2 - 1) • z‖ ^ 2 • v -
        s • (⟪‖z‖ ^ (-s / 2 - 1) • z, v⟫_ℝ • ‖z‖ ^ (-s / 2 - 1) • z) := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  set q : ℝ := -s / 2 - 1
  have h1 : ‖‖z‖ ^ q • z‖ ^ 2 = ‖z‖ ^ (-s) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← Real.rpow_add_one hz'.ne',
      ← Real.rpow_natCast, ← Real.rpow_mul hz'.le]
    congr 1
    simp only [q]
    push_cast
    ring
  have h2 : ‖z‖ ^ q * ‖z‖ ^ q = ‖z‖ ^ (-s - 2) := by
    rw [← Real.rpow_add hz']
    congr 1
    simp only [q]
    ring
  have hD : fderiv ℝ (fun x : E ↦ ‖x‖ ^ (-s) • x) z v =
      ‖z‖ ^ (-s) • v - (s * ‖z‖ ^ (-s - 2) * ⟪z, v⟫_ℝ) • z := by
    rw [fderiv_norm_rpow_smul_self_of_ne _ hz]
    simp [sub_eq_add_neg, neg_smul, mul_assoc]
  rw [hD, h1, real_inner_smul_left, smul_smul, smul_smul]
  congr 2
  rw [← h2]
  ring

/-- **Smoothness of the derivative of the radial field `x ↦ ‖x‖ ^ (-s) • x`** for `s ≥ 0`: if
`2 ‖a - b‖ ≤ ‖b‖`, then the derivatives `D` at `a` and `b` satisfy

`‖D(a) - D(b)‖ ≤ (1 + s) (4 + s) 2 ^ (s + 1) ‖a - b‖ ‖b‖ ^ (-s - 1)`.

For `s = dim E` the field is a multiple of the divergence kernel, and this is the smoothness
estimate of its derivative, homogeneous of degree `-dim E`. -/
theorem norm_fderiv_norm_rpow_neg_smul_self_sub_le {s : ℝ} (hs : 0 ≤ s) {a b : E}
    (hab : 2 * ‖a - b‖ ≤ ‖b‖) :
    ‖fderiv ℝ (fun x : E ↦ ‖x‖ ^ (-s) • x) a - fderiv ℝ (fun x : E ↦ ‖x‖ ^ (-s) • x) b‖ ≤
      (1 + s) * ((4 + s) * 2 ^ (s + 1)) * ‖a - b‖ * ‖b‖ ^ (-s - 1) := by
  rcases eq_or_ne b 0 with rfl | hb
  · obtain rfl : a = 0 := by simpa using (le_div_iff₀' two_pos).2 hab
    simp
  have hbN : 0 < ‖b‖ := norm_pos_iff.2 hb
  have ha : a ≠ 0 := norm_pos_iff.1 <| (half_pos hbN).trans_le <| by
    linarith [norm_sub_norm_le b a, norm_sub_rev a b]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [sub_apply, fderiv_norm_rpow_neg_smul_self_apply_eq_norm_sq_smul_sub s ha,
    fderiv_norm_rpow_neg_smul_self_apply_eq_norm_sq_smul_sub s hb]
  calc _ ≤ (1 + s) * (‖‖a‖ ^ (-s / 2 - 1) • a - ‖b‖ ^ (-s / 2 - 1) • b‖ *
        (‖‖a‖ ^ (-s / 2 - 1) • a‖ + ‖‖b‖ ^ (-s / 2 - 1) • b‖)) * ‖v‖ :=
        norm_sq_smul_sub_smul_inner_smul_sub_le hs _ _ v
    _ ≤ (1 + s) * ((4 + s) * 2 ^ (s + 1) * ‖a - b‖ * ‖b‖ ^ (-s - 1)) * ‖v‖ := by
        gcongr (1 + s) * ?_ * _
        exact norm_rpow_smul_sub_mul_add_le hs hab
    _ = _ := by ring

/-- For `r ≥ 0` the map `y ↦ ‖y‖ ^ r • y` is differentiable everywhere, including at the origin,
with derivative `‖y‖ ^ r • id + (r ‖y‖ ^ (r - 2) ⟨y, ·⟩) y`. At the origin the formula gives `0`
for `r > 0` and the identity for `r = 0`. For `r = q - 2` this is the map `y ↦ ‖y‖ ^ (q - 2) • y`
with `⟨y, ‖y‖ ^ (q - 2) • y⟩ = ‖y‖ ^ q`, used to test the derivative of a function against itself
in `L^q` estimates. -/
theorem hasFDerivAt_norm_rpow_smul_self {r : ℝ} (hr : 0 ≤ r) (y : E) :
    HasFDerivAt (fun z : E ↦ ‖z‖ ^ r • z)
      (‖y‖ ^ r • ContinuousLinearMap.id ℝ E + ((r * ‖y‖ ^ (r - 2)) • innerSL ℝ y).smulRight y)
      y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rcases hr.eq_or_lt with rfl | hr
    · simp only [Real.rpow_zero, one_smul, norm_zero, zero_mul, zero_smul,
        ContinuousLinearMap.smulRight_zero, add_zero]
      exact hasFDerivAt_id (0 : E)
    · simp only [norm_zero, Real.zero_rpow hr.ne', zero_smul, map_zero, smul_zero,
        ContinuousLinearMap.smulRight_zero, add_zero]
      refine HasFDerivAt.of_isLittleO ?_
      have h1 : (fun z : E ↦ ‖z‖ ^ r) =o[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
        refine (Asymptotics.isLittleO_one_iff ℝ).2 ?_
        simpa [Real.zero_rpow hr.ne'] using
          ((continuous_norm (E := E)).rpow_const (fun _ ↦ Or.inr hr.le)).tendsto 0
      simpa using h1.smul_isBigO (Asymptotics.isBigO_refl (fun z : E ↦ z) (𝓝 0))
  · exact hasFDerivAt_norm_rpow_smul_self_of_ne r hy

/-- For `r ≥ 0` the derivative of the radial field `x ↦ ‖x‖ ^ r • x` is bounded by
`(1 + r) ‖x‖ ^ r`, including at the origin. -/
theorem norm_fderiv_norm_rpow_smul_self_le {r : ℝ} (hr : 0 ≤ r) (x : E) :
    ‖fderiv ℝ (fun y : E ↦ ‖y‖ ^ r • y) x‖ ≤ (1 + r) * ‖x‖ ^ r := by
  rw [(hasFDerivAt_norm_rpow_smul_self hr x).fderiv]
  simpa only [abs_of_nonneg hr] using norm_rpow_smul_id_add_smulRight_le r x

/-- For `r ≥ 0` the radial field `x ↦ ‖x‖ ^ r • x` satisfies a difference bound with the
maximum of the two input norms. -/
theorem norm_norm_rpow_smul_self_sub_le {r : ℝ} (hr : 0 ≤ r) (a b : E) :
    ‖‖a‖ ^ r • a - ‖b‖ ^ r • b‖ ≤ (1 + r) * max ‖a‖ ‖b‖ ^ r * ‖a - b‖ := by
  have hbound (x : E) (hx : x ∈ Metric.closedBall (0 : E) (max ‖a‖ ‖b‖)) :
      ‖fderiv ℝ (fun y : E ↦ ‖y‖ ^ r • y) x‖ ≤ (1 + r) * max ‖a‖ ‖b‖ ^ r := by
    refine (norm_fderiv_norm_rpow_smul_self_le hr x).trans ?_
    gcongr
    simpa using hx
  exact (convex_closedBall (0 : E) (max ‖a‖ ‖b‖)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (hasFDerivAt_norm_rpow_smul_self hr x).differentiableAt)
    hbound (by simp) (by simp)

/-- For `r ≥ 0` the radial field `x ↦ ‖x‖ ^ r • x` is continuously differentiable everywhere,
including at the origin. -/
theorem contDiff_norm_rpow_smul_self {r : ℝ} (hr : 0 ≤ r) :
    ContDiff ℝ 1 (fun x : E ↦ ‖x‖ ^ r • x) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [Real.rpow_zero, one_smul]
    exact contDiff_id
  refine contDiff_one_iff_fderiv.2
    ⟨fun x ↦ (hasFDerivAt_norm_rpow_smul_self hr.le x).differentiableAt,
      continuous_iff_continuousAt.2 fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · have hzero : fderiv ℝ (fun y : E ↦ ‖y‖ ^ r • y) 0 = 0 := by
      rw [(hasFDerivAt_norm_rpow_smul_self hr.le 0).fderiv]
      simp [Real.zero_rpow hr.ne']
    rw [ContinuousAt, hzero]
    refine squeeze_zero_norm (norm_fderiv_norm_rpow_smul_self_le hr.le) ?_
    simpa [Real.zero_rpow hr.ne'] using
      ((continuous_norm.rpow_const (fun _ ↦ Or.inr hr.le)).const_mul (1 + r)).tendsto (0 : E)
  · exact ((contDiffAt_norm_rpow_of_ne (n := 2) r hx).smul contDiffAt_id).continuousAt_fderiv
      (by norm_num)

/-- Away from the origin, the derivative of `x ↦ log ‖x‖` is `‖x‖⁻² ⟨x, ·⟩`. -/
theorem hasFDerivAt_log_norm_of_ne {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ Real.log ‖y‖) ((‖x‖ ^ 2)⁻¹ • innerSL ℝ x) x := by
  have h := ((Real.hasDerivAt_log (pow_pos (norm_pos_iff.2 hx) 2).ne').div_const 2
    ).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  convert h using 1
  · funext y
    simp only [Function.comp_apply, Real.log_pow]
    ring
  · ext v
    simp only [smul_apply, coe_innerSL_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring

/-- The function `x ↦ log ‖x - a‖` is smooth away from `a`. -/
theorem contDiffAt_log_norm_sub {n : WithTop ℕ∞} {a x : E} (hx : x ≠ a) :
    ContDiffAt ℝ n (fun y : E ↦ Real.log ‖y - a‖) x :=
  (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))).comp x
    ((contDiffAt_norm ℝ (sub_ne_zero.2 hx)).comp x (contDiffAt_id.sub contDiffAt_const))

/-- The Fréchet derivative of `x ↦ log ‖x‖` is `‖x‖⁻² ⟨x, ·⟩`. At the origin both sides are `0`: the
function is even, and not differentiable there unless `E` is trivial. -/
theorem fderiv_log_norm (x : E) :
    fderiv ℝ (fun y : E ↦ Real.log ‖y‖) x = (‖x‖ ^ 2)⁻¹ • innerSL ℝ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [Function.Even.fderiv_zero fun y ↦ by simp only [norm_neg], map_zero, smul_zero]
  · exact (hasFDerivAt_log_norm_of_ne hx).fderiv

/-- The derivative of `x ↦ log ‖x‖` has norm `‖x‖⁻¹`. At the origin both sides are `0`. -/
theorem norm_fderiv_log_norm (x : E) :
    ‖fderiv ℝ (fun y : E ↦ Real.log ‖y‖) x‖ = ‖x‖⁻¹ := by
  rw [fderiv_log_norm, norm_inv_smul_of_nonneg (sq_nonneg ‖x‖), innerSL_apply_norm, sq,
    div_self_mul_self']

/-- The norm of the gradient of the radial function `w(log ‖z‖) - log ‖z‖` at a point `y` where
`w` is differentiable at `s = log ‖y‖` is `|w'(s) - 1| / ‖y‖`. At the origin both sides are `0`. -/
theorem norm_gradient_comp_log_norm_sub_log_norm [CompleteSpace E] {w : ℝ → ℝ} {y : E}
    (hw : DifferentiableAt ℝ w (Real.log ‖y‖)) :
    ‖∇ (fun z : E ↦ w (Real.log ‖z‖) - Real.log ‖z‖) y‖ = |deriv w (Real.log ‖y‖) - 1| * ‖y‖⁻¹ := by
  rw [norm_gradient_eq_norm_fderiv]
  rcases eq_or_ne y 0 with rfl | hy
  · rw [Function.Even.fderiv_zero fun z ↦ by simp only [norm_neg]]
    simp
  have hd : HasFDerivAt ((fun s ↦ w s - s) ∘ fun z : E ↦ Real.log ‖z‖)
      ((deriv w (Real.log ‖y‖) - 1) • fderiv ℝ (fun z : E ↦ Real.log ‖z‖) y) y :=
    (hw.hasDerivAt.sub (hasDerivAt_id _)).comp_hasFDerivAt y
      (hasFDerivAt_log_norm_of_ne hy).differentiableAt.hasFDerivAt
  -- The function is the composition `ψ ∘ log ‖·‖` with `ψ s = w s - s`, the form matched by the
  -- chain rule.
  rw [show (fun z : E ↦ w (Real.log ‖z‖) - Real.log ‖z‖) =
      (fun s ↦ w s - s) ∘ fun z : E ↦ Real.log ‖z‖ from rfl,
    hd.fderiv, norm_smul, norm_fderiv_log_norm, Real.norm_eq_abs]

/-- For a smooth `w` and every `c`, there is a smooth function on `E` equal to the radial function
`w(log ‖z‖) - log ‖z‖` where `‖z‖ > e^c`. The radial function itself may be singular at the origin;
it is cut off below `log ‖z‖ = c - 1`. -/
theorem exists_contDiff_eq_comp_log_norm_sub_log_norm {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (c : ℝ) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧
      ∀ z : E, Real.exp c < ‖z‖ → φ z = w (Real.log ‖z‖) - Real.log ‖z‖ := by
  classical
  set ψ : ℝ → ℝ := fun s ↦ Real.smoothTransition (s - c + 1) * (w s - s)
  have hψ : ContDiff ℝ ∞ ψ := (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).add contDiff_const)).mul (hw.sub contDiff_id)
  refine ⟨fun z ↦ if z = 0 then 0 else ψ (Real.log ‖z‖), ?_, fun z hz ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    rcases eq_or_ne z 0 with rfl | hz
    · -- Near the origin `log ‖x‖ < c - 1`, where the cutoff vanishes.
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E) (Real.exp_pos (c - 1))] with x hx
      rcases eq_or_ne x 0 with rfl | hx₀
      · simp
      have hlog : Real.log ‖x‖ ≤ c - 1 :=
        ((Real.log_lt_iff_lt_exp (norm_pos_iff.2 hx₀)).2 (mem_ball_zero_iff.1 hx)).le
      simp [hx₀, ψ, Real.smoothTransition.zero_of_nonpos (by linarith : Real.log ‖x‖ - c + 1 ≤ 0)]
    · refine (hψ.contDiffAt.comp z ((Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hz)).comp z
        (contDiffAt_norm ℝ hz))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with x hx
      simp [hx]
  · have hz₀ : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz)
    have hlog : c < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hz₀)).2 hz
    simp [hz₀, ψ, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ Real.log ‖z‖ - c + 1)]

/-- A function `φ` that is `Cⁿ` at `y ≠ 0` and agrees near `y` with `z ↦ w (log ‖z‖) - log ‖z‖`
forces `w` to be `Cⁿ` at `log ‖y‖`: along the ray `s ↦ e^s y / ‖y‖`, `w` agrees near `log ‖y‖`
with the `Cⁿ` function `φ + id`. -/
theorem contDiffAt_of_eventuallyEq_comp_log_norm_sub_log_norm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : WithTop ℕ∞} {φ : F → ℝ} {w : ℝ → ℝ} {y : F}
    (hφ : ContDiffAt ℝ n φ y) (hy : y ≠ 0)
    (heq : φ =ᶠ[𝓝 y] fun z ↦ w (Real.log ‖z‖) - Real.log ‖z‖) :
    ContDiffAt ℝ n w (Real.log ‖y‖) := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  let γ : ℝ → F := fun s ↦ Real.exp s • (‖y‖⁻¹ • y)
  have hγ : ContDiff ℝ n γ := Real.contDiff_exp.smul contDiff_const
  have hγ0 : γ (Real.log ‖y‖) = y := by
    simp [γ, Real.exp_log hy', smul_smul, hy'.ne']
  have hnorm (t : ℝ) : ‖γ t‖ = Real.exp t := by
    simp [γ, norm_smul, abs_of_pos (Real.exp_pos t), hy'.ne']
  have ht : Tendsto γ (𝓝 (Real.log ‖y‖)) (𝓝 y) := by
    simpa only [ContinuousAt, hγ0] using hγ.continuous.continuousAt (x := Real.log ‖y‖)
  have hev : ∀ᶠ t in 𝓝 (Real.log ‖y‖),
      φ (γ t) = w (Real.log ‖γ t‖) - Real.log ‖γ t‖ := ht.eventually heq
  have hφ' : ContDiffAt ℝ n φ (γ (Real.log ‖y‖)) := by rwa [hγ0]
  refine ((hφ'.comp (Real.log ‖y‖) hγ.contDiffAt).add
    contDiff_id.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hev] with t ht'
  rw [hnorm, Real.log_exp] at ht'
  simp only [Function.comp_apply, id_eq]
  linarith

/-- Away from the origin, the derivative of the norm is `‖x‖⁻¹ ⟨x, ·⟩`. -/
theorem hasFDerivAt_norm_of_ne {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  simpa using (hasFDerivAt_id x).norm hx

omit [InnerProductSpace ℝ E] in
/-- A function `ψ` on the line vanishing near `0` gives a radial function `x ↦ ψ ‖x‖` vanishing
near the origin. -/
private theorem comp_norm_eventuallyEq_zero {F : Type*} [Zero F] {ψ : ℝ → F}
    (hψ0 : 0 ∉ tsupport ψ) :
    (fun y : E ↦ ψ ‖y‖) =ᶠ[𝓝 0] fun _ ↦ 0 :=
  (continuous_norm.tendsto' (0 : E) 0 norm_zero).eventually
    (notMem_tsupport_iff_eventuallyEq.mp hψ0)

/-- **The gradient of a radial function.** If `ψ` vanishes near `0` and is differentiable at
`‖x‖`, the radial function `y ↦ ψ ‖y‖` has derivative `(ψ' (‖x‖) / ‖x‖) ⟪x, ·⟫` at `x`, also
when `x` is the origin. -/
theorem _root_.DifferentiableAt.hasFDerivAt_comp_norm {ψ : ℝ → ℝ} {x : E}
    (hψ : DifferentiableAt ℝ ψ ‖x‖) (hψ0 : 0 ∉ tsupport ψ) :
    HasFDerivAt (fun y : E ↦ ψ ‖y‖) ((deriv ψ ‖x‖ / ‖x‖) • innerSL ℝ x) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (hasFDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq
      (comp_norm_eventuallyEq_zero hψ0)
  · have h := hψ.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_norm_of_ne hx)
    rwa [div_eq_mul_inv, mul_smul]

/-- Away from the origin, the radial function `y ↦ ψ ‖y‖` is differentiable at `x` if and only if
`ψ` is differentiable at `‖x‖`: conversely to the chain rule, `ψ t = ψ ‖t u‖` for `t > 0` and the
unit vector `u = x / ‖x‖`. -/
theorem differentiableAt_comp_norm_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : ℝ → F} {x : E} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y : E ↦ ψ ‖y‖) x ↔ DifferentiableAt ℝ ψ ‖x‖ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp x (hasFDerivAt_norm_of_ne hx).differentiableAt⟩
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hu : ‖x‖ • (‖x‖⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hx', one_smul]
  refine DifferentiableAt.congr_of_eventuallyEq
    ((hu.symm ▸ h).comp ‖x‖ (differentiableAt_id.smul_const (‖x‖⁻¹ • x))) ?_
  filter_upwards [lt_mem_nhds (norm_pos_iff.2 hx)] with t ht
  rw [Function.comp_apply, id, norm_smul, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ hx', mul_one, Real.norm_of_nonneg ht.le]

/-- The radial function `x ↦ ψ ‖x‖` of a `Cⁿ` function `ψ` on the line vanishing near `0` is
`Cⁿ`, including at the origin. -/
theorem _root_.ContDiff.comp_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {ψ : ℝ → F} (hψ : ContDiff ℝ n ψ) (hψ0 : 0 ∉ tsupport ψ) :
    ContDiff ℝ n fun x : E ↦ ψ ‖x‖ := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · exact contDiffAt_const.congr_of_eventuallyEq (comp_norm_eventuallyEq_zero hψ0)
  · exact hψ.contDiffAt.comp x (contDiffAt_norm ℝ hx)

/-- A function `φ` constant near `0` gives, for every `ρ`, a function `t ↦ φ (t / ρ) - φ 0`
vanishing near `0`. -/
private theorem zero_notMem_tsupport_comp_div_sub_const {F : Type*} [NormedAddCommGroup F]
    {φ : ℝ → F} (hφ0 : φ =ᶠ[𝓝 0] fun _ ↦ φ 0) (ρ : ℝ) :
    0 ∉ tsupport fun t : ℝ ↦ φ (t / ρ) - φ 0 := by
  rw [notMem_tsupport_iff_eventuallyEq]
  have : Tendsto (fun t : ℝ ↦ t / ρ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.div_const ρ).tendsto 0
  filter_upwards [this.eventually hφ0] with t ht
  simp [ht]

/-- **The gradient of a translated and rescaled radial function.** If `φ` is constant near `0` and
differentiable at `‖y - x‖ / ρ`, the function `z ↦ φ (‖z - x‖ / ρ)` has derivative
`(φ' (‖y - x‖ / ρ) / ρ / ‖y - x‖) ⟪y - x, ·⟫` at `y`, also when `y = x`. -/
theorem _root_.DifferentiableAt.hasFDerivAt_comp_norm_sub_div {φ : ℝ → ℝ} {x y : E} {ρ : ℝ}
    (hφ : DifferentiableAt ℝ φ (‖y - x‖ / ρ)) (hφ0 : φ =ᶠ[𝓝 0] fun _ ↦ φ 0) :
    HasFDerivAt (fun z ↦ φ (‖z - x‖ / ρ))
      ((deriv φ (‖y - x‖ / ρ) / ρ / ‖y - x‖) • innerSL ℝ (y - x)) y := by
  set ψ : ℝ → ℝ := fun t ↦ φ (t / ρ) - φ 0
  have hψ0 : 0 ∉ tsupport ψ := zero_notMem_tsupport_comp_div_sub_const hφ0 ρ
  have hψd : HasDerivAt ψ (deriv φ (‖y - x‖ / ρ) * (1 / ρ)) ‖y - x‖ :=
    (hφ.hasDerivAt.comp (‖y - x‖) ((hasDerivAt_id (‖y - x‖)).div_const ρ)).sub_const (φ 0)
  have h := (hψd.differentiableAt.hasFDerivAt_comp_norm hψ0).comp y
    ((hasFDerivAt_id y).sub_const x)
  rw [hψd.deriv] at h
  convert h.add_const (φ 0) using 1
  · ext z
    simp [ψ]
  · ext v
    simp [div_eq_mul_inv, mul_comm]

/-- The translated and rescaled radial function `z ↦ φ (‖z - x‖ / ρ)` of a `Cⁿ` function `φ` on the
line that is constant near `0` is `Cⁿ`, including at `x`. -/
theorem _root_.ContDiff.comp_norm_sub_div {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {φ : ℝ → F} (hφ : ContDiff ℝ n φ) (hφ0 : φ =ᶠ[𝓝 0] fun _ ↦ φ 0) (x : E)
    (ρ : ℝ) : ContDiff ℝ n fun z : E ↦ φ (‖z - x‖ / ρ) := by
  have h := ((hφ.comp (contDiff_id.div_const ρ)).sub contDiff_const).comp_norm (E := E)
    (zero_notMem_tsupport_comp_div_sub_const hφ0 ρ)
  simpa using (h.comp (contDiff_id.sub (contDiff_const (c := x)))).add (contDiff_const (c := φ 0))

/-- For `p ≠ 2` the Hessian of `x ↦ ‖x‖ ^ p` vanishes at the origin: it is homogeneous of the
nonzero degree `p - 2`. For `p < 2` with `p ≠ 0` and `F` nontrivial this is the value `0` of the
iterated derivative at a point where it does not exist; for `p = 2` on an inner product space the
Hessian is `2 ⟪·, ·⟫`. -/
theorem iteratedFDeriv_two_norm_rpow_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ} (hp : p ≠ 2) : iteratedFDeriv ℝ 2 (fun y : F ↦ ‖y‖ ^ p) 0 = 0 :=
  iteratedFDeriv_at_zero_eq_zero_of_homogeneous (p := p) (fun t ht y ↦ by
    simp only [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg y),
      smul_eq_mul]) (by exact_mod_cast hp.symm)

/-- The Hessian of `x ↦ ‖x‖ ^ p`, evaluated on two directions. At the origin both sides are
`2 ⟪v, w⟫` for `p = 2` and `0` otherwise. -/
theorem iteratedFDeriv_two_norm_rpow_apply (p : ℝ) (x v w : E) :
    iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ p) x ![v, w] =
      p * (p - 2) * ‖x‖ ^ (p - 4) * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ +
        p * ‖x‖ ^ (p - 2) * ⟪v, w⟫_ℝ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne p 2 with rfl | hp
    · simp [iteratedFDeriv_two_apply, fderiv_fderiv_norm_sq_apply]
    · simp [iteratedFDeriv_two_norm_rpow_zero hp, Real.zero_rpow (sub_ne_zero.2 hp)]
  have hfd : fderiv ℝ (fun y : E ↦ ‖y‖ ^ p) = fun y ↦ (p * ‖y‖ ^ (p - 2)) • innerSL ℝ y :=
    funext (TauCeti.fderiv_norm_rpow p)
  have hc : DifferentiableAt ℝ (fun y : E ↦ p * ‖y‖ ^ (p - 2)) x :=
    (hasFDerivAt_norm_rpow_of_ne (p - 2) hx).const_mul p |>.differentiableAt
  have hi : DifferentiableAt ℝ (innerSL ℝ : E → E →L[ℝ] ℝ) x :=
    (innerSL ℝ).differentiableAt
  rw [iteratedFDeriv_two_apply, hfd, fderiv_fun_smul hc hi]
  rw [((hasFDerivAt_norm_rpow_of_ne (p - 2) hx).const_mul p).fderiv]
  rw [(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).fderiv]
  -- `innerSL ℝ` is bundled as a conjugate-linear map, so this evaluation is not syntactically
  -- an instance of `innerSL_apply_apply`; it is stated separately rather than proved by `rfl`.
  have hinner : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) v w = ⟪v, w⟫_ℝ := innerSL_apply_apply (𝕜 := ℝ) v w
  simp only [Fin.isValue, Matrix.cons_val_zero, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, smul_eq_mul,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hinner]
  ring_nf

/-- `t ^ (p - 4) * t ^ 2 = t ^ (p - 2)` after multiplication by `p - 2`. The factor is
needed only for `t = 0` and `p = 2`, where the two sides without it are `0` and `1`. -/
private theorem sub_two_mul_rpow_sub_four_mul_sq (p t : ℝ) :
    (p - 2) * (t ^ (p - 4) * t ^ 2) = (p - 2) * t ^ (p - 2) := by
  have h := Real.mul_rpow_sub_two_mul_sq (p - 2) t
  rwa [show p - 2 - 2 = p - 4 by ring] at h

/-- The Hessian of `x ↦ ‖x‖ ^ p` has operator norm at most `|p| (|p - 2| + 1) ‖x‖ ^ (p - 2)`, at
every point and for every `p`. -/
theorem norm_iteratedFDeriv_two_norm_rpow_le (p : ℝ) (x : E) :
    ‖iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ p) x‖ ≤ |p| * (|p - 2| + 1) * ‖x‖ ^ (p - 2) := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  rw [hm, iteratedFDeriv_two_norm_rpow_apply, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
  have h1 := abs_real_inner_le_norm x (m 0)
  have h2 := abs_real_inner_le_norm x (m 1)
  have h3 := abs_real_inner_le_norm (m 0) (m 1)
  have hX := Real.rpow_nonneg (norm_nonneg x) (p - 4)
  have hY := Real.rpow_nonneg (norm_nonneg x) (p - 2)
  calc |p * (p - 2) * ‖x‖ ^ (p - 4) * ⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ +
        p * ‖x‖ ^ (p - 2) * ⟪m 0, m 1⟫_ℝ|
      ≤ |p| * |p - 2| * ‖x‖ ^ (p - 4) * (‖x‖ * ‖m 0‖) * (‖x‖ * ‖m 1‖) +
          |p| * ‖x‖ ^ (p - 2) * (‖m 0‖ * ‖m 1‖) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hX]
          gcongr
        · rw [abs_mul, abs_mul, abs_of_nonneg hY]
          gcongr
    _ = |p| * (|p - 2| + 1) * ‖x‖ ^ (p - 2) * (‖m 0‖ * ‖m 1‖) := by
        have h := congrArg abs (sub_two_mul_rpow_sub_four_mul_sq p ‖x‖)
        simp only [abs_mul, abs_of_nonneg hX, abs_of_nonneg hY, abs_of_nonneg (sq_nonneg ‖x‖)] at h
        linear_combination |p| * ‖m 0‖ * ‖m 1‖ * h

/-- The second derivative of the norm has operator norm at least `‖x‖⁻¹` when some nonzero
direction `v` is orthogonal to `x`: by the Hessian formula for `‖·‖ ^ p` with `p = 1`, it takes the
value `‖v‖ ^ 2 / ‖x‖` on `v` twice. At the origin `‖x‖⁻¹` is `0`. -/
theorem inv_norm_le_norm_fderiv_fderiv_norm {x v : E} (hv : v ≠ 0) (hxv : ⟪x, v⟫_ℝ = 0) :
    ‖x‖⁻¹ ≤ ‖fderiv ℝ (fderiv ℝ fun y : E ↦ ‖y‖) x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero, inv_zero]
    exact norm_nonneg (fderiv ℝ (fderiv ℝ fun y : E ↦ ‖y‖) 0)
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hH := iteratedFDeriv_two_norm_rpow_apply 1 x v v
  simp only [Real.rpow_one, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hxv, mul_zero, zero_add, one_mul, real_inner_self_eq_norm_sq] at hH
  have hvv : fderiv ℝ (fderiv ℝ fun y : E ↦ ‖y‖) x v v = ‖v‖ ^ 2 / ‖x‖ := by
    rw [hH, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, div_eq_inv_mul]
  have hle := (fderiv ℝ (fderiv ℝ fun y : E ↦ ‖y‖) x).le_opNorm₂ v v
  rw [hvv, Real.norm_of_nonneg (by positivity), div_le_iff₀ hx0] at hle
  rw [inv_le_iff_one_le_mul₀ hx0]
  nlinarith [mul_pos hv0 hv0]

/-- Along the line `s ↦ b + s • d`, the Hessian formula of `x ↦ ‖x‖ ^ p`
(`TauCeti.iteratedFDeriv_two_norm_rpow_apply`) evaluated on two fixed directions `v`, `w` is
differentiable at every `t` with `b + t • d ≠ 0`, with derivative at most
`|p (p - 2)| (|p - 4| + 3) ‖b + t • d‖ ^ (p - 3) ‖d‖ ‖v‖ ‖w‖` in absolute value. -/
private theorem exists_hasDerivAt_norm_rpow_hessian_line (p : ℝ) (b d v w : E) {t : ℝ}
    (hz : b + t • d ≠ 0) :
    ∃ g', HasDerivAt (fun s : ℝ ↦ p * (p - 2) * ‖b + s • d‖ ^ (p - 4) * ⟪b + s • d, v⟫_ℝ *
        ⟪b + s • d, w⟫_ℝ + p * ‖b + s • d‖ ^ (p - 2) * ⟪v, w⟫_ℝ) g' t ∧
      |g'| ≤ |p * (p - 2)| * (|p - 4| + 3) * ‖b + t • d‖ ^ (p - 3) * ‖d‖ * ‖v‖ * ‖w‖ := by
  set z := b + t • d with hzdef
  have hN : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpath : HasDerivAt (fun s : ℝ ↦ b + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add b
  have hnorm (q : ℝ) :
      HasDerivAt (fun s : ℝ ↦ ‖b + s • d‖ ^ q) (q * ‖z‖ ^ (q - 2) * ⟪z, d⟫_ℝ) t := by
    simpa [Function.comp_def, mul_assoc] using
      (hasFDerivAt_norm_rpow_of_ne q hz).comp_hasDerivAt t hpath
  have hinner (u : E) : HasDerivAt (fun s : ℝ ↦ ⟪b + s • d, u⟫_ℝ) ⟪d, u⟫_ℝ t := by
    simpa using hpath.inner ℝ (hasDerivAt_const t u)
  refine ⟨p * (p - 2) * (p - 4) * ‖z‖ ^ (p - 4 - 2) * ⟪z, d⟫_ℝ * ⟪z, v⟫_ℝ * ⟪z, w⟫_ℝ +
      p * (p - 2) * ‖z‖ ^ (p - 4) * ⟪d, v⟫_ℝ * ⟪z, w⟫_ℝ +
      p * (p - 2) * ‖z‖ ^ (p - 4) * ⟪z, v⟫_ℝ * ⟪d, w⟫_ℝ +
      p * (p - 2) * ‖z‖ ^ (p - 4) * ⟪z, d⟫_ℝ * ⟪v, w⟫_ℝ,
    (((((hnorm (p - 4)).const_mul (p * (p - 2))).mul (hinner v)).mul (hinner w)).add
      (((hnorm (p - 2)).const_mul p).mul_const ⟪v, w⟫_ℝ)).congr_deriv ?_, ?_⟩
  · -- `ring_nf` also normalizes the real exponents `p - 2 - 2` and `p - 4`.
    simp only [Pi.mul_apply, ← hzdef]
    ring_nf
  -- Each term is a power of `‖z‖` times inner products, each bounded by Cauchy–Schwarz.
  have h6 : ‖z‖ ^ (p - 4 - 2) * ‖z‖ ^ 3 = ‖z‖ ^ (p - 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hN]
    ring_nf
  have h4 : ‖z‖ ^ (p - 4) * ‖z‖ = ‖z‖ ^ (p - 3) := by
    rw [← Real.rpow_add_one hN.ne']
    ring_nf
  have hzd := abs_real_inner_le_norm z d
  have hzv := abs_real_inner_le_norm z v
  have hzw := abs_real_inner_le_norm z w
  have hdv := abs_real_inner_le_norm d v
  have hdw := abs_real_inner_le_norm d w
  have hvw := abs_real_inner_le_norm v w
  have hX := Real.rpow_pos_of_pos hN (p - 4 - 2)
  have hY := Real.rpow_pos_of_pos hN (p - 4)
  set A := |p * (p - 2)|
  have hA : A = |p| * |p - 2| := abs_mul _ _
  calc
    _ ≤ A * |p - 4| * ‖z‖ ^ (p - 4 - 2) * (‖z‖ * ‖d‖) * (‖z‖ * ‖v‖) * (‖z‖ * ‖w‖) +
        A * ‖z‖ ^ (p - 4) * (‖d‖ * ‖v‖) * (‖z‖ * ‖w‖) +
        A * ‖z‖ ^ (p - 4) * (‖z‖ * ‖v‖) * (‖d‖ * ‖w‖) +
        A * ‖z‖ ^ (p - 4) * (‖z‖ * ‖d‖) * (‖v‖ * ‖w‖) := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
      · simp only [abs_mul, abs_of_pos hX, hA]
        gcongr
      all_goals
        simp only [abs_mul, abs_of_pos hY, hA]
        gcongr
    _ = A * (|p - 4| * (‖z‖ ^ (p - 4 - 2) * ‖z‖ ^ 3) + 3 * (‖z‖ ^ (p - 4) * ‖z‖)) *
        ‖d‖ * ‖v‖ * ‖w‖ := by ring
    _ = _ := by
      rw [h6, h4]
      ring

/-- The derivative bound along a segment of `exists_hasDerivAt_norm_rpow_hessian_line`, with the
power of the norm replaced by its bound `2 ^ (3 - p) * B ^ (p - 3)`. -/
private theorem abs_mul_abs_sub_four_add_three_le {p n B D V W : ℝ} (hp : p ≤ 3) (hD : 0 ≤ D)
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hpow : n ^ (p - 3) ≤ 2 ^ (3 - p) * B ^ (p - 3)) :
    |p * (p - 2)| * (|p - 4| + 3) * n ^ (p - 3) * D * V * W ≤
      |p * (p - 2)| * (7 - p) * 2 ^ (3 - p) * D * B ^ (p - 3) * (V * W) := by
  rw [abs_of_nonpos (by linarith : p - 4 ≤ 0)]
  calc |p * (p - 2)| * (-(p - 4) + 3) * n ^ (p - 3) * D * V * W
      = |p * (p - 2)| * (7 - p) * D * V * W * n ^ (p - 3) := by ring
    _ ≤ |p * (p - 2)| * (7 - p) * D * V * W * (2 ^ (3 - p) * B ^ (p - 3)) := by
      gcongr
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) hD) hV) hW
    _ = _ := by ring

/-- **Smoothness of the Hessian of `x ↦ ‖x‖ ^ p`** for `p ≤ 3`: if `2 ‖a - b‖ ≤ ‖b‖`, then

`‖D²(‖·‖ ^ p)(a) - D²(‖·‖ ^ p)(b)‖ ≤ |p (p - 2)| (7 - p) 2 ^ (3 - p) ‖a - b‖ ‖b‖ ^ (p - 3)`.

For `p < 0` this is the smoothness estimate of a singular kernel homogeneous of degree `p - 2`.
The hypothesis `p ≤ 3` is what makes `‖z‖ ^ (p - 3)` largest where `‖z‖` is smallest on the
segment from `b` to `a`, where `‖z‖ ≥ ‖b‖ / 2`. -/
theorem norm_iteratedFDeriv_two_norm_rpow_sub_le {p : ℝ} (hp : p ≤ 3) {a b : E}
    (hab : 2 * ‖a - b‖ ≤ ‖b‖) :
    ‖iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ p) a - iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ p) b‖ ≤
      |p * (p - 2)| * (7 - p) * 2 ^ (3 - p) * ‖a - b‖ * ‖b‖ ^ (p - 3) := by
  have hC : 0 ≤ |p * (p - 2)| * (7 - p) * 2 ^ (3 - p) * ‖a - b‖ * ‖b‖ ^ (p - 3) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith))
      (by positivity)) (norm_nonneg _)) (by positivity)
  rcases eq_or_ne b 0 with rfl | hb
  · obtain rfl : a = 0 := by simpa using (le_div_iff₀' two_pos).2 hab
    simp
  set d := a - b with hd
  have hbN : 0 < ‖b‖ := norm_pos_iff.mpr hb
  -- Every point of the segment from `b` to `a` has norm at least `‖b‖ / 2`.
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖b‖ / 2 ≤ ‖b + t • d‖ := by
    have htd : ‖t • d‖ ≤ ‖d‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    linarith [norm_sub_le_norm_add b (t • d)]
  have hpow (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖b + t • d‖ ^ (p - 3) ≤ 2 ^ (3 - p) * ‖b‖ ^ (p - 3) := by
    calc ‖b + t • d‖ ^ (p - 3) ≤ (‖b‖ / 2) ^ (p - 3) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (hseg t ht) (sub_nonpos.2 hp)
      _ = 2 ^ (3 - p) * ‖b‖ ^ (p - 3) := by
          rw [Real.div_rpow hbN.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
          ring_nf
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun m ↦ ?_
  set v := m 0
  set w := m 1
  have hm : m = ![v, w] := by ext i; fin_cases i <;> rfl
  rw [Fin.prod_univ_two, sub_apply, hm,
    iteratedFDeriv_two_norm_rpow_apply p a, iteratedFDeriv_two_norm_rpow_apply p b]
  -- Apply the mean value inequality to the Hessian formula along the segment from `b` to `a`.
  set g : ℝ → ℝ := fun s ↦ p * (p - 2) * ‖b + s • d‖ ^ (p - 4) * ⟪b + s • d, v⟫_ℝ *
    ⟪b + s • d, w⟫_ℝ + p * ‖b + s • d‖ ^ (p - 2) * ⟪v, w⟫_ℝ with hg
  have key (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
    exists_hasDerivAt_norm_rpow_hessian_line p b d v w (t := t)
      (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hseg t ht)))
  choose! g' hg' hg'b using key
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := g) (f' := g')
    (fun t ht ↦ (hg' t ht).hasDerivWithinAt) (C := |p * (p - 2)| * (7 - p) * 2 ^ (3 - p) *
      ‖d‖ * ‖b‖ ^ (p - 3) * (‖v‖ * ‖w‖)) fun t ht ↦ by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    rw [Real.norm_eq_abs]
    exact (hg'b t ht').trans <| abs_mul_abs_sub_four_add_three_le hp (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) (hpow t ht')
  simpa only [hg, one_smul, zero_smul, add_zero, hd, add_sub_cancel, Matrix.cons_val_zero,
    Matrix.cons_val_one] using hmvt

/-- Near the diagonal, `2 ‖a - b‖ ≤ ‖b‖`, the Hessian of `x ↦ ‖x‖ ^ (2 + α)` changes by at most
`30 ‖a - b‖ ^ α`, by the variation bound `norm_iteratedFDeriv_two_norm_rpow_sub_le`. -/
private theorem norm_iteratedFDeriv_two_norm_rpow_two_add_sub_le_of_two_mul_le {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {a b : E} (hab : 2 * ‖a - b‖ ≤ ‖b‖) :
    ‖iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ (2 + α)) a -
        iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ (2 + α)) b‖ ≤ 30 * ‖a - b‖ ^ α := by
  have h := norm_iteratedFDeriv_two_norm_rpow_sub_le (p := 2 + α) (by linarith) hab
  -- `‖a - b‖ ‖b‖ ^ (α - 1) ≤ ‖a - b‖ ^ α`, since `‖a - b‖ ≤ ‖b‖` and `α ≤ 1`.
  have hd : ‖a - b‖ * ‖b‖ ^ (2 + α - 3) ≤ ‖a - b‖ ^ α := by
    rcases eq_or_lt_of_le (norm_nonneg (a - b)) with h0 | h0
    · rw [← h0, zero_mul, Real.zero_rpow hα0.ne']
    have hb : 0 < ‖b‖ := by linarith
    have hsplit : ‖a - b‖ ^ α * ‖a - b‖ ^ (1 - α) = ‖a - b‖ := by
      rw [← Real.rpow_add h0, add_sub_cancel, Real.rpow_one]
    have hone : ‖b‖ ^ (1 - α) * ‖b‖ ^ (2 + α - 3) = 1 := by
      rw [← Real.rpow_add hb, show 1 - α + (2 + α - 3) = 0 by ring, Real.rpow_zero]
    calc ‖a - b‖ * ‖b‖ ^ (2 + α - 3)
        = ‖a - b‖ ^ α * (‖a - b‖ ^ (1 - α) * ‖b‖ ^ (2 + α - 3)) := by
          rw [← mul_assoc, hsplit]
      _ ≤ ‖a - b‖ ^ α * (‖b‖ ^ (1 - α) * ‖b‖ ^ (2 + α - 3)) := by
          gcongr
          linarith
      _ = ‖a - b‖ ^ α := by rw [hone, mul_one]
  have h2 : (2 : ℝ) ^ (3 - (2 + α)) ≤ 2 := by
    calc (2 : ℝ) ^ (3 - (2 + α)) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hK : |(2 + α) * (2 + α - 2)| * (7 - (2 + α)) * 2 ^ (3 - (2 + α)) ≤ 30 := by
    rw [abs_of_nonneg (by nlinarith)]
    calc (2 + α) * (2 + α - 2) * (7 - (2 + α)) * 2 ^ (3 - (2 + α)) ≤ 3 * 5 * 2 :=
          mul_le_mul (mul_le_mul (by nlinarith) (by linarith) (by linarith) (by norm_num)) h2
            (by positivity) (by norm_num)
      _ = 30 := by norm_num
  calc _ ≤ _ := h
    _ = |(2 + α) * (2 + α - 2)| * (7 - (2 + α)) * 2 ^ (3 - (2 + α)) *
        (‖a - b‖ * ‖b‖ ^ (2 + α - 3)) := by ring
    _ ≤ 30 * ‖a - b‖ ^ α := mul_le_mul hK hd (by positivity) (by norm_num)

/-- Far from the diagonal, `‖b‖ < 2 ‖a - b‖`, the Hessian of `x ↦ ‖x‖ ^ (2 + α)` changes by at most
`30 ‖a - b‖ ^ α`: then `‖a‖ < 3 ‖a - b‖`, and both Hessians are at most `6 ‖·‖ ^ α` by the size
bound `norm_iteratedFDeriv_two_norm_rpow_le`. -/
private theorem norm_iteratedFDeriv_two_norm_rpow_two_add_sub_le_of_lt_two_mul {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {a b : E} (hab : ‖b‖ < 2 * ‖a - b‖) :
    ‖iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ (2 + α)) a -
        iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ (2 + α)) b‖ ≤ 30 * ‖a - b‖ ^ α := by
  have hB (x : E) : ‖iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ (2 + α)) x‖ ≤ 6 * ‖x‖ ^ α := by
    have h := norm_iteratedFDeriv_two_norm_rpow_le (2 + α) x
    rw [show 2 + α - 2 = α by ring, abs_of_pos (by linarith : (0 : ℝ) < 2 + α),
      abs_of_pos hα0] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  have h3 : ‖a‖ ^ α ≤ 3 * ‖a - b‖ ^ α :=
    (Real.rpow_le_rpow (norm_nonneg _) (by linarith [norm_sub_norm_le a b]) hα0.le).trans
      (Real.mul_rpow_le_mul_rpow_of_one_le (by norm_num) (norm_nonneg _) hα1)
  have h2 : ‖b‖ ^ α ≤ 2 * ‖a - b‖ ^ α :=
    (Real.rpow_le_rpow (norm_nonneg _) hab.le hα0.le).trans
      (Real.mul_rpow_le_mul_rpow_of_one_le (by norm_num) (norm_nonneg _) hα1)
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ 6 * ‖a‖ ^ α + 6 * ‖b‖ ^ α := add_le_add (hB a) (hB b)
    _ ≤ 30 * ‖a - b‖ ^ α := by linarith

/-- For `0 < α ≤ 1` the Hessian of `x ↦ ‖x‖ ^ (2 + α)` is `α`-Hölder on the whole space, with
constant `30`. -/
theorem holderWith_iteratedFDeriv_two_norm_rpow_two_add {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    HolderWith 30 α (iteratedFDeriv ℝ 2 fun y : E ↦ ‖y‖ ^ (2 + (α : ℝ))) := by
  have ha0 : (0 : ℝ) < α := hα0
  have ha1 : (α : ℝ) ≤ 1 := hα1
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun a _ b _ ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  rcases le_or_gt (2 * ‖a - b‖) ‖b‖ with hab | hab
  · exact norm_iteratedFDeriv_two_norm_rpow_two_add_sub_le_of_two_mul_le ha0 ha1 hab
  · exact norm_iteratedFDeriv_two_norm_rpow_two_add_sub_le_of_lt_two_mul ha0 ha1 hab

/-- On a unit vector `e`, the Hessian of `x ↦ ‖x‖ ^ p` at `t • e`, `t ≥ 0`, evaluated on `(e, e)` is
`p (p - 1) t ^ (p - 2)`, which for `t > 0` is the second derivative of `t ↦ t ^ p`. -/
theorem iteratedFDeriv_two_norm_rpow_smul_apply (p : ℝ) {e : E} (he : ‖e‖ = 1) {t : ℝ}
    (ht : 0 ≤ t) :
    iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ p) (t • e) ![e, e] = p * (p - 1) * t ^ (p - 2) := by
  rw [iteratedFDeriv_two_norm_rpow_apply, norm_smul, he, mul_one, Real.norm_of_nonneg ht,
    real_inner_smul_left, real_inner_self_eq_norm_sq, he]
  linear_combination p * sub_two_mul_rpow_sub_four_mul_sq p t

/-- For `p > 2` and `β > p - 2` the Hessian of `x ↦ ‖x‖ ^ p` is not `β`-Hölder on any
neighbourhood of the origin, whatever the constant: it vanishes at the origin, and along a ray it
grows like `p (p - 1) ‖x‖ ^ (p - 2)` (`iteratedFDeriv_two_norm_rpow_smul_apply`). -/
theorem not_holderOnWith_iteratedFDeriv_two_norm_rpow [Nontrivial E] {p : ℝ} (hp : 2 < p)
    {β C : ℝ≥0} (hβ : p - 2 < β) {s : Set E} (hs : s ∈ 𝓝 0) :
    ¬ HolderOnWith C β (iteratedFDeriv ℝ 2 fun y : E ↦ ‖y‖ ^ p) s := by
  intro hH
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  -- On the ray through `e`, the Hölder bound against the origin reads
  -- `p (p - 1) t ^ (p - 2) ≤ C t ^ β`.
  have key (t : ℝ) (ht : 0 < t) (htε : t < ε) : p * (p - 1) * t ^ (p - 2) ≤ C * t ^ (β : ℝ) := by
    have hmem : t • e ∈ s := hball (mem_ball_zero_iff.mpr (by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht.le]
      exact htε))
    have hd := hH.dist_le hmem (mem_of_mem_nhds hs)
    rw [dist_zero_right, dist_eq_norm, iteratedFDeriv_two_norm_rpow_zero hp.ne', sub_zero,
      norm_smul, he, mul_one, Real.norm_of_nonneg ht.le] at hd
    have hpos : 0 ≤ p * (p - 1) * t ^ (p - 2) := by
      have : 0 ≤ p - 1 := by linarith
      positivity
    calc p * (p - 1) * t ^ (p - 2)
        = ‖iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ p) (t • e) ![e, e]‖ := by
          rw [iteratedFDeriv_two_norm_rpow_smul_apply p he ht.le, Real.norm_of_nonneg hpos]
      _ ≤ ‖iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ p) (t • e)‖ * ∏ i, ‖![e, e] i‖ :=
          (iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ p) (t • e)).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ p) (t • e)‖ := by
          simp [Fin.prod_univ_two, he]
      _ ≤ C * t ^ (β : ℝ) := hd
  -- Since `β > p - 2`, dividing by `t ^ (p - 2)` leaves `p (p - 1) ≤ C t ^ (β - (p - 2)) → 0`.
  have hγ : 0 < (β : ℝ) - (p - 2) := by linarith
  have hlim : Tendsto (fun t : ℝ ↦ (C : ℝ) * t ^ ((β : ℝ) - (p - 2))) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const hγ.le).tendsto 0).const_mul (C : ℝ)
    rw [Real.zero_rpow hγ.ne', mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hpos : 0 < p * (p - 1) := by nlinarith
  obtain ⟨t, hlt, ht, htε⟩ :=
    ((hlim.eventually (gt_mem_nhds hpos)).and (Ioo_mem_nhdsGT hε)).exists
  have h := key t ht htε
  rw [show (β : ℝ) = ((β : ℝ) - (p - 2)) + (p - 2) by ring, Real.rpow_add ht, ← mul_assoc] at h
  have := le_of_mul_le_mul_right h (Real.rpow_pos_of_pos ht _)
  linarith

variable [FiniteDimensional ℝ E]

/-- The divergence of the radial field `x ↦ ‖x‖ ^ p • x`: the trace of its derivative
`‖x‖ ^ p id + p ‖x‖ ^ (p - 2) ⟪x, ·⟫ x` is `(dim E + p) ‖x‖ ^ p`. -/
theorem trace_rpow_smul_id_add_smulRight (p : ℝ) (x : E) :
    LinearMap.trace ℝ E
        (‖x‖ ^ p • ContinuousLinearMap.id ℝ E +
          ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x).smulRight x : E →L[ℝ] E) =
      (Module.finrank ℝ E + p) * ‖x‖ ^ p := by
  have h : LinearMap.trace ℝ E
        (‖x‖ ^ p • ContinuousLinearMap.id ℝ E +
          ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x).smulRight x : E →L[ℝ] E) =
      Module.finrank ℝ E * ‖x‖ ^ p + p * ‖x‖ ^ (p - 2) * ‖x‖ ^ 2 := by
    simp [LinearMap.trace_smulRight, mul_comm]
  rw [h]
  linear_combination Real.mul_rpow_sub_two_mul_sq p ‖x‖

/-- Divergence of the unit radial field. At the origin both sides are zero by
the conventions for the Fréchet derivative and division by zero. -/
theorem trace_fderiv_normalize (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ NormedSpace.normalize x) =
      (Module.finrank ℝ E - 1) / ‖x‖ := by
  by_cases hx : x = 0
  · subst x
    simp
  have h := fderiv_norm_rpow_smul_self_of_ne (-1) hx
  simp only [Real.rpow_neg_one] at h
  unfold NormedSpace.normalize
  rw [h]
  simpa only [Real.rpow_neg_one, sub_eq_add_neg, div_eq_mul_inv] using
    trace_rpow_smul_id_add_smulRight (-1) x

/-- The Laplacian of a real power of the norm is `p (p + dim E - 2) ‖x‖ ^ (p - 2)`. At the origin
both sides are `2 dim E` for `p = 2` and `0` otherwise. -/
theorem laplacian_norm_rpow (p : ℝ) (x : E) :
    Δ (fun y : E ↦ ‖y‖ ^ p) x =
      p * (p + Module.finrank ℝ E - 2) * ‖x‖ ^ (p - 2) := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis
    (fun y : E ↦ ‖y‖ ^ p) (stdOrthonormalBasis ℝ E)) x]
  simp_rw [iteratedFDeriv_two_norm_rpow_apply]
  rw [Finset.sum_add_distrib]
  have hfirst :
      ∑ i, p * (p - 2) * ‖x‖ ^ (p - 4) * ⟪x, stdOrthonormalBasis ℝ E i⟫_ℝ *
          ⟪x, stdOrthonormalBasis ℝ E i⟫_ℝ =
        p * (p - 2) * ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 := by
    rw [← (stdOrthonormalBasis ℝ E).sum_sq_inner_left x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hfirst]
  simp_rw [real_inner_self_eq_norm_sq,
    (stdOrthonormalBasis ℝ E).orthonormal.norm_eq_one, one_pow]
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination p * sub_two_mul_rpow_sub_four_mul_sq p ‖x‖

/-- **The Laplacian of a power of the distance with a rank-one Hessian perturbation.** For
`x ≠ 0` in a finite-dimensional real inner-product space,
`Δ ‖x‖ ^ α + b ‖x‖ ^ (-2) D²(‖x‖ ^ α)(x, x) = α ‖x‖ ^ (α - 2) ((dim E + α - 2) + b (α - 1))`. -/
theorem laplacian_add_proj_rpow {α b : ℝ} {x : E} (hx : x ≠ 0) :
    Δ (fun y : E => ‖y‖ ^ α) x +
        b * ‖x‖ ^ (-2 : ℝ) *
          iteratedFDeriv ℝ 2 (fun y : E => ‖y‖ ^ α) x ![x, x] =
      α * ‖x‖ ^ (α - 2) *
        (((Module.finrank ℝ E : ℝ) + α - 2) + b * (α - 1)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  let e := NormedSpace.normalize x
  have he : ‖e‖ = 1 := NormedSpace.norm_normalize hx
  have hx' : ‖x‖ • e = x := NormedSpace.norm_smul_normalize x
  have hH_e : iteratedFDeriv ℝ 2 (fun y : E => ‖y‖ ^ α) x ![e, e] =
      α * (α - 1) * ‖x‖ ^ (α - 2) := by
    simpa [hx'] using
      iteratedFDeriv_two_norm_rpow_smul_apply (p := α) (e := e) (t := ‖x‖) he (norm_nonneg x)
  have hH : iteratedFDeriv ℝ 2 (fun y : E => ‖y‖ ^ α) x ![x, x] =
      α * (α - 1) * ‖x‖ ^ α := by
    have hscaled := (iteratedFDeriv ℝ 2 (fun y : E => ‖y‖ ^ α) x).map_smul_univ
      (fun _ : Fin 2 => ‖x‖) ![e, e]
    simp only [Fin.prod_univ_two, smul_eq_mul] at hscaled
    have hsmul : (fun i : Fin 2 => ‖x‖ • (![e, e] : Fin 2 → E) i) = ![x, x] := by
      ext i
      fin_cases i <;> simp [hx']
    rw [hsmul] at hscaled
    rw [hscaled, hH_e]
    have hpow2 : ‖x‖ ^ (2 : ℝ) = ‖x‖ * ‖x‖ := by
      rw [Real.rpow_two]
      ring
    calc (‖x‖ * ‖x‖) * (α * (α - 1) * ‖x‖ ^ (α - 2))
        = α * (α - 1) * (‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (α - 2)) := by
          rw [hpow2]
          ring
      _ = α * (α - 1) * ‖x‖ ^ α := by
          rw [← Real.rpow_add hr]
          congr 2
          ring
  have hlap := laplacian_norm_rpow α x
  rw [hlap, hH]
  have hpow : ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ α = ‖x‖ ^ (α - 2) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  linear_combination α * b * (α - 1) * hpow

open Gradient in
/-- **The radial Laplacian.** Away from the origin, a radial function `x ↦ F ‖x‖` has Laplacian
`F'' (‖x‖) + (dim E - 1) F' (‖x‖) / ‖x‖`. Only the regularity of `F` at `‖x‖` is used. -/
theorem _root_.ContDiffAt.laplacian_comp_norm {F : ℝ → ℝ} {x : E} (hF : ContDiffAt ℝ 2 F ‖x‖)
    (hx : x ≠ 0) :
    Δ (fun y : E ↦ F ‖y‖) x =
      deriv (deriv F) ‖x‖ + (Module.finrank ℝ E - 1) * deriv F ‖x‖ / ‖x‖ := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hΔ : Δ (fun y : E ↦ ‖y‖) x = (Module.finrank ℝ E - 1) / ‖x‖ := by
    have h := laplacian_norm_rpow 1 x
    norm_num only [Real.rpow_one, Real.rpow_neg_one] at h
    rw [h, div_eq_mul_inv]
    ring
  have hgrad : ‖∇ (fun y : E ↦ ‖y‖) x‖ = 1 := by
    rw [norm_gradient_eq_norm_fderiv, (hasFDerivAt_norm_of_ne hx).fderiv, norm_smul,
      innerSL_apply_norm, norm_inv, norm_norm, inv_mul_cancel₀ hnorm.ne']
  rw [← Function.comp_def F fun y : E ↦ ‖y‖,
    hF.laplacian_comp (contDiffAt_norm ℝ hx), hgrad, hΔ]
  ring

/-- **The radial Laplacian of a vector-valued function.** Away from the origin, a radial function
`x ↦ F ‖x‖` with values in a real normed space `G` has Laplacian
`F'' (‖x‖) + ((dim E - 1) / ‖x‖) • F' (‖x‖)`. Only the regularity of `F` at `‖x‖` is used. For
real-valued `F` this is `ContDiffAt.laplacian_comp_norm`, to which the proof reduces by applying
continuous linear functionals. -/
theorem _root_.ContDiffAt.laplacian_comp_norm' {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : ℝ → G} {x : E} (hF : ContDiffAt ℝ 2 F ‖x‖) (hx : x ≠ 0) :
    Δ (fun y : E ↦ F ‖y‖) x =
      deriv (deriv F) ‖x‖ + ((Module.finrank ℝ E - 1) / ‖x‖) • deriv F ‖x‖ := by
  have hu : ContDiffAt ℝ 2 (fun y : E ↦ F ‖y‖) x := hF.comp x (contDiffAt_norm ℝ hx)
  have hFd : ∀ᶠ t in 𝓝 ‖x‖, DifferentiableAt ℝ F t :=
    (hF.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp)
  have hF' : DifferentiableAt ℝ (deriv F) ‖x‖ :=
    (hF.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun g ↦ ?_
  -- The real radial function `g ∘ F` has derivatives `g ∘ F'` and `g ∘ F''`.
  have hd : deriv (g ∘ F) =ᶠ[𝓝 ‖x‖] g ∘ deriv F :=
    hFd.mono fun t ht ↦ (g.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
  have h := (g.contDiff.contDiffAt.comp _ hF).laplacian_comp_norm hx
  rw [hd.deriv_eq, hd.self_of_nhds, (g.hasFDerivAt.comp_hasDerivAt _ hF'.hasDerivAt).deriv] at h
  rw [← Function.comp_apply (f := g), ← hu.laplacian_CLM_comp_left]
  simp only [Function.comp_def] at h ⊢
  rw [h, map_add, map_smul, smul_eq_mul]
  ring

/-- The Laplacian of the dipole-type product `x ↦ ⟪a, x⟫ ‖x‖ ^ p` is
`p (p + dim E) ⟪a, x⟫ ‖x‖ ^ (p - 2)`. At the origin both sides are `0`: the product is odd. -/
theorem laplacian_inner_mul_norm_rpow (a : E) (p : ℝ) (x : E) :
    Δ (fun y : E ↦ ⟪a, y⟫_ℝ * ‖y‖ ^ p) x =
      p * (p + Module.finrank ℝ E) * ⟪a, x⟫_ℝ * ‖x‖ ^ (p - 2) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E)) 0]
    simp [iteratedFDeriv_two_apply, fderiv_fderiv_apply_eq_zero_of_eventually_odd
      (g := fun y : E ↦ ⟪a, y⟫_ℝ * ‖y‖ ^ p) (.of_forall fun y ↦ by simp [inner_neg_right])]
  have hℓd : ∀ y, HasFDerivAt (fun y : E ↦ ⟪a, y⟫_ℝ) (toDual ℝ E a) y :=
    fun y ↦ (toDual ℝ E a).hasFDerivAt
  have hℓ : ContDiffAt ℝ 2 (fun y : E ↦ ⟪a, y⟫_ℝ) x := (toDual ℝ E a).contDiff.contDiffAt
  have hg : ContDiffAt ℝ 2 (fun y : E ↦ ‖y‖ ^ p) x := contDiffAt_norm_rpow_of_ne p hx
  have hΔℓ : Δ (fun y : E ↦ ⟪a, y⟫_ℝ) x = 0 := congrFun (toDual ℝ E a : E →L[ℝ] ℝ).laplacian x
  rw [hℓ.laplacian_fun_mul hg, laplacian_norm_rpow, hΔℓ,
    (hasGradientAt_iff_hasFDerivAt.mpr (hℓd x)).gradient, inner_gradient_right, conj_trivial,
    TauCeti.fderiv_norm_rpow]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm x a]
  ring

/-- Away from the origin, `x ↦ ‖x‖ ^ (2 - dim E)` is harmonic. -/
theorem harmonicAt_norm_rpow_two_sub_finrank {x : E} (hx : x ≠ 0) :
    HarmonicAt (fun y : E ↦ ‖y‖ ^ (2 - Module.finrank ℝ E : ℝ)) x := by
  refine ⟨contDiffAt_norm_rpow_of_ne _ hx, ?_⟩
  filter_upwards with y
  rw [laplacian_norm_rpow, Pi.zero_apply]
  ring

/-- Away from `a`, `x ↦ ‖x - a‖ ^ (2 - dim E)` is harmonic. -/
theorem harmonicOnNhd_norm_sub_rpow_two_sub_finrank (a : E) :
    HarmonicOnNhd (fun y : E ↦ ‖y - a‖ ^ (2 - Module.finrank ℝ E : ℝ)) {a}ᶜ := fun _ hx ↦
  harmonicAt_comp_sub_right_iff.2 (harmonicAt_norm_rpow_two_sub_finrank (sub_ne_zero.2 hx))

/-- Away from the origin, the dipole `x ↦ ⟪a, x⟫ ‖x‖ ^ (-dim E)` is harmonic. -/
theorem harmonicAt_inner_mul_norm_rpow_neg_finrank (a : E) {x : E} (hx : x ≠ 0) :
    HarmonicAt (fun y : E ↦ ⟪a, y⟫_ℝ * ‖y‖ ^ (-(Module.finrank ℝ E : ℝ))) x := by
  refine ⟨(toDual ℝ E a).contDiff.contDiffAt.mul (contDiffAt_norm_rpow_of_ne _ hx), ?_⟩
  filter_upwards with y
  rw [laplacian_inner_mul_norm_rpow, Pi.zero_apply]
  ring

/-- The Laplacian of `x ↦ log ‖x‖` is `(dim E - 2) / ‖x‖²`. At the origin both sides are `0`: the
derivative of `x ↦ log ‖x‖` is homogeneous of degree `-1`, so its derivative there is `0`. -/
theorem laplacian_log_norm (x : E) :
    Δ (fun y : E ↦ Real.log ‖y‖) x = (Module.finrank ℝ E - 2) / ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hhom (t : ℝ) (ht : 0 < t) (y : E) : fderiv ℝ (fun y : E ↦ Real.log ‖y‖) (t • y) =
        t ^ (-1 : ℝ) • fderiv ℝ (fun y : E ↦ Real.log ‖y‖) y := by
      simp only [fderiv_log_norm, norm_smul, Real.norm_of_nonneg ht.le, map_smul, smul_smul,
        Real.rpow_neg_one]
      congr 1
      field_simp
    have h (v : E) : fderiv ℝ (fderiv ℝ fun y : E ↦ Real.log ‖y‖) 0 v = 0 := by
      simpa [iteratedFDeriv_one_apply] using congrArg (fun A ↦ A ![v])
        (iteratedFDeriv_at_zero_eq_zero_of_homogeneous (f := fderiv ℝ fun y : E ↦ Real.log ‖y‖)
          (p := -1) (j := 1) hhom (by norm_num))
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E)) 0]
    simp [iteratedFDeriv_two_apply, h]
  have ht : ‖x‖ ^ 2 ≠ 0 := by positivity
  have hcomp : (fun y : E ↦ Real.log ‖y‖) = (fun t ↦ Real.log t / 2) ∘ fun y : E ↦ ‖y‖ ^ 2 := by
    funext y
    simp only [Function.comp_apply, Real.log_pow]
    ring
  have hlog : deriv (fun t : ℝ ↦ Real.log t / 2) = fun t ↦ t⁻¹ / 2 := by
    funext t
    simp
  rw [hcomp, ContDiffAt.laplacian_comp (q := fun y : E ↦ ‖y‖ ^ 2)
    ((Real.contDiffAt_log.2 ht).div_const _) (contDiff_norm_sq ℝ).contDiffAt, laplacian_norm_sq,
    hlog, norm_gradient_eq_norm_fderiv, norm_fderiv_norm_sq]
  simp
  field_simp
  ring

/-- The Laplacian of the radial function `w(log ‖z‖) - log ‖z‖` on a real inner product space of
dimension `N`, at a point `y ≠ 0` with `s = log ‖y‖` where `w` is `C²`, is
`(w''(s) + (w'(s) - 1) (N - 2)) / ‖y‖²`. -/
theorem laplacian_comp_log_norm_sub_log_norm {w : ℝ → ℝ} {y : E} (hy : y ≠ 0)
    (hw : ContDiffAt ℝ 2 w (Real.log ‖y‖)) :
    Δ (fun z : E ↦ w (Real.log ‖z‖) - Real.log ‖z‖) y =
      (deriv (deriv w) (Real.log ‖y‖) + (deriv w (Real.log ‖y‖) - 1) *
        (Module.finrank ℝ E - 2)) / ‖y‖ ^ 2 := by
  have hlog : ContDiffAt ℝ 2 (fun z : E ↦ Real.log ‖z‖) y :=
    (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hy)).comp y (contDiffAt_norm ℝ hy)
  have hψ : ContDiffAt ℝ 2 (fun s ↦ w s - s) (Real.log ‖y‖) := hw.sub contDiffAt_id
  have hderiv : deriv (fun s ↦ w s - s) =ᶠ[𝓝 (Real.log ‖y‖)] fun s ↦ deriv w s - 1 := by
    filter_upwards [hw.eventually (by simp)] with s hs
    exact ((hs.differentiableAt (by simp)).hasDerivAt.sub (hasDerivAt_id s)).deriv
  -- As in `TauCeti.norm_gradient_comp_log_norm_sub_log_norm`, the function is the composition
  -- `ψ ∘ log ‖·‖` with `ψ s = w s - s`, the form matched by the chain rule
  -- `ContDiffAt.laplacian_comp`.
  change Δ ((fun s ↦ w s - s) ∘ fun z : E ↦ Real.log ‖z‖) y = _
  rw [ContDiffAt.laplacian_comp (q := fun z : E ↦ Real.log ‖z‖) hψ hlog, hderiv.deriv_eq,
    hderiv.eq_of_nhds, deriv_sub_const, laplacian_log_norm, norm_gradient_eq_norm_fderiv,
    norm_fderiv_log_norm]
  field_simp

end TauCeti

end
