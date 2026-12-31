/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Newton
public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.DualLocalNorm
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The Newton decrement

The *Newton decrement* of a function `f` at a point `x` is
`λ(f, x) = √(Df(x)[D²f(x)⁻¹ Df(x)])`. It is `0` where the second derivative is not invertible, and
also where the number under the square root is negative.

The Newton direction of the derivative of `f` is `d = D²f(x)⁻¹ Df(x)`, so that `-d` is the Newton
step at `x` for the equation `fderiv ℝ f = 0`. The Newton decrement is the local norm `|d|ₓ` of this
direction, hence also the length of the Newton step (`TauCeti.localNorm_newtonDir_fderiv`,
`TauCeti.localNorm_newtonMap_fderiv_sub`).

The Newton decrement is the dual local norm `|Df(x)|⋆ₓ`
(`TauCeti.newtonDecrement_eq_dualLocalNorm`). On a real normed space, where `D²f(x)` is invertible
and `D²f(x)[v, v] ≥ 0` for every `v`, it is the largest value of the quotient `Df(x)[v] / |v|ₓ`.
Adding a continuous linear functional `ℓ` to `f` does not change `D²f(x)`, so that the Newton
decrement of `ℓ + f` is the dual local norm of `ℓ + Df(x)` for `f`
(`TauCeti.newtonDecrement_clm_add`).

## Main definitions

* `TauCeti.newtonDecrement f x`: the Newton decrement `√(Df(x)[D²f(x)⁻¹ Df(x)])`.

## Main results

* `TauCeti.newtonDecrement_eq_dualLocalNorm`: the Newton decrement is the dual local norm of the
  derivative.
* `TauCeti.localNorm_newtonDir_fderiv`: the Newton decrement is the local norm of the Newton
  direction.
* `TauCeti.fderiv_apply_newtonDir_div_localNorm`: the Newton decrement is the value of
  `Df(x)[v] / |v|ₓ` at the Newton direction.

The following results are for a real normed space. The last one assumes that `f` is differentiable
near `x`, the others assume that `D²f(x)` is invertible and that
`D²f(x)[v, v] ≥ 0` for every `v`.

* `TauCeti.abs_fderiv_apply_le_newtonDecrement_mul_localNorm`: `|Df(x)[v]| ≤ λ(f, x) |v|ₓ`.
* `TauCeti.newtonDecrement_eq_zero_iff`: the Newton decrement is `0` if and only if `Df(x) = 0`.
* `TauCeti.isGreatest_newtonDecrement`: the Newton decrement is the greatest value of
  `Df(x)[v] / |v|ₓ` over all `v`.
* `TauCeti.newtonDecrement_eq_iSup`: it is the supremum of `Df(x)[v] / |v|ₓ` over `v ≠ 0`.
* `TauCeti.newtonDecrement_clm_add`: the Newton decrement of the sum of a continuous linear
  functional and `f`.

## References

* A. Nemirovski, *Interior Point Polynomial Time Methods in Convex Programming*, lecture notes,
  1996, §2.2, items IV and IVa.
* S. Boyd, L. Vandenberghe, *Convex Optimization*, §9.6.3.
-/

public section

open scoped Topology

namespace TauCeti

section TopologicalModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The *Newton decrement* of a function `f` at a point `x`, namely
`λ(f, x) = √(Df(x)[D²f(x)⁻¹ Df(x)])`. It is `0` where the second derivative is not invertible, and
where the number under the square root is negative. -/
noncomputable def newtonDecrement (f : E → ℝ) (x : E) : ℝ :=
  √(fderiv ℝ f x ((fderiv ℝ (fderiv ℝ f) x).inverse (fderiv ℝ f x)))

/-- The defining formula of `TauCeti.newtonDecrement`. -/
theorem newtonDecrement_def (f : E → ℝ) (x : E) :
    newtonDecrement f x =
      √(fderiv ℝ f x ((fderiv ℝ (fderiv ℝ f) x).inverse (fderiv ℝ f x))) :=
  (rfl)

/-- The Newton decrement is the dual local norm of the derivative. This holds at every point. -/
theorem newtonDecrement_eq_dualLocalNorm (f : E → ℝ) (x : E) :
    newtonDecrement f x = dualLocalNorm f x (fderiv ℝ f x) := by
  rw [newtonDecrement_def, dualLocalNorm_def]

/-- The Newton decrement is nonnegative. -/
@[simp]
theorem newtonDecrement_nonneg (f : E → ℝ) (x : E) : 0 ≤ newtonDecrement f x := by
  rw [newtonDecrement_eq_dualLocalNorm]
  exact dualLocalNorm_nonneg _ _ _

grind_pattern newtonDecrement_nonneg => newtonDecrement f x

/-- The Newton decrement is the local norm of the Newton direction `D²f(x)⁻¹ Df(x)`. This holds at
every point: where the second derivative is not invertible, both sides are `0`. -/
@[simp]
theorem localNorm_newtonDir_fderiv (f : E → ℝ) (x : E) :
    localNorm f x (newtonDir (fderiv ℝ f) x) = newtonDecrement f x := by
  rw [newtonDir_def, localNorm_inverse_fderiv_fderiv, newtonDecrement_eq_dualLocalNorm]

/-- The Newton decrement is the length, in the local norm at `x`, of the Newton step from `x`
for the equation `fderiv ℝ f = 0`. This holds at every point. -/
@[simp]
theorem localNorm_newtonMap_fderiv_sub (f : E → ℝ) (x : E) :
    localNorm f x (newtonMap (fderiv ℝ f) x - x) = newtonDecrement f x := by
  rw [← sub_newtonDir, sub_sub_cancel_left, localNorm_neg, localNorm_newtonDir_fderiv]

/-- The Newton decrement is the value of `Df(x)[v] / |v|ₓ` at the Newton direction. This holds at
every point: where the local norm of the Newton direction is `0`, both sides are `0`. -/
@[simp↓]
theorem fderiv_apply_newtonDir_div_localNorm (f : E → ℝ) (x : E) :
    fderiv ℝ f x (newtonDir (fderiv ℝ f) x) / localNorm f x (newtonDir (fderiv ℝ f) x) =
      newtonDecrement f x := by
  rw [newtonDir_def, apply_inverse_div_localNorm, newtonDecrement_eq_dualLocalNorm]

/-- The square of the Newton decrement is `Df(x)[d]`, where `d` is the Newton direction, provided
that `D²f(x)[d, d] ≥ 0`. Without this the square root in the definition is `0` while `Df(x)[d]`
can be negative. -/
@[simp]
theorem sq_newtonDecrement_of_nonneg {f : E → ℝ} {x : E}
    (hnn : 0 ≤ fderiv ℝ (fderiv ℝ f) x (newtonDir (fderiv ℝ f) x) (newtonDir (fderiv ℝ f) x)) :
    newtonDecrement f x ^ 2 = fderiv ℝ f x (newtonDir (fderiv ℝ f) x) := by
  rw [← localNorm_newtonDir_fderiv, sq_localNorm_of_nonneg hnn, newtonDir_def,
    ContinuousLinearMap.apply_inverse_apply_inverse]

/-- Along the Newton step, the derivative of `f` at `x` takes the value `-λ(f, x) ^ 2`, provided
that `D²f(x)[d, d] ≥ 0` for the Newton direction `d`. -/
theorem fderiv_apply_newtonMap_fderiv_sub_of_nonneg {f : E → ℝ} {x : E}
    (hnn : 0 ≤ fderiv ℝ (fderiv ℝ f) x (newtonDir (fderiv ℝ f) x) (newtonDir (fderiv ℝ f) x)) :
    fderiv ℝ f x (newtonMap (fderiv ℝ f) x - x) = -newtonDecrement f x ^ 2 := by
  rw [← sub_newtonDir, sub_sub_cancel_left, map_neg, sq_newtonDecrement_of_nonneg hnn]

/-- The Newton decrement is `0` where the second derivative is not invertible. -/
@[simp]
theorem newtonDecrement_eq_zero_of_not_isInvertible {f : E → ℝ} {x : E}
    (h : ¬ (fderiv ℝ (fderiv ℝ f) x).IsInvertible) : newtonDecrement f x = 0 := by
  rw [newtonDecrement_eq_dualLocalNorm, dualLocalNorm_eq_zero_of_not_isInvertible h]

/-- The Newton decrement is `0` where the derivative vanishes. -/
@[simp]
theorem newtonDecrement_eq_zero_of_fderiv_eq_zero {f : E → ℝ} {x : E} (h : fderiv ℝ f x = 0) :
    newtonDecrement f x = 0 := by
  rw [newtonDecrement_eq_dualLocalNorm, h, dualLocalNorm_zero]

end TopologicalModule

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}

/-- `|Df(x)[v]| ≤ λ(f, x) |v|ₓ`, where the second derivative is invertible and `D²f(x)[v, v] ≥ 0`
for every `v`. Without invertibility the left side can be nonzero while `λ(f, x)` is `0`, and the
sign condition is what the Cauchy-Schwarz inequality needs. No symmetry of the second derivative
is assumed, because it holds at every point (`TauCeti.isSymmSndFDerivAt`). -/
theorem abs_fderiv_apply_le_newtonDecrement_mul_localNorm
    (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible) (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v)
    (v : E) : |fderiv ℝ f x v| ≤ newtonDecrement f x * localNorm f x v := by
  rw [newtonDecrement_eq_dualLocalNorm]
  exact abs_apply_le_dualLocalNorm_mul_localNorm hH hnn _ v

/-- Where the second derivative is invertible and `D²f(x)[v, v] ≥ 0` for every `v`, the Newton
decrement is `0` if and only if `fderiv ℝ f x = 0`. -/
theorem newtonDecrement_eq_zero_iff (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible)
    (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v) :
    newtonDecrement f x = 0 ↔ fderiv ℝ f x = 0 := by
  rw [newtonDecrement_eq_dualLocalNorm, dualLocalNorm_eq_zero_iff hH hnn]

/-- The Newton decrement is the greatest value of `Df(x)[v] / |v|ₓ`, where the second derivative is
invertible and `D²f(x)[v, v] ≥ 0` for every `v`. It is attained at the Newton direction
(`TauCeti.fderiv_apply_newtonDir_div_localNorm`). The direction `v = 0` contributes `0 / 0 = 0`. -/
theorem isGreatest_newtonDecrement (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible)
    (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v) :
    IsGreatest (Set.range fun v ↦ fderiv ℝ f x v / localNorm f x v) (newtonDecrement f x) := by
  rw [newtonDecrement_eq_dualLocalNorm]
  exact isGreatest_dualLocalNorm hH hnn _

/-- The Newton decrement is the supremum of `Df(x)[v] / |v|ₓ` over the nonzero directions `v`,
where the second derivative is invertible and `D²f(x)[v, v] ≥ 0` for every `v`. If `E` is trivial,
there is no `v ≠ 0` and both sides are `0`. In finite dimension a positive definite second
derivative satisfies both hypotheses, invertibility by
`ContinuousLinearMap.isInvertible_of_pos`. -/
theorem newtonDecrement_eq_iSup (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible)
    (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v) :
    newtonDecrement f x = ⨆ v : {v : E // v ≠ 0}, fderiv ℝ f x v / localNorm f x v := by
  rw [newtonDecrement_eq_dualLocalNorm, dualLocalNorm_eq_iSup hH hnn]

/-- The Newton decrement at `x` of the sum of a continuous linear functional `ℓ` and `f` is the dual
local norm, for `f`, of `ℓ + Df(x)`, if `f` is differentiable at every point near `x`. -/
theorem newtonDecrement_clm_add (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (ℓ : E →L[ℝ] ℝ) :
    newtonDecrement (fun y ↦ ℓ y + f y) x = dualLocalNorm f x (ℓ + fderiv ℝ f x) := by
  have h : fderiv ℝ (fun y ↦ ℓ y + f y) =ᶠ[𝓝 x] fun y ↦ ℓ + fderiv ℝ f y := by
    filter_upwards [hf] with y hy
    rw [fderiv_fun_add ℓ.differentiableAt hy, ℓ.fderiv]
  rw [newtonDecrement_def, dualLocalNorm_def, h.fderiv_eq, h.eq_of_nhds, fderiv_const_add]

end NormedSpace

end TauCeti
