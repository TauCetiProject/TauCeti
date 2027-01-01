/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Newton.Decrement
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Bounds
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.DikinEllipsoid
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.HessianComparison

/-!
# The full Newton step for a self-concordant function

Let `f` be self-concordant on `U`, let `x ∈ U`, and let `λ(x)` be the Newton decrement of `f` at
`x`. If `λ(x) < 1` and `f` tends to infinity at the frontier of `U`, then the Newton point
`x₊ = x - D²f(x)⁻¹ Df(x)` lies in `U`, and

`λ(x₊) ≤ (λ(x) / (1 - λ(x)))²`.

The bound follows from an estimate of the error of the linear approximation of `Df` in local norms:
if `x + h ∈ U` and `r = |h|ₓ < 1`, then
`|Df(x + h)[v] - Df(x)[v] - D²f(x)[h, v]| ≤ r² / (1 - r) |v|ₓ` for every direction `v`.
When `D²f(x)` is invertible, the Newton step `h` makes `Df(x)[v]` and `D²f(x)[h, v]` cancel.
Otherwise the Newton point is `x` and the decrement is `0` by convention, so the bound is immediate.
Neither case requires finite dimension.

## Main results

* `TauCeti.SelfConcordantOn.newtonMap_mem`: the Newton point lies in `U`.
* `TauCeti.SelfConcordantOn.newtonDecrement_newtonMap_le`: the bound on the Newton decrement at the
  Newton point, for any self-concordant `f` for which that point lies in `U`.
* `TauCeti.newtonMap_mem_and_newtonDecrement_le`: the two together.

## References

* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd edition, Springer, 2018, Theorem 5.2.2,
  (5.2.6), p. 356, with `M = 1`.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

namespace SelfConcordantOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {U : Set E} {x : E}

/-- **The Newton point lies in the domain.** If `f` is self-concordant on `U`, tends to infinity at
the frontier of `U`, and its Newton decrement at `x ∈ U` is less than `1`, then the Newton point
of `x` lies in `U`. -/
theorem newtonMap_mem (hf : SelfConcordantOn f U)
    (hbar : ∀ y ∈ frontier U, Tendsto f (𝓝[U] y) atTop) (hx : x ∈ U)
    (hlam : newtonDecrement f x < 1) : newtonMap (fderiv ℝ f) x ∈ U := by
  simpa using hf.add_mem_of_localNorm_lt_one (h := newtonMap (fderiv ℝ f) x - x) hbar hx
    (by simpa using hlam)

/-- **The Newton decrement after a full Newton step.** If `f` is self-concordant on `U`, the point
`x` and its Newton point `x₊` lie in `U`, and `λ(x) < 1`, then `λ(x₊) ≤ (λ(x) / (1 - λ(x)))²`. -/
theorem newtonDecrement_newtonMap_le (hf : SelfConcordantOn f U) (hx : x ∈ U)
    (hx' : newtonMap (fderiv ℝ f) x ∈ U) (hlam : newtonDecrement f x < 1) :
    newtonDecrement f (newtonMap (fderiv ℝ f) x) ≤
      (newtonDecrement f x / (1 - newtonDecrement f x)) ^ 2 := by
  by_cases hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible
  swap
  · rw [newtonMap_eq_self_of_not_isInvertible hH, newtonDecrement_eq_zero_of_not_isInvertible hH]
    positivity
  set y := newtonMap (fderiv ℝ f) x with hy
  set l := newtonDecrement f x
  have : 0 ≤ l := newtonDecrement_nonneg f x
  have hl1 : 0 < 1 - l := sub_pos.2 hlam
  have hstep : localNorm f x (y - x) = l := localNorm_newtonMap_fderiv_sub f x
  have hxy : x + (y - x) = y := add_sub_cancel x y
  -- The Newton equation: `Df(x)[v] + D²f(x)[y - x, v] = 0`.
  have hnewton (v : E) : fderiv ℝ (fderiv ℝ f) x (y - x) v = -fderiv ℝ f x v := by
    rw [hy, ← sub_newtonDir, sub_sub_cancel_left, map_neg, fderiv_apply_newtonDir hH,
      neg_apply]
  have hbound (v : E) : |fderiv ℝ f y v| ≤ (l / (1 - l)) ^ 2 * localNorm f y v := by
    have h1 := hf.abs_fderiv_add_sub_sub_le hx (by rwa [hxy]) (by rwa [hstep]) v
    have h2 := (hf.localNorm_comparison hx (by rwa [hxy]) (by rwa [hstep]) v).1
    rw [hxy, hstep, hnewton, sub_neg_eq_add, sub_add_cancel] at h1
    rw [hxy, hstep, ← le_div_iff₀' hl1] at h2
    calc |fderiv ℝ f y v| ≤ l ^ 2 / (1 - l) * localNorm f x v := h1
      _ ≤ l ^ 2 / (1 - l) * (localNorm f y v / (1 - l)) := by gcongr
      _ = _ := by field_simp
  rw [← fderiv_apply_newtonDir_div_localNorm]
  exact div_le_of_le_mul₀ (localNorm_nonneg _ _ _) (by positivity)
    ((le_abs_self _).trans (hbound _))

end SelfConcordantOn

/-- **The full Newton step** (Nesterov, Theorem 5.2.2, (5.2.6)). If `f` is self-concordant on `U`,
tends to infinity at the frontier of `U`, and its Newton decrement `λ(x)` at `x ∈ U` is less than
`1`, then the Newton point `x₊` lies in `U` and `λ(x₊) ≤ (λ(x) / (1 - λ(x)))²`. -/
theorem newtonMap_mem_and_newtonDecrement_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} (hf : SelfConcordantOn f U)
    (hbar : ∀ y ∈ frontier U, Tendsto f (𝓝[U] y) atTop) {x : E} (hx : x ∈ U)
    (hlam : newtonDecrement f x < 1) :
    newtonMap (fderiv ℝ f) x ∈ U ∧
      newtonDecrement f (newtonMap (fderiv ℝ f) x) ≤
        (newtonDecrement f x / (1 - newtonDecrement f x)) ^ 2 :=
  ⟨hf.newtonMap_mem hbar hx hlam,
    hf.newtonDecrement_newtonMap_le hx (hf.newtonMap_mem hbar hx hlam) hlam⟩

end TauCeti
