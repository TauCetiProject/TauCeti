/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The mean value theorem for iterated forward differences

Iterated forward differences commute with differentiation, and the `k`-th forward difference with
step `h ≥ 0` of a function `f` of class `C^k` is `hᵏ` times a value of the `k`-th derivative:
`Δₕᵏ f(x) = hᵏ f⁽ᵏ⁾(ξ)` for some `ξ ∈ [x, x + k h]`, if `f` is real-valued. This compares the
difference quotients `Δₕᵏ f / hᵏ` with derivatives, for instance in the derivatives of Bernstein
polynomials. For `f` with values in a real normed space there is no such `ξ` in general, but the
mean value inequality `‖Δₕᵏ f(x)‖ ≤ hᵏ B` holds for a bound `B` of the `k`-th derivative on
`[x, x + k h]`; here the successive derivatives of `f` are given as a sequence of functions. The
derivatives are taken within a set containing `[x, x + k h]`, or within `[x, x + k h]` itself in the
mean value inequality, so `f` need not be differentiable beyond the ends of the interval.

## Main statements

* `HasDerivWithinAt.fwdDiff_iter`: the derivative of `Δₕᵏ f` is `Δₕᵏ f'`.
* `ContDiffOn.exists_fwdDiff_iter_eq`: the mean value theorem for iterated forward differences.
* `TauCeti.norm_fwdDiff_iter_le_of_forall_hasDerivWithinAt`: the mean value inequality for iterated
  forward differences of vector-valued functions.

## References

* J. de Villiers, *Mathematics of Approximation*, Mathematics Textbooks for Science and
  Engineering 1, Atlantis Press, 2012, Theorem 2.1.2.
-/

public section

open Set
open scoped fwdDiff

/-- Iterated forward differences commute with differentiation: if `f` has derivative `f' (x + j h)`
within `s` at each of the points `x + j h`, `j ≤ k`, and translation by each `j h` maps `t` into
`s`, then `Δₕᵏ f` has derivative `Δₕᵏ f' x` within `t` at `x`. -/
theorem HasDerivWithinAt.fwdDiff_iter {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f f' : 𝕜 → E} {s t : Set 𝕜} {x h : 𝕜} {k : ℕ}
    (hf : ∀ j ≤ k, HasDerivWithinAt f (f' (x + j • h)) s (x + j • h))
    (hst : ∀ j ≤ k, MapsTo (fun y ↦ y + j • h) t s) :
    HasDerivWithinAt (Δ_[h]^[k] f) (Δ_[h]^[k] f' x) t x := by
  rw [funext (fwdDiff_iter_eq_sum_shift h f k), fwdDiff_iter_eq_sum_shift]
  refine HasDerivWithinAt.fun_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Finset.mem_range_succ_iff.1 hj
  simpa [Function.comp_def, Pi.smul_def] using (HasDerivWithinAt.scomp x (hf j hjk)
    ((hasDerivWithinAt_id x t).add_const (j • h)) (hst j hjk)).const_smul
      ((-1 : ℤ) ^ (k - j) * k.choose j)

/-- **The mean value theorem for iterated forward differences.** If `f` is of class `C^k` on a set
`s` with unique derivatives that contains `[x, x + k h]`, where `h ≥ 0`, then
`Δₕᵏ f(x) = hᵏ f⁽ᵏ⁾(ξ)` for some `ξ ∈ [x, x + k h]`, with the `k`-th derivative taken within
`s`. -/
theorem ContDiffOn.exists_fwdDiff_iter_eq {f : ℝ → ℝ} {s : Set ℝ} {k : ℕ} {x h : ℝ}
    (hf : ContDiffOn ℝ k f s) (hs : UniqueDiffOn ℝ s) (hh : 0 ≤ h) (hsub : Icc x (x + k * h) ⊆ s) :
    ∃ ξ ∈ Icc x (x + k * h), Δ_[h]^[k] f x = h ^ k * iteratedDerivWithin k f s ξ := by
  induction k generalizing f x with
  | zero => exact ⟨x, by simp, by simp⟩
  | succ k ih =>
    rcases hh.eq_or_lt with rfl | hh
    · exact ⟨x, by simp, by simp [Function.iterate_succ_apply', fwdDiff]⟩
    push_cast at hf hsub ⊢
    have hd := hf.differentiableOn (by simp)
    have hmem {y : ℝ} (hy : y ∈ Icc x (x + h)) {j : ℕ} (hj : j ≤ k) :
        y + j • h ∈ Icc x (x + (k + 1) * h) := by
      have hjk : (j : ℝ) * h ≤ k * h := by gcongr
      rw [nsmul_eq_mul]
      exact ⟨by linarith [hy.1, mul_nonneg j.cast_nonneg hh.le], by linarith [hy.2]⟩
    -- the `k`-th difference `Δₕᵏ f` is differentiable on `[x, x + h]`, with derivative `Δₕᵏ f'`
    have hderiv : ∀ y ∈ Icc x (x + h), HasDerivWithinAt (Δ_[h]^[k] f)
        (Δ_[h]^[k] (derivWithin f s) y) (Icc x (x + h)) y := fun y hy ↦
      HasDerivWithinAt.fwdDiff_iter (fun j hj ↦ (hd _ (hsub (hmem hy hj))).hasDerivWithinAt)
        fun j hj z hz ↦ hsub (hmem hz hj)
    obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (Δ_[h]^[k] f)
      (Δ_[h]^[k] (derivWithin f s)) (lt_add_of_pos_right x hh)
      (fun y hy ↦ (hderiv y hy).continuousWithinAt)
      fun y hy ↦ (hderiv y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
    have hηsub : Icc η (η + k * h) ⊆ Icc x (x + (k + 1) * h) :=
      Icc_subset_Icc hη.1.le (by linarith [hη.2])
    obtain ⟨ξ, hξ, hξ'⟩ := ih (hf.derivWithin hs le_rfl) (hηsub.trans hsub)
    refine ⟨ξ, hηsub hξ, ?_⟩
    rw [add_sub_cancel_left, eq_div_iff hh.ne', hξ', ← iteratedDerivWithin_succ'] at hslope
    rw [Function.iterate_succ_apply', fwdDiff, ← hslope]
    ring

namespace TauCeti

/-- **The mean value inequality for iterated forward differences.** Let `f 0, …, f k` be functions
on `ℝ` with values in a real normed space such that `f (i + 1)` is the derivative of `f i` within
`[x, x + k h]` for `i < k`. If `h ≥ 0` and `‖f k‖ ≤ B` on `[x, x + k h]`, then
`‖Δₕᵏ (f 0) x‖ ≤ hᵏ B`. -/
theorem norm_fwdDiff_iter_le_of_forall_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℕ → ℝ → E} {k : ℕ} {x h B : ℝ}
    (hf : ∀ i < k, ∀ y ∈ Icc x (x + k * h),
      HasDerivWithinAt (f i) (f (i + 1) y) (Icc x (x + k * h)) y)
    (hh : 0 ≤ h) (hB : ∀ y ∈ Icc x (x + k * h), ‖f k y‖ ≤ B) :
    ‖Δ_[h]^[k] (f 0) x‖ ≤ h ^ k * B := by
  induction k generalizing f B with
  | zero => simpa using hB x (by simp)
  | succ k ih =>
    have hmem {y : ℝ} (hy : y ∈ Icc x (x + k * h)) {j : ℕ} (hj : j ≤ 1) :
        y + j • h ∈ Icc x (x + (k + 1 : ℕ) * h) := by
      have hjh : (j : ℝ) * h ≤ h := mul_le_of_le_one_left hh (by exact_mod_cast hj)
      rw [nsmul_eq_mul]
      push_cast
      exact ⟨by linarith [hy.1, mul_nonneg j.cast_nonneg hh], by linarith [hy.2]⟩
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    refine ih (f := fun i ↦ Δ_[h] (f i)) (fun i hi y hy ↦ ?_) fun y hy ↦ ?_
    · exact HasDerivWithinAt.fwdDiff_iter (k := 1)
        (fun j hj ↦ hf i (hi.trans k.lt_succ_self) _ (hmem hy hj)) fun j hj z hz ↦ hmem hz hj
    · have hy' : Icc y (y + h) ⊆ Icc x (x + (k + 1 : ℕ) * h) :=
        Icc_subset_Icc hy.1 (by simpa using (hmem hy le_rfl).2)
      have := (convex_Icc y (y + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz ↦ (hf k k.lt_succ_self z (hy' hz)).mono hy') (fun z hz ↦ hB z (hy' hz))
        (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
      simpa [fwdDiff, abs_of_nonneg hh, mul_comm] using this

end TauCeti
