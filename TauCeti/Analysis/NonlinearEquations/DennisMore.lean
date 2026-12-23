/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Calculus.LineDeriv.MeanValue

/-!
# The Dennis–Moré characterization of superlinear convergence

Let `f : E → F` be differentiable at `x⋆` with invertible derivative `A = f'(x⋆)`, and let
`x_{k+1} = x_k - B_k⁻¹ f(x_k)` be a quasi-Newton sequence driven by arbitrary invertible
continuous linear maps `B_k`, converging to `x⋆`. With the steps `s_k = x_{k+1} - x_k`, the theorem
of Dennis and Moré says that the convergence is superlinear and `x⋆` is a zero of `f` if and only
if the maps `B_k` approximate `A` along the steps:

`‖x_{k+1} - x⋆‖ / ‖x_k - x⋆‖ → 0` and `f x⋆ = 0` if and only if `‖(B_k - A) s_k‖ / ‖s_k‖ → 0`.

The condition on the right constrains `B_k` only in the directions `s_k`, so it can hold without
`B_k → A`; this is what makes it the convergence criterion for secant methods such as Broyden's.

Both directions rest on the identity
`(B_k - A) s_k = -(f(x_k) - f(x⋆) - A (x_k - x⋆)) - A (x_{k+1} - x⋆) - f(x⋆)`,
which follows from `B_k s_k = -f(x_k)`, and on `f(x_k) - f(x⋆) - A (x_k - x⋆) = o(‖x_k - x⋆‖)`.
Since only this expansion about `x⋆` enters, Fréchet differentiability at `x⋆` alone suffices:
no derivative is needed at other points, and `E` need not be complete or finite-dimensional.
The source assumes Gâteaux derivatives `f' z` near `x⋆` with `f'` continuous at `x⋆`; these make
`f` strictly differentiable at `x⋆` (`TauCeti.hasStrictFDerivAt_of_hasLineDerivAt_of_continuousAt`),
so its hypotheses imply the ones used here. Division is Lean's, with `a / 0 = 0`, so neither
quotient needs a side condition: when some `x_k = x⋆` is a zero of `f`, the sequence stays at `x⋆`
and both quotients vanish from there on.

## Main results

* `TauCeti.dennisMore_of_superlinear`: superlinear convergence to a zero gives the Dennis–Moré
  condition; this direction needs no invertibility.
* `TauCeti.superlinear_of_dennisMore`: the Dennis–Moré condition gives a zero and superlinear
  convergence.
* `TauCeti.superlinear_iff_dennisMore`: the Dennis–Moré characterization.
* `TauCeti.superlinear_iff_dennisMore_of_hasLineDerivAt`: the characterization under the original
  hypotheses, Gâteaux derivatives near `x⋆` continuous at `x⋆`.

## References

* J. E. Dennis, Jr. and J. J. Moré, *A characterization of superlinear convergence and its
  application to quasi-Newton methods*, Math. Comp. 28 (1974), 549–560, Theorem 2.2.
* J. E. Dennis, Jr. and J. J. Moré, *Quasi-Newton methods, motivation and theory*, SIAM Rev. 19
  (1977), 46–89, Theorem 3.1.
-/

public section

open Asymptotics ContinuousLinearMap Filter
open scoped Topology

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The Dennis–Moré identity: if `B (v - u) = -f u`, then
`(B - A) (v - u) = -(f u - f x⋆ - A (u - x⋆)) - A (v - x⋆) - f x⋆`. -/
private lemma sub_apply_sub_eq {f : E → F} {A B : E →L[𝕜] F} {u v xStar : E}
    (h : B (v - u) = -f u) :
    (B - A) (v - u) = -(f u - f xStar - A (u - xStar)) - A (v - xStar) - f xStar := by
  have hsplit : v - u = (v - xStar) - (u - xStar) := by abel
  rw [sub_apply, h, hsplit, map_sub A]
  abel

/-- A quasi-Newton step with invertible `B` satisfies `B s = -f x`. -/
private lemma apply_sub_eq_neg {f : E → F} {B : E →L[𝕜] F} {u v : E} (hB : B.IsInvertible)
    (h : v = u - B.inverse (f u)) : B (v - u) = -f u := by
  rw [h, sub_sub_cancel_left, map_neg, hB.self_apply_inverse]

/-- If `‖x_{k+1} - x⋆‖ / ‖x_k - x⋆‖ → 0` and the sequence stays at `x⋆` once it reaches it, then
eventually the error at least halves at every step, and `x_k → x⋆`. -/
private lemma eventually_le_half_and_tendsto {x : ℕ → E} {xStar : E}
    (hstay : ∀ k, x k = xStar → x (k + 1) = xStar)
    (hr : Tendsto (fun k ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖) atTop (𝓝 0)) :
    (∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ ‖x k - xStar‖ / 2) ∧ Tendsto x atTop (𝓝 xStar) := by
  have hhalf : ∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ ‖x k - xStar‖ / 2 := by
    filter_upwards [hr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
    rcases eq_or_ne (x k) xStar with he | he
    · simp [hstay k he, he]
    · rw [div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 he))] at hk
      linarith
  refine ⟨hhalf, tendsto_iff_norm_sub_tendsto_zero.2 (summable_of_ratio_norm_eventually_le
    (f := fun k ↦ ‖x k - xStar‖) (r := 1 / 2) (by norm_num) ?_).tendsto_atTop_zero⟩
  filter_upwards [hhalf] with k hk
  simp only [norm_norm]
  linarith

/-- **Superlinear convergence gives the Dennis–Moré condition.** Let `f` be differentiable at `x⋆`
with derivative `A` and `f x⋆ = 0`, and let `x_{k+1} = x_k - B_k⁻¹ f(x_k)` with
`‖x_{k+1} - x⋆‖ / ‖x_k - x⋆‖ → 0`. Then `‖(B_k - A) s_k‖ / ‖s_k‖ → 0` for the steps
`s_k = x_{k+1} - x_k`. Neither `A` nor the `B_k` need be invertible, and `x_k → x⋆` follows. -/
theorem dennisMore_of_superlinear {f : E → F} {A : E →L[𝕜] F} {xStar : E} {x : ℕ → E}
    {B : ℕ → E →L[𝕜] F} (hf : HasFDerivAt f A xStar)
    (hx : ∀ k, x (k + 1) = x k - (B k).inverse (f (x k)))
    (hr : Tendsto (fun k ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖) atTop (𝓝 0))
    (hzero : f xStar = 0) :
    Tendsto (fun k ↦ ‖(B k - A) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  -- At `x_k = x⋆` the step vanishes; otherwise the error eventually at least halves.
  have hs0 (k : ℕ) (he : x k = xStar) : x (k + 1) - x k = 0 := by
    rw [hx k, sub_sub_cancel_left, neg_eq_zero, he, hzero, map_zero]
  obtain ⟨hhalf, hlim⟩ := eventually_le_half_and_tendsto
    (fun k he ↦ by rw [← he]; exact sub_eq_zero.1 (hs0 k he)) hr
  -- The remainder `ρ_k = f(x_k) - f(x⋆) - A (x_k - x⋆)` is `o(‖x_k - x⋆‖)`.
  set ρ : ℕ → ℝ := fun k ↦ ‖f (x k) - f xStar - A (x k - xStar)‖
  have hρ : ρ =o[atTop] (fun k ↦ ‖x k - xStar‖) :=
    (hf.isLittleO.comp_tendsto hlim).norm_left.norm_right
  have hbound : Tendsto (fun k ↦ 2 * (ρ k / ‖x k - xStar‖ +
      ‖A‖ * (‖x (k + 1) - xStar‖ / ‖x k - xStar‖))) atTop (𝓝 0) := by
    simpa using (hρ.tendsto_div_nhds_zero.add (hr.const_mul ‖A‖)).const_mul 2
  refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_ hbound
  filter_upwards [hhalf] with k hk
  -- The step vanishes when `B_k` is not invertible or `x_k = x⋆`, and then so does the quotient.
  by_cases hk₀ : (B k).IsInvertible ∧ x k ≠ xStar
  swap
  · have hs : x (k + 1) - x k = 0 := by
      rcases not_and_or.1 hk₀ with hBk | he
      · rw [hx k, sub_sub_cancel_left, neg_eq_zero, inverse_of_not_isInvertible hBk, zero_apply]
      · exact hs0 k (not_not.1 he)
    rw [hs, norm_zero, div_zero]
    positivity
  obtain ⟨hBk, he⟩ := hk₀
  -- Otherwise `‖s_k‖ ≥ ‖x_k - x⋆‖ / 2`, while `‖(B_k - A) s_k‖ ≤ ρ_k + ‖A‖ ‖x_{k+1} - x⋆‖` by the
  -- Dennis–Moré identity.
  have hsk : ‖x k - xStar‖ / 2 ≤ ‖x (k + 1) - x k‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (x k) (x (k + 1)) xStar
    rw [norm_sub_rev (x k) (x (k + 1))] at this
    linarith
  have hnum : ‖(B k - A) (x (k + 1) - x k)‖ ≤ ρ k + ‖A‖ * ‖x (k + 1) - xStar‖ := by
    simp only [ρ]
    rw [sub_apply_sub_eq (apply_sub_eq_neg hBk (hx k)), hzero, sub_zero, sub_zero]
    exact (norm_sub_le _ _).trans (by rw [norm_neg]; gcongr; exact A.le_opNorm _)
  have hepos : 0 < ‖x k - xStar‖ := norm_pos_iff.2 (sub_ne_zero.2 he)
  calc ‖(B k - A) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖
      ≤ (ρ k + ‖A‖ * ‖x (k + 1) - xStar‖) / (‖x k - xStar‖ / 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hsk
    _ = _ := by field_simp

/-- Under the Dennis–Moré condition, `‖f(x_k)‖ ≤ (q_k + ‖A‖) ‖s_k‖` for the quotient `q_k` and
the step `s_k`, so `f(x_k) → 0` and the limit `x⋆` is a zero of `f`. -/
private lemma apply_eq_zero_of_dennisMore {f : E → F} {A : E →L[𝕜] F} {xStar : E} {x : ℕ → E}
    {B : ℕ → E →L[𝕜] F} (hf : ContinuousAt f xStar) (hB : ∀ k, (B k).IsInvertible)
    (hx : ∀ k, x (k + 1) = x k - (B k).inverse (f (x k))) (hlim : Tendsto x atTop (𝓝 xStar))
    (hq : Tendsto (fun k ↦ ‖(B k - A) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖) atTop (𝓝 0)) :
    f xStar = 0 := by
  have hsto : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) := by
    simpa using (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
  have hbd : Tendsto (fun k ↦ (‖(B k - A) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖ + ‖A‖) *
      ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    simpa using (hq.add (tendsto_const_nhds (x := ‖A‖))).mul hsto.norm
  refine tendsto_nhds_unique (hf.tendsto.comp hlim)
    (squeeze_zero_norm (f := fun k ↦ f (x k)) (fun k ↦ ?_) hbd)
  -- `f(x_k) = -(B_k - A) s_k - A s_k`.
  have hfk : f (x k) = -((B k - A) (x (k + 1) - x k)) - A (x (k + 1) - x k) := by
    rw [sub_apply, apply_sub_eq_neg (hB k) (hx k)]
    abel
  rw [hfk, add_mul, div_mul_cancel_of_imp fun h ↦ by rw [norm_eq_zero.1 h, map_zero, norm_zero]]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  gcongr
  exact A.le_opNorm _

/-- **The Dennis–Moré condition gives superlinear convergence.** Let `f` be differentiable at `x⋆`
with invertible derivative `A`, and let `x_{k+1} = x_k - B_k⁻¹ f(x_k)` for invertible `B_k`, with
`x_k → x⋆`. If `‖(B_k - A) s_k‖ / ‖s_k‖ → 0` for the steps `s_k = x_{k+1} - x_k`, then `x⋆` is a
zero of `f` and the convergence is superlinear. -/
theorem superlinear_of_dennisMore {f : E → F} {A : E →L[𝕜] F} {xStar : E} {x : ℕ → E}
    {B : ℕ → E →L[𝕜] F} (hf : HasFDerivAt f A xStar) (hA : A.IsInvertible)
    (hB : ∀ k, (B k).IsInvertible) (hx : ∀ k, x (k + 1) = x k - (B k).inverse (f (x k)))
    (hlim : Tendsto x atTop (𝓝 xStar))
    (hq : Tendsto (fun k ↦ ‖(B k - A) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖) atTop (𝓝 0) ∧ f xStar = 0 := by
  have hzero := apply_eq_zero_of_dennisMore hf.continuousAt hB hx hlim hq
  refine ⟨?_, hzero⟩
  set q : ℕ → ℝ := fun k ↦ ‖(B k - A) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖
  have hq0 (k : ℕ) : 0 ≤ q k := by positivity
  set ρ : ℕ → ℝ := fun k ↦ ‖f (x k) - f xStar - A (x k - xStar)‖
  have hρ : ρ =o[atTop] (fun k ↦ ‖x k - xStar‖) :=
    (hf.isLittleO.comp_tendsto hlim).norm_left.norm_right
  -- `‖h‖ ≤ M ‖A h‖` with `M = ‖A⁻¹‖`; by the Dennis–Moré identity
  -- `A (x_{k+1} - x⋆) = -(f(x_k) - f(x⋆) - A (x_k - x⋆)) - (B_k - A) s_k`, so
  -- `‖x_{k+1} - x⋆‖ ≤ M (ρ_k + q_k (‖x_k - x⋆‖ + ‖x_{k+1} - x⋆‖))`.
  set M := ‖A.inverse‖
  have hstep (k : ℕ) : ‖x (k + 1) - xStar‖ ≤
      M * (ρ k + q k * (‖x k - xStar‖ + ‖x (k + 1) - xStar‖)) := by
    conv_lhs => rw [← hA.inverse_apply_self (x (k + 1) - xStar)]
    refine (A.inverse.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have hAe : A (x (k + 1) - xStar) =
        -(f (x k) - f xStar - A (x k - xStar)) - (B k - A) (x (k + 1) - x k) := by
      rw [sub_apply_sub_eq (apply_sub_eq_neg (hB k) (hx k)), hzero]
      abel
    rw [hAe]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    gcongr
    rw [← div_mul_cancel_of_imp (a := ‖(B k - A) (x (k + 1) - x k)‖) (b := ‖x (k + 1) - x k‖)
      fun h ↦ by rw [norm_eq_zero.1 h, map_zero, norm_zero]]
    refine mul_le_mul_of_nonneg_left ?_ (hq0 k)
    have := norm_sub_le (x (k + 1) - xStar) (x k - xStar)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  -- Eventually `M q_k ≤ 1 / 2`, so `‖x_{k+1} - x⋆‖ ≤ 2 M (ρ_k + q_k ‖x_k - x⋆‖) = o(‖x_k - x⋆‖)`.
  have hqe : (fun k ↦ q k * ‖x k - xStar‖) =o[atTop] (fun k ↦ ‖x k - xStar‖) := by
    simpa only [one_mul] using
      ((isLittleO_one_iff ℝ).2 hq).mul_isBigO (isBigO_refl (fun k ↦ ‖x k - xStar‖) atTop)
  have hO : (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] (fun k ↦ ρ k + q k * ‖x k - xStar‖) := by
    refine IsBigO.of_bound (2 * M) ?_
    filter_upwards [(hq.const_mul M).eventually (ge_mem_nhds (by norm_num : M * 0 < 1 / 2))]
      with k hk
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by have := hq0 k; positivity)]
    nlinarith [hstep k, hq0 k, norm_nonneg (x k - xStar), norm_nonneg (x (k + 1) - xStar),
      norm_nonneg A.inverse, (norm_nonneg _ : 0 ≤ ρ k)]
  simpa using (hO.trans_isLittleO (hρ.add hqe)).tendsto_div_nhds_zero

/-- **The Dennis–Moré characterization of superlinear convergence** (Dennis–Moré 1974,
Theorem 2.2). Let `f` be differentiable at `x⋆` with invertible derivative `A`, and let
`x_{k+1} = x_k - B_k⁻¹ f(x_k)` for invertible `B_k`, with `x_k → x⋆`. Then the convergence is
superlinear and `f x⋆ = 0` if and only if `‖(B_k - A) s_k‖ / ‖s_k‖ → 0` for the steps
`s_k = x_{k+1} - x_k`. -/
theorem superlinear_iff_dennisMore {f : E → F} {A : E →L[𝕜] F} {xStar : E} {x : ℕ → E}
    {B : ℕ → E →L[𝕜] F} (hf : HasFDerivAt f A xStar) (hA : A.IsInvertible)
    (hB : ∀ k, (B k).IsInvertible) (hx : ∀ k, x (k + 1) = x k - (B k).inverse (f (x k)))
    (hlim : Tendsto x atTop (𝓝 xStar)) :
    (Tendsto (fun k ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖) atTop (𝓝 0) ∧ f xStar = 0) ↔
      Tendsto (fun k ↦ ‖(B k - A) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
  ⟨fun h ↦ dennisMore_of_superlinear hf hx h.1 h.2,
    superlinear_of_dennisMore hf hA hB hx hlim⟩

/-- **The Dennis–Moré characterization for Gâteaux derivatives** (Dennis–Moré 1974,
Theorem 2.2, in its original hypotheses). Let `f` have directional derivative `f' z v` in every
direction `v` at every point `z` near `x⋆`, with `f'` continuous at `x⋆` and `f' x⋆` invertible,
and let `x_{k+1} = x_k - B_k⁻¹ f(x_k)` for invertible `B_k`, with `x_k → x⋆`. Then the
convergence is superlinear and `f x⋆ = 0` if and only if `‖(B_k - f' x⋆) s_k‖ / ‖s_k‖ → 0` for
the steps `s_k = x_{k+1} - x_k`. -/
theorem superlinear_iff_dennisMore_of_hasLineDerivAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {f' : E → E →L[ℝ] F} {xStar : E} {x : ℕ → E} {B : ℕ → E →L[ℝ] F}
    (hf : ∀ᶠ z in 𝓝 xStar, ∀ v, HasLineDerivAt ℝ f (f' z v) z v) (hcont : ContinuousAt f' xStar)
    (hinv : (f' xStar).IsInvertible) (hB : ∀ k, (B k).IsInvertible)
    (hx : ∀ k, x (k + 1) = x k - (B k).inverse (f (x k))) (hlim : Tendsto x atTop (𝓝 xStar)) :
    (Tendsto (fun k ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖) atTop (𝓝 0) ∧ f xStar = 0) ↔
      Tendsto (fun k ↦ ‖(B k - f' xStar) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖) atTop
        (𝓝 0) :=
  superlinear_iff_dennisMore
    (hasStrictFDerivAt_of_hasLineDerivAt_of_continuousAt hf hcont).hasFDerivAt hinv hB hx hlim

end TauCeti
