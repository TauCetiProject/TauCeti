/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Asymptotics
import TauCeti.Analysis.Calculus.LineDeriv.StrictFDeriv

/-!
# The Dennis–Moré characterization of superlinear convergence

Let `x_k → x⋆` be a sequence in a normed space `E`, driven by linear maps `B_k : E → F` through
the quasi-Newton equation `B_k s_k = -f(x_k)`, where `s_k = x_(k+1) - x_k`; for instance
`x_(k+1) = x_k - B_k⁻¹ f(x_k)` with `B_k` invertible. Let `f` be strictly differentiable at `x⋆`
with invertible derivative `A`, and let `x_k ≠ x⋆` for all large `k`. Dennis and Moré showed
that the convergence is superlinear and `x⋆` is a zero of `f` exactly when `B_k` approximates
`A` along the steps:

`‖x_(k+1) - x⋆‖ / ‖x_k - x⋆‖ → 0` and `f x⋆ = 0`  if and only if  `‖(B_k - A) s_k‖ / ‖s_k‖ → 0`.

The condition on the right constrains `B_k` only in the directions `s_k`, so it can hold without
`B_k` converging to `A`; it holds when `B_k → A`, since the quotient is at most `‖B_k - A‖`.

The proof rewrites `(B_k - A) s_k` as `(f(x_(k+1)) - f(x_k) - A s_k) - f(x_(k+1))`. Strict
differentiability makes the bracket `o(s_k)`, so the right side says `f(x_(k+1)) = o(s_k)`. This
forces `f x⋆ = 0`, since `s_k → 0`. Near a zero with invertible derivative, `‖f x‖` is comparable
with `‖x - x⋆‖`, and superlinear convergence makes `‖s_k‖` comparable with `‖x_k - x⋆‖`.

Strict differentiability at `x⋆` follows from a Gâteaux derivative near `x⋆` that is continuous
at `x⋆` (`TauCeti.hasStrictFDerivAt_of_hasLineDerivAt_of_continuousAt`), which is the hypothesis
of Dennis and Moré. Neither finite dimension, completeness, nor a convex domain is needed.

## Main results

* `HasStrictFDerivAt.superlinear_iff_dennisMore`: the characterization for a map strictly
  differentiable at `x⋆` and steps satisfying the quasi-Newton equation for all large `k`.
* `TauCeti.superlinear_iff_dennisMore`: the characterization in the form of Dennis and Moré, for
  a Gâteaux derivative continuous at `x⋆` and the iteration `x_(k+1) = x_k - B_k⁻¹ f(x_k)`.

## References

* J. E. Dennis, Jr. and J. J. Moré, *A characterization of superlinear convergence and its
  application to quasi-Newton methods*, Math. Comp. 28 (1974), 549–560, Lemma 2.1 and
  Theorem 2.2.
* J. E. Dennis, Jr. and J. J. Moré, *Quasi-Newton methods, motivation and theory*, SIAM Rev. 19
  (1977), 46–89, Theorem 3.1.
-/

public section

open Asymptotics Filter
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace HasStrictFDerivAt

variable {f : E → F} {A : E →L[𝕜] F} {xStar : E} {x : ℕ → E} {B : ℕ → E →L[𝕜] F}

/-- The core of the Dennis–Moré characterization, in little-o form: under its hypotheses,
`x_(k+1) - x⋆ = o(x_k - x⋆)` and `f x⋆ = 0` exactly when `f(x_(k+1)) = o(s_k)`. -/
private theorem isLittleO_and_eq_zero_iff (hf : HasStrictFDerivAt f A xStar)
    (hA : A.IsInvertible) (hlim : Tendsto x atTop (𝓝 xStar)) :
    ((fun k ↦ x (k + 1) - xStar) =o[atTop] (fun k ↦ x k - xStar) ∧ f xStar = 0) ↔
      (fun k ↦ f (x (k + 1))) =o[atTop] (fun k ↦ x (k + 1) - x k) := by
  obtain ⟨A, rfl⟩ := hA
  have hlim' : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 xStar) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  -- Near a zero, `f x - A (x - x⋆) = o(x - x⋆)`, evaluated along `x_(k+1)`.
  have hlin (hz : f xStar = 0) :
      (fun k ↦ f (x (k + 1)) - A (x (k + 1) - xStar)) =o[atTop] (fun k ↦ x (k + 1) - xStar) := by
    simpa [hz, Function.comp_def] using hf.hasFDerivAt.isLittleO.comp_tendsto hlim'
  -- The errors and the steps: `x_k - x⋆ - (x_(k+1) - x⋆) = -s_k`.
  have hdiff : ∀ k, x k - xStar - (x (k + 1) - xStar) = -(x (k + 1) - x k) := fun k ↦ by abel
  constructor
  · rintro ⟨hsup, hz⟩
    -- `f(x_(k+1)) = O(x_(k+1) - x⋆)`, which is `o(x_k - x⋆)`, which is `O(s_k)`.
    have hfO : (fun k ↦ f (x (k + 1))) =O[atTop] (fun k ↦ x (k + 1) - xStar) :=
      ((hlin hz).isBigO.add (A.isBigO_comp _ _)).congr_left fun k ↦ sub_add_cancel _ _
    have heO : (fun k ↦ x k - xStar) =O[atTop] (fun k ↦ x (k + 1) - x k) :=
      isBigO_neg_right.1 (hsup.right_isBigO_sub.congr_right hdiff)
    exact hfO.trans_isLittleO (hsup.trans_isBigO heO)
  · intro hg
    -- `f(x_(k+1)) → 0` because `s_k → 0`; by continuity `f x⋆ = 0`.
    have hs : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) := by
      simpa using hlim'.sub hlim
    have hz : f xStar = 0 :=
      tendsto_nhds_unique (hf.continuousAt.tendsto.comp hlim') (hg.trans_tendsto hs)
    -- `x_(k+1) - x⋆ = O(A (x_(k+1) - x⋆)) = O(f(x_(k+1))) = o(s_k)`.
    have hAe : (fun k ↦ x (k + 1) - xStar) =O[atTop] (fun k ↦ A (x (k + 1) - xStar)) :=
      A.isBigO_comp_rev _ _
    have hAg : (fun k ↦ A (x (k + 1) - xStar)) =O[atTop] (fun k ↦ f (x (k + 1))) :=
      ((hlin hz).trans_isBigO hAe).right_isBigO_add.congr_right fun k ↦ sub_add_cancel _ _
    have hes : (fun k ↦ x (k + 1) - xStar) =o[atTop] (fun k ↦ x (k + 1) - x k) :=
      hAe.trans_isLittleO (hAg.trans_isLittleO hg)
    -- Hence `s_k = O(x_k - x⋆)`, and `x_(k+1) - x⋆ = o(x_k - x⋆)`.
    have hsO : (fun k ↦ x (k + 1) - x k) =O[atTop] (fun k ↦ x k - xStar) :=
      isBigO_neg_right.1 (hes.right_isBigO_sub.congr_right fun k ↦ by abel)
    exact ⟨hes.trans_isBigO hsO, hz⟩

/-- **The Dennis–Moré characterization of superlinear convergence.** Let `f` be strictly
differentiable at `x⋆` with invertible derivative `A`, let `x_k → x⋆` with `x_k ≠ x⋆` for all
large `k`, and let the steps `s_k = x_(k+1) - x_k` satisfy the quasi-Newton equation
`B_k s_k = -f(x_k)` for all large `k`. Then `x_k → x⋆` superlinearly and `f x⋆ = 0` if and only
if `‖(B_k - A) s_k‖ / ‖s_k‖ → 0`. -/
theorem superlinear_iff_dennisMore (hf : HasStrictFDerivAt f A xStar) (hA : A.IsInvertible)
    (hstep : ∀ᶠ k in atTop, B k (x (k + 1) - x k) = -f (x k))
    (hlim : Tendsto x atTop (𝓝 xStar)) (hne : ∀ᶠ k in atTop, x k ≠ xStar) :
    (Tendsto (fun k ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖) atTop (𝓝 0) ∧ f xStar = 0) ↔
      Tendsto (fun k ↦ ‖(B k - A) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  -- The bracket `f(x_(k+1)) - f(x_k) - A s_k` is `o(s_k)` by strict differentiability.
  have hr : (fun k ↦ f (x (k + 1)) - f (x k) - A (x (k + 1) - x k)) =o[atTop]
      (fun k ↦ x (k + 1) - x k) :=
    hf.isLittleO.comp_tendsto ((hlim.comp (tendsto_add_atTop_nat 1)).prodMk_nhds hlim)
  -- By the quasi-Newton equation, `(B_k - A) s_k` is the bracket minus `f(x_(k+1))`.
  have hBs : (fun k ↦ (B k - A) (x (k + 1) - x k)) =ᶠ[atTop]
      fun k ↦ (f (x (k + 1)) - f (x k) - A (x (k + 1) - x k)) - f (x (k + 1)) := by
    filter_upwards [hstep] with k hk
    rw [sub_apply, hk]
    abel
  -- Both quotients tend to `0` exactly when the corresponding little-o relation holds.
  rw [← isLittleO_iff_tendsto' (f := fun k ↦ ‖x (k + 1) - xStar‖) (g := fun k ↦ ‖x k - xStar‖)
      (hne.mono fun k hk h ↦ absurd (sub_eq_zero.1 (norm_eq_zero.1 h)) hk),
    ← isLittleO_iff_tendsto' (f := fun k ↦ ‖(B k - A) (x (k + 1) - x k)‖)
      (g := fun k ↦ ‖x (k + 1) - x k‖)
      (.of_forall fun k h ↦ by rw [norm_eq_zero.1 h, map_zero, norm_zero]),
    isLittleO_norm_norm, isLittleO_norm_norm, isLittleO_congr hBs .rfl, hr.sub_iff_right]
  exact isLittleO_and_eq_zero_iff hf hA hlim

end HasStrictFDerivAt

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The Dennis–Moré characterization** (Dennis–Moré 1974, Theorem 2.2). Let `f` have a
Gâteaux derivative `f' z` at every `z` near `x⋆`, with `f'` continuous at `x⋆` and `f'(x⋆)`
invertible. Let `x_(k+1) = x_k - B_k⁻¹ f(x_k)` with every `B_k` invertible, `x_k → x⋆` and
`x_k ≠ x⋆` for all large `k`. Then `x_k → x⋆` superlinearly and `f x⋆ = 0` if and only if
`‖(B_k - f'(x⋆)) s_k‖ / ‖s_k‖ → 0`, where `s_k = x_(k+1) - x_k`.

Dennis and Moré assume the Gâteaux derivative on an open convex set `D` containing `x⋆` and every
`x_k`; this is used only near `x⋆`, which is the hypothesis here. -/
theorem superlinear_iff_dennisMore {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E} {x : ℕ → E}
    {B : ℕ → E →L[ℝ] F} (hf : ∀ᶠ z in 𝓝 xStar, ∀ h, HasLineDerivAt ℝ f (f' z h) z h)
    (hcont : ContinuousAt f' xStar) (hinv : (f' xStar).IsInvertible)
    (hB : ∀ k, (B k).IsInvertible) (hx : ∀ k, x (k + 1) = x k - (B k).inverse (f (x k)))
    (hlim : Tendsto x atTop (𝓝 xStar)) (hne : ∀ᶠ k in atTop, x k ≠ xStar) :
    (Tendsto (fun k ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖) atTop (𝓝 0) ∧ f xStar = 0) ↔
      Tendsto (fun k ↦ ‖(B k - f' xStar) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖) atTop
        (𝓝 0) :=
  (hasStrictFDerivAt_of_hasLineDerivAt_of_continuousAt hf hcont).superlinear_iff_dennisMore hinv
    (.of_forall fun k ↦ by rw [hx k, sub_sub_cancel_left, map_neg, (hB k).self_apply_inverse])
    hlim hne

end TauCeti
