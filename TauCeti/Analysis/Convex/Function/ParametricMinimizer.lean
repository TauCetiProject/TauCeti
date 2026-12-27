/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Lipschitz dependence of the minimizer of a strongly convex family

Let `g : Λ × W → ℝ` be a family of objectives on a real normed space `W`, indexed by a parameter
`l` in a pseudometric space `Λ`, and let `w l` minimize the slice `g (l, ·)` for every `l`. If
every slice is `μ`-strongly convex with `μ > 0` and the derivatives of the slices depend
`C`-Lipschitz continuously on the parameter, uniformly in the point where they are taken, then
`w` is Lipschitz with constant `C / μ` (`TauCeti.norm_argmin_sub_le`).

This is the first regularity estimate for the inner solution of a bilevel problem with a strongly
convex inner problem: it controls how far the weights move when the hyperparameter moves. The
derivatives are data `G l v` with `HasFDerivAt` at every point, so the Lipschitz hypothesis is a
statement about true derivatives, and no second derivative of `g` enters.

The estimate is Ghadimi and Wang,
[Approximation Methods for Bilevel Programming](https://arxiv.org/abs/1802.02246), Lemma 2.2(b),
there in `ℝᵐ` with a bound on the mixed second derivative and a proof through the derivative of
`w`. Here the two minimizers are compared directly: the derivative of `g (l', ·)` is strongly
monotone (`StrongConvexOn.le_sub_apply_of_hasFDerivWithinAt`), it vanishes at `w l'`, and at `w l`
it equals its difference from the derivative of `g (l, ·)`, which vanishes there.
-/

public section

open Set

namespace TauCeti

variable {Λ W : Type*} [PseudoMetricSpace Λ] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The minimizer of a strongly convex family is Lipschitz in the parameter.** Let every slice
`g (l, ·)` be `μ`-strongly convex with `0 < μ`, with derivative `G l v` at every point `v`, and let
these derivatives satisfy `‖G l v - G l' v‖ ≤ C * dist l l'`. If `w l` minimizes `g (l, ·)` for
every `l`, then `‖w l - w l'‖ ≤ C / μ * dist l l'`. -/
theorem norm_argmin_sub_le {g : Λ × W → ℝ} {μ C : ℝ} (hμ : 0 < μ)
    (hg : ∀ l, StrongConvexOn univ μ fun v ↦ g (l, v)) {G : Λ → W → StrongDual ℝ W}
    (hG : ∀ l v, HasFDerivAt (fun v ↦ g (l, v)) (G l v) v)
    (hC : ∀ l l' v, ‖G l v - G l' v‖ ≤ C * dist l l') {w : Λ → W}
    (hw : ∀ l, IsMinOn (fun v ↦ g (l, v)) univ (w l)) (l l' : Λ) :
    ‖w l - w l'‖ ≤ C / μ * dist l l' := by
  set a := w l
  set b := w l'
  -- Fermat's rule at the minimizers `a` of `g (l, ·)` and `b` of `g (l', ·)`.
  have ha : G l a = 0 := ((hw l).isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero (hG l a)
  have hb : G l' b = 0 := ((hw l').isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero (hG l' b)
  -- Strong monotonicity of the derivative of `g (l', ·)` between `a` and `b`.
  have hmono : μ * ‖a - b‖ ^ 2 ≤ (G l' a - G l a) (a - b) := by
    simpa only [ha, hb, sub_zero] using (hg l').le_sub_apply_of_hasFDerivWithinAt (mem_univ a)
      (mem_univ b) (hG l' a).hasFDerivWithinAt (hG l' b).hasFDerivWithinAt
  have hd : ‖G l' a - G l a‖ ≤ C * dist l l' := by
    rw [norm_sub_rev]
    exact hC l l' a
  have hle : μ * ‖a - b‖ ^ 2 ≤ C * dist l l' * ‖a - b‖ :=
    hmono.trans ((le_abs_self _).trans (((G l' a - G l a).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))))
  have hCd : 0 ≤ C * dist l l' := (norm_nonneg _).trans hd
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
  rcases (norm_nonneg (a - b)).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact hCd
  · nlinarith only [hle, h0]

end TauCeti
