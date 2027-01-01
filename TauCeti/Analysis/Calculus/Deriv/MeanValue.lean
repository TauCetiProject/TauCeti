/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Mean value theorem and monotonicity

Mathlib's `monotoneOn_of_hasDerivWithinAt_nonneg` asks for continuity on a convex set `D ⊆ ℝ` and
for derivatives within `interior D` at each interior point
(`HasDerivWithinAt f (f' x) (interior D) x`). When the function has a derivative (`HasDerivAt`)
at every point of `D`, both hypotheses follow, and `TauCeti.monotoneOn_of_hasDerivAt_nonneg`
packages this common special case; as in Mathlib, the derivative need only be nonnegative on
`interior D`. `TauCeti.antitoneOn_of_hasDerivAt_nonpos` is the antitone counterpart for a
nonpositive derivative, `TauCeti.strictMonoOn_of_hasDerivAt_pos` is the strict analogue, and
`TauCeti.strictMonoOn_Icc_of_hasDerivAt_pos` its variant for a closed interval `[a, b]`, which
asks for a derivative only on the open interval `(a, b)` and for continuity on `[a, b]`.

`TauCeti.exists_derivWithin_Icc_eq_slope` is the mean value theorem for a function differentiable
on a closed interval `[l, r]`, with the derivative taken within `[l, r]` and the two points of
`[l, r]` in either order.

If `f` is continuous on `[a, b]` and has at every point of `(a, b)` a derivative (`HasDerivAt`)
lying in a nonempty set `s`, then for all `u, v ∈ [a, b]` some `d ∈ s` satisfies
`f v - f u = d * (v - u)` (`TauCeti.exists_mem_sub_eq_mul_sub_of_hasDerivAt`); for `u ≠ v` this
says that the secant slope lies in `s`, and for `u = v` every `d ∈ s` works. Unlike
`TauCeti.exists_derivWithin_Icc_eq_slope`, it asks only for continuity on `[a, b]` and for
derivatives on the open interval `(a, b)`, places the slope in an arbitrary set `s` instead of
equating it with a derivative value, and covers `u = v`.

## Main results

* `Convex.exists_lipschitzOnWith_of_hasDerivWithinAt`: a continuous derivative within
  a compact convex set gives a Lipschitz bound there.
* `TauCeti.monotoneOn_of_hasDerivAt_nonneg`: monotonicity from a nonnegative derivative.
* `TauCeti.antitoneOn_of_hasDerivAt_nonpos`: antitonicity from a nonpositive derivative.
* `TauCeti.le_of_hasDerivAt_le`: if `f` and `g` are continuous on a convex set, `f' ≤ g'` on its
  interior and `f a ≤ g a`, then `f ≤ g` on the part of the set to the right of `a`.
* `TauCeti.strictMonoOn_of_hasDerivAt_pos`: strict monotonicity from a positive derivative.
* `TauCeti.strictMonoOn_Icc_of_hasDerivAt_pos`: strict monotonicity on `[a, b]` from a positive
  derivative on `(a, b)`.
* `TauCeti.pos_of_hasDerivAt_pos`, `TauCeti.neg_of_hasDerivAt_neg`: a function vanishing at `0`
  with positive (negative) derivative on `(0, ∞)` is positive (negative) there.
* `TauCeti.le_of_tendsto_endpoints_of_deriv_ge`: a vanishing lower error bound for derivatives
  orders the limiting endpoint values.
* `TauCeti.mem_Icc_of_derivWithin_ne_zero`: a nonzero derivative within `[l, r]` lies in `[l, r]`.
* `TauCeti.derivWithin_ne_zero_of_abs_div_le`: a curvature bound prevents the derivative from
  vanishing on `[l, r]`.
* `TauCeti.exists_derivWithin_Icc_eq_slope`: the slope of `f` between two distinct points of
  `[l, r]` is the derivative of `f` within `[l, r]` at some point of `[l, r]`.
* `TauCeti.sub_le_of_hasDerivAt_deriv_le`: an upper second-derivative bound controls
  the increase over an interval `[a, b]` when the initial derivative vanishes.
* `TauCeti.add_mul_sub_le_of_hasDerivAt_of_hasDerivAt_nonneg`: if `F' = P` and `P' = Q ≥ 0` on
  `(a, t)` with `F`, `P` continuous on `[a, t]` and `a ≤ t`, then `F(a) + P(a) (t - a) ≤ F(t)`.
* `TauCeti.sub_add_sub_mul_sub_le_sub_of_hasDerivAt_of_hasDerivAt_le`: if `u'' ≤ v''` on `(a, t)`
  with `u`, `u'`, `v`, `v'` continuous on `[a, t]` and `a ≤ t`, then `v - u` lies at `t` on or
  above its tangent at `a`.
* `TauCeti.exists_hasDerivAt_add_sub_two_mul_eq`: the mean value theorem for second differences.
* `TauCeti.abs_add_sub_two_mul_add_le`: a second derivative bounded by `M` on `(a, b]` bounds the
  second differences `K (x + h) - 2 K x + K (x - h)` on `[a, b]` by `M h²`.
* `TauCeti.exists_mem_sub_eq_mul_sub_of_hasDerivAt`: if `f` is continuous on `[a, b]` with
  derivative in a nonempty set `s` at every point of `(a, b)`, then for all `u, v ∈ [a, b]` some
  `d ∈ s` satisfies `f v - f u = d * (v - u)`.
* `TauCeti.mul_abs_sub_le_abs_sub_of_le_abs_deriv`: if `|f'| ≥ m` on the line, then
  `m |x - y| ≤ |f x - f y|`.
* `TauCeti.exists_abs_deriv_le_of_abs_le`: a function bounded by `C` at both endpoints of
  `[p, q]` has a derivative bounded by `2 C / (q - p)` somewhere in `(p, q)`.
* `TauCeti.eqOn_Iio_of_deriv_eq`: two functions differentiable on `(-∞, a)` with equal derivatives
  there and a common limit at `a⁻` coincide on `(-∞, a)`.
* `TauCeti.eqOn_const_Icc_of_hasDerivAt_zero`: a function continuous on `[a, b]` with zero
  derivative on `(a, b)` is constant on `[a, b]`.
* `TauCeti.eqOn_deriv_of_deriv_deriv_eq_zero`, `TauCeti.eqOn_add_smul_of_deriv_deriv_eq_zero`:
  a function `C²` on `(a, b)` with values in a real normed space, continuous on `[a, b]` together
  with its derivative, that solves `φ'' = 0` on `(a, b)` has constant derivative `φ' a` on
  `[a, b]` and is the affine function `φ a + (θ - a) φ' a` there.

## The mean value theorem for second differences

If `f` is continuous on `[x - h, x + h]` and twice differentiable on `(x - h, x + h)`, then the
symmetric second difference is `f (x + h) + f (x - h) - 2 f x = h² f''(ξ)` for some
`ξ ∈ (x - h, x + h)` (`TauCeti.exists_hasDerivAt_add_sub_two_mul_eq`). The proof applies
Mathlib's `exists_hasDerivAt_eq_slope` twice: to `y ↦ f (y + h) - f y` on `[x - h, x]`, and then
to `f'` on `[η, η + h]`. Consequently, a second derivative bounded by `M` on `(a, b]` bounds these
second differences on `[a, b]` by `M h²` (`TauCeti.abs_add_sub_two_mul_add_le`).

## References

* Prior formalization of `TauCeti.exists_mem_sub_eq_mul_sub_of_hasDerivAt` for intervals `s`:
  [lean-NASC](https://github.com/bjbraams/lean-NASC) by B. J. Braams, commit `e3d2bb7`,
  `NASC/VerifiedComputation/Enclosures.lean`, `NASC.exists_intervalSlope`, which assumes
  derivatives within `[a, b]` (`HasDerivWithinAt`) in `s` at every point of `[a, b]`. The proof
  here is adapted from it: the mean value theorem (`exists_deriv_eq_slope`) for `u < v`, symmetry
  for `v < u`, and any `d ∈ s` for `u = v`.
-/

public section

open Filter Set
open scoped Topology

/-- A function with continuous derivative within a compact convex set
is Lipschitz there. -/
theorem Convex.exists_lipschitzOnWith_of_hasDerivWithinAt {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {s : Set 𝕜} {f f' : 𝕜 → E}
    (hs : Convex ℝ s) (hc : IsCompact s) (hf : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
    (hf' : ContinuousOn f' s) : ∃ K, LipschitzOnWith K f s := by
  obtain ⟨K, hK⟩ := hc.bddAbove_image hf'.nnNorm
  exact ⟨K, hs.lipschitzOnWith_of_nnNorm_hasDerivWithin_le hf fun _ hx ↦ hK (mem_image_of_mem _ hx)⟩

open scoped NNReal in
/-- If `Y' r = F r (X' r)` with `F` β-Hölder and `X'` bounded, freezing `F` at `s` gives
a remainder of order `β + 1`. The derivative of `X` need not be continuous. -/
theorem HolderOnWith.norm_remainder_le_of_hasDerivWithinAt
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {X X' : ℝ → E} {Y : ℝ → W}
    {F : ℝ → E →L[ℝ] W} {a b : ℝ}
    {K β M : ℝ≥0} (hf : HolderOnWith K β F (Icc a b))
    (hX : ∀ r ∈ Icc a b, HasDerivWithinAt X (X' r) (Icc a b) r)
    (hX' : ∀ r ∈ Icc a b, ‖X' r‖₊ ≤ M)
    (hY : ∀ t ∈ Icc a b, HasDerivWithinAt Y (F t (X' t)) (Icc a b) t)
    (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) :
    ‖Y t - Y s - F s (X t - X s)‖ ≤ (K : ℝ) * M * |t - s| ^ ((β : ℝ) + 1) := by
  have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  -- The remainder `r ↦ Y r - F s (X r)` has derivative `(F r - F s) (X' r)`.
  have h := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r ↦ Y r - F s (X r)) (C := K * |t - s| ^ (β : ℝ) * M)
    (fun r hr ↦ ((hY r (hsub hr)).mono hsub).sub ((F s).hasFDerivAt.comp_hasDerivWithinAt r
      ((hX r (hsub hr)).mono hsub)))
    (fun r hr ↦ by
      rw [← sub_apply]
      have hdist : dist r s ≤ |t - s| := by
        rw [Real.dist_eq]
        exact abs_sub_left_of_mem_uIcc hr
      have h := hf.dist_le_of_le (hsub hr) hs hdist
      rw [dist_eq_norm] at h
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul h (NNReal.coe_le_coe.mpr (hX' r (hsub hr))) (norm_nonneg _) (by positivity)))
    left_mem_uIcc right_mem_uIcc
  calc ‖Y t - Y s - F s (X t - X s)‖
      = ‖Y t - F s (X t) - (Y s - F s (X s))‖ := by rw [map_sub]; congr 1; abel
    _ ≤ K * |t - s| ^ (β : ℝ) * M * |t - s| := h
    _ = _ := by rw [Real.rpow_add_one' (abs_nonneg _) (by positivity)]; ring

namespace TauCeti

/-- A function with a derivative at every point of a convex set `D ⊆ ℝ`, nonnegative on the
interior of `D`, is monotone on `D`. -/
theorem monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, 0 ≤ f' x) :
    MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) hf'

/-- A function with a derivative at every point of a convex set `D ⊆ ℝ`, nonpositive on the
interior of `D`, is antitone on `D`. -/
theorem antitoneOn_of_hasDerivAt_nonpos {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, f' x ≤ 0) :
    AntitoneOn f D :=
  antitoneOn_of_hasDerivWithinAt_nonpos hD
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) hf'

/-- **Comparison of derivatives.** If `f` and `g` are continuous on a convex set `D ⊆ ℝ` and have
derivatives `f' ≤ g'` at every point of the interior of `D`, then `f a ≤ g a` at a point `a ∈ D`
implies `f t ≤ g t` at every `t ∈ D` with `a ≤ t`. -/
theorem le_of_hasDerivAt_le {D : Set ℝ} (hD : Convex ℝ D) {f g f' g' : ℝ → ℝ}
    (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (hf' : ∀ x ∈ interior D, HasDerivAt f (f' x) x)
    (hg' : ∀ x ∈ interior D, HasDerivAt g (g' x) x)
    (h : ∀ x ∈ interior D, f' x ≤ g' x) {a t : ℝ} (ha : a ∈ D) (ht : t ∈ D) (hat : a ≤ t)
    (h0 : f a ≤ g a) : f t ≤ g t := by
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg hD (hg.sub hf)
    (fun x hx => ((hg' x hx).sub (hf' x hx)).hasDerivWithinAt)
    (fun x hx => sub_nonneg.2 (h x hx)) ha ht hat
  simp only [Pi.sub_apply] at hmono
  linarith

/-- If `G'' ≤ M` on `[a, b]` and `G' a = 0`, then `G b - G a ≤ M / 2 * (b - a) ^ 2`. -/
theorem sub_le_of_hasDerivAt_deriv_le {G G' G'' : ℝ → ℝ} {M a b : ℝ} (hab : a ≤ b)
    (hG : ∀ s ∈ Icc a b, HasDerivAt G (G' s) s)
    (hG' : ∀ s ∈ Icc a b, HasDerivAt G' (G'' s) s) (h0 : G' a = 0)
    (h : ∀ s ∈ Icc a b, G'' s ≤ M) : G b - G a ≤ M / 2 * (b - a) ^ 2 := by
  have h1 : MonotoneOn (fun s ↦ M * (s - a) - G' s) (Icc a b) :=
    monotoneOn_of_hasDerivAt_nonneg (f' := fun s ↦ M - G'' s) (convex_Icc a b)
      (fun s hs ↦ ((((hasDerivAt_id' s).sub_const a).const_mul M).fun_sub
        (hG' s hs)).congr_deriv (by ring))
      fun s hs ↦ sub_nonneg.2 (h s (interior_subset hs))
  have h2 : MonotoneOn (fun s ↦ M / 2 * ((s - a) * (s - a)) - G s) (Icc a b) :=
    monotoneOn_of_hasDerivAt_nonneg (f' := fun s ↦ M * (s - a) - G' s) (convex_Icc a b)
      (fun s hs ↦ (((((hasDerivAt_id' s).sub_const a).fun_mul
        ((hasDerivAt_id' s).sub_const a)).const_mul (M / 2)).fun_sub
        (hG s hs)).congr_deriv (by ring))
      fun s hs ↦ by
        have := h1 ⟨le_rfl, hab⟩ (interior_subset hs) (interior_subset hs).1
        simp only [sub_self, mul_zero, h0] at this
        exact this
  have := h2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only [sub_self, mul_zero, zero_sub] at this
  linarith [sq (b - a)]

/-- If `F' = P` and `P' = Q ≥ 0` on `(a, t)`, and `F`, `P` are continuous on `[a, t]` with
`a ≤ t`, then `F(a) + P(a) (t - a) ≤ F(t)`. -/
theorem add_mul_sub_le_of_hasDerivAt_of_hasDerivAt_nonneg {F P Q : ℝ → ℝ} {a t : ℝ} (hat : a ≤ t)
    (hFc : ContinuousOn F (Icc a t)) (hPc : ContinuousOn P (Icc a t))
    (hF : ∀ s ∈ Ioo a t, HasDerivAt F (P s) s) (hP : ∀ s ∈ Ioo a t, HasDerivAt P (Q s) s)
    (hQ : ∀ s ∈ Ioo a t, 0 ≤ Q s) :
    F a + P a * (t - a) ≤ F t := by
  have hPmono : MonotoneOn P (Icc a t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t) hPc
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hP s hs).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact hQ s hs)
  have h := (convex_Icc a t).mul_sub_le_image_sub_of_le_deriv hFc
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hF s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      rw [(hF s hs).deriv]
      exact hPmono (left_mem_Icc.2 hat) (Ioo_subset_Icc_self hs) hs.1.le)
    a (left_mem_Icc.2 hat) t (right_mem_Icc.2 hat) hat
  linarith

/-- **Comparison of two functions by their second derivatives.** If `u` and `v` have first
derivatives `u'`, `v'` and second derivatives `u'' ≤ v''` on `(a, t)`, and `u`, `u'`, `v`, `v'` are
continuous on `[a, t]` with `a ≤ t`, then `v - u` lies at `t` on or above its tangent at `a`:
`v(a) - u(a) + (v'(a) - u'(a)) (t - a) ≤ v(t) - u(t)`. -/
theorem sub_add_sub_mul_sub_le_sub_of_hasDerivAt_of_hasDerivAt_le
    {u u' u'' v v' v'' : ℝ → ℝ} {a t : ℝ} (hat : a ≤ t)
    (huc : ContinuousOn u (Icc a t)) (huc' : ContinuousOn u' (Icc a t))
    (hvc : ContinuousOn v (Icc a t)) (hvc' : ContinuousOn v' (Icc a t))
    (hu : ∀ s ∈ Ioo a t, HasDerivAt u (u' s) s) (hu' : ∀ s ∈ Ioo a t, HasDerivAt u' (u'' s) s)
    (hv : ∀ s ∈ Ioo a t, HasDerivAt v (v' s) s) (hv' : ∀ s ∈ Ioo a t, HasDerivAt v' (v'' s) s)
    (h : ∀ s ∈ Ioo a t, u'' s ≤ v'' s) :
    v a - u a + (v' a - u' a) * (t - a) ≤ v t - u t :=
  add_mul_sub_le_of_hasDerivAt_of_hasDerivAt_nonneg hat (hvc.fun_sub huc) (hvc'.fun_sub huc')
    (fun s hs ↦ (hv s hs).fun_sub (hu s hs)) (fun s hs ↦ (hv' s hs).fun_sub (hu' s hs))
    fun s hs ↦ sub_nonneg.2 (h s hs)

/-- A function with a derivative at every point of a convex set `D ⊆ ℝ`, positive on the
interior of `D`, is strictly monotone on `D`. -/
theorem strictMonoOn_of_hasDerivAt_pos {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, 0 < f' x) :
    StrictMonoOn f D :=
  strictMonoOn_of_hasDerivWithinAt_pos hD
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) hf'

/-- A function continuous on `[a, b]` with positive derivative on `(a, b)` is strictly
increasing on `[a, b]`. -/
theorem strictMonoOn_Icc_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b)) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, 0 < f' x) : StrictMonoOn f (Icc a b) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hfc
    (fun x hx => (hf x (by rwa [interior_Icc] at hx)).hasDerivWithinAt)
    (fun x hx => hf' x (by rwa [interior_Icc] at hx))

/-- A real function that vanishes at `0` and has positive derivative on `(0, ∞)` is positive on
`(0, ∞)`. -/
theorem pos_of_hasDerivAt_pos {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (h0 : f 0 = 0)
    (hf' : ∀ y, 0 < y → 0 < f' y) : ∀ x, 0 < x → 0 < f x := by
  intro x hx
  have h := strictMonoOn_Icc_of_hasDerivAt_pos (a := 0) (b := x) (f := f) (f' := f')
    (fun y _ => (hf y).continuousAt.continuousWithinAt)
    (fun y _ => hf y) (fun y hy => hf' y hy.1)
    (left_mem_Icc.2 hx.le) (right_mem_Icc.2 hx.le) hx
  rwa [h0] at h

/-- A real function that vanishes at `0` and has negative derivative on `(0, ∞)` is negative on
`(0, ∞)`. -/
theorem neg_of_hasDerivAt_neg {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (h0 : f 0 = 0)
    (hf' : ∀ y, 0 < y → f' y < 0) : ∀ x, 0 < x → f x < 0 := by
  intro x hx
  exact neg_pos.1 (pos_of_hasDerivAt_pos (f := fun y => -f y) (f' := fun y => -f' y)
    (fun y => (hf y).neg) (by simp [h0]) (fun y hy => neg_pos.2 (hf' y hy)) x hx)

/-- For a family of functions continuous on `[a, b]` and differentiable on `(a, b)`,
a derivative lower bound `-B j` with `B` tending to zero orders the limiting endpoint
values. -/
theorem le_of_tendsto_endpoints_of_deriv_ge
    {ι : Type*} {l : Filter ι} [l.NeBot] {a b A A' : ℝ} (hab : a ≤ b)
    {f : ι → ℝ → ℝ} {B : ι → ℝ} (hcont : ∀ j, ContinuousOn (f j) (Icc a b))
    (hd : ∀ j t, t ∈ Ioo a b → DifferentiableAt ℝ (f j) t ∧ -B j ≤ deriv (f j) t)
    (ha : Tendsto (fun j ↦ f j a) l (𝓝 A))
    (hb : Tendsto (fun j ↦ f j b) l (𝓝 A'))
    (hBlim : Tendsto B l (𝓝 0)) : A ≤ A' := by
  have hbound (j : ι) : f j a - f j b ≤ B j * (b - a) := by
    have h := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (hcont j)
      (by rw [interior_Icc]; exact fun t ht ↦ (hd j t ht).1.differentiableWithinAt)
      (by rw [interior_Icc]; exact fun t ht ↦ (hd j t ht).2)
      a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
    linarith
  have hlim : Tendsto (fun j ↦ B j * (b - a)) l (𝓝 0) := by
    simpa only [zero_mul] using hBlim.mul_const (b - a)
  exact sub_nonpos.mp (le_of_tendsto_of_tendsto (ha.sub hb) hlim
    (Eventually.of_forall hbound))

/-- A point with a nonzero derivative within a closed interval belongs to that interval. -/
theorem mem_Icc_of_derivWithin_ne_zero {f : ℝ → ℝ} {l r c : ℝ}
    (hc : derivWithin f (Icc l r) c ≠ 0) : c ∈ Icc l r := by
  by_contra h
  exact hc (derivWithin_zero_of_notMem_closure (by simpa using h))

/-- **Mean value theorem inside an interval.** If `f` is differentiable on `[l, r]` and `a ≠ b`
lie in `[l, r]`, the slope of `f` between `a` and `b` is the derivative of `f` within `[l, r]` at
some point of `[l, r]`. -/
theorem exists_derivWithin_Icc_eq_slope {f : ℝ → ℝ} {l r a b : ℝ}
    (hf : DifferentiableOn ℝ f (Icc l r)) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hab : a ≠ b) :
    ∃ t ∈ Icc l r, derivWithin f (Icc l r) t = (f b - f a) / (b - a) := by
  have key {a b : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hlt : a < b) :
      ∃ t ∈ Icc l r, derivWithin f (Icc l r) t = (f b - f a) / (b - a) := by
    have hsub : Icc a b ⊆ Icc l r := Icc_subset_Icc ha.1 hb.2
    obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope f hlt (hf.continuousOn.mono hsub)
      (hf.mono (Ioo_subset_Icc_self.trans hsub))
    refine ⟨t, hsub (Ioo_subset_Icc_self ht), ?_⟩
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds (ha.1.trans_lt ht.1) (ht.2.trans_le hb.2))]
  rcases hab.lt_or_gt with hab | hba
  · exact key ha hb hab
  · obtain ⟨t, ht, h⟩ := key hb ha hba
    exact ⟨t, ht, h.trans (by rw [← neg_sub (f b), ← neg_sub b, neg_div_neg_eq])⟩

/-- **A curvature bound keeps the derivative away from zero.** Let `f` be twice continuously
differentiable on `[l, r]` with derivative `f'` and second derivative `f''` within `[l, r]`, let
`f' (c) ≠ 0` at some `c` (so `c ∈ [l, r]`), and let `|f'' (s) / (2 f' (t))| ≤ M` for all
`s, t ∈ [l, r]`, with Lean's convention that the quotient is `0` where `f' (t) = 0`. Then `f'`
vanishes nowhere on `[l, r]`. -/
theorem derivWithin_ne_zero_of_abs_div_le {f : ℝ → ℝ} {l r c M : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc l r)) (hc' : derivWithin f (Icc l r) c ≠ 0)
    (hM : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r,
      |iteratedDerivWithin 2 f (Icc l r) s / (2 * derivWithin f (Icc l r) t)| ≤ M)
    {t : ℝ} (ht : t ∈ Icc l r) : derivWithin f (Icc l r) t ≠ 0 := by
  have hc : c ∈ Icc l r := mem_Icc_of_derivWithin_ne_zero hc'
  set D := derivWithin f (Icc l r)
  have hlr : l < r := by
    rcases (hc.1.trans hc.2).eq_or_lt with rfl | h
    · obtain rfl : c = l := le_antisymm hc.2 hc.1
      refine absurd (derivWithin_zero_of_not_accPt ?_) hc'
      rw [Icc_self, accPt_principal_iff_nhdsWithin]
      simp
    · exact h
  have hD : ContDiffOn ℝ 1 D (Icc l r) := hf.derivWithin (uniqueDiffOn_Icc hlr) (by norm_num)
  have hD2 (s : ℝ) : iteratedDerivWithin 2 f (Icc l r) s = derivWithin D (Icc l r) s := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  -- If `f' (t) = 0`, then `f'` takes the values `f' (c) / (n + 1)` on `[l, r]`, which forces
  -- `|f''| ≤ 2 M |f' (c)| / (n + 1)` for all `n`, so `f'' = 0`, `f'` is constant and `f' (c) = 0`.
  intro h0
  have hzero (s : ℝ) (hs : s ∈ Icc l r) : iteratedDerivWithin 2 f (Icc l r) s = 0 := by
    have hbound (n : ℕ) : |iteratedDerivWithin 2 f (Icc l r) s| ≤ 2 * M * |D c| / (n + 1) := by
      have hn : (0 : ℝ) < n + 1 := by positivity
      have hmem : D c / (n + 1) ∈ uIcc (D t) (D c) := by
        rw [h0, mem_uIcc]
        rcases le_total 0 (D c) with h | h
        · exact Or.inl ⟨by positivity, div_le_self h (by linarith)⟩
        · exact Or.inr ⟨(le_div_iff₀ hn).mpr (by nlinarith),
            div_nonpos_of_nonpos_of_nonneg h hn.le⟩
      obtain ⟨u, hu, hDu⟩ := intermediate_value_uIcc (hD.continuousOn.mono (uIcc_subset_Icc ht hc))
        hmem
      have h2 : 2 * D u ≠ 0 := by
        rw [hDu]
        exact mul_ne_zero two_ne_zero (div_ne_zero hc' hn.ne')
      calc |iteratedDerivWithin 2 f (Icc l r) s|
          = |iteratedDerivWithin 2 f (Icc l r) s / (2 * D u)| * |2 * D u| := by
            rw [← abs_mul, div_mul_cancel₀ _ h2]
        _ ≤ M * |2 * D u| := by gcongr; exact hM s hs u (uIcc_subset_Icc ht hc hu)
        _ = 2 * M * |D c| / (n + 1) := by
            simp only [hDu, abs_mul, abs_div, abs_of_pos hn, abs_two]
            ring
    have hlim : Tendsto (fun n : ℕ ↦ 2 * M * |D c| / (n + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact abs_nonpos_iff.mp (ge_of_tendsto' hlim hbound)
  rcases eq_or_ne t c with rfl | htc
  · exact hc' h0
  obtain ⟨u, hu, hu'⟩ := exists_derivWithin_Icc_eq_slope (hD.differentiableOn one_ne_zero) ht hc htc
  rw [← hD2, hzero u hu, h0, sub_zero, eq_comm, div_eq_zero_iff] at hu'
  exact hu'.elim hc' (sub_ne_zero.mpr htc.symm)

/-- **Mean value theorem for second differences.** If `f` is continuous on `[x - h, x + h]`, with
derivative `f'` on `(x - h, x + h)` which itself has derivative `f''` there, then
`f (x + h) + f (x - h) - 2 f x = h ^ 2 f'' ξ` for some `ξ ∈ (x - h, x + h)`. -/
theorem exists_hasDerivAt_add_sub_two_mul_eq {f f' f'' : ℝ → ℝ} {x h : ℝ} (hh : 0 < h)
    (hfc : ContinuousOn f (Icc (x - h) (x + h)))
    (hf : ∀ y ∈ Ioo (x - h) (x + h), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Ioo (x - h) (x + h), HasDerivAt f' (f'' y) y) :
    ∃ ξ ∈ Ioo (x - h) (x + h), f (x + h) + f (x - h) - 2 * f x = h ^ 2 * f'' ξ := by
  -- First mean value theorem: for `y ↦ f (y + h) - f y` on `[x - h, x]`.
  obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope (fun y => f (y + h) - f y)
    (fun y => f' (y + h) - f' y) (by linarith : x - h < x)
    ((hfc.comp (continuousOn_id.add continuousOn_const) fun y hy =>
        show y + h ∈ _ from ⟨by linarith [hy.1], by linarith [hy.2]⟩).sub
      (hfc.mono (Icc_subset_Icc le_rfl (by linarith))))
    (fun y hy => ((hf (y + h) ⟨by linarith [hy.1], by linarith [hy.2]⟩).comp_add_const y h).sub
      (hf y ⟨hy.1, by linarith [hy.2]⟩))
  -- Second mean value theorem: for `f'` on `[η, η + h]`.
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f' f'' (by linarith : η < η + h)
    (fun y hy => (hf' y ⟨by linarith [hy.1, hη.1], by linarith [hy.2, hη.2]⟩).continuousAt
      |>.continuousWithinAt)
    (fun y hy => hf' y ⟨by linarith [hy.1, hη.1], by linarith [hy.2, hη.2]⟩)
  refine ⟨ξ, ⟨by linarith [hη.1, hξ.1], by linarith [hη.2, hξ.2]⟩, ?_⟩
  rw [sub_add_cancel, sub_sub_cancel] at hηeq
  rw [add_sub_cancel_left] at hξeq
  rw [hξeq, hηeq]
  field_simp
  ring

/-- **Second differences from a bounded second derivative.** If `K` is continuous on `[a, b]` and
twice continuously differentiable on `(a, b]`, with second derivative within `(a, b]` bounded by
`M` there, then `|K (x + h) - 2 K x + K (x - h)| ≤ M h²` whenever `a ≤ x - h` and `x + h ≤ b`. -/
theorem abs_add_sub_two_mul_add_le {K : ℝ → ℝ} {a b M : ℝ} (hc : ContinuousOn K (Icc a b))
    (hK2 : ContDiffOn ℝ 2 K (Ioc a b))
    (hM : ∀ t ∈ Ioc a b, |iteratedDerivWithin 2 K (Ioc a b) t| ≤ M)
    {x h : ℝ} (hh : 0 ≤ h) (ha : a ≤ x - h) (hb : x + h ≤ b) :
    |K (x + h) - 2 * K x + K (x - h)| ≤ M * h ^ 2 := by
  obtain ⟨hdiff, -, hK1⟩ := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).1
    (hK2.mono Ioo_subset_Ioc_self)
  have hdd : DifferentiableOn ℝ (deriv K) (Ioo a b) := hK1.differentiableOn one_ne_zero
  rcases hh.eq_or_lt with rfl | hpos
  · ring_nf
    simp
  have hsub : Ioo (x - h) (x + h) ⊆ Ioo a b := Ioo_subset_Ioo ha hb
  obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_add_sub_two_mul_eq hpos
    (hc.mono (Icc_subset_Icc ha hb))
    (fun y hy ↦ (hdiff.differentiableAt (isOpen_Ioo.mem_nhds (hsub hy))).hasDerivAt)
    (fun y hy ↦ (hdd.differentiableAt (isOpen_Ioo.mem_nhds (hsub hy))).hasDerivAt)
  -- At interior points the second derivative within `(a, b]` is `deriv (deriv K)`.
  have h2 : iteratedDerivWithin 2 K (Ioc a b) ξ = deriv (deriv K) ξ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioc a b)
      ((hK2.mono Ioo_subset_Ioc_self).contDiffAt (isOpen_Ioo.mem_nhds (hsub hξ)))
      (Ioo_subset_Ioc_self (hsub hξ)), iteratedDeriv_succ, iteratedDeriv_one]
  rw [show K (x + h) - 2 * K x + K (x - h) = K (x + h) + K (x - h) - 2 * K x by ring, heq,
    abs_mul, abs_of_nonneg (sq_nonneg h), ← h2, mul_comm]
  gcongr
  exact hM ξ (Ioo_subset_Ioc_self (hsub hξ))

/-- **Secant slopes lie in a set containing the derivatives.** Let `f` be continuous on `[a, b]`
and, at every point of `(a, b)`, have a derivative (`HasDerivAt`) that lies in a nonempty set `s`.
Then for all `u, v ∈ [a, b]` some `d ∈ s` satisfies `f v - f u = d * (v - u)`. For `u ≠ v` this
places the secant slope `(f v - f u) / (v - u)` in `s`; for `u = v` every `d ∈ s` works, which is
why `s` is assumed nonempty. -/
theorem exists_mem_sub_eq_mul_sub_of_hasDerivAt {f : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hs : s.Nonempty) (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ y ∈ Ioo a b, ∃ d ∈ s, HasDerivAt f d y) {u v : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) : ∃ d ∈ s, f v - f u = d * (v - u) := by
  have hlt {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v) :
      ∃ d ∈ s, f v - f u = d * (v - u) := by
    have hsub : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo hu.1 hv.2
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f huv (hf.mono (Icc_subset_Icc hu.1 hv.2))
      fun z hz ↦ (hderiv z (hsub hz)).elim fun _ h ↦ h.2.differentiableAt.differentiableWithinAt
    obtain ⟨d, hds, hdf⟩ := hderiv c (hsub hc)
    rw [hdf.deriv, eq_div_iff (sub_ne_zero.mpr huv.ne')] at hslope
    exact ⟨d, hds, hslope.symm⟩
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact hlt hu hv huv
  · obtain ⟨d, hd⟩ := hs
    exact ⟨d, hd, by simp⟩
  · obtain ⟨d, hd, h⟩ := hlt hv hu hvu
    exact ⟨d, hd, by linarith⟩

/-- A function on the line whose derivative is at least `m` in absolute value changes by at least
`m |x - y|` between `x` and `y`. If `m > 0`, the bound implies differentiability. -/
theorem mul_abs_sub_le_abs_sub_of_le_abs_deriv {f : ℝ → ℝ} {m : ℝ} (hf : ∀ t, m ≤ |deriv f t|)
    (x y : ℝ) : m * |x - y| ≤ |f x - f y| := by
  rcases le_or_gt m 0 with hm | hm
  · exact (mul_nonpos_of_nonpos_of_nonneg hm (abs_nonneg _)).trans (abs_nonneg _)
  have hd (t : ℝ) : HasDerivAt f (deriv f t) t :=
    (differentiableAt_of_deriv_ne_zero (abs_pos.1 (hm.trans_le (hf t)))).hasDerivAt
  obtain ⟨d, hdm, h⟩ := exists_mem_sub_eq_mul_sub_of_hasDerivAt (s := {d | m ≤ |d|}) ⟨_, hf 0⟩
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ ⟨_, hf t, hd t⟩)
    (right_mem_uIcc : y ∈ uIcc x y) left_mem_uIcc
  rw [h, abs_mul]
  exact mul_le_mul_of_nonneg_right hdm (abs_nonneg _)

/-- **A derivative bound from endpoint values.** If `f` is continuous on `[p, q]`, `p < q`, has
derivative `f'` on `(p, q)`, and `|f p| ≤ C` and `|f q| ≤ C`, then `|f' ξ| ≤ 2 C / (q - p)` at
some `ξ ∈ (p, q)`. -/
theorem exists_abs_deriv_le_of_abs_le {f f' : ℝ → ℝ} {p q C : ℝ} (hpq : p < q)
    (hf : ContinuousOn f (Icc p q)) (hf' : ∀ y ∈ Ioo p q, HasDerivAt f (f' y) y)
    (hp : |f p| ≤ C) (hq : |f q| ≤ C) : ∃ ξ ∈ Ioo p q, |f' ξ| ≤ 2 * C / (q - p) := by
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f f' hpq hf hf'
  refine ⟨ξ, hξ, ?_⟩
  rw [hξeq, abs_div, abs_of_pos (sub_pos.2 hpq)]
  gcongr
  linarith [abs_sub (f q) (f p)]

/-- Two functions differentiable on `(-∞, a)` with equal derivatives there and the same limit at
`a⁻` coincide on `(-∞, a)`: they differ by a constant, which the limits force to vanish. -/
theorem eqOn_Iio_of_deriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    {a : ℝ} {L : E} (hf : DifferentiableOn ℝ f (Iio a))
    (hg : DifferentiableOn ℝ g (Iio a)) (hfg : EqOn (deriv f) (deriv g) (Iio a))
    (hfL : Tendsto f (𝓝[<] a) (𝓝 L)) (hgL : Tendsto g (𝓝[<] a) (𝓝 L)) :
    EqOn f g (Iio a) := by
  obtain ⟨C, hC⟩ := isOpen_Iio.exists_eq_add_of_deriv_eq isPreconnected_Iio hf hg hfg
  have hC0 : C = 0 := by
    have h : Tendsto f (𝓝[<] a) (𝓝 (L + C)) :=
      (hgL.add_const C).congr' (eventuallyEq_nhdsWithin_of_eqOn hC).symm
    simpa using tendsto_nhds_unique h hfL
  intro t ht
  simpa [hC0] using hC ht

section SecondDerivZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f φ : ℝ → E} {a b : ℝ}

/-- **Constancy on a closed interval.** A function that is continuous on `[a, b]` and has zero
derivative at every point of `(a, b)` is constant on `[a, b]`. Mathlib's
`constant_of_has_deriv_right_zero` also asks for a zero right derivative at `a`. -/
theorem eqOn_const_Icc_of_hasDerivAt_zero (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) : EqOn f (fun _ ↦ f a) (Icc a b) := by
  intro θ hθ
  rcases eq_or_lt_of_le (hθ.1.trans hθ.2) with rfl | hab
  · rw [le_antisymm hθ.2 hθ.1]
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hf' t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ (hf' t ht).deriv
  have hcl : EqOn f (fun _ ↦ c) (Icc a b) := EqOn.of_subset_closure hc hf continuousOn_const
    Ioo_subset_Icc_self (closure_Ioo hab.ne).ge
  exact (hcl hθ).trans (hcl ⟨le_rfl, hab.le⟩).symm

/-- **The derivative of a solution of `φ'' = 0`.** A function `φ` that is `C²` on `(a, b)`, whose
derivative is continuous on `[a, b]`, and that solves `φ'' = 0` on `(a, b)` has constant
derivative `φ' a` on `[a, b]`. -/
theorem eqOn_deriv_of_deriv_deriv_eq_zero (hφ : ContDiffOn ℝ 2 φ (Ioo a b))
    (hφ₁ : ContinuousOn (deriv φ) (Icc a b)) (h : ∀ θ ∈ Ioo a b, deriv (deriv φ) θ = 0) :
    EqOn (deriv φ) (fun _ ↦ deriv φ a) (Icc a b) :=
  eqOn_const_Icc_of_hasDerivAt_zero hφ₁ fun t ht ↦
    h t ht ▸ ((hφ.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)

/-- **The general solution of `φ'' = 0`.** A function `φ` that is `C²` on `(a, b)`, continuous on
`[a, b]` together with its derivative, and that solves `φ'' = 0` on `(a, b)` is the affine function
`φ a + (θ - a) φ' a` on `[a, b]`. -/
theorem eqOn_add_smul_of_deriv_deriv_eq_zero (hφ : ContDiffOn ℝ 2 φ (Ioo a b))
    (hφ₀ : ContinuousOn φ (Icc a b)) (hφ₁ : ContinuousOn (deriv φ) (Icc a b))
    (h : ∀ θ ∈ Ioo a b, deriv (deriv φ) θ = 0) :
    EqOn φ (fun θ ↦ φ a + (θ - a) • deriv φ a) (Icc a b) := by
  have hconst := eqOn_const_Icc_of_hasDerivAt_zero (f := fun θ ↦ φ θ - (θ - a) • deriv φ a)
    (hφ₀.sub (by fun_prop)) fun t ht ↦ by
      have hd := (hφ.differentiableOn two_ne_zero).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)
      refine (hd.sub (((hasDerivAt_id t).sub_const a).smul_const (deriv φ a))).congr_deriv ?_
      simp [eqOn_deriv_of_deriv_deriv_eq_zero hφ hφ₁ h (Ioo_subset_Icc_self ht)]
  intro θ hθ
  simpa [sub_eq_iff_eq_add] using hconst hθ

end SecondDerivZero

end TauCeti
