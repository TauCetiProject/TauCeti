/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Calculus.MeanValue.PowerMajorant
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.ODE.Gronwall.Segment
import TauCeti.Topology.Connected.Basic

/-!
# Holomorphic solutions of differential equations in a complex time variable

Let `F` be a complex Banach space and `f : ℂ × F → F` holomorphic on the polydisc
`ball t₀ a ×ˢ ball y₀ b` and bounded there by `M`. Cauchy's existence theorem for the equation
`y' = f (t, y)` with `y t₀ = y₀` gives a holomorphic solution on the disc `ball t₀ r` for every
radius `r ≤ a` with `r M ≤ b`, taking values in `ball y₀ b`
(`DifferentiableOn.exists_eq_forall_mem_ball_hasDerivAt`). No Lipschitz bound is assumed: Cauchy's
estimate gives one on every smaller ball of states.

Solutions are unique: two solutions of `y' = f (t, y)` on a disc `ball t₀ r` which agree at `t₀`
and whose values at each time `t` of the disc lie in a set `s t` on which `f (t, ·)` is
`L`-Lipschitz agree on the whole disc (`TauCeti.eqOn_ball_of_hasDerivAt_of_lipschitzOnWith`). The
same holds on a preconnected open set `U` of times: two solutions on `U` which agree at one point of
`U`, and satisfy the Lipschitz and range hypotheses at every time of `U`, agree on `U`
(`IsOpen.eqOn_of_isPreconnected_of_hasDerivAt_of_lipschitzOnWith`). There the Lipschitz constant
only has to be locally uniform in time. Uniqueness uses neither the holomorphy of `f` nor the
completeness of `F`.

The local solutions of these equations are the holomorphic horizontal sections of a holomorphic
connection over a one-dimensional base, written in a product chart: the horizontal section through
`(t₀, y₀)` of the connection whose horizontal lift of `∂_t` at `(t, y)` is `∂_t + f (t, y) ∂_y` is
the graph of the solution through `y₀`.

## Picard iteration

The solution is the locally uniform limit on `ball t₀ r` of the Picard iterates `y₀, y₁, y₂, …`
(`TauCeti.picardIterate`), where `yₙ₊₁` is `y₀` plus the primitive of `t ↦ f (t, yₙ t)` vanishing at
`t₀`. If `f` is moreover `L`-Lipschitz in the state on the whole polydisc, the convergence is
uniform on `ball t₀ r`, with explicit bounds. The iterates and their estimates are public, because
the constants in them depend only on `r`, `M` and `L`: for a family of equations or of initial
values they are uniform in the parameter, which is what passes joint holomorphy from the iterates to
the solution.

* `DifferentiableOn.hasDerivAt_picardIterate_succ`: `yₙ₊₁' = f (t, yₙ t)`.
* `DifferentiableOn.norm_picardIterate_sub_le`: `‖yₙ t - y₀‖ ≤ M ‖t - t₀‖`, so every iterate stays
  in the polydisc (`DifferentiableOn.picardIterate_mem_ball`).
* `DifferentiableOn.norm_picardIterate_succ_sub_le`:
  `‖yₙ₊₁ t - yₙ t‖ ≤ M Lⁿ ‖t - t₀‖ ^ (n + 1) / (n + 1)!` when `f` is `L`-Lipschitz in the state.
* `DifferentiableOn.exists_tendstoUniformlyOn_picardIterate`: the iterates then converge uniformly
  on the disc to a solution.
* `DifferentiableOn.exists_tendstoLocallyUniformlyOn_picardIterate`: without a Lipschitz bound they
  converge locally uniformly on the disc to a solution.

## Implementation notes

The primitive is Mathlib's `Complex.wedgeIntegral`, the integral along a horizontal and then a
vertical segment, so the iterates are given by a formula that does not mention the disc; on a disc
it is a primitive of a holomorphic function by Morera's theorem
(`Complex.IsConservativeOn.hasDerivAt_wedgeIntegral`). The time domain is a disc rather than an
interval, so the classical estimates are proved along the segments from `t₀`: a derivative bound
`‖g' t‖ ≤ C ‖t - t₀‖ ^ n` on the disc gives `‖g t - g t₀‖ ≤ C ‖t - t₀‖ ^ (n + 1) / (n + 1)`
(`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le_mul_pow`). The derivatives `t ↦ f (t, yₙ t)`
converge uniformly as well, so the limit has derivative `f (t, y t)`
(`hasDerivAt_of_tendstoUniformlyOn`). Without a Lipschitz bound this applies on each disc
`ball t₀ r'` with `r' < r`: there the iterates stay in a ball `ball y₀ b'` with `b' < b`, on which
Cauchy's estimate bounds the Lipschitz constant
(`TauCeti.norm_image_sub_le_of_forall_mem_ball_norm_le`). The iterates do not depend on the disc, so
neither do their limits. Uniqueness on a disc is Grönwall's inequality along the segments from `t₀`
(`TauCeti.norm_le_norm_mul_exp_of_norm_deriv_le`).

## References

* Yu. Ilyashenko, S. Yakovenko, *Lectures on Analytic Differential Equations*, Graduate Studies in
  Mathematics 86, American Mathematical Society (2008), Theorem 1.1.
-/

public section

open Metric Set Filter Topology
open scoped NNReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

section Uniqueness

variable {f : ℂ × F → F} {s : ℂ → Set F} {L : ℝ≥0} {t₀ : ℂ} {r : ℝ} {y z : ℂ → F}

/-- **Uniqueness of solutions on a disc.** Let `f (t, ·)` be `L`-Lipschitz on a set `s t` for every
time `t` of the disc `ball t₀ r`. Two solutions `y` and `z` of `y' = f (t, y)` on the disc, with
values in `s t` at each time `t`, which agree at `t₀` agree on the whole disc. -/
theorem eqOn_ball_of_hasDerivAt_of_lipschitzOnWith
    (hL : ∀ t ∈ ball t₀ r, LipschitzOnWith L (fun x ↦ f (t, x)) (s t))
    (hy : ∀ t ∈ ball t₀ r, HasDerivAt y (f (t, y t)) t ∧ y t ∈ s t)
    (hz : ∀ t ∈ ball t₀ r, HasDerivAt z (f (t, z t)) t ∧ z t ∈ s t) (h₀ : y t₀ = z t₀) :
    EqOn y z (ball t₀ r) := by
  intro t ht
  have hseg := (convex_ball t₀ r).segment_subset (mem_ball_self (pos_of_mem_ball ht)) ht
  have hd := fun x hx ↦ (hy x (hseg hx)).1.sub (hz x (hseg hx)).1
  have key := norm_le_norm_mul_exp_of_norm_deriv_le (f := y - z) (K := L)
    (fun x hx ↦ (hd x hx).differentiableAt) fun x hx ↦ by
      rw [(hd x hx).deriv]
      exact (hL x (hseg hx)).norm_sub_le (hy x (hseg hx)).2 (hz x (hseg hx)).2
  simpa [h₀, sub_eq_zero] using key

/-- **Uniqueness of solutions on a preconnected open set.** Let `f (t, ·)` be Lipschitz on a set
`s t` for the times `t` of a preconnected open set `U ⊆ ℂ`, with a constant that is locally uniform
in `t`. Two solutions `y` and `z` of `y' = f (t, y)` on `U`, with values in `s t` at each time `t`,
which agree at one time `t₁ ∈ U` agree on `U`. -/
theorem _root_.IsOpen.eqOn_of_isPreconnected_of_hasDerivAt_of_lipschitzOnWith {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hL : ∀ t ∈ U, ∃ L : ℝ≥0, ∀ᶠ t' in 𝓝 t, LipschitzOnWith L (fun x ↦ f (t', x)) (s t'))
    (hy : ∀ t ∈ U, HasDerivAt y (f (t, y t)) t ∧ y t ∈ s t)
    (hz : ∀ t ∈ U, HasDerivAt z (f (t, z t)) t ∧ z t ∈ s t) {t₁ : ℂ} (ht₁ : t₁ ∈ U)
    (h₁ : y t₁ = z t₁) : EqOn y z U := by
  have h := hUc.eqOn_const_of_eventually_eq (f := y - z) ht₁
    (fun t ht ↦ ((hy t ht).1.sub (hz t ht).1).continuousAt) fun t ht hyz ↦ ?_
  · exact fun t ht ↦ sub_eq_zero.1 (by simpa [h₁] using h ht)
  -- Solutions agreeing at a time of `U` agree near it, on a disc inside `U` with one constant `L`.
  · obtain ⟨L, hLt⟩ := hL t ht
    obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff_ball.1 (hLt.and (hU.eventually_mem ht))
    filter_upwards [ball_mem_nhds t hε] with x hx
    have := eqOn_ball_of_hasDerivAt_of_lipschitzOnWith (fun x hx ↦ (hεU x hx).1)
      (fun x hx ↦ hy x (hεU x hx).2) (fun x hx ↦ hz x (hεU x hx).2)
      (sub_eq_zero.1 (by simpa [h₁] using hyz)) hx
    simp [h₁, this]

end Uniqueness

section Existence

/-- The Picard iterates of `y' = f (t, y)` with `y t₀ = y₀` in a complex time variable: the
constant function `y₀`, and then `yₙ₊₁ t = y₀ + ∫ f (s, yₙ s) ds`, integrated from `t₀` to `t` along
a horizontal and then a vertical segment (`Complex.wedgeIntegral`). -/
noncomputable def picardIterate (f : ℂ × F → F) (t₀ : ℂ) (y₀ : F) : ℕ → ℂ → F
  | 0 => fun _ ↦ y₀
  | n + 1 => fun t ↦ y₀ + Complex.wedgeIntegral t₀ t fun s ↦ f (s, picardIterate f t₀ y₀ n s)

variable {f : ℂ × F → F} {t₀ t : ℂ} {y₀ : F} {a b r M : ℝ} {L : ℝ≥0}

/-- The zeroth Picard iterate is the constant function `y₀`. -/
@[simp]
theorem picardIterate_zero : picardIterate f t₀ y₀ 0 = fun _ ↦ y₀ := by
  simp only [picardIterate]

/-- The recurrence defining the Picard iterates. -/
theorem picardIterate_succ (n : ℕ) (t : ℂ) :
    picardIterate f t₀ y₀ (n + 1) t =
      y₀ + Complex.wedgeIntegral t₀ t fun s ↦ f (s, picardIterate f t₀ y₀ n s) := by
  simp only [picardIterate]

/-- Every Picard iterate takes the initial value `y₀` at `t₀`. -/
@[simp]
theorem picardIterate_self (n : ℕ) : picardIterate f t₀ y₀ n t₀ = y₀ := by
  cases n <;> simp [picardIterate_succ, Complex.wedgeIntegral]

variable [CompleteSpace F] (hf : DifferentiableOn ℂ f (ball t₀ a ×ˢ ball y₀ b))
  (hM : ∀ p ∈ ball t₀ a ×ˢ ball y₀ b, ‖f p‖ ≤ M)
  (hL : ∀ t ∈ ball t₀ a, LipschitzOnWith L (fun y ↦ f (t, y)) (ball y₀ b))
  (hr : r ≤ a) (hrM : r * M ≤ b) (hb : 0 < b)

omit [NormedSpace ℂ F] [CompleteSpace F] in
include hM hr hb in
/-- The bound `M` is nonnegative as soon as the disc `ball t₀ r` is nonempty. -/
private theorem nonneg_of_mem_ball (ht : t ∈ ball t₀ r) : 0 ≤ M :=
  (norm_nonneg _).trans (hM (t₀, y₀) ⟨mem_ball_self ((norm_nonneg _).trans_lt
    (mem_ball_iff_norm.1 ht) |>.trans_le hr), mem_ball_self hb⟩)

omit [NormedSpace ℂ F] [CompleteSpace F] in
include hM hr hrM hb in
/-- A point within `M ‖t - t₀‖` of `y₀`, for `t ∈ ball t₀ r`, lies in `ball y₀ b`. -/
private theorem mul_norm_sub_lt (ht : t ∈ ball t₀ r) : M * ‖t - t₀‖ < b := by
  have ht' := mem_ball_iff_norm.1 ht
  rcases (nonneg_of_mem_ball hM hr hb ht).eq_or_lt with h | h
  · simpa [← h] using hb
  · calc M * ‖t - t₀‖ < M * r := mul_lt_mul_of_pos_left ht' h
      _ = r * M := mul_comm _ _
      _ ≤ b := hrM

include hf hr in
/-- If the `n`-th Picard iterate is holomorphic on the disc with values in `ball y₀ b`, the next
one has derivative `f (t, yₙ t)` there. -/
private theorem hasDerivAt_picardIterate_succ_of {n : ℕ}
    (hn : DifferentiableOn ℂ (picardIterate f t₀ y₀ n) (ball t₀ r))
    (hn' : ∀ s ∈ ball t₀ r, picardIterate f t₀ y₀ n s ∈ ball y₀ b) (ht : t ∈ ball t₀ r) :
    HasDerivAt (picardIterate f t₀ y₀ (n + 1)) (f (t, picardIterate f t₀ y₀ n t)) t :=
  have hg : DifferentiableOn ℂ (fun s ↦ f (s, picardIterate f t₀ y₀ n s)) (ball t₀ r) :=
    hf.comp (differentiableOn_id.prodMk hn) fun s hs ↦ ⟨ball_subset_ball hr hs, hn' s hs⟩
  (hg.isConservativeOn.hasDerivAt_wedgeIntegral hg.continuousOn ht).const_add y₀

include hf hM hr hrM hb in
/-- The Picard iterates are holomorphic on the disc and stay within `M ‖t - t₀‖` of `y₀`. -/
private theorem picardIterate_spec (n : ℕ) :
    DifferentiableOn ℂ (picardIterate f t₀ y₀ n) (ball t₀ r) ∧
      ∀ t ∈ ball t₀ r, ‖picardIterate f t₀ y₀ n t - y₀‖ ≤ M * ‖t - t₀‖ := by
  induction n with
  | zero =>
    refine ⟨differentiableOn_const _, fun t ht ↦ ?_⟩
    simp only [picardIterate_zero, sub_self, norm_zero]
    exact mul_nonneg (nonneg_of_mem_ball hM hr hb ht) (norm_nonneg _)
  | succ n ih =>
    have hmem : ∀ s ∈ ball t₀ r, picardIterate f t₀ y₀ n s ∈ ball y₀ b := fun s hs ↦
      mem_ball_iff_norm.2 ((ih.2 s hs).trans_lt (mul_norm_sub_lt hM hr hrM hb hs))
    have hd := fun s (hs : s ∈ ball t₀ r) ↦ hasDerivAt_picardIterate_succ_of hf hr ih.1 hmem hs
    refine ⟨fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt, fun t ht ↦ ?_⟩
    have key := (convex_ball t₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le_mul_pow (n := 0)
      (fun s hs ↦ (hd s hs).hasDerivWithinAt)
      (fun s hs ↦ by simpa using hM _ ⟨ball_subset_ball hr hs, hmem s hs⟩)
      (mem_ball_self ((norm_nonneg _).trans_lt (mem_ball_iff_norm.1 ht))) ht
    simpa [picardIterate_self] using key

include hf hM hr hrM hb in
/-- The Picard iterates are holomorphic on the disc `ball t₀ r`. -/
theorem _root_.DifferentiableOn.differentiableOn_picardIterate (n : ℕ) :
    DifferentiableOn ℂ (picardIterate f t₀ y₀ n) (ball t₀ r) :=
  (picardIterate_spec hf hM hr hrM hb n).1

include hf hM hr hrM hb in
/-- The Picard iterates stay within `M ‖t - t₀‖` of the initial value `y₀`. -/
theorem _root_.DifferentiableOn.norm_picardIterate_sub_le (n : ℕ) (ht : t ∈ ball t₀ r) :
    ‖picardIterate f t₀ y₀ n t - y₀‖ ≤ M * ‖t - t₀‖ :=
  (picardIterate_spec hf hM hr hrM hb n).2 t ht

include hf hM hr hrM hb in
/-- The Picard iterates take values in `ball y₀ b` on the disc `ball t₀ r`. -/
theorem _root_.DifferentiableOn.picardIterate_mem_ball (n : ℕ) (ht : t ∈ ball t₀ r) :
    picardIterate f t₀ y₀ n t ∈ ball y₀ b :=
  mem_ball_iff_norm.2 ((hf.norm_picardIterate_sub_le hM hr hrM hb n ht).trans_lt
    (mul_norm_sub_lt hM hr hrM hb ht))

include hf hM hr hrM hb in
/-- The `(n + 1)`-st Picard iterate has derivative `f (t, yₙ t)` on the disc `ball t₀ r`. -/
theorem _root_.DifferentiableOn.hasDerivAt_picardIterate_succ (n : ℕ) (ht : t ∈ ball t₀ r) :
    HasDerivAt (picardIterate f t₀ y₀ (n + 1)) (f (t, picardIterate f t₀ y₀ n t)) t :=
  hasDerivAt_picardIterate_succ_of hf hr (hf.differentiableOn_picardIterate hM hr hrM hb n)
    (fun _ hs ↦ hf.picardIterate_mem_ball hM hr hrM hb n hs) ht

include hf hM hL hr hrM hb in
/-- Consecutive Picard iterates differ by at most `M Lⁿ ‖t - t₀‖ ^ (n + 1) / (n + 1)!`. -/
theorem _root_.DifferentiableOn.norm_picardIterate_succ_sub_le (n : ℕ) (ht : t ∈ ball t₀ r) :
    ‖picardIterate f t₀ y₀ (n + 1) t - picardIterate f t₀ y₀ n t‖ ≤
      M * L ^ n * ‖t - t₀‖ ^ (n + 1) / (n + 1).factorial := by
  induction n generalizing t with
  | zero => simpa using hf.norm_picardIterate_sub_le hM hr hrM hb 1 ht
  | succ n ih =>
    have hr0 : t₀ ∈ ball t₀ r := mem_ball_self ((norm_nonneg _).trans_lt (mem_ball_iff_norm.1 ht))
    have key := (convex_ball t₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le_mul_pow
      (f := picardIterate f t₀ y₀ (n + 2) - picardIterate f t₀ y₀ (n + 1))
      (C := M * L ^ (n + 1) / (n + 1).factorial) (n := n + 1)
      (fun s hs ↦ ((hf.hasDerivAt_picardIterate_succ hM hr hrM hb (n + 1) hs).sub
        (hf.hasDerivAt_picardIterate_succ hM hr hrM hb n hs)).hasDerivWithinAt)
      (fun s hs ↦ ?_) hr0 ht
    · rw [Pi.sub_apply, Pi.sub_apply, picardIterate_self, picardIterate_self, sub_self,
        sub_zero] at key
      refine key.trans (le_of_eq ?_)
      rw [Nat.factorial_succ (n + 1)]
      push_cast
      field_simp
    · calc ‖f (s, picardIterate f t₀ y₀ (n + 1) s) - f (s, picardIterate f t₀ y₀ n s)‖
          ≤ L * ‖picardIterate f t₀ y₀ (n + 1) s - picardIterate f t₀ y₀ n s‖ :=
            (hL s (ball_subset_ball hr hs)).norm_sub_le
              (hf.picardIterate_mem_ball hM hr hrM hb (n + 1) hs)
              (hf.picardIterate_mem_ball hM hr hrM hb n hs)
        _ ≤ L * (M * L ^ n * ‖s - t₀‖ ^ (n + 1) / (n + 1).factorial) :=
            mul_le_mul_of_nonneg_left (ih hs) L.coe_nonneg
        _ = M * L ^ (n + 1) / (n + 1).factorial * ‖s - t₀‖ ^ (n + 1) := by ring

include hf hM hL hr hrM hb in
/-- The Picard iterates converge uniformly on the disc `ball t₀ r`, to a function taking the value
`y₀` at `t₀`. -/
private theorem exists_tendstoUniformlyOn_picardIterate_aux :
    ∃ y : ℂ → F, y t₀ = y₀ ∧ TendstoUniformlyOn (picardIterate f t₀ y₀) y atTop (ball t₀ r) := by
  set Y := picardIterate f t₀ y₀
  -- The increments of the Picard iterates are bounded on the disc by a summable sequence.
  have hu : ∀ n, ∀ t ∈ ball t₀ r, ‖Y (n + 1) t - Y n t‖ ≤ M * r * (L * r) ^ n / n.factorial := by
    intro n t ht
    have h₁ : ‖t - t₀‖ ^ (n + 1) ≤ r ^ (n + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.1 ht).le _
    have h₂ : 0 ≤ M * L ^ n :=
      mul_nonneg (nonneg_of_mem_ball (y₀ := y₀) hM hr hb ht) (pow_nonneg L.coe_nonneg _)
    calc ‖Y (n + 1) t - Y n t‖ ≤ M * L ^ n * ‖t - t₀‖ ^ (n + 1) / (n + 1).factorial :=
          hf.norm_picardIterate_succ_sub_le hM hL hr hrM hb n ht
      _ ≤ M * L ^ n * r ^ (n + 1) / n.factorial := by
          refine div_le_div₀ (mul_nonneg h₂ ((pow_nonneg (norm_nonneg _) _).trans h₁))
            (mul_le_mul_of_nonneg_left h₁ h₂) (by positivity) ?_
          exact_mod_cast Nat.factorial_le n.le_succ
      _ = M * r * (L * r) ^ n / n.factorial := by ring
  have hsum : Summable fun n : ℕ ↦ M * r * (L * r) ^ n / n.factorial := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (L * r)).mul_left (M * r)
  -- The iterates are `y₀` plus the partial sums of the increments.
  refine ⟨fun t ↦ y₀ + ∑' n, (Y (n + 1) t - Y n t), by simp [Y, picardIterate_self], ?_⟩
  exact (TendstoUniformlyOn.const_left (f := fun _ ↦ y₀)).add
    (tendstoUniformlyOn_tsum_nat hsum hu) |>.congr <| Eventually.of_forall fun N t _ ↦ by
      simp only [Pi.add_apply, Function.const_apply]
      rw [Finset.sum_range_sub (fun n ↦ Y n t)]
      simp [Y]

include hf hM hL hr hrM hb in
/-- **Convergence of the Picard iteration.** The Picard iterates converge uniformly on the disc
`ball t₀ r` to a solution of `y' = f (t, y)` with `y t₀ = y₀` and values in `ball y₀ b`. -/
theorem _root_.DifferentiableOn.exists_tendstoUniformlyOn_picardIterate :
    ∃ y : ℂ → F, y t₀ = y₀ ∧
      (∀ t ∈ ball t₀ r, HasDerivAt y (f (t, y t)) t ∧ y t ∈ ball y₀ b) ∧
        TendstoUniformlyOn (picardIterate f t₀ y₀) y atTop (ball t₀ r) := by
  obtain ⟨y, hy₀, hY⟩ := exists_tendstoUniformlyOn_picardIterate_aux hf hM hL hr hrM hb
  -- The limit stays within `M ‖t - t₀‖` of `y₀`, like the iterates.
  have hmem : ∀ t ∈ ball t₀ r, y t ∈ ball y₀ b := fun t ht ↦
    closedBall_subset_ball (mul_norm_sub_lt hM hr hrM hb ht)
      (isClosed_closedBall.mem_of_tendsto (hY.tendsto_at ht) (Eventually.of_forall fun n ↦
        mem_closedBall_iff_norm.2 (hf.norm_picardIterate_sub_le hM hr hrM hb n ht)))
  -- The derivatives `t ↦ f (t, yₙ t)` of the iterates converge uniformly to `t ↦ f (t, y t)`.
  have hf' : TendstoUniformlyOn (fun n t ↦ f (t, picardIterate f t₀ y₀ n t))
      (fun t ↦ f (t, y t)) atTop (ball t₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff] at hY ⊢
    intro ε hε
    filter_upwards [hY (ε / (L + 1)) (by positivity)] with N hN
    intro t ht
    calc dist (f (t, y t)) (f (t, picardIterate f t₀ y₀ N t))
        ≤ L * dist (y t) (picardIterate f t₀ y₀ N t) :=
          (hL t (ball_subset_ball hr ht)).dist_le_mul _ (hmem t ht) _
            (hf.picardIterate_mem_ball hM hr hrM hb N ht)
      _ ≤ (L + 1) * dist (y t) (picardIterate f t₀ y₀ N t) :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left (hN t ht) (by positivity)
      _ = ε := by field_simp
  refine ⟨y, hy₀, fun t ht ↦ ⟨?_, hmem t ht⟩, hY⟩
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_ball (f := fun n ↦ picardIterate f t₀ y₀ (n + 1))
    hf' (Eventually.of_forall fun n s hs ↦ hf.hasDerivAt_picardIterate_succ hM hr hrM hb n hs)
    (fun s hs ↦ (hY.tendsto_at hs).comp (tendsto_add_atTop_nat 1)) ht

omit [CompleteSpace F] in
include hf hM in
/-- On a smaller ball of states, a bounded holomorphic `f` is Lipschitz in the state, uniformly in
time, by Cauchy's estimate. -/
private theorem lipschitzOnWith_of_lt {b' : ℝ} (hb' : b' < b) (ht : t ∈ ball t₀ a) :
    LipschitzOnWith (M / (b - b')).toNNReal (fun y ↦ f (t, y)) (ball y₀ b') :=
  .of_dist_le_mul fun u hu v hv ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    refine (norm_image_sub_le_of_forall_mem_ball_norm_le
      (hf.comp ((differentiableOn_const t).prodMk differentiableOn_id) fun y hy ↦ ⟨ht, hy⟩) hb'
      (fun y hy ↦ hM _ ⟨ht, hy⟩) (ball_subset_closedBall hu) (ball_subset_closedBall hv)).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)

include hf hM hr hrM hb in
/-- Around every time of `ball t₀ r` there is a smaller concentric disc on which the Picard iterates
converge uniformly to a solution. -/
private theorem exists_lt_tendstoUniformlyOn_picardIterate (ht : t ∈ ball t₀ r) :
    ∃ r' : ℝ, t ∈ ball t₀ r' ∧ ∃ y : ℂ → F,
      (∀ s ∈ ball t₀ r', HasDerivAt y (f (s, y s)) s ∧ y s ∈ ball y₀ b) ∧
        TendstoUniformlyOn (picardIterate f t₀ y₀) y atTop (ball t₀ r') := by
  obtain ⟨r', htr', hr'⟩ := exists_between (mem_ball.1 ht)
  have hr'M : r' * M < b := by
    rcases (nonneg_of_mem_ball hM hr hb ht).eq_or_lt with h | h
    · simpa [← h] using hb
    · exact (mul_lt_mul_of_pos_right hr' h).trans_le hrM
  -- The iterates on `ball t₀ r'` stay in a ball `ball y₀ b'` with `b' < b`.
  obtain ⟨b', hb', hb'b⟩ := exists_between (max_lt hb hr'M)
  have hsub : ball t₀ a ×ˢ ball y₀ b' ⊆ ball t₀ a ×ˢ ball y₀ b :=
    prod_mono_right (ball_subset_ball hb'b.le)
  obtain ⟨y, -, hy, hY⟩ := (hf.mono hsub).exists_tendstoUniformlyOn_picardIterate
    (fun p hp ↦ hM p (hsub hp)) (fun s hs ↦ lipschitzOnWith_of_lt hf hM hb'b hs)
    (hr'.le.trans hr) ((le_max_right _ _).trans hb'.le) ((le_max_left _ _).trans_lt hb')
  exact ⟨r', htr', y, fun s hs ↦ ⟨(hy s hs).1, ball_subset_ball hb'b.le (hy s hs).2⟩, hY⟩

include hf hM hr hrM hb in
/-- **Local convergence of the Picard iteration.** Without a Lipschitz bound on `f`, the Picard
iterates converge locally uniformly on the disc `ball t₀ r` to a solution of `y' = f (t, y)` with
`y t₀ = y₀` and values in `ball y₀ b`. -/
theorem _root_.DifferentiableOn.exists_tendstoLocallyUniformlyOn_picardIterate :
    ∃ y : ℂ → F, y t₀ = y₀ ∧
      (∀ t ∈ ball t₀ r, HasDerivAt y (f (t, y t)) t ∧ y t ∈ ball y₀ b) ∧
        TendstoLocallyUniformlyOn (picardIterate f t₀ y₀) y atTop (ball t₀ r) := by
  -- The solutions on the smaller discs are all the pointwise limit of the same iterates.
  set y : ℂ → F := fun t ↦ limUnder atTop fun n ↦ picardIterate f t₀ y₀ n t
  have key : ∀ t ∈ ball t₀ r, ∃ r' : ℝ, t ∈ ball t₀ r' ∧
      (∀ s ∈ ball t₀ r', HasDerivAt y (f (s, y s)) s ∧ y s ∈ ball y₀ b) ∧
        TendstoUniformlyOn (picardIterate f t₀ y₀) y atTop (ball t₀ r') := by
    intro t ht
    obtain ⟨r', ht', z, hz, hZ⟩ := exists_lt_tendstoUniformlyOn_picardIterate hf hM hr hrM hb ht
    have hzy : EqOn z y (ball t₀ r') := fun s hs ↦ (hZ.tendsto_at hs).limUnder_eq.symm
    refine ⟨r', ht', fun s hs ↦ ?_, hZ.congr_right hzy⟩
    rw [← hzy hs]
    exact ⟨(hz s hs).1.congr_of_eventuallyEq
      (hzy.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hs)), (hz s hs).2⟩
  refine ⟨y, by simp [y, tendsto_const_nhds.limUnder_eq], fun t ht ↦ ?_, fun u hu t ht ↦ ?_⟩
  · obtain ⟨r', ht', h, -⟩ := key t ht
    exact h t ht'
  · obtain ⟨r', ht', -, h⟩ := key t ht
    exact ⟨ball t₀ r', mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht'), h u hu⟩

include hf hM hr hrM hb in
/-- **Cauchy's existence theorem for holomorphic differential equations.** Let `f : ℂ × F → F` be
holomorphic on the polydisc `ball t₀ a ×ˢ ball y₀ b` and bounded there by `M`. For every radius
`r ≤ a` with `r M ≤ b`, the equation `y' = f (t, y)` has a solution `y` with `y t₀ = y₀` on the disc
`ball t₀ r`, with values in `ball y₀ b`. It is holomorphic on the disc, and the locally uniform
limit of the Picard iterates by `DifferentiableOn.exists_tendstoLocallyUniformlyOn_picardIterate`.
For uniqueness see `IsOpen.eqOn_of_isPreconnected_of_hasDerivAt_of_lipschitzOnWith`. -/
theorem _root_.DifferentiableOn.exists_eq_forall_mem_ball_hasDerivAt :
    ∃ y : ℂ → F, y t₀ = y₀ ∧ ∀ t ∈ ball t₀ r, HasDerivAt y (f (t, y t)) t ∧ y t ∈ ball y₀ b :=
  let ⟨y, hy₀, hy, _⟩ := hf.exists_tendstoLocallyUniformlyOn_picardIterate hM hr hrM hb
  ⟨y, hy₀, hy⟩

end Existence

end TauCeti
