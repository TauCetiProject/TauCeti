/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.Calculus.MeanValue.PowerMajorant

/-!
# Holomorphic solutions of differential equations in a complex time variable

Let `F` be a complex Banach space and `f : ℂ × F → F` holomorphic on the polydisc
`ball t₀ a ×ˢ ball y₀ b`, bounded there by `M`, and Lipschitz in the state with constant `L`,
uniformly in time. Cauchy's existence theorem for the equation `y' = f (t, y)` with `y t₀ = y₀`
gives a holomorphic solution on the disc `ball t₀ r` for every radius `r ≤ a` with `r M ≤ b`,
taking values in `ball y₀ b` (`TauCeti.exists_eq_forall_mem_ball_hasDerivAt`). The radius depends
only on `a`, `b` and `M`, not on the Lipschitz constant.

Solutions are unique: two solutions of `y' = f (t, y)` on a disc `ball t₀ r` which agree at `t₀`
and take values in a set on which `f (t, ·)` is `L`-Lipschitz for every time `t` of the disc agree
on the whole disc (`TauCeti.eqOn_ball_of_hasDerivAt_of_lipschitzOnWith`), and then on every
preconnected open set of times on which they are solutions
(`TauCeti.eqOn_of_isPreconnected_of_hasDerivAt_of_lipschitzOnWith`). Uniqueness uses neither the
holomorphy of `f` nor the completeness of `F`.

The local solutions of these equations are the holomorphic horizontal sections of a holomorphic
connection over a one-dimensional base, written in a product chart: the horizontal section through
`(t₀, y₀)` of the connection whose horizontal lift of `∂_t` at `(t, y)` is `∂_t + f (t, y) ∂_y` is
the graph of the solution through `y₀`.

## Implementation notes

The solution is the uniform limit of the Picard iterates `y₀, y₁, y₂, …` on `ball t₀ r`, where
`yₙ₊₁` is the primitive of the holomorphic function `t ↦ f (t, yₙ t)` on the disc vanishing at
`t₀`, shifted by `y₀`; primitives exist by Mathlib's Morera theorem for discs
(`DifferentiableOn.isExactOn_ball`). The time domain is a disc rather than an interval, so the
classical estimates are proved along the segments from `t₀`: a derivative bound
`‖g' t‖ ≤ C ‖t - t₀‖ ^ n` on the disc gives `‖g t - g t₀‖ ≤ C ‖t - t₀‖ ^ (n + 1) / (n + 1)`
(`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le_mul_pow`). Inductively,
`‖yₙ t - y₀‖ ≤ M ‖t - t₀‖`, so every iterate stays in the polydisc, and
`‖yₙ₊₁ t - yₙ t‖ ≤ M Lⁿ ‖t - t₀‖ ^ (n + 1) / (n + 1)!`, so the iterates converge uniformly on the
disc. The derivatives `t ↦ f (t, yₙ t)` converge uniformly as well, so the limit has derivative
`f (t, y t)` (`hasDerivAt_of_tendstoUniformlyOn`). The same estimate, started from a bound on the
difference of two solutions, proves uniqueness.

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

variable {f : ℂ × F → F} {s : Set F} {L : ℝ≥0} {t₀ : ℂ} {r : ℝ} {y z : ℂ → F}

/-- **Uniqueness of solutions on a disc.** Let `f (t, ·)` be `L`-Lipschitz on a set `s` for every
time `t` of the disc `ball t₀ r`. Two solutions `y` and `z` of `y' = f (t, y)` on the disc, with
values in `s`, which agree at `t₀` agree on the whole disc. -/
theorem eqOn_ball_of_hasDerivAt_of_lipschitzOnWith
    (hL : ∀ t ∈ ball t₀ r, LipschitzOnWith L (fun x ↦ f (t, x)) s)
    (hy : ∀ t ∈ ball t₀ r, HasDerivAt y (f (t, y t)) t ∧ y t ∈ s)
    (hz : ∀ t ∈ ball t₀ r, HasDerivAt z (f (t, z t)) t ∧ z t ∈ s) (h₀ : y t₀ = z t₀) :
    EqOn y z (ball t₀ r) := by
  intro t ht
  -- Work on a closed disc `closedBall t₀ ρ` inside `ball t₀ r` containing `t`, on which the
  -- difference `y - z` is bounded by some `C`.
  set ρ := (‖t - t₀‖ + r) / 2
  have hρt : ‖t - t₀‖ ≤ ρ := by
    have := mem_ball_iff_norm.1 ht
    simp only [ρ]
    linarith
  have hρ : closedBall t₀ ρ ⊆ ball t₀ r := closedBall_subset_ball (by
    have := mem_ball_iff_norm.1 ht
    simp only [ρ]
    linarith)
  have hderiv : ∀ x ∈ closedBall t₀ ρ,
      HasDerivAt (y - z) (f (x, y x) - f (x, z x)) x := fun x hx ↦
    (hy x (hρ hx)).1.sub (hz x (hρ hx)).1
  obtain ⟨C, hC⟩ := (isCompact_closedBall t₀ ρ).exists_bound_of_continuousOn
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  -- By induction, `‖(y - z) x‖ ≤ C Lⁿ ‖x - t₀‖ⁿ / n!` on the closed disc.
  have key : ∀ n : ℕ, ∀ x ∈ closedBall t₀ ρ,
      ‖(y - z) x‖ ≤ C * (L * ‖x - t₀‖) ^ n / n.factorial := by
    intro n
    induction n with
    | zero => simpa using hC
    | succ n ih =>
      intro x hx
      have hb := (convex_closedBall t₀ ρ).norm_image_sub_le_of_norm_hasDerivWithin_le_mul_pow
        (C := C * L ^ (n + 1) / n.factorial) (n := n)
        (fun x hx ↦ (hderiv x hx).hasDerivWithinAt) (fun x' hx' ↦ ?_)
        (mem_closedBall_self ((norm_nonneg _).trans hρt)) hx
      · rw [Pi.sub_apply (f := y), Pi.sub_apply (f := y), h₀, sub_self, sub_zero] at hb
        refine hb.trans (le_of_eq ?_)
        rw [Nat.factorial_succ]
        push_cast
        field_simp
        ring
      · calc ‖f (x', y x') - f (x', z x')‖ ≤ L * ‖y x' - z x'‖ :=
              (hL x' (hρ hx')).norm_sub_le (hy x' (hρ hx')).2 (hz x' (hρ hx')).2
          _ ≤ L * (C * (L * ‖x' - t₀‖) ^ n / n.factorial) :=
              mul_le_mul_of_nonneg_left (ih x' hx') L.coe_nonneg
          _ = C * L ^ (n + 1) / n.factorial * ‖x' - t₀‖ ^ n := by ring
  -- The bounds tend to `0`.
  have hlim := ((FloorSemiring.tendsto_pow_div_factorial_atTop (L * ‖t - t₀‖)).const_mul C)
  rw [mul_zero] at hlim
  have h0 : ‖(y - z) t‖ ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall fun n ↦ by
    simpa only [mul_div_assoc] using key n t (mem_closedBall_iff_norm.2 hρt))
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- **Uniqueness of solutions on a preconnected open set.** Let `f (t, ·)` be `L`-Lipschitz on a
set `s` for every time `t` of a preconnected open set `U ⊆ ℂ`. Two solutions `y` and `z` of
`y' = f (t, y)` on `U`, with values in `s`, which agree at one time `t₁ ∈ U` agree on `U`. -/
theorem eqOn_of_isPreconnected_of_hasDerivAt_of_lipschitzOnWith {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hL : ∀ t ∈ U, LipschitzOnWith L (fun x ↦ f (t, x)) s)
    (hy : ∀ t ∈ U, HasDerivAt y (f (t, y t)) t ∧ y t ∈ s)
    (hz : ∀ t ∈ U, HasDerivAt z (f (t, z t)) t ∧ z t ∈ s) {t₁ : ℂ} (ht₁ : t₁ ∈ U)
    (h₁ : y t₁ = z t₁) : EqOn y z U := by
  -- Solutions agreeing at a time of `U` agree near it, on a disc inside `U`.
  have hloc : ∀ t ∈ U, y t = z t → y =ᶠ[𝓝 t] z := fun t ht hyz ↦ by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU t ht
    exact eventuallyEq_of_mem (ball_mem_nhds t hε)
      (eqOn_ball_of_hasDerivAt_of_lipschitzOnWith (fun x hx ↦ hL x (hεU hx))
        (fun x hx ↦ hy x (hεU hx)) (fun x hx ↦ hz x (hεU hx)) hyz)
  -- The times near which the solutions agree form an open set, closed in `U`.
  set A := {t | y =ᶠ[𝓝 t] z}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun t ht ↦ ht.eventually_nhds
  have hclosure : closure A ∩ U ⊆ A := by
    rintro t ⟨htA, htU⟩
    refine hloc t htU (sub_eq_zero.1 ?_)
    have hfreq : ∃ᶠ x in 𝓝 t, (y - z) x ∈ ({0} : Set F) :=
      (mem_closure_iff_frequently.1 htA).mono fun x hx ↦ sub_eq_zero.2 hx.eq_of_nhds
    exact isClosed_singleton.mem_of_frequently_of_tendsto hfreq
      (((hy t htU).1.sub (hz t htU).1).continuousAt.tendsto)
  have hUA := hUc.subset_of_closure_inter_subset hA ⟨t₁, ht₁, hloc t₁ ht₁ h₁⟩ hclosure
  exact fun t ht ↦ (hUA ht).eq_of_nhds

end Uniqueness

section Existence

variable [CompleteSpace F] {f : ℂ × F → F} {t₀ t : ℂ} {y₀ : F} {a b r M : ℝ} {L : ℝ≥0}

open Classical in
/-- A primitive of `g` on the disc `ball t₀ r` vanishing at `t₀`, when `g` is holomorphic on the
disc, and `0` otherwise. -/
private noncomputable def ballPrimitive (t₀ : ℂ) (r : ℝ) (g : ℂ → F) : ℂ → F :=
  if h : DifferentiableOn ℂ g (ball t₀ r) then (h.isExactOn_ball.with_val_at t₀ 0).choose else 0

private theorem ballPrimitive_self (g : ℂ → F) : ballPrimitive t₀ r g t₀ = 0 := by
  unfold ballPrimitive
  split_ifs with h
  · exact (h.isExactOn_ball.with_val_at t₀ 0).choose_spec.1
  · exact Pi.zero_apply t₀

private theorem hasDerivAt_ballPrimitive {g : ℂ → F} (hg : DifferentiableOn ℂ g (ball t₀ r))
    (ht : t ∈ ball t₀ r) : HasDerivAt (ballPrimitive t₀ r g) (g t) t := by
  simp only [ballPrimitive, hg, ↓reduceDIte]
  exact (hg.isExactOn_ball.with_val_at t₀ 0).choose_spec.2 t ht

/-- The Picard iterates of `y' = f (t, y)` with `y t₀ = y₀` on the disc `ball t₀ r`. -/
private noncomputable def picardIterate (f : ℂ × F → F) (t₀ : ℂ) (y₀ : F) (r : ℝ) : ℕ → ℂ → F
  | 0 => fun _ ↦ y₀
  | n + 1 => fun t ↦ y₀ + ballPrimitive t₀ r (fun s ↦ f (s, picardIterate f t₀ y₀ r n s)) t

private theorem picardIterate_self (n : ℕ) : picardIterate f t₀ y₀ r n t₀ = y₀ := by
  cases n <;> simp [picardIterate, ballPrimitive_self]

variable (hf : DifferentiableOn ℂ f (ball t₀ a ×ˢ ball y₀ b))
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
    (hn : DifferentiableOn ℂ (picardIterate f t₀ y₀ r n) (ball t₀ r))
    (hn' : ∀ s ∈ ball t₀ r, picardIterate f t₀ y₀ r n s ∈ ball y₀ b) (ht : t ∈ ball t₀ r) :
    HasDerivAt (picardIterate f t₀ y₀ r (n + 1)) (f (t, picardIterate f t₀ y₀ r n t)) t :=
  (hasDerivAt_ballPrimitive (hf.comp (differentiableOn_id.prodMk hn)
    fun s hs ↦ ⟨ball_subset_ball hr hs, hn' s hs⟩) ht).const_add y₀

include hf hM hr hrM hb in
/-- The Picard iterates are holomorphic on the disc and stay within `M ‖t - t₀‖` of `y₀`. -/
private theorem picardIterate_spec (n : ℕ) :
    DifferentiableOn ℂ (picardIterate f t₀ y₀ r n) (ball t₀ r) ∧
      ∀ t ∈ ball t₀ r, ‖picardIterate f t₀ y₀ r n t - y₀‖ ≤ M * ‖t - t₀‖ := by
  induction n with
  | zero =>
    refine ⟨differentiableOn_const _, fun t ht ↦ ?_⟩
    simp only [picardIterate, sub_self, norm_zero]
    exact mul_nonneg (nonneg_of_mem_ball hM hr hb ht) (norm_nonneg _)
  | succ n ih =>
    have hmem : ∀ s ∈ ball t₀ r, picardIterate f t₀ y₀ r n s ∈ ball y₀ b := fun s hs ↦
      mem_ball_iff_norm.2 ((ih.2 s hs).trans_lt (mul_norm_sub_lt hM hr hrM hb hs))
    have hd := fun s (hs : s ∈ ball t₀ r) ↦ hasDerivAt_picardIterate_succ_of hf hr ih.1 hmem hs
    refine ⟨fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt, fun t ht ↦ ?_⟩
    have key := (convex_ball t₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le_mul_pow (n := 0)
      (fun s hs ↦ (hd s hs).hasDerivWithinAt)
      (fun s hs ↦ by simpa using hM _ ⟨ball_subset_ball hr hs, hmem s hs⟩)
      (mem_ball_self ((norm_nonneg _).trans_lt (mem_ball_iff_norm.1 ht))) ht
    simpa [picardIterate_self] using key

include hf hM hr hrM hb in
private theorem picardIterate_mem_ball (n : ℕ) (ht : t ∈ ball t₀ r) :
    picardIterate f t₀ y₀ r n t ∈ ball y₀ b :=
  mem_ball_iff_norm.2 (((picardIterate_spec hf hM hr hrM hb n).2 t ht).trans_lt
    (mul_norm_sub_lt hM hr hrM hb ht))

include hf hM hr hrM hb in
private theorem hasDerivAt_picardIterate_succ (n : ℕ) (ht : t ∈ ball t₀ r) :
    HasDerivAt (picardIterate f t₀ y₀ r (n + 1)) (f (t, picardIterate f t₀ y₀ r n t)) t :=
  hasDerivAt_picardIterate_succ_of hf hr (picardIterate_spec hf hM hr hrM hb n).1
    (fun _ hs ↦ picardIterate_mem_ball hf hM hr hrM hb n hs) ht

include hf hM hL hr hrM hb in
/-- Consecutive Picard iterates differ by at most `M Lⁿ ‖t - t₀‖ ^ (n + 1) / (n + 1)!`. -/
private theorem norm_picardIterate_succ_sub_le (n : ℕ) (ht : t ∈ ball t₀ r) :
    ‖picardIterate f t₀ y₀ r (n + 1) t - picardIterate f t₀ y₀ r n t‖ ≤
      M * L ^ n * ‖t - t₀‖ ^ (n + 1) / (n + 1).factorial := by
  induction n generalizing t with
  | zero => simpa [picardIterate] using (picardIterate_spec hf hM hr hrM hb 1).2 t ht
  | succ n ih =>
    have hr0 : t₀ ∈ ball t₀ r := mem_ball_self ((norm_nonneg _).trans_lt (mem_ball_iff_norm.1 ht))
    have key := (convex_ball t₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le_mul_pow
      (f := picardIterate f t₀ y₀ r (n + 2) - picardIterate f t₀ y₀ r (n + 1))
      (C := M * L ^ (n + 1) / (n + 1).factorial) (n := n + 1)
      (fun s hs ↦ ((hasDerivAt_picardIterate_succ hf hM hr hrM hb (n + 1) hs).sub
        (hasDerivAt_picardIterate_succ hf hM hr hrM hb n hs)).hasDerivWithinAt)
      (fun s hs ↦ ?_) hr0 ht
    · rw [Pi.sub_apply, Pi.sub_apply, picardIterate_self, picardIterate_self, sub_self,
        sub_zero] at key
      refine key.trans (le_of_eq ?_)
      rw [Nat.factorial_succ (n + 1)]
      push_cast
      field_simp
    · calc ‖f (s, picardIterate f t₀ y₀ r (n + 1) s) - f (s, picardIterate f t₀ y₀ r n s)‖
          ≤ L * ‖picardIterate f t₀ y₀ r (n + 1) s - picardIterate f t₀ y₀ r n s‖ :=
            (hL s (ball_subset_ball hr hs)).norm_sub_le
              (picardIterate_mem_ball hf hM hr hrM hb (n + 1) hs)
              (picardIterate_mem_ball hf hM hr hrM hb n hs)
        _ ≤ L * (M * L ^ n * ‖s - t₀‖ ^ (n + 1) / (n + 1).factorial) :=
            mul_le_mul_of_nonneg_left (ih hs) L.coe_nonneg
        _ = M * L ^ (n + 1) / (n + 1).factorial * ‖s - t₀‖ ^ (n + 1) := by ring

include hf hM hL hr hrM hb in
/-- The Picard iterates converge uniformly on the disc `ball t₀ r`, to a function taking the value
`y₀` at `t₀`. -/
private theorem exists_tendstoUniformlyOn_picardIterate :
    ∃ y : ℂ → F, y t₀ = y₀ ∧ TendstoUniformlyOn (picardIterate f t₀ y₀ r) y atTop (ball t₀ r) := by
  set Y := picardIterate f t₀ y₀ r
  -- The increments of the Picard iterates are bounded on the disc by a summable sequence.
  have hu : ∀ n, ∀ t ∈ ball t₀ r, ‖Y (n + 1) t - Y n t‖ ≤ M * r * (L * r) ^ n / n.factorial := by
    intro n t ht
    have h₁ : ‖t - t₀‖ ^ (n + 1) ≤ r ^ (n + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.1 ht).le _
    have h₂ : 0 ≤ M * L ^ n :=
      mul_nonneg (nonneg_of_mem_ball (y₀ := y₀) hM hr hb ht) (pow_nonneg L.coe_nonneg _)
    calc ‖Y (n + 1) t - Y n t‖ ≤ M * L ^ n * ‖t - t₀‖ ^ (n + 1) / (n + 1).factorial :=
          norm_picardIterate_succ_sub_le hf hM hL hr hrM hb n ht
      _ ≤ M * L ^ n * r ^ (n + 1) / n.factorial := by
          refine div_le_div₀ (mul_nonneg h₂ ((pow_nonneg (norm_nonneg _) _).trans h₁))
            (mul_le_mul_of_nonneg_left h₁ h₂) (by positivity) ?_
          exact_mod_cast Nat.factorial_le n.le_succ
      _ = M * r * (L * r) ^ n / n.factorial := by ring
  have hsum : Summable fun n : ℕ ↦ M * r * (L * r) ^ n / n.factorial := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (L * r)).mul_left (M * r)
  -- The iterates are `y₀` plus the partial sums of the increments.
  refine ⟨fun t ↦ y₀ + ∑' n, (Y (n + 1) t - Y n t), by simp [Y, picardIterate_self], ?_⟩
  have hT := tendstoUniformlyOn_tsum_nat hsum hu
  rw [Metric.tendstoUniformlyOn_iff] at hT ⊢
  intro ε hε
  filter_upwards [hT ε hε] with N hN
  intro t ht
  specialize hN t ht
  rw [Finset.sum_range_sub (fun n ↦ Y n t) N, show Y 0 t = y₀ by simp [Y, picardIterate],
    dist_eq_norm] at hN
  rw [dist_eq_norm]
  convert hN using 2
  abel

include hf hM hL hr hrM hb in
/-- **Cauchy's existence theorem for holomorphic differential equations.** Let `f : ℂ × F → F` be
holomorphic on the polydisc `ball t₀ a ×ˢ ball y₀ b`, bounded there by `M`, and `L`-Lipschitz in the
state for every time of `ball t₀ a`. For every radius `r ≤ a` with `r M ≤ b`, the equation
`y' = f (t, y)` has a solution `y` with `y t₀ = y₀` on the disc `ball t₀ r`, with values in
`ball y₀ b`. It is holomorphic on the disc, and unique there by
`TauCeti.eqOn_ball_of_hasDerivAt_of_lipschitzOnWith`. -/
theorem exists_eq_forall_mem_ball_hasDerivAt :
    ∃ y : ℂ → F, y t₀ = y₀ ∧ ∀ t ∈ ball t₀ r, HasDerivAt y (f (t, y t)) t ∧ y t ∈ ball y₀ b := by
  obtain ⟨y, hy₀, hY⟩ := exists_tendstoUniformlyOn_picardIterate hf hM hL hr hrM hb
  -- The limit stays within `M ‖t - t₀‖` of `y₀`, like the iterates.
  have hmem : ∀ t ∈ ball t₀ r, y t ∈ ball y₀ b := fun t ht ↦
    closedBall_subset_ball (mul_norm_sub_lt hM hr hrM hb ht)
      (isClosed_closedBall.mem_of_tendsto (hY.tendsto_at ht) (Eventually.of_forall fun n ↦
        mem_closedBall_iff_norm.2 ((picardIterate_spec hf hM hr hrM hb n).2 t ht)))
  -- The derivatives `t ↦ f (t, yₙ t)` of the iterates converge uniformly to `t ↦ f (t, y t)`.
  have hf' : TendstoUniformlyOn (fun n t ↦ f (t, picardIterate f t₀ y₀ r n t))
      (fun t ↦ f (t, y t)) atTop (ball t₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff] at hY ⊢
    intro ε hε
    filter_upwards [hY (ε / (L + 1)) (by positivity)] with N hN
    intro t ht
    calc dist (f (t, y t)) (f (t, picardIterate f t₀ y₀ r N t))
        ≤ L * dist (y t) (picardIterate f t₀ y₀ r N t) :=
          (hL t (ball_subset_ball hr ht)).dist_le_mul _ (hmem t ht) _
            (picardIterate_mem_ball hf hM hr hrM hb N ht)
      _ ≤ (L + 1) * dist (y t) (picardIterate f t₀ y₀ r N t) :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left (hN t ht) (by positivity)
      _ = ε := by field_simp
  refine ⟨y, hy₀, fun t ht ↦ ⟨?_, hmem t ht⟩⟩
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_ball (f := fun n ↦ picardIterate f t₀ y₀ r (n + 1))
    hf' (Eventually.of_forall fun n s hs ↦ hasDerivAt_picardIterate_succ hf hM hr hrM hb n hs)
    (fun s hs ↦ (hY.tendsto_at hs).comp (tendsto_add_atTop_nat 1)) ht

end Existence

end TauCeti
