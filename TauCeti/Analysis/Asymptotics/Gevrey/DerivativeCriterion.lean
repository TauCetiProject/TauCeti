/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Gevrey.Poincare
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Asymptotics.Gevrey.Algebra

/-!
# Gevrey asymptotics and bounds on all derivatives

In the coordinate `x = exp ζ` the derivative `d/dx` is the operator `D g ζ = exp(−ζ) g′(ζ)`: the
`N`-th iterate of `D` on `F ∘ exp` is `F⁽ᴺ⁾ ∘ exp`. For a holomorphic function `f` on the sector
`logSector α β ρ`, with values in a complex Banach space, and every real `s`, this file proves that
`f` is Gevrey asymptotic of order `s` to some series if and only if on every proper subsector there
are `C` and `A` with `‖Dᴺ f‖ ≤ C Aᴺ (N!)^(s+1)` for all `N`.

If `f` is Gevrey asymptotic to `∑ aₙ xⁿ`, then `Dᴺ f` is also the `N`-th derivative of the remainder
after `N` terms, and Cauchy's estimate on a disc of radius `c |x|` about `x`, with `c` depending
only on the two subsectors, gives the bound. A single estimate for the `N`-th derivative is needed
here: iterating the estimate for one derivative loses the uniformity in `N`.

Conversely, a bound on `D (Dⁿ f)` gives `Dⁿ f` a limit `bₙ` at the vertex, the same along all rays,
and integrating `N` times from the vertex bounds the remainder of the Taylor series `∑ bₙ xⁿ / n!`
after `N` terms by `sup ‖Dᴺ f‖ |x|ᴺ / N!`.

Completeness is needed for the converse. In the span of the functions `t ↦ (x + 1 + t)⁻ᵏ` on
`[0, 1]`, with the supremum norm, `x` in a small sector at `0` and `k ≥ 1`, take
`f x = (t ↦ (x + 1 + t)⁻¹)`. Its derivatives satisfy the bounds for `s = 0`, but its limit
`t ↦ (1 + t)⁻¹` at the vertex is not in the span.

## Main results

* `TauCeti.exists_isGevreyAsymp_iff_forall_norm_iterate_le`: the criterion.
* `TauCeti.IsGevreyAsymp.exists_norm_iterate_le`: the bounds on the derivatives, for values in any
  complex normed space.
* `TauCeti.exists_isGevreyAsymp_of_forall_norm_iterate_le`: the converse.
* `TauCeti.IsGevreyAsymp.iterate_exp_neg_smul_deriv`: all derivatives of a Gevrey asymptotic
  function are Gevrey asymptotic of the same order to the derived series.
* `TauCeti.IsGevreyAsymp.tendsto_iterate_exp_neg_smul_deriv`: `Dᴺ f` tends to `N! a_N` at the
  vertex.
* `TauCeti.iterate_exp_neg_smul_deriv_comp_exp`: `Dᴺ (F ∘ exp) = F⁽ᴺ⁾ ∘ exp`.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II. Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Proposition 1.2.11, p. 18.
-/

public section

open Set Complex Filter Metric
open scoped Nat Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section Iterate

/-- The iterates of `exp(−ζ) d/dζ` on functions that agree on an open set agree there. -/
private theorem eqOn_iterate {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → E} (h : EqOn f g U) (N : ℕ) :
    EqOn ((fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] f)
      ((fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] g) U := by
  induction N with
  | zero => exact h
  | succ N ih =>
    intro ζ hζ
    simp only [Function.iterate_succ_apply', (ih.eventuallyEq_of_mem (hU.mem_nhds hζ)).deriv_eq]

/-- The chain rule for `G ∘ exp`, for an arbitrary function `G`: where `G` is not differentiable,
neither is `G ∘ exp`, and both derivatives are `0`. -/
private theorem exp_neg_smul_deriv_comp_exp (G : ℂ → E) (ζ : ℂ) :
    cexp (-ζ) • deriv (G ∘ cexp) ζ = deriv G (cexp ζ) := by
  by_cases hG : DifferentiableAt ℂ G (cexp ζ)
  · rw [(hG.hasDerivAt.scomp ζ (Complex.hasDerivAt_exp ζ)).deriv, smul_smul, ← Complex.exp_add,
      neg_add_cancel, exp_zero, one_smul]
  suffices ¬ DifferentiableAt ℂ (G ∘ cexp) ζ by
    rw [deriv_zero_of_not_differentiableAt hG, deriv_zero_of_not_differentiableAt this, smul_zero]
  -- `G x = (G ∘ exp) (ζ + log (x / exp ζ))` for `x ≠ 0`.
  refine fun h ↦ hG ?_
  have hlog : DifferentiableAt ℂ (fun x ↦ ζ + log (x / cexp ζ)) (cexp ζ) :=
    ((differentiableAt_id.div_const _).clog (by simp)).const_add ζ
  have h' : DifferentiableAt ℂ (G ∘ cexp) (ζ + log (cexp ζ / cexp ζ)) := by
    simpa [div_self (exp_ne_zero ζ)] using h
  refine (h'.comp (cexp ζ) hlog).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds (exp_ne_zero ζ)] with x hx
  simp only [Function.comp_apply]
  rw [Complex.exp_add, exp_log (div_ne_zero hx (exp_ne_zero ζ)), mul_div_cancel₀ _ (exp_ne_zero ζ)]

/-- **The derivative in the coordinate `x = exp ζ`.** The `N`-th iterate of `exp(−ζ) d/dζ` on
`F ∘ exp` is `F⁽ᴺ⁾ ∘ exp`, for every function `F`. -/
theorem iterate_exp_neg_smul_deriv_comp_exp (F : ℂ → E) (N : ℕ) :
    (fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] (F ∘ cexp) = iteratedDeriv N F ∘ cexp := by
  induction N with
  | zero => simp
  | succ N ih =>
    ext ζ
    rw [Function.iterate_succ_apply', ih, exp_neg_smul_deriv_comp_exp, iteratedDeriv_succ,
      Function.comp_apply]

/-- The iterates of `exp(−ζ) d/dζ` on a holomorphic function are holomorphic. -/
private theorem differentiableOn_iterate [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f U) (N : ℕ) :
    DifferentiableOn ℂ ((fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] f) U := by
  induction N with
  | zero => exact hf
  | succ N ih =>
    rw [Function.iterate_succ']
    exact (differentiable_exp.comp differentiable_neg).differentiableOn.smul (ih.deriv hU)

/-- The derivative `exp(−ζ) d/dζ` of the remainder after `N + 1` terms is the remainder after `N`
terms of the derivative, for the derived series. -/
private theorem exp_neg_smul_deriv_sub_sum_range {f : ℂ → E} {ζ : ℂ}
    (hf : DifferentiableAt ℂ f ζ) (a : ℕ → E) (N : ℕ) :
    cexp (-ζ) • deriv (fun w ↦ f w - ∑ n ∈ Finset.range (N + 1), cexp (n * w) • a n) ζ =
      cexp (-ζ) • deriv f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • (((n : ℂ) + 1) • a (n + 1)) := by
  have hsum : HasDerivAt (fun w ↦ ∑ n ∈ Finset.range (N + 1), cexp (n * w) • a n)
      (∑ n ∈ Finset.range (N + 1), (cexp (n * ζ) * (n * 1)) • a n) ζ :=
    HasDerivAt.fun_sum fun n _ ↦ (((hasDerivAt_id ζ).const_mul (n : ℂ)).cexp).smul_const (a n)
  rw [(hf.hasDerivAt.fun_sub hsum).deriv, exp_neg_smul_sub_sum_range]

/-- The `N`-th derivative does not see the terms of degree less than `N`. -/
private theorem iterate_sub_sum_range {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E} (a : ℕ → E) (N : ℕ)
    (hf : ∀ n < N, DifferentiableOn ℂ ((fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[n] f) U) :
    EqOn ((fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N]
        (fun w ↦ f w - ∑ n ∈ Finset.range N, cexp (n * w) • a n))
      ((fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] f) U := by
  induction N generalizing f a with
  | zero => simp [EqOn]
  | succ N ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hf₀ : DifferentiableOn ℂ f U := hf 0 N.succ_pos
    exact (eqOn_iterate hU (fun ζ hζ ↦ exp_neg_smul_deriv_sub_sum_range
      (hf₀.differentiableAt (hU.mem_nhds hζ)) a N) N).trans
        (ih (fun n ↦ ((n : ℂ) + 1) • a (n + 1)) fun n hn ↦ by
          simpa only [Function.iterate_succ_apply] using hf (n + 1) (Nat.succ_lt_succ hn))

end Iterate

section Cauchy

/-- The chain rule for `H (ζ + log (1 + u))`, for an arbitrary function `H`. -/
private theorem deriv_comp_add_log (H : ℂ → E) (ζ : ℂ) {u : ℂ} (hu : 1 + u ∈ slitPlane) :
    deriv (fun u ↦ H (ζ + log (1 + u))) u =
      cexp (-log (1 + u)) • deriv H (ζ + log (1 + u)) := by
  have h := exp_neg_smul_deriv_comp_exp (fun x ↦ H (ζ + log x)) (log (1 + u))
  rw [exp_log (slitPlane_ne_zero hu)] at h
  rw [deriv_comp_const_add (fun x ↦ H (ζ + log x)) 1 u, ← h]
  have hpi : (log (1 + u)).im < Real.pi := by
    rw [log_im]
    exact (arg_le_pi _).lt_of_ne (mem_slitPlane_iff_arg.1 hu).1
  have hev : (fun x ↦ H (ζ + log x)) ∘ cexp =ᶠ[𝓝 (log (1 + u))] fun w ↦ H (ζ + w) := by
    filter_upwards [continuous_im.continuousAt.eventually_const_lt (neg_pi_lt_log_im (1 + u)),
      continuous_im.continuousAt.eventually_lt_const hpi] with w h₁ h₂
    simp only [Function.comp_apply, log_exp h₁ h₂.le]
  rw [hev.deriv_eq, deriv_comp_const_add]

/-- In the coordinate `u` with `exp w = exp ζ (1 + u)`, the `N`-th derivative is
`exp(N ζ)` times the `N`-th iterate of `exp(−w) d/dw`, for an arbitrary function `g`. -/
private theorem iteratedDeriv_comp_add_log (g : ℂ → E) (ζ : ℂ) (N : ℕ) {u : ℂ}
    (hu : 1 + u ∈ slitPlane) :
    iteratedDeriv N (fun u ↦ g (ζ + log (1 + u))) u =
      cexp (N * ζ) • (fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] g (ζ + log (1 + u)) := by
  induction N generalizing u with
  | zero => simp
  | succ N ih =>
    have hev : iteratedDeriv N (fun u ↦ g (ζ + log (1 + u))) =ᶠ[𝓝 u] fun u ↦ cexp (N * ζ) •
        (fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] g (ζ + log (1 + u)) := by
      filter_upwards [(isOpen_slitPlane.preimage (continuous_const_add 1)).mem_nhds hu]
        with w hw using ih hw
    rw [iteratedDeriv_succ, hev.deriv_eq, deriv_fun_const_smul_field, deriv_comp_add_log _ _ hu,
      Function.iterate_succ_apply', smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- **Cauchy's estimate in the coordinate `x = exp ζ`**, for all derivatives, on a disc of radius
`c |x|` about `x`. -/
private theorem norm_iterate_le [CompleteSpace E] {U : Set ℂ} {g : ℂ → E}
    (hg : DifferentiableOn ℂ g U) {ζ : ℂ} {c M : ℝ} (hc₀ : 0 < c) (hc : c < 1)
    (hcU : ∀ u ∈ closedBall (0 : ℂ) c, ζ + log (1 + u) ∈ U) (N : ℕ)
    (hM : ∀ u ∈ closedBall (0 : ℂ) c, ‖g (ζ + log (1 + u))‖ ≤ M) :
    Real.exp ζ.re ^ N * ‖(fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] g ζ‖ ≤
      N ! * M / c ^ N := by
  have hd : DifferentiableOn ℂ (fun u ↦ g (ζ + log (1 + u))) (closedBall 0 c) := by
    refine hg.comp (fun u hu ↦ ?_) hcU
    have hs : 1 + u ∈ slitPlane := mem_slitPlane_of_norm_lt_one
      ((mem_closedBall_zero_iff.1 hu).trans_lt hc)
    exact ((((hasDerivAt_id u).const_add 1).clog hs).const_add ζ).differentiableAt
      |>.differentiableWithinAt
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le N hc₀
    (hd.diffContOnCl_ball subset_rfl) fun u hu ↦ hM u (sphere_subset_closedBall hu)
  rw [iteratedDeriv_comp_add_log g ζ N (by simp), norm_smul, Complex.norm_exp] at h
  simpa [Real.exp_natCast_mul] using h

/-- The bounds on the derivatives of a Gevrey asymptotic function with values in a complete space.
The general case `TauCeti.IsGevreyAsymp.exists_norm_iterate_le` is reduced to this one. -/
private theorem exists_norm_iterate_le_of_completeSpace [CompleteSpace E]
    {s α β ρ : ℝ} {a : ℕ → E} {f : ℂ → E} (hf : IsGevreyAsymp s a f α β ρ)
    {α' β' ρ' : ℝ} (hα : α < α') (hβ : β' < β) (hρ' : 0 < ρ') (hρ : ρ' < ρ) :
    ∃ C A : ℝ, ∀ (N : ℕ) (ζ : ℂ), ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
      ‖(fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] f ζ‖ ≤
        C * A ^ N * (N ! : ℝ) ^ (s + 1) := by
  obtain ⟨δ, hδ, hδα, hδβ, hδρ⟩ := exists_pos_widen_subsector hα hβ hρ' hρ
  have hlog : Real.log (ρ' * Real.exp δ) = Real.log ρ' + δ := by
    rw [Real.log_mul hρ'.ne' (Real.exp_pos δ).ne', Real.log_exp]
  obtain ⟨C, A, hC, hA, hCA⟩ := hf.exists_bound_nonneg (ρ' := ρ' * Real.exp δ) hδα hδβ
    (by positivity) (by rwa [← Real.log_lt_log_iff (by positivity) (hρ'.trans hρ), hlog])
  -- A disc about `1` on which `|log| ≤ δ`.
  obtain ⟨c, hc₀, hc, hcδ⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ u ∈ closedBall (0 : ℂ) c, ‖log (1 + u)‖ ≤ δ := by
    have hcont : ContinuousAt (fun u : ℂ ↦ ‖log (1 + u)‖) 0 :=
      ((continuousAt_const.add continuousAt_id).clog (by simp)).norm
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1
      (hcont.eventually_lt_const (u := δ) (by simpa using hδ))
    refine ⟨min (ε / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
      fun u hu ↦ (h u ?_).le⟩
    exact closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε)) hu
  refine ⟨C, A * Real.exp δ / c, fun N ζ hre him ↦ ?_⟩
  have hnear (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) c) :
      (ζ + log (1 + u)).re ≤ Real.log (ρ' * Real.exp δ) ∧ (ζ + log (1 + u)).re ≤ ζ.re + δ ∧
        (ζ + log (1 + u)).im ∈ Icc (α' - δ) (β' + δ) := by
    have hre' := (abs_le.1 ((abs_re_le_norm _).trans (hcδ u hu))).2
    have him' := abs_le.1 ((abs_im_le_norm _).trans (hcδ u hu))
    simp only [add_re, add_im]
    exact ⟨by linarith, by linarith, by linarith [him.1], by linarith [him.2]⟩
  have hU (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) c) : ζ + log (1 + u) ∈ logSector α β ρ := by
    obtain ⟨h₁, -, h₂, h₃⟩ := hnear u hu
    exact mem_logSector.2 ⟨by linarith, by linarith, by linarith⟩
  have hζ : ζ ∈ logSector α β ρ := by simpa using hU 0 (mem_closedBall_self hc₀.le)
  -- Cauchy's estimate for the remainder after `N` terms.
  have h := norm_iterate_le (U := logSector α β ρ)
    (hf.differentiableOn.fun_sub (DifferentiableOn.fun_sum fun n _ ↦ by fun_prop)) hc₀ hc hU N
    (g := fun w ↦ f w - ∑ n ∈ Finset.range N, cexp (n * w) • a n)
    (M := C * A ^ N * (N ! : ℝ) ^ s * (Real.exp ζ.re * Real.exp δ) ^ N) fun u hu ↦ by
      obtain ⟨h₁, h₂, h₃⟩ := hnear u hu
      refine (hCA N _ h₁ h₃).trans ?_
      gcongr
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 h₂
  rw [iterate_sub_sum_range isOpen_logSector a N
    (fun n _ ↦ differentiableOn_iterate isOpen_logSector hf.differentiableOn n) hζ] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (pow_pos (Real.exp_pos ζ.re) N)
  rw [Real.rpow_add_one (by positivity), div_pow, mul_pow, mul_pow]
  ring

/-- If the derivative of `P` in the coordinate `x = exp ζ` is not `0` near `ζ`, then it is
continuous at `ζ`, since `P` is holomorphic near `ζ`. -/
private theorem continuousAt_exp_neg_smul_deriv {P : ℂ → UniformSpace.Completion E} {ζ : ℂ}
    (h : ∀ᶠ z in 𝓝 ζ, cexp (-z) • deriv P z ≠ 0) :
    ContinuousAt (fun z ↦ cexp (-z) • deriv P z) ζ := by
  have hP : AnalyticAt ℂ P ζ := analyticAt_iff_eventually_differentiableAt.2 <| h.mono fun z hz ↦ by
    by_contra hPz
    exact hz (by simp [deriv_zero_of_not_differentiableAt hPz])
  exact (by fun_prop : ContinuousAt (fun z ↦ cexp (-z)) ζ).smul hP.deriv.continuousAt

/-- Each iterate of `exp(−ζ) d/dζ` on a function `f`, with values in a space that need not be
complete, is at each point `0` or the corresponding iterate on `f` as a function into the
completion. The first case occurs where the previous iterate is not differentiable, so that `deriv`
is `0` by convention. -/
private theorem iterate_eq_zero_or_toComplL_iterate_eq (f : ℂ → E) (N : ℕ) (ζ : ℂ) :
    (fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] f ζ = 0 ∨
      (UniformSpace.Completion.toComplL : E →L[ℂ] UniformSpace.Completion E)
          ((fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] f ζ) =
        (fun (g : ℂ → UniformSpace.Completion E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N]
          ((UniformSpace.Completion.toComplL : E →L[ℂ] UniformSpace.Completion E) ∘ f) ζ := by
  set c : E →L[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hc {v : E} (hv : v ≠ 0) : c v ≠ 0 := by
    exact norm_ne_zero_iff.1 ((UniformSpace.Completion.norm_coe v).trans_ne (norm_ne_zero_iff.2 hv))
  induction N generalizing ζ with
  | zero => exact .inr rfl
  | succ N ih =>
    simp only [Function.iterate_succ_apply']
    set h := (fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] f with hh
    set H := (fun (g : ℂ → UniformSpace.Completion E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] (c ∘ f) with hH
    by_cases hd : DifferentiableAt ℂ h ζ
    swap
    · simp [deriv_zero_of_not_differentiableAt hd]
    refine or_iff_not_imp_left.2 fun hne ↦ ?_
    -- Near `ζ`, `h` is not `0`, so that `H = c ∘ h`.
    have hev : ∀ᶠ z in 𝓝[≠] ζ, h z ≠ 0 ∧ c (h z) = H z :=
      (hd.hasDerivAt.eventually_ne (c := 0) fun h0 ↦ hne (by rw [h0, smul_zero])).mono
        fun z hz ↦ ⟨hz, (ih z).resolve_left hz⟩
    -- This holds at `ζ` too: if `H ζ ≠ 0`, then `H` is the derivative of a holomorphic function.
    have hζ : c (h ζ) = H ζ := by
      refine (ih ζ).elim (fun h0 ↦ ?_) id
      rcases N with _ | N
      · rfl
      by_contra hHζ
      rw [h0, map_zero] at hHζ
      have hHc : ContinuousAt H ζ := by
        have hHP : H = fun z ↦ cexp (-z) • deriv ((fun (g : ℂ → UniformSpace.Completion E) ζ ↦
            cexp (-ζ) • deriv g ζ)^[N] (c ∘ f)) z := by
          rw [hH, Function.iterate_succ']
          rfl
        rw [hHP]
        refine continuousAt_exp_neg_smul_deriv ?_
        rw [hHP] at hHζ
        filter_upwards [eventually_nhdsWithin_iff.1 hev] with z hz
        rcases eq_or_ne z ζ with rfl | hzζ
        · exact Ne.symm hHζ
        · have := (hz hzζ).2 ▸ hc (hz hzζ).1
          rwa [hHP] at this
      have hlim := (c.continuous.continuousAt.comp hd.continuousAt).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {ζ}ᶜ))
      refine hHζ ?_
      have := tendsto_nhds_unique (hlim.congr' (hev.mono fun z hz ↦ hz.2))
        (hHc.tendsto.mono_left nhdsWithin_le_nhds)
      simpa [h0] using this
    have hcH : c ∘ h =ᶠ[𝓝 ζ] H := by
      filter_upwards [eventually_nhdsWithin_iff.1 hev] with z hz
      rcases eq_or_ne z ζ with rfl | hzζ
      · exact hζ
      · exact (hz hzζ).2
    rw [map_smul, ← hcH.deriv_eq, (c.hasFDerivAt.comp_hasDerivAt ζ hd.hasDerivAt).deriv]

/-- **Bounds on the derivatives of a Gevrey asymptotic function.** If `f` is Gevrey asymptotic of
order `s` on `logSector α β ρ`, then on every proper subsector the `N`-th derivative of `f` in the
coordinate `x = exp ζ` is at most `C Aᴺ (N!)^(s+1)`, for every real `s` (Loday-Richaud,
Proposition 1.2.11). -/
theorem IsGevreyAsymp.exists_norm_iterate_le {s α β ρ : ℝ} {a : ℕ → E} {f : ℂ → E}
    (hf : IsGevreyAsymp s a f α β ρ) {α' β' ρ' : ℝ} (hα : α < α') (hβ : β' < β) (hρ' : 0 < ρ')
    (hρ : ρ' < ρ) :
    ∃ C A : ℝ, ∀ (N : ℕ) (ζ : ℂ), ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
      ‖(fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] f ζ‖ ≤
        C * A ^ N * (N ! : ℝ) ^ (s + 1) := by
  set c : E →L[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hnorm (v : E) : ‖c v‖ = ‖v‖ := UniformSpace.Completion.norm_coe v
  have hcf : IsGevreyAsymp s (c ∘ a) (c ∘ f) α β ρ := by
    refine isGevreyAsymp_iff.2 ⟨c.differentiable.comp_differentiableOn hf.differentiableOn,
      fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
    obtain ⟨C, A, hCA⟩ := hf.exists_bound hα hβ hρ' hρ
    refine ⟨C, A, fun N ζ hre him ↦ ?_⟩
    simpa only [← hnorm, map_sub, map_sum, map_smul, Function.comp_apply] using hCA N ζ hre him
  obtain ⟨C, A, hCA⟩ := exists_norm_iterate_le_of_completeSpace hcf hα hβ hρ' hρ
  refine ⟨C, A, fun N ζ hre him ↦ ?_⟩
  have h := hCA N ζ hre him
  rcases iterate_eq_zero_or_toComplL_iterate_eq f N ζ with h0 | h0
  · rw [h0, norm_zero]
    exact (norm_nonneg _).trans h
  · rwa [← hnorm, h0]

/-- **All derivatives of Gevrey asymptotic functions.** If `f` is Gevrey asymptotic of order `s` to
`∑ aₙ xⁿ`, then its `N`-th derivative in the coordinate `x = exp ζ` is Gevrey asymptotic of order
`s` to the `N`-th derived series `∑ (n + 1) ⋯ (n + N) a_{n+N} xⁿ`. -/
theorem IsGevreyAsymp.iterate_exp_neg_smul_deriv [CompleteSpace E] {s α β ρ : ℝ} {a : ℕ → E}
    {f : ℂ → E} (hf : IsGevreyAsymp s a f α β ρ) (N : ℕ) :
    IsGevreyAsymp s (fun n ↦ ((n + 1).ascFactorial N : ℂ) • a (n + N))
      ((fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] f) α β ρ := by
  induction N with
  | zero => simpa using hf
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    convert ih.exp_neg_smul_deriv using 2 with n
    rw [smul_smul, add_right_comm n 1 N, add_assoc n N 1]
    congr 1
    rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
    push_cast
    ring

/-- The `N`-th derivative of a Gevrey asymptotic function tends at the vertex, in every proper
subsector, to `N!` times the `N`-th coefficient. -/
theorem IsGevreyAsymp.tendsto_iterate_exp_neg_smul_deriv [CompleteSpace E] {s α β ρ : ℝ}
    {a : ℕ → E} {f : ℂ → E} (hf : IsGevreyAsymp s a f α β ρ) (hρ : 0 < ρ) {α' β' : ℝ} (hα : α < α')
    (hβ : β' < β) (N : ℕ) :
    Tendsto ((fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] f) (logSubsectorFilter α' β')
      (𝓝 ((N ! : ℂ) • a N)) := by
  simpa [Nat.one_ascFactorial] using (hf.iterate_exp_neg_smul_deriv N).tendsto_coeff hρ hα hβ 0

end Cauchy

section Taylor

/-- A curve whose derivative is at most `K exp(k t)` with `k > 0` has increment over `[x, y]` at
most `K / k (exp(k y) - exp(k x))`. -/
private theorem norm_sub_le_of_norm_deriv_le_exp {g g' : ℝ → E} {K k x y : ℝ} (hk : 0 < k)
    (hxy : x ≤ y) (hg : ∀ t ∈ Icc x y, HasDerivAt g (g' t) t)
    (hb : ∀ t ∈ Icc x y, ‖g' t‖ ≤ K * Real.exp (k * t)) :
    ‖g y - g x‖ ≤ K / k * (Real.exp (k * y) - Real.exp (k * x)) := by
  have hB (t : ℝ) : HasDerivAt (fun t ↦ K / k * (Real.exp (k * t) - Real.exp (k * x)))
      (K * Real.exp (k * t)) t := by
    have hk' : HasDerivAt (fun t ↦ k * t) k t := by simpa using (hasDerivAt_id' t).const_mul k
    convert (hk'.exp.sub_const (Real.exp (k * x))).const_mul (K / k) using 1
    field_simp
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun t ↦ g t - g x) (f' := g')
    (fun t ht ↦ ((hg t ht).sub_const _).continuousAt.continuousWithinAt)
    (fun t ht ↦ ((hg t (Ico_subset_Icc_self ht)).sub_const _).hasDerivWithinAt) (by simp)
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt) (fun t _ ↦ (hB t).hasDerivWithinAt)
    (fun t ht ↦ hb t (Ico_subset_Icc_self ht)) (right_mem_Icc.2 hxy)

/-- A holomorphic function `g` restricted to the horizontal line through `ζ`. -/
private theorem hasDerivAt_add_ofReal {g : ℂ → E} {ζ : ℂ} {t : ℝ}
    (hg : DifferentiableAt ℂ g (ζ + t)) :
    HasDerivAt (fun t : ℝ ↦ g (ζ + t)) (deriv g (ζ + t)) t := by
  simpa [Function.comp_def] using hg.hasDerivAt.scomp t ((hasDerivAt_id t).ofReal_comp.const_add ζ)

/-- **Taylor's formula at the vertex.** Let `T` be stable under translations to the left. If the
`n`-th derivatives of `f` in the coordinate `x = exp ζ` tend to `n! aₙ` at the vertex for `n < N`
and the `N`-th is at most `M` on `T`, then the remainder after `N` terms is at most
`M / N! |x|ᴺ`. -/
private theorem norm_sub_sum_range_le {U T : Set ℂ} [CompleteSpace E] (hU : IsOpen U)
    (hTU : T ⊆ U) (hT : ∀ ζ ∈ T, ∀ t : ℝ, t ≤ 0 → ζ + t ∈ T) {M : ℝ} (N : ℕ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f U) {a : ℕ → E}
    (hlim : ∀ n < N, ∀ ζ ∈ T, Tendsto (fun t : ℝ ↦
      (fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[n] f (ζ + t)) atBot (𝓝 ((n ! : ℂ) • a n)))
    (hM : ∀ ζ ∈ T, ‖(fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] f ζ‖ ≤ M) {ζ : ℂ}
    (hζ : ζ ∈ T) :
    ‖f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n‖ ≤ M / N ! * Real.exp (N * ζ.re) := by
  induction N generalizing f a ζ with
  | zero => simpa using hM ζ hζ
  | succ N ih =>
    -- The induction hypothesis bounds the derivative of the remainder `R`.
    set R : ℂ → E := fun w ↦ f w - ∑ n ∈ Finset.range (N + 1), cexp (n * w) • a n
    have hfd {w : ℂ} (hw : w ∈ T) : DifferentiableAt ℂ f w :=
      hf.differentiableAt (hU.mem_nhds (hTU hw))
    have hR {w : ℂ} (hw : w ∈ T) : DifferentiableAt ℂ R w :=
      (hfd hw).fun_sub (DifferentiableAt.fun_sum fun n _ ↦ by fun_prop)
    have hR' {w : ℂ} (hw : w ∈ T) :
        ‖deriv R w‖ ≤ M / N ! * Real.exp ((N + 1 : ℕ) * w.re) := by
      have h := ih (f := fun ζ ↦ cexp (-ζ) • deriv f ζ) (differentiableOn_iterate hU hf 1)
        (a := fun n ↦ ((n : ℂ) + 1) • a (n + 1))
        (fun n hn w hw ↦ by
          have := hlim (n + 1) (by lia) w hw
          rwa [Nat.factorial_succ, mul_comm, Nat.cast_mul, Nat.cast_succ, mul_smul,
            Function.iterate_succ] at this)
        (by simpa only [Function.iterate_succ_apply] using hM) hw
      rw [← exp_neg_smul_deriv_sub_sum_range (hfd hw), norm_smul,
        Complex.norm_exp, neg_re, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h
      refine h.trans_eq ?_
      rw [Nat.cast_succ, add_one_mul, Real.exp_add]
      ring
    -- Integrate from `-∞`, where `R` tends to `0`.
    have hR₀ : Tendsto (fun t : ℝ ↦ R (ζ + t)) atBot (𝓝 0) := by
      have hsum : Tendsto (fun t : ℝ ↦ ∑ n ∈ Finset.range (N + 1), cexp (n * (ζ + t)) • a n) atBot
          (𝓝 (∑ n ∈ Finset.range (N + 1), if n = 0 then a 0 else 0)) := by
        refine tendsto_finsetSum _ fun n _ ↦ ?_
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        rw [ite_eq_right hn, ← zero_smul ℂ (a n)]
        refine Tendsto.smul_const (tendsto_exp_nhds_zero_iff.2 ?_) _
        simpa using (tendsto_atBot_add_const_left _ ζ.re tendsto_id).const_mul_atBot
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn) : (0 : ℝ) < n)
      simpa [R] using (hlim 0 N.succ_pos ζ hζ).sub hsum
    refine le_of_tendsto ((tendsto_const_nhds (x := R ζ)).sub hR₀).norm ?_
      |>.trans_eq' (by simp [R])
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    have h := norm_sub_le_of_norm_deriv_le_exp (g := fun t : ℝ ↦ R (ζ + t))
      (K := M / N ! * Real.exp ((N + 1 : ℕ) * ζ.re)) (k := (N + 1 : ℕ)) (by positivity) ht
      (fun r hr ↦ hasDerivAt_add_ofReal (hR (hT ζ hζ r hr.2))) fun r hr ↦ by
        refine (hR' (hT ζ hζ r hr.2)).trans_eq ?_
        rw [mul_assoc, ← Real.exp_add, add_re, ofReal_re, mul_add]
    have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM ζ hζ)
    simp only [ofReal_zero, add_zero, mul_zero, Real.exp_zero] at h
    refine h.trans ((mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (Real.exp_pos _).le)).trans_eq ?_)
    rw [Nat.factorial_succ]
    push_cast
    field_simp

/-- A curve whose derivative is at most `K exp t` near `-∞` has a limit at `-∞`. -/
private theorem exists_tendsto_atBot_of_norm_deriv_le_exp [CompleteSpace E] {g g' : ℝ → E} {K : ℝ}
    (hg : ∀ t ≤ 0, HasDerivAt g (g' t) t) (hb : ∀ t ≤ 0, ‖g' t‖ ≤ K * Real.exp t) :
    ∃ b, Tendsto g atBot (𝓝 b) := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hb 0 le_rfl)
  have hinc {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) : ‖g y - g x‖ ≤ K * Real.exp y := by
    have h := norm_sub_le_of_norm_deriv_le_exp one_pos hxy (fun t ht ↦ hg t (ht.2.trans hy))
      fun t ht ↦ by simpa using hb t (ht.2.trans hy)
    simp only [div_one, one_mul] at h
    exact h.trans (by gcongr; exact sub_le_self _ (Real.exp_pos _).le)
  have h0 : Tendsto (fun t ↦ K * Real.exp t) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.const_mul K
  -- The Cauchy criterion, for the reversed order on `ℝ`.
  refine cauchySeq_tendsto_of_complete (u := fun t ↦ g (OrderDual.ofDual (α := ℝ) t))
    (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
  obtain ⟨y, hy, hy₀⟩ := ((h0.eventually_lt_const hε).and (eventually_le_atBot 0)).exists
  refine ⟨OrderDual.toDual y, fun x hx ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact (hinc (OrderDual.ofDual_le_ofDual.2 hx) hy₀).trans_lt hy

/-- A bound on `exp(−z) g′(z)` on proper subsectors bounds `g′` by a multiple of `exp (re z)` to
the left of two given points `ζ` and `w` of the sector and between their rays. -/
private theorem exists_norm_deriv_le_mul_exp {α β ρ : ℝ} {g : ℂ → E} (hρ : 0 < ρ)
    (h : ∀ α' β' ρ' : ℝ, α < α' → β' < β → 0 < ρ' → ρ' < ρ → ∃ K : ℝ, ∀ ζ : ℂ,
      ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' → ‖cexp (-ζ) • deriv g ζ‖ ≤ K) {ζ w : ℂ}
    (hζ : ζ ∈ logSector α β ρ) (hw : w ∈ logSector α β ρ) :
    ∃ K : ℝ, ∀ z : ℂ, z.re ≤ max ζ.re w.re → z.im ∈ Icc (min ζ.im w.im) (max ζ.im w.im) →
      z ∈ logSector α β ρ ∧ ‖deriv g z‖ ≤ K * Real.exp z.re := by
  rw [mem_logSector] at hζ hw
  have hα := lt_min hζ.2.1 hw.2.1
  have hβ := max_lt hζ.2.2 hw.2.2
  have hm := max_lt hζ.1 hw.1
  obtain ⟨K, hK⟩ := h _ _ (Real.exp (max ζ.re w.re)) hα hβ (Real.exp_pos _)
    ((Real.lt_log_iff_exp_lt hρ).1 hm)
  refine ⟨K, fun z hre him ↦ ⟨mem_logSector.2 ⟨hre.trans_lt hm, hα.trans_le him.1,
    him.2.trans_lt hβ⟩, ?_⟩⟩
  have := hK z (by rwa [Real.log_exp]) him
  rwa [norm_smul, Complex.norm_exp, neg_re, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _),
    mul_comm] at this

/-- A holomorphic function on a sector whose derivative in the coordinate `x = exp ζ` is bounded
on proper subsectors has a limit at the vertex, the same along all rays. -/
private theorem exists_tendsto_add_ofReal_atBot [CompleteSpace E] {α β ρ : ℝ} {g : ℂ → E}
    (hρ : 0 < ρ) (hg : DifferentiableOn ℂ g (logSector α β ρ))
    (h : ∀ α' β' ρ' : ℝ, α < α' → β' < β → 0 < ρ' → ρ' < ρ → ∃ K : ℝ, ∀ ζ : ℂ,
      ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' → ‖cexp (-ζ) • deriv g ζ‖ ≤ K) :
    ∃ b : E, ∀ ζ ∈ logSector α β ρ, Tendsto (fun t : ℝ ↦ g (ζ + t)) atBot (𝓝 b) := by
  rcases (logSector α β ρ).eq_empty_or_nonempty with hempty | ⟨w, hw⟩
  · exact ⟨0, by simp [hempty]⟩
  -- The limit along the ray through `w`.
  obtain ⟨b, hb⟩ : ∃ b, Tendsto (fun t : ℝ ↦ g (w + t)) atBot (𝓝 b) := by
    obtain ⟨K, hK⟩ := exists_norm_deriv_le_mul_exp hρ h hw hw
    have hKt (t : ℝ) (ht : t ≤ 0) := hK (w + t) (by simpa using ht) (by simp)
    exact exists_tendsto_atBot_of_norm_deriv_le_exp (K := K * Real.exp w.re)
      (fun t ht ↦ hasDerivAt_add_ofReal
        (hg.differentiableAt (isOpen_logSector.mem_nhds (hKt t ht).1)))
      fun t ht ↦ by simpa [Real.exp_add, mul_assoc] using (hKt t ht).2
  refine ⟨b, fun ζ hζ ↦ ?_⟩
  -- The difference between two rays tends to `0`, by the mean value inequality.
  obtain ⟨K, hK⟩ := exists_norm_deriv_le_mul_exp hρ h hζ hw
  have hdiff : Tendsto (fun t : ℝ ↦ g (ζ + t) - g (w + t)) atBot (𝓝 0) := by
    have h0 : Tendsto (fun t ↦ K * Real.exp (max ζ.re w.re + t) * ‖ζ - w‖) atBot (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ (max ζ.re w.re)
        tendsto_id)).const_mul K).mul_const ‖ζ - w‖
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    let S : Set ℂ := {z | z.re ≤ max ζ.re w.re + t} ∩ im ⁻¹' Icc (min ζ.im w.im) (max ζ.im w.im)
    have hconv : Convex ℝ S := (convex_halfSpace_re_le _).inter
      ((convex_Icc _ _).is_linear_preimage imLm.isLinear)
    have hK₀ : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
      (hK ζ (le_max_left _ _) ⟨min_le_left _ _, le_max_left _ _⟩).2) (Real.exp_pos _)
    have h := hconv.norm_image_sub_le_of_norm_deriv_le (f := g) (s := S) (x := w + t) (y := ζ + t)
      (fun z hz ↦ hg.differentiableAt (isOpen_logSector.mem_nhds
        (hK z (hz.1.trans (by linarith)) hz.2).1))
      (fun z hz ↦ (hK z (hz.1.trans (by linarith)) hz.2).2.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hz.1) hK₀)) (by simp [S]) (by simp [S])
    simpa using h
  simpa using hdiff.add hb

/-- **Gevrey asymptotics from bounds on the derivatives.** If on every proper subsector of
`logSector α β ρ` the `N`-th derivative of the holomorphic function `f` in the coordinate
`x = exp ζ` is at most `C Aᴺ (N!)^(s+1)`, then `f` is Gevrey asymptotic of order `s` to some
series, for every real `s` (Loday-Richaud, Proposition 1.2.11). -/
theorem exists_isGevreyAsymp_of_forall_norm_iterate_le [CompleteSpace E] {s α β ρ : ℝ} {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (logSector α β ρ))
    (h : ∀ α' β' ρ' : ℝ, α < α' → β' < β → 0 < ρ' → ρ' < ρ →
      ∃ C A : ℝ, ∀ (N : ℕ) (ζ : ℂ), ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
        ‖(fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] f ζ‖ ≤
          C * A ^ N * (N ! : ℝ) ^ (s + 1)) :
    ∃ a : ℕ → E, IsGevreyAsymp s a f α β ρ := by
  rcases le_or_gt ρ 0 with hρ₀ | hρ₀
  · exact ⟨0, isGevreyAsymp_iff.2 ⟨hf, fun _ _ _ _ _ h₀ h₁ ↦ absurd (h₀.trans h₁) hρ₀.not_gt⟩⟩
  choose b hb using fun n : ℕ ↦ exists_tendsto_add_ofReal_atBot hρ₀
    (differentiableOn_iterate isOpen_logSector hf n) fun α' β' ρ' hα hβ hρ' hρ ↦ by
      obtain ⟨C, A, hCA⟩ := h α' β' ρ' hα hβ hρ' hρ
      refine ⟨C * A ^ (n + 1) * ((n + 1)! : ℝ) ^ (s + 1), fun ζ hre him ↦ ?_⟩
      simpa only [Function.iterate_succ_apply'] using hCA (n + 1) ζ hre him
  refine ⟨fun n ↦ (n ! : ℂ)⁻¹ • b n, isGevreyAsymp_iff.2 ⟨hf, fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩⟩
  obtain ⟨C, A, hCA⟩ := h α' β' ρ' hα hβ hρ' hρ
  refine ⟨C, A, fun N ζ hre him ↦ ?_⟩
  have hTU : {ζ : ℂ | ζ.re ≤ Real.log ρ' ∧ ζ.im ∈ Icc α' β'} ⊆ logSector α β ρ := fun z hz ↦
    mem_logSector.2 ⟨hz.1.trans_lt (Real.log_lt_log hρ' hρ), hα.trans_le hz.2.1,
      hz.2.2.trans_lt hβ⟩
  refine (norm_sub_sum_range_le isOpen_logSector hTU (fun z hz t ht ↦ ?_) N hf (fun n _ z hz ↦ ?_)
    (fun z hz ↦ hCA N z hz.1 hz.2) ⟨hre, him⟩).trans_eq ?_
  · exact ⟨by simpa using add_le_of_le_of_nonpos hz.1 ht, by simpa using hz.2⟩
  · rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]
    exact hb n z (hTU hz)
  · rw [Real.rpow_add_one (by positivity)]
    field_simp

/-- **Derivative criterion for Gevrey asymptotics.** A holomorphic function `f` on
`logSector α β ρ` with values in a complex Banach space is Gevrey asymptotic of order `s` to some
series if and only if on every proper subsector there are `C` and `A` such that for all `N` its
`N`-th derivative in the coordinate `x = exp ζ` is at most `C Aᴺ (N!)^(s+1)`. Here `s` is any real
number (Loday-Richaud, Proposition 1.2.11). -/
theorem exists_isGevreyAsymp_iff_forall_norm_iterate_le [CompleteSpace E] {s α β ρ : ℝ}
    {f : ℂ → E} :
    (∃ a : ℕ → E, IsGevreyAsymp s a f α β ρ) ↔
      DifferentiableOn ℂ f (logSector α β ρ) ∧
        ∀ α' β' ρ' : ℝ, α < α' → β' < β → 0 < ρ' → ρ' < ρ →
          ∃ C A : ℝ, ∀ (N : ℕ) (ζ : ℂ), ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
            ‖(fun (g : ℂ → E) ζ ↦ cexp (-ζ) • deriv g ζ)^[N] f ζ‖ ≤
              C * A ^ N * (N ! : ℝ) ^ (s + 1) :=
  ⟨fun ⟨_, ha⟩ ↦ ⟨ha.differentiableOn, fun _ _ _ hα hβ hρ' hρ ↦
    ha.exists_norm_iterate_le hα hβ hρ' hρ⟩,
    fun h ↦ exists_isGevreyAsymp_of_forall_norm_iterate_le h.1 h.2⟩

end Taylor

end TauCeti
