/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import TauCeti.Analysis.Complex.Pick.InverseStep
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Schur parameters and Schur's uniqueness theorem

The `n`-th Schur parameter `schurParam f n` of a function `f : ℂ → ℂ` is the value at `0` of the
`n`-th iterate of the Schur step `schurStep`. The Schur parameters of a Schur function form a
Schur sequence: either every parameter lies in the open unit disc, or the parameters before some
index `N` lie in the open unit disc, the parameter at `N` has norm one, and every later parameter
is `0`. Two Schur functions with the same Schur parameters agree on the open unit disc.

## Main definitions

* `TauCeti.schurParam`: the `n`-th Schur parameter of a function.
* `TauCeti.IsSchurSequence`: the sequences that occur as Schur parameters of Schur functions.

## Main statements

* `TauCeti.IsSchurFunction.isSchurSequence_schurParam`: the Schur parameters of a Schur function
  form a Schur sequence.
* `TauCeti.IsSchurFunction.natCast_le_analyticOrderAt_sub_of_schurParam_eq`: if the first `n`
  Schur parameters of two Schur functions agree, then their difference vanishes to order at least
  `n` at `0`.
* `TauCeti.IsSchurFunction.eqOn_of_schurParam_eq`: Schur's uniqueness theorem, two Schur functions
  with the same Schur parameters agree on the open unit disc.

## Implementation notes

The uniqueness proof does not use the coefficient formula of Simon, (3.6). Write `f` and `g` as
inverse Schur steps of their Schur steps; their difference is `z` times an analytic function times
the difference of the Schur steps. So the order of vanishing of `f - g` at `0` grows by one with
each Schur parameter that agrees. If all parameters agree, the order is infinite, and `f = g` on
the disc by the identity theorem.

## References

* B. Simon, *OPUC on one foot*, arXiv:math/0502485, version 1 (February 2005), published in
  Bull. Amer. Math. Soc. 42 (2005): the Schur parameters (3.2), p. 7, the set of Schur sequences,
  p. 6, and the uniqueness part of Lemma 3.2, p. 8.
-/

public section

open Metric Set Filter Topology

namespace TauCeti

/-! ### Schur parameters -/

/-- The `n`-th Schur parameter `γₙ(f)` of `f`: the value at `0` of the `n`-th iterate of the Schur
step (Simon, *OPUC on one foot*, (3.2)). -/
noncomputable def schurParam (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (schurStep^[n] f) 0

/-- The `n`-th Schur parameter is the value at `0` of the `n`-th iterate of the Schur step. -/
theorem schurParam_apply (f : ℂ → ℂ) (n : ℕ) : schurParam f n = (schurStep^[n] f) 0 := by
  rw [schurParam]

/-- The Schur parameter of index `0` is the value at `0`. -/
@[simp]
theorem schurParam_zero (f : ℂ → ℂ) : schurParam f 0 = f 0 := by
  rw [schurParam_apply, Function.iterate_zero_apply]

/-- The Schur parameter of index `n + 1` of `f` is the Schur parameter of index `n` of the Schur
step of `f`. -/
theorem schurParam_succ (f : ℂ → ℂ) (n : ℕ) :
    schurParam f (n + 1) = schurParam (schurStep f) n := by
  rw [schurParam_apply, schurParam_apply, Function.iterate_succ_apply]

/-- Every Schur parameter of a function that vanishes on the open unit disc is `0`. -/
theorem schurParam_eq_zero_of_eqOn_zero {f : ℂ → ℂ} (h : EqOn f 0 (ball 0 1)) (n : ℕ) :
    schurParam f n = 0 := by
  induction n generalizing f with
  | zero => simpa only [schurParam_zero, Pi.zero_apply] using h (mem_ball_self zero_lt_one)
  | succ n ih =>
    rw [schurParam_succ]
    exact ih (schurStep_zero ▸ eqOn_schurStep_of_eqOn h)

/-- Every Schur parameter of a Schur function has norm at most one. -/
theorem IsSchurFunction.norm_schurParam_le_one {f : ℂ → ℂ} (hf : IsSchurFunction f) (n : ℕ) :
    ‖schurParam f n‖ ≤ 1 :=
  (hf.iterate_schurStep n).norm_apply_le_one (mem_ball_self zero_lt_one)

/-- After a Schur parameter of norm one, every Schur parameter of a Schur function is `0`. -/
theorem IsSchurFunction.schurParam_eq_zero_of_lt {f : ℂ → ℂ} (hf : IsSchurFunction f) {N n : ℕ}
    (hN : ‖schurParam f N‖ = 1) (hn : N < n) : schurParam f n = 0 := by
  induction N generalizing f n with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [zero_add, schurParam_succ]
    exact schurParam_eq_zero_of_eqOn_zero
      (hf.eqOn_schurStep_zero_of_norm_apply_zero_eq_one (by rwa [schurParam_zero] at hN)) m
  | succ N ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.zero_lt_of_lt hn)
    rw [zero_add, schurParam_succ] at *
    exact ih hf.schurStep hN (by omega)

/-! ### Schur sequences -/

/-- A sequence `γ` is a Schur sequence if either every term lies in the open unit disc, or the
terms before some index `N` lie in the open unit disc, the term at `N` has norm one, and every
later term is `0` (Simon, *OPUC on one foot*, p. 6). -/
def IsSchurSequence (γ : ℕ → ℂ) : Prop :=
  (∀ n, ‖γ n‖ < 1) ∨ ∃ N, (∀ n < N, ‖γ n‖ < 1) ∧ ‖γ N‖ = 1 ∧ ∀ n, N < n → γ n = 0

/-- The Schur parameters of a Schur function form a Schur sequence
(Simon, *OPUC on one foot*, (3.2)). -/
theorem IsSchurFunction.isSchurSequence_schurParam {f : ℂ → ℂ} (hf : IsSchurFunction f) :
    IsSchurSequence (schurParam f) := by
  classical
  by_cases h : ∃ n, ‖schurParam f n‖ = 1
  · refine Or.inr ⟨Nat.find h, fun n hn ↦ ?_, Nat.find_spec h, fun n hn ↦
      hf.schurParam_eq_zero_of_lt (Nat.find_spec h) hn⟩
    exact (hf.norm_schurParam_le_one n).lt_of_ne (Nat.find_min h hn)
  · simp only [not_exists] at h
    exact Or.inl fun n ↦ (hf.norm_schurParam_le_one n).lt_of_ne (h n)

/-! ### Uniqueness -/

/-- If `f` and `g` are analytic at `0`, then the difference of their inverse Schur steps at `γ`
vanishes at `0` to an order at least one more than the order of `f - g`. -/
theorem analyticOrderAt_sub_add_one_le_analyticOrderAt_schurUnstep_sub (γ : ℂ) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticOrderAt (f - g) 0 + 1 ≤
      analyticOrderAt (schurUnstep γ f - schurUnstep γ g) 0 := by
  set D : (ℂ → ℂ) → ℂ → ℂ := fun h z ↦ 1 - (starRingEnd ℂ) (-γ) * (z * h z)
  have hD : ∀ h : ℂ → ℂ, AnalyticAt ℂ h 0 → AnalyticAt ℂ (D h) 0 ∧ D h 0 ≠ 0 := fun h hh ↦
    ⟨by fun_prop, by simp [D]⟩
  set c : ℂ → ℂ := fun z ↦ z * ((1 - (starRingEnd ℂ) (-γ) * -γ) / (D f z * D g z))
  have hc : AnalyticAt ℂ c 0 :=
    analyticAt_id.mul (analyticAt_const.div ((hD f hf).1.mul (hD g hg).1)
      (mul_ne_zero (hD f hf).2 (hD g hg).2))
  -- `schurUnstep γ` is the Moebius formula centred at `-γ` applied to `z * f z`.
  have hev : schurUnstep γ f - schurUnstep γ g =ᶠ[𝓝 0] c * (f - g) := by
    filter_upwards [(hD f hf).1.continuousAt.eventually_ne (hD f hf).2,
      (hD g hg).1.continuousAt.eventually_ne (hD g hg).2] with z hfz hgz
    simp only [Pi.sub_apply, Pi.mul_apply, schurUnstep_eq_unitDiscMoebiusFormula]
    rw [unitDiscMoebiusFormula_sub_unitDiscMoebiusFormula (-γ) hfz hgz]
    simp only [c, D]
    ring
  have hc₀ : 1 ≤ analyticOrderAt c 0 :=
    Order.one_le_iff_ne_zero.mpr (hc.analyticOrderAt_ne_zero.mpr (by simp [c]))
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hc (hf.sub hg), add_comm]
  exact add_le_add hc₀ le_rfl

/-- If the first `n` Schur parameters of two Schur functions agree, then their difference
vanishes to order at least `n` at `0`. -/
theorem IsSchurFunction.natCast_le_analyticOrderAt_sub_of_schurParam_eq {f g : ℂ → ℂ}
    (hf : IsSchurFunction f) (hg : IsSchurFunction g) {n : ℕ}
    (h : ∀ k < n, schurParam f k = schurParam g k) :
    (n : ℕ∞) ≤ analyticOrderAt (f - g) 0 := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    have hmem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have h₀ : f 0 = g 0 := by simpa only [schurParam_zero] using h 0 n.succ_pos
    rcases (hf.norm_apply_le_one hmem).lt_or_eq with hγ | hγ
    · have ih' := ih hf.schurStep hg.schurStep fun k hk ↦ by
        simpa only [schurParam_succ] using h (k + 1) (by omega)
      have hev : f - g =ᶠ[𝓝 0]
          TauCeti.schurUnstep (f 0) (TauCeti.schurStep f) -
            TauCeti.schurUnstep (f 0) (TauCeti.schurStep g) := by
        filter_upwards [isOpen_ball.mem_nhds hmem] with z hz
        have hgz := eqOn_schurUnstep_schurStep hg.mapsTo (h₀ ▸ hγ) hz
        rw [← h₀] at hgz
        rw [Pi.sub_apply, Pi.sub_apply, eqOn_schurUnstep_schurStep hf.mapsTo hγ hz, hgz]
      have han : ∀ {u : ℂ → ℂ}, IsSchurFunction u → AnalyticAt ℂ u 0 := fun hu ↦
        hu.differentiableOn.analyticAt (isOpen_ball.mem_nhds hmem)
      rw [analyticOrderAt_congr hev, Nat.cast_succ]
      exact (add_le_add ih' le_rfl).trans
        (analyticOrderAt_sub_add_one_le_analyticOrderAt_schurUnstep_sub _
          (han hf.schurStep) (han hg.schurStep))
    · have hev : f - g =ᶠ[𝓝 0] 0 := by
        filter_upwards [isOpen_ball.mem_nhds hmem] with z hz
        rw [Pi.sub_apply, hf.eqOn_const_of_norm_apply_zero_eq_one hγ hz,
          hg.eqOn_const_of_norm_apply_zero_eq_one (h₀ ▸ hγ) hz]
        simp [h₀]
      rw [analyticOrderAt_congr hev, analyticOrderAt_zero]
      exact le_top

/-- Schur's uniqueness theorem: two Schur functions with the same Schur parameters agree on the
open unit disc (Simon, *OPUC on one foot*, Lemma 3.2). -/
theorem IsSchurFunction.eqOn_of_schurParam_eq {f g : ℂ → ℂ} (hf : IsSchurFunction f)
    (hg : IsSchurFunction g) (h : schurParam f = schurParam g) : EqOn f g (ball 0 1) := by
  have htop : analyticOrderAt (f - g) 0 = ⊤ := ENat.eq_top_iff_forall_ge.mpr fun n ↦
    hf.natCast_le_analyticOrderAt_sub_of_schurParam_eq hg fun k _ ↦ congrFun h k
  have hev : f =ᶠ[𝓝 0] g :=
    (analyticOrderAt_eq_top.mp htop).mono fun z hz ↦ sub_eq_zero.mp hz
  exact (hf.differentiableOn.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hg.differentiableOn.analyticOnNhd isOpen_ball) (convex_ball 0 1).isPreconnected
    (mem_ball_self zero_lt_one) hev

end TauCeti
