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

/-- Two functions that agree near `0` have the same Schur parameters. -/
theorem schurParam_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) : schurParam f = schurParam g := by
  ext n
  induction n generalizing f g with
  | zero => rw [schurParam_zero, schurParam_zero, h.eq_of_nhds]
  | succ n ih =>
    rw [schurParam_succ, schurParam_succ]
    refine ih ?_
    filter_upwards [h] with z hz
    rcases eq_or_ne z 0 with rfl | hne
    · rw [schurStep_apply_zero, schurStep_apply_zero, h.deriv_eq, hz]
    · simp only [schurStep_apply_of_ne hne, hz, h.eq_of_nhds]

/-- For `‖γ‖ < 1` and a function `g` that is continuous at `0`, the Schur parameter of index
`n + 1` of `schurUnstep γ g` is the Schur parameter of index `n` of `g`. -/
theorem schurParam_schurUnstep_succ {γ : ℂ} (hγ : ‖γ‖ < 1) {g : ℂ → ℂ} (hg₀ : ContinuousAt g 0)
    (n : ℕ) : schurParam (schurUnstep γ g) (n + 1) = schurParam g n := by
  -- Near `0`, `z * g z` lies in the open unit disc, where the Moebius factor at `-γ` inverts.
  have hw : ∀ᶠ z in 𝓝 0, z * g z ∈ ball (0 : ℂ) 1 :=
    (continuousAt_id.mul hg₀).eventually_mem (by simpa using ball_mem_nhds (0 : ℂ) one_pos)
  have hconj : schwarzPickConjugate (schurUnstep γ g) 0 =ᶠ[𝓝 0] fun z ↦ z * g z := by
    filter_upwards [hw] with z hz
    have hinv := leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -γ) (by rwa [norm_neg]) hz
    rw [schwarzPickConjugate_zero_apply, schurUnstep_apply_zero,
      schurUnstep_eq_unitDiscMoebiusFormula]
    simpa only [neg_neg] using hinv
  have hd : HasDerivAt (fun z ↦ z * g z) (g 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hg₀.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [slope_def_field, zero_mul, sub_zero, mul_div_cancel_left₀ _ hz]
  rw [schurParam_succ, schurStep_eq_dslope_schwarzPickConjugate]
  refine congrFun (schurParam_congr ?_) n
  filter_upwards [hconj] with z hz
  rcases eq_or_ne z 0 with rfl | hne
  · rw [dslope_same, hconj.deriv_eq, hd.deriv]
  · simp only [dslope_of_ne _ hne, slope_def_field, hz, schwarzPickConjugate_apply_zero, sub_zero,
      mul_div_cancel_left₀ _ hne]

/-- If `g 0 = 0` and near `0` every value of `g` is `0` or has norm at least one, then the Schur
step of `g` has the same two properties. -/
private theorem schurStep_apply_zero_eq_zero_and_eventually {g : ℂ → ℂ} (h₀ : g 0 = 0)
    (hg : ∀ᶠ z in 𝓝 0, g z = 0 ∨ 1 ≤ ‖g z‖) :
    schurStep g 0 = 0 ∧ ∀ᶠ z in 𝓝 0, schurStep g z = 0 ∨ 1 ≤ ‖schurStep g z‖ := by
  have hd : deriv g 0 = 0 := by
    by_cases hdg : DifferentiableAt ℂ g 0
    · -- `g` is continuous at `0`, so near `0` its values have norm less than one and are `0`.
      have hev : g =ᶠ[𝓝 0] fun _ ↦ 0 := by
        filter_upwards [hg, hdg.continuousAt.preimage_mem_nhds (ball_mem_nhds (g 0) one_pos)]
          with z hz hz'
        rw [mem_preimage, h₀, mem_ball_zero_iff] at hz'
        exact hz.resolve_right hz'.not_ge
      rw [hev.deriv_eq, deriv_const]
    · exact deriv_zero_of_not_differentiableAt hdg
  have hs₀ : schurStep g 0 = 0 := by rw [schurStep_apply_zero, hd, zero_div]
  refine ⟨hs₀, ?_⟩
  filter_upwards [hg, ball_mem_nhds (0 : ℂ) one_pos] with z hz hz1
  rcases eq_or_ne z 0 with rfl | hne
  · exact Or.inl hs₀
  · simp only [schurStep_apply_of_ne hne, h₀, map_zero, zero_mul, sub_zero, div_one]
    rcases hz with hz | hz
    · simp [hz]
    · rw [mem_ball_zero_iff] at hz1
      exact Or.inr ((one_le_div (norm_pos_iff.mpr hne)).mpr (hz1.le.trans hz) |>.trans_eq
        (norm_div _ _).symm)

/-- If `‖f 0‖ = 1`, then the Schur step of `f` vanishes at `0`, and near `0` each of its values is
`0` or has norm at least one: off `0` it is `0` or `-f 0 / z`. -/
private theorem schurStep_apply_zero_eq_zero_and_eventually_of_norm_eq_one {f : ℂ → ℂ}
    (h : ‖f 0‖ = 1) :
    schurStep f 0 = 0 ∧ ∀ᶠ z in 𝓝 0, schurStep f z = 0 ∨ 1 ≤ ‖schurStep f z‖ := by
  have hconj : (starRingEnd ℂ) (f 0) * f 0 = 1 := by
    rw [Complex.conj_mul', h, Complex.ofReal_one, one_pow]
  have hs₀ : schurStep f 0 = 0 := by rw [schurStep_apply_zero, hconj, sub_self, div_zero]
  refine ⟨hs₀, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz1
  rcases eq_or_ne z 0 with rfl | hne
  · exact Or.inl hs₀
  · rw [schurStep_apply_of_ne hne]
    by_cases hfz : f z = f 0
    · simp [hfz]
    · have hD : 1 - (starRingEnd ℂ) (f 0) * f z = (starRingEnd ℂ) (f 0) * (f 0 - f z) := by
        rw [mul_sub, hconj]
      have hnum : ‖(f z - f 0) / (1 - (starRingEnd ℂ) (f 0) * f z)‖ = 1 := by
        rw [hD]
        simp [h, norm_sub_rev, sub_eq_zero, hfz]
      rw [mem_ball_zero_iff] at hz1
      exact Or.inr (by rw [norm_div, hnum]; exact (one_le_div (norm_pos_iff.mpr hne)).mpr hz1.le)

/-- If `g 0 = 0` and near `0` every value of `g` is `0` or has norm at least one, then every Schur
parameter of `g` is `0`. -/
private theorem schurParam_eq_zero_of_eventually {g : ℂ → ℂ} (h₀ : g 0 = 0)
    (hg : ∀ᶠ z in 𝓝 0, g z = 0 ∨ 1 ≤ ‖g z‖) (n : ℕ) : schurParam g n = 0 := by
  induction n generalizing g with
  | zero => rwa [schurParam_zero]
  | succ n ih =>
    obtain ⟨h₁, hg₁⟩ := schurStep_apply_zero_eq_zero_and_eventually h₀ hg
    rw [schurParam_succ]
    exact ih h₁ hg₁

/-- After a Schur parameter of norm one, every later Schur parameter is `0`. This holds for every
function `f`, through the conventions `x / 0 = 0` and `deriv g 0 = 0` for a function `g` that is
not differentiable at `0`. -/
theorem schurParam_eq_zero_of_lt {f : ℂ → ℂ} {N n : ℕ} (hN : ‖schurParam f N‖ = 1) (hn : N < n) :
    schurParam f n = 0 := by
  induction N generalizing f n with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [schurParam_zero] at hN
    obtain ⟨h₁, hg₁⟩ := schurStep_apply_zero_eq_zero_and_eventually_of_norm_eq_one hN
    rw [zero_add, schurParam_succ]
    exact schurParam_eq_zero_of_eventually h₁ hg₁ m
  | succ N ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.zero_lt_of_lt hn)
    rw [schurParam_succ] at hN
    rw [zero_add, schurParam_succ]
    exact ih hN (by omega)

/-- Every Schur parameter of a Schur function has norm at most one. -/
theorem IsSchurFunction.norm_schurParam_le_one {f : ℂ → ℂ} (hf : IsSchurFunction f) (n : ℕ) :
    ‖schurParam f n‖ ≤ 1 :=
  (hf.iterate_schurStep n).norm_apply_le_one (mem_ball_self zero_lt_one)

/-! ### Schur sequences -/

/-- A sequence `γ` is a Schur sequence if either every term lies in the open unit disc, or the
terms before some index `N` lie in the open unit disc, the term at `N` has norm one, and every
later term is `0` (Simon, *OPUC on one foot*, p. 6). -/
def IsSchurSequence (γ : ℕ → ℂ) : Prop :=
  (∀ n, ‖γ n‖ < 1) ∨ ∃ N, (∀ n < N, ‖γ n‖ < 1) ∧ ‖γ N‖ = 1 ∧ ∀ n, N < n → γ n = 0

/-- The defining property of a Schur sequence. -/
theorem isSchurSequence_iff {γ : ℕ → ℂ} :
    IsSchurSequence γ ↔
      (∀ n, ‖γ n‖ < 1) ∨ ∃ N, (∀ n < N, ‖γ n‖ < 1) ∧ ‖γ N‖ = 1 ∧ ∀ n, N < n → γ n = 0 := by
  rw [IsSchurSequence]

/-- The Schur parameters of a Schur function form a Schur sequence
(Simon, *OPUC on one foot*, (3.2)). -/
theorem IsSchurFunction.isSchurSequence_schurParam {f : ℂ → ℂ} (hf : IsSchurFunction f) :
    IsSchurSequence (schurParam f) := by
  classical
  rw [isSchurSequence_iff]
  by_cases h : ∃ n, ‖schurParam f n‖ = 1
  · refine Or.inr ⟨Nat.find h, fun n hn ↦ ?_, Nat.find_spec h, fun n hn ↦
      schurParam_eq_zero_of_lt (Nat.find_spec h) hn⟩
    exact (hf.norm_schurParam_le_one n).lt_of_ne (Nat.find_min h hn)
  · simp only [not_exists] at h
    exact Or.inl fun n ↦ (hf.norm_schurParam_le_one n).lt_of_ne (h n)

/-! ### Uniqueness -/

/-- If `f` and `g` are analytic at `0`, then the difference of their inverse Schur steps at `γ`
vanishes at `0` to an order at least one more than the order of `f - g`. -/
theorem analyticOrderAt_sub_add_one_le_analyticOrderAt_schurUnstep_sub_schurUnstep (γ : ℂ)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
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
      rw [analyticOrderAt_congr hev, Nat.cast_succ]
      exact (add_le_add ih' le_rfl).trans
        (analyticOrderAt_sub_add_one_le_analyticOrderAt_schurUnstep_sub_schurUnstep _
          (hf.schurStep.differentiableOn.analyticAt (isOpen_ball.mem_nhds hmem))
          (hg.schurStep.differentiableOn.analyticAt (isOpen_ball.mem_nhds hmem)))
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
