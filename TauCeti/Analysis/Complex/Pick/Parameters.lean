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
import TauCeti.Analysis.Complex.Schwarz

/-!
# Schur parameters and Schur's uniqueness theorem

The `n`-th Schur parameter `schurParam f n` of a function `f : ℂ → ℂ` is the value at `0` of the
`n`-th iterate of the Schur step `schurStep`. The Schur parameters of a Schur function form a
Schur sequence: either every parameter lies in the open unit disc, or the parameters before some
index `N` lie in the open unit disc, the parameter at `N` has norm one, and every later parameter
is `0`. Two Schur functions with the same Schur parameters agree on the open unit disc.

## Main definitions

* `TauCeti.schurParam`: the `n`-th Schur parameter of a function.
* `TauCeti.IsSchurSequence`: the sequences whose terms all lie in the open unit disc, or whose terms
  before some index `N` lie in the open unit disc, whose term at `N` has norm one, and whose later
  terms are `0`.

## Main statements

* `TauCeti.schurParam_const_mul_pow`: the Schur parameters of `c * z ^ k` are `0`, except for the
  one of index `k`, which is `c`.
* `TauCeti.IsSchurFunction.isSchurSequence_schurParam`: the Schur parameters of a Schur function
  form a Schur sequence.
* `TauCeti.analyticOrderAt_schurUnstep_sub_schurUnstep`: for `‖γ‖ ≠ 1`, the inverse Schur step
  at `γ` raises the order of vanishing at `0` of a difference by exactly one.
* `TauCeti.IsSchurFunction.natCast_le_analyticOrderAt_sub_iff_schurParam_eq`: the first `n`
  Schur parameters of two Schur functions agree exactly when their difference vanishes to order at
  least `n` at `0`.
* `TauCeti.IsSchurFunction.norm_sub_le_two_mul_pow_of_schurParam_eq`: if the first `n` Schur
  parameters of two Schur functions agree, their difference is at most `2 * ‖z‖ ^ n` on the disc.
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

/-- Every Schur parameter of positive index of a constant function is `0`. -/
@[simp]
theorem schurParam_const_succ (c : ℂ) (n : ℕ) : schurParam (fun _ ↦ c) (n + 1) = 0 := by
  induction n generalizing c with
  | zero => rw [schurParam_succ, schurStep_const, schurParam_zero, Pi.zero_apply]
  | succ n ih =>
    rw [schurParam_succ, schurStep_const]
    exact ih 0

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
  rw [schurParam_succ]
  exact congrFun (schurParam_congr (eventuallyEq_schurStep_schurUnstep hγ hg₀)) n

/-- The Schur parameters of `c * z ^ k` are `0`, except for the one of index `k`, which is `c`. -/
theorem schurParam_const_mul_pow (c : ℂ) (k : ℕ) :
    schurParam (fun z ↦ c * z ^ k) = Pi.single k c := by
  induction k with
  | zero => ext (_ | n) <;> simp
  | succ k ih =>
    have h : (fun z ↦ c * z ^ (k + 1)) = schurUnstep 0 fun z ↦ c * z ^ k := by
      ext z
      rw [schurUnstep_zero]
      ring
    ext (_ | n)
    · simp
    · rw [h, schurParam_schurUnstep_succ (by simp) (by fun_prop), ih]
      simp [Pi.single_apply]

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

/-- Near `0`, the difference of the inverse Schur steps at `γ` of two functions analytic at `0` is
`z` times an analytic factor with value `1 - conj γ * γ` at `0`, times their difference. -/
private theorem exists_schurUnstep_sub_schurUnstep_eventuallyEq (γ : ℂ) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ a 0 = 1 - (starRingEnd ℂ) γ * γ ∧
      schurUnstep γ f - schurUnstep γ g =ᶠ[𝓝 0] id * (a * (f - g)) := by
  set D : (ℂ → ℂ) → ℂ → ℂ := fun h z ↦ 1 - (starRingEnd ℂ) (-γ) * (z * h z)
  have hD : ∀ h : ℂ → ℂ, AnalyticAt ℂ h 0 → AnalyticAt ℂ (D h) 0 ∧ D h 0 ≠ 0 := fun h hh ↦
    ⟨by fun_prop, by simp [D]⟩
  refine ⟨fun z ↦ (1 - (starRingEnd ℂ) (-γ) * -γ) / (D f z * D g z),
    analyticAt_const.div ((hD f hf).1.mul (hD g hg).1) (mul_ne_zero (hD f hf).2 (hD g hg).2),
    by simp [D], ?_⟩
  -- `schurUnstep γ` is the Moebius formula centred at `-γ` applied to `z * f z`.
  filter_upwards [(hD f hf).1.continuousAt.eventually_ne (hD f hf).2,
    (hD g hg).1.continuousAt.eventually_ne (hD g hg).2] with z hfz hgz
  simp only [Pi.sub_apply, Pi.mul_apply, id, schurUnstep_eq_unitDiscMoebiusFormula]
  rw [unitDiscMoebiusFormula_sub_unitDiscMoebiusFormula (-γ) hfz hgz]
  simp only [D]
  ring

/-- If `f` and `g` are analytic at `0`, then the difference of their inverse Schur steps at `γ`
vanishes at `0` to an order at least one more than the order of `f - g`. -/
theorem analyticOrderAt_sub_add_one_le_analyticOrderAt_schurUnstep_sub_schurUnstep (γ : ℂ)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticOrderAt (f - g) 0 + 1 ≤
      analyticOrderAt (schurUnstep γ f - schurUnstep γ g) 0 := by
  obtain ⟨a, ha, -, hev⟩ := exists_schurUnstep_sub_schurUnstep_eventuallyEq γ hf hg
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul analyticAt_id (ha.mul (hf.sub hg)),
    analyticOrderAt_mul ha (hf.sub hg), analyticOrderAt_id, add_comm 1]
  exact add_le_add le_add_self le_rfl

/-- For `‖γ‖ ≠ 1` and `f`, `g` analytic at `0`, the difference of the inverse Schur steps at `γ`
vanishes at `0` to order exactly one more than `f - g`. -/
theorem analyticOrderAt_schurUnstep_sub_schurUnstep {γ : ℂ} (hγ : ‖γ‖ ≠ 1) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticOrderAt (schurUnstep γ f - schurUnstep γ g) 0 = analyticOrderAt (f - g) 0 + 1 := by
  obtain ⟨a, ha, ha₀, hev⟩ := exists_schurUnstep_sub_schurUnstep_eventuallyEq γ hf hg
  have ha₀' : a 0 ≠ 0 := by
    rw [ha₀, Complex.conj_mul', sub_ne_zero, ne_comm]
    exact_mod_cast (pow_eq_one_iff_of_nonneg (norm_nonneg γ) two_ne_zero).not.mpr hγ
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul analyticAt_id (ha.mul (hf.sub hg)),
    analyticOrderAt_mul ha (hf.sub hg), ha.analyticOrderAt_eq_zero.mpr ha₀', zero_add,
    analyticOrderAt_id, add_comm]

/-- Near `0`, the difference of two Schur functions with the same value `f 0` in the open unit
disc is the difference of the inverse Schur steps at `f 0` of their Schur steps. -/
private theorem IsSchurFunction.sub_eventuallyEq_schurUnstep_sub_schurUnstep {f g : ℂ → ℂ}
    (hf : IsSchurFunction f) (hg : IsSchurFunction g) (h₀ : f 0 = g 0) (hγ : ‖f 0‖ < 1) :
    f - g =ᶠ[𝓝 0]
      TauCeti.schurUnstep (f 0) (TauCeti.schurStep f) -
        TauCeti.schurUnstep (f 0) (TauCeti.schurStep g) := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
  have hgz := eqOn_schurUnstep_schurStep hg.mapsTo (h₀ ▸ hγ) hz
  rw [← h₀] at hgz
  rw [Pi.sub_apply, Pi.sub_apply, eqOn_schurUnstep_schurStep hf.mapsTo hγ hz, hgz]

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
      rw [analyticOrderAt_congr (hf.sub_eventuallyEq_schurUnstep_sub_schurUnstep hg h₀ hγ),
        Nat.cast_succ]
      exact (add_le_add ih' le_rfl).trans
        (analyticOrderAt_sub_add_one_le_analyticOrderAt_schurUnstep_sub_schurUnstep _
          (hf.schurStep.analyticAt hmem) (hg.schurStep.analyticAt hmem))
    · have hev : f - g =ᶠ[𝓝 0] 0 := by
        filter_upwards [isOpen_ball.mem_nhds hmem] with z hz
        rw [Pi.sub_apply, hf.eqOn_const_of_norm_apply_zero_eq_one hγ hz,
          hg.eqOn_const_of_norm_apply_zero_eq_one (h₀ ▸ hγ) hz]
        simp [h₀]
      rw [analyticOrderAt_congr hev, analyticOrderAt_zero]
      exact le_top

/-- If the difference of two Schur functions vanishes to order at least `n` at `0`, then their
first `n` Schur parameters agree. -/
theorem IsSchurFunction.schurParam_eq_of_natCast_le_analyticOrderAt_sub {f g : ℂ → ℂ}
    (hf : IsSchurFunction f) (hg : IsSchurFunction g) {n : ℕ}
    (h : (n : ℕ∞) ≤ analyticOrderAt (f - g) 0) {k : ℕ} (hk : k < n) :
    schurParam f k = schurParam g k := by
  induction n generalizing f g k with
  | zero => exact absurd hk k.not_lt_zero
  | succ n ih =>
    have hmem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have h₀ : f 0 = g 0 := by
      refine sub_eq_zero.mp (apply_eq_zero_of_analyticOrderAt_ne_zero (f := f - g) ?_)
      exact (lt_of_lt_of_le (by exact_mod_cast n.succ_pos) h).ne'
    rcases (hf.norm_apply_le_one hmem).lt_or_eq with hγ | hγ
    · cases k with
      | zero => rw [schurParam_zero, schurParam_zero, h₀]
      | succ k =>
        rw [schurParam_succ, schurParam_succ]
        refine ih hf.schurStep hg.schurStep ?_ (by omega)
        rwa [analyticOrderAt_congr (hf.sub_eventuallyEq_schurUnstep_sub_schurUnstep hg h₀ hγ),
          analyticOrderAt_schurUnstep_sub_schurUnstep hγ.ne
            (hf.schurStep.analyticAt hmem) (hg.schurStep.analyticAt hmem),
          Nat.cast_succ, ENat.add_le_add_iff_right ENat.one_ne_top] at h
    · have hev : f =ᶠ[𝓝 0] g := by
        filter_upwards [isOpen_ball.mem_nhds hmem] with z hz
        rw [hf.eqOn_const_of_norm_apply_zero_eq_one hγ hz,
          hg.eqOn_const_of_norm_apply_zero_eq_one (h₀ ▸ hγ) hz, Function.const_apply,
          Function.const_apply, h₀]
      rw [schurParam_congr hev]

/-- The first `n` Schur parameters of two Schur functions agree exactly when their difference
vanishes to order at least `n` at `0`. -/
theorem IsSchurFunction.natCast_le_analyticOrderAt_sub_iff_schurParam_eq {f g : ℂ → ℂ}
    (hf : IsSchurFunction f) (hg : IsSchurFunction g) {n : ℕ} :
    (n : ℕ∞) ≤ analyticOrderAt (f - g) 0 ↔ ∀ k < n, schurParam f k = schurParam g k :=
  ⟨fun h _ hk ↦ hf.schurParam_eq_of_natCast_le_analyticOrderAt_sub hg h hk,
    hf.natCast_le_analyticOrderAt_sub_of_schurParam_eq hg⟩

/-- If the first `n` Schur parameters of two Schur functions agree, then their difference is at
most `2 * ‖z‖ ^ n` at each point `z` of the open unit disc. -/
theorem IsSchurFunction.norm_sub_le_two_mul_pow_of_schurParam_eq {f g : ℂ → ℂ}
    (hf : IsSchurFunction f) (hg : IsSchurFunction g) {n : ℕ}
    (h : ∀ k < n, schurParam f k = schurParam g k) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z - g z‖ ≤ 2 * ‖z‖ ^ n := by
  have hle : ∀ w ∈ ball (0 : ℂ) 1, ‖(f - g) w‖ ≤ 2 := fun w hw ↦
    (norm_sub_le _ _).trans (by linarith [hf.norm_apply_le_one hw, hg.norm_apply_le_one hw])
  simpa using Complex.norm_le_mul_div_pow_of_le_analyticOrderAt
    (hf.differentiableOn.sub hg.differentiableOn) hle
    (hf.natCast_le_analyticOrderAt_sub_of_schurParam_eq hg h) hz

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
