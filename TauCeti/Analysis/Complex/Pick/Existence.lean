/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pick.Parameters
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Analytic.Order

/-!
# Schur's existence theorem

Every Schur sequence is the sequence of Schur parameters of a Schur function. Together with
`TauCeti.IsSchurFunction.isSchurSequence_schurParam`, this characterizes the sequences of Schur
parameters of Schur functions as the Schur sequences.

## Main definitions

* `TauCeti.schurUnsteps`: the inverse Schur steps at `γ 0, …, γ (n - 1)`, applied to a function.

## Main statements

* `TauCeti.schurParam_schurUnsteps_of_lt` and `TauCeti.schurParam_schurUnsteps_add`: for
  parameters in the open unit disc, the first `n` Schur parameters of `schurUnsteps γ n g` are
  `γ 0, …, γ (n - 1)`, and its later ones are those of `g`.
* `TauCeti.IsSchurSequence.exists_isSchurFunction_schurParam_eq`: Schur's existence theorem,
  every Schur sequence is the sequence of Schur parameters of a Schur function.
* `TauCeti.isSchurSequence_iff_exists_isSchurFunction_schurParam_eq`: a sequence is a Schur
  sequence exactly when it is the sequence of Schur parameters of a Schur function.

## Implementation notes

For a sequence that reaches the unit circle at `N`, the function is the constant `γ N` with the
inverse Schur steps at `γ (N - 1), …, γ 0` applied to it. For a sequence in the open unit disc,
the approximants `schurUnsteps γ n 0` have Schur parameters `γ 0, …, γ (n - 1), 0, 0, …`
(Simon, (3.9)). Instead of the coefficient formula of Simon, (3.6), the proof uses that two Schur
functions share their first `n` Schur parameters exactly when their difference vanishes to order
at least `n` at `0` (`TauCeti.IsSchurFunction.natCast_le_analyticOrderAt_sub_iff_schurParam_eq`).
The difference of two approximants is bounded by `2` on the disc, so by Schwarz's lemma for a zero
of order `n` it is at most `2 * ‖z‖ ^ n`
(`TauCeti.IsSchurFunction.norm_sub_le_two_mul_pow_of_schurParam_eq`). The approximants therefore
converge locally uniformly on the disc, and the limit is a Schur function whose difference from the
`n`-th approximant is again at most `2 * ‖z‖ ^ n`, so that it has the first `n` Schur parameters
of that approximant.

## References

* B. Simon, *OPUC on one foot*, arXiv:math/0502485, version 1 (February 2005), published in
  Bull. Amer. Math. Soc. 42 (2005): the existence part of Lemma 3.2 and the approximants (3.9),
  p. 8.
-/

public section

open Metric Set Filter Topology

namespace TauCeti

/-- `schurUnsteps γ n g` applies the inverse Schur steps at `γ (n - 1), …, γ 0` to `g`:
`schurUnstep (γ 0) (schurUnstep (γ 1) (⋯ (schurUnstep (γ (n - 1)) g)))`. -/
noncomputable def schurUnsteps : (ℕ → ℂ) → ℕ → (ℂ → ℂ) → ℂ → ℂ
  | _, 0, g => g
  | γ, n + 1, g => schurUnstep (γ 0) (schurUnsteps (fun k ↦ γ (k + 1)) n g)

/-- No inverse Schur step leaves the function unchanged. -/
@[simp]
theorem schurUnsteps_zero (γ : ℕ → ℂ) (g : ℂ → ℂ) : schurUnsteps γ 0 g = g := by
  rw [schurUnsteps]

/-- The outermost of `n + 1` inverse Schur steps is the one at `γ 0`. -/
theorem schurUnsteps_succ (γ : ℕ → ℂ) (n : ℕ) (g : ℂ → ℂ) :
    schurUnsteps γ (n + 1) g = schurUnstep (γ 0) (schurUnsteps (fun k ↦ γ (k + 1)) n g) := by
  rw [schurUnsteps]

/-- Inverse Schur steps of a function continuous at `0` are continuous at `0`. -/
theorem continuousAt_schurUnsteps_zero (γ : ℕ → ℂ) (n : ℕ) {g : ℂ → ℂ}
    (hg : ContinuousAt g 0) : ContinuousAt (schurUnsteps γ n g) 0 := by
  induction n generalizing γ with
  | zero => rwa [schurUnsteps_zero]
  | succ n ih =>
    rw [schurUnsteps_succ]
    exact continuousAt_schurUnstep_zero _ (ih _)

/-- Inverse Schur steps at points of the open unit disc send Schur functions to Schur functions. -/
theorem IsSchurFunction.schurUnsteps {γ : ℕ → ℂ} {n : ℕ} (hγ : ∀ k < n, ‖γ k‖ < 1)
    {g : ℂ → ℂ} (hg : IsSchurFunction g) : IsSchurFunction (TauCeti.schurUnsteps γ n g) := by
  induction n generalizing γ with
  | zero => rwa [schurUnsteps_zero]
  | succ n ih =>
    rw [schurUnsteps_succ]
    exact (ih fun k hk ↦ hγ (k + 1) (by omega)).schurUnstep (hγ 0 n.succ_pos)

/-- For `γ 0, …, γ (n - 1)` in the open unit disc and `g` continuous at `0`, the Schur parameter of
index `k < n` of `schurUnsteps γ n g` is `γ k`. -/
theorem schurParam_schurUnsteps_of_lt {γ : ℕ → ℂ} {n : ℕ} (hγ : ∀ k < n, ‖γ k‖ < 1)
    {g : ℂ → ℂ} (hg : ContinuousAt g 0) {k : ℕ} (hk : k < n) :
    schurParam (schurUnsteps γ n g) k = γ k := by
  induction n generalizing γ k with
  | zero => exact absurd hk k.not_lt_zero
  | succ n ih =>
    rw [schurUnsteps_succ]
    cases k with
    | zero => rw [schurParam_zero, schurUnstep_apply_zero]
    | succ k =>
      rw [schurParam_schurUnstep_succ (hγ 0 n.succ_pos) (continuousAt_schurUnsteps_zero _ n hg)]
      exact ih (fun j hj ↦ hγ (j + 1) (by omega)) (by omega)

/-- For `γ 0, …, γ (n - 1)` in the open unit disc and `g` continuous at `0`, the Schur parameter of
index `n + k` of `schurUnsteps γ n g` is the Schur parameter of index `k` of `g`. -/
theorem schurParam_schurUnsteps_add {γ : ℕ → ℂ} {n : ℕ} (hγ : ∀ k < n, ‖γ k‖ < 1)
    {g : ℂ → ℂ} (hg : ContinuousAt g 0) (k : ℕ) :
    schurParam (schurUnsteps γ n g) (n + k) = schurParam g k := by
  induction n generalizing γ with
  | zero => rw [schurUnsteps_zero, zero_add]
  | succ n ih =>
    rw [schurUnsteps_succ, add_right_comm,
      schurParam_schurUnstep_succ (hγ 0 n.succ_pos) (continuousAt_schurUnsteps_zero _ n hg)]
    exact ih fun j hj ↦ hγ (j + 1) (by omega)

/-- A sequence of functions with `‖F m z - F n z‖ ≤ 2 * ‖z‖ ^ n` on the open unit disc for all
`n ≤ m` converges locally uniformly on the disc to a function `f` with
`‖f z - F n z‖ ≤ 2 * ‖z‖ ^ n` there. -/
private theorem exists_tendstoLocallyUniformlyOn_of_norm_sub_le {F : ℕ → ℂ → ℂ}
    (hF : ∀ n m, n ≤ m → ∀ z ∈ ball (0 : ℂ) 1, ‖F m z - F n z‖ ≤ 2 * ‖z‖ ^ n) :
    ∃ f : ℂ → ℂ, (∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖f z - F n z‖ ≤ 2 * ‖z‖ ^ n) ∧
      TendstoLocallyUniformlyOn F f atTop (ball 0 1) := by
  have hpow : ∀ {r : ℝ}, 0 ≤ r → r < 1 → Tendsto (fun n ↦ 2 * r ^ n) atTop (𝓝 0) :=
    fun h₀ h₁ ↦ by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).const_mul 2
  -- At each point of the disc the sequence is Cauchy; let `f` be its pointwise limit.
  have htend : ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun n ↦ F n z) atTop (𝓝 (limUnder atTop fun n ↦ F n z)) := fun z hz ↦
    (cauchySeq_of_le_tendsto_0' (fun n ↦ 2 * ‖z‖ ^ n)
      (fun n m hnm ↦ by rw [dist_comm, dist_eq_norm]; exact hF n m hnm z hz)
      (hpow (norm_nonneg z) (mem_ball_zero_iff.mp hz))).tendsto_limUnder
  set f : ℂ → ℂ := fun z ↦ limUnder atTop fun n ↦ F n z
  have hlim : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖f z - F n z‖ ≤ 2 * ‖z‖ ^ n := fun n z hz ↦
    le_of_tendsto ((htend z hz).sub_const (F n z)).norm
      (eventually_atTop.mpr ⟨n, fun m hm ↦ hF n m hm z hz⟩)
  refine ⟨f, hlim, tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx ↦ ?_⟩
  -- On a smaller disc `ball 0 r` around `x`, the bound `2 * r ^ n` is uniform.
  obtain ⟨r, hxr, hr⟩ := exists_between (mem_ball_zero_iff.mp hx)
  refine ⟨ball 0 r,
    mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hxr)), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(hpow ((norm_nonneg x).trans hxr.le) hr).eventually (gt_mem_nhds hε)]
    with n hn y hy
  rw [dist_eq_norm]
  calc ‖f y - F n y‖ ≤ 2 * ‖y‖ ^ n := hlim n y (ball_subset_ball hr.le hy)
    _ ≤ 2 * r ^ n := by gcongr; exact (mem_ball_zero_iff.mp hy).le
    _ < ε := hn

/-- Schur's existence theorem for a sequence in the open unit disc: the approximants
`schurUnsteps γ n 0` converge locally uniformly on the open unit disc to a Schur function with
Schur parameters `γ`. -/
private theorem exists_isSchurFunction_schurParam_eq_of_forall_norm_lt_one {γ : ℕ → ℂ}
    (hγ : ∀ n, ‖γ n‖ < 1) : ∃ f, IsSchurFunction f ∧ schurParam f = γ := by
  have hmem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  set F : ℕ → ℂ → ℂ := fun n ↦ schurUnsteps γ n fun _ ↦ 0
  have hF : ∀ n, IsSchurFunction (F n) := fun n ↦
    (IsSchurFunction.const (by rw [norm_zero]; exact zero_le_one)).schurUnsteps fun k _ ↦ hγ k
  have hparam : ∀ n k, k < n → schurParam (F n) k = γ k := fun _ _ hk ↦
    schurParam_schurUnsteps_of_lt (fun k _ ↦ hγ k) continuousAt_const hk
  obtain ⟨f, hlim, hlu⟩ := exists_tendstoLocallyUniformlyOn_of_norm_sub_le fun n m hnm _ hz ↦
    (hF m).norm_sub_le_two_mul_pow_of_schurParam_eq (hF n)
      (fun k hk ↦ by rw [hparam m k (by omega), hparam n k hk]) hz
  have hfS : IsSchurFunction f :=
    ⟨hlu.differentiableOn (Eventually.of_forall fun n ↦ (hF n).differentiableOn) isOpen_ball,
      fun z hz ↦ isClosed_closedBall.mem_of_tendsto (hlu.tendsto_at hz)
        (Eventually.of_forall fun n ↦ (hF n).mapsTo hz)⟩
  refine ⟨f, hfS, funext fun k ↦ ?_⟩
  -- The limit differs from the approximant of index `k + 1` by `O(‖z‖ ^ (k + 1))`.
  have hord : ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (f - F (k + 1)) 0 := by
    refine ((hfS.differentiableOn.analyticAt (isOpen_ball.mem_nhds hmem)).sub
      ((hF (k + 1)).differentiableOn.analyticAt
        (isOpen_ball.mem_nhds hmem))).natCast_le_analyticOrderAt_iff_isBigO.mpr ?_
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [isOpen_ball.mem_nhds hmem] with z hz
    simpa using hlim (k + 1) z hz
  rw [hfS.schurParam_eq_of_natCast_le_analyticOrderAt_sub (hF (k + 1)) hord k.lt_succ_self,
    hparam _ _ k.lt_succ_self]

/-- Schur's existence theorem: every Schur sequence is the sequence of Schur parameters of a Schur
function (Simon, *OPUC on one foot*, Lemma 3.2). -/
theorem IsSchurSequence.exists_isSchurFunction_schurParam_eq {γ : ℕ → ℂ}
    (hγ : IsSchurSequence γ) : ∃ f, IsSchurFunction f ∧ schurParam f = γ := by
  rcases isSchurSequence_iff.mp hγ with hγ | ⟨N, hlt, hN, hzero⟩
  · exact exists_isSchurFunction_schurParam_eq_of_forall_norm_lt_one hγ
  · have hN' : schurParam (schurUnsteps γ N fun _ ↦ γ N) N = γ N := by
      simpa using schurParam_schurUnsteps_add hlt continuousAt_const 0
    refine ⟨schurUnsteps γ N fun _ ↦ γ N, (IsSchurFunction.const hN.le).schurUnsteps hlt,
      funext fun n ↦ ?_⟩
    rcases lt_trichotomy n N with hn | rfl | hn
    · exact schurParam_schurUnsteps_of_lt hlt continuousAt_const hn
    · exact hN'
    · rw [schurParam_eq_zero_of_lt (by rw [hN']; exact hN) hn, hzero n hn]

/-- A sequence is a Schur sequence exactly when it is the sequence of Schur parameters of a Schur
function (Simon, *OPUC on one foot*, (3.2) and Lemma 3.2). -/
theorem isSchurSequence_iff_exists_isSchurFunction_schurParam_eq {γ : ℕ → ℂ} :
    IsSchurSequence γ ↔ ∃ f, IsSchurFunction f ∧ schurParam f = γ :=
  ⟨IsSchurSequence.exists_isSchurFunction_schurParam_eq, fun ⟨_, hf, hfγ⟩ ↦
    hfγ ▸ hf.isSchurSequence_schurParam⟩

end TauCeti
