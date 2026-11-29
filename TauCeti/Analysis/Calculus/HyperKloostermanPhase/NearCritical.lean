/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.HyperKloostermanPhase.Basic
import Mathlib.Analysis.Analytic.Constructions
import TauCeti.Analysis.Complex.RootsOfUnity.Separation

/-!
# The hyper-Kloosterman phase near a critical point

On a polydisc about a nonzero diagonal critical point, the hyper-Kloosterman phase is
holomorphic and bounded. On a smaller polydisc the gradient controls the distance to that
particular critical point, not merely to the set of critical points. These are the local
bounds used to apply stationary phase.

The uniform estimate corresponds to L. Alpöge's
`Formalism.FourierDecayAlt.G.PhaseFunctionNearCritical` in
`Formalism/HermitianCurvature/StatementG.lean` of the Dirichlet L-function formalization
(<https://github.com/leanprover-community/riemann-hypothesis>).
-/

public section

open Finset Metric

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The hyper-Kloosterman phase is analytic wherever all coordinates are nonzero. -/
theorem analyticOnNhd_hyperKloostermanPhase {𝕜 : Type*} [NontriviallyNormedField 𝕜] (D : 𝕜) :
    AnalyticOnNhd 𝕜 (hyperKloostermanPhase (ι := ι) D) {x | ∀ i, x i ≠ 0} := by
  intro x hx
  have ha (i : ι) : AnalyticAt 𝕜 (fun y : ι → 𝕜 ↦ y i) x :=
    (ContinuousLinearMap.proj i : (ι → 𝕜) →L[𝕜] 𝕜).analyticAt x
  have hs := (univ : Finset ι).analyticAt_fun_sum (fun i _ ↦ ha i)
  have hp := (univ : Finset ι).analyticAt_fun_prod (fun i _ ↦ ha i)
  have heq : hyperKloostermanPhase (ι := ι) D = fun y ↦ ∑ i, y i + D / ∏ i, y i :=
    funext (hyperKloostermanPhase_apply D)
  rw [heq]
  exact hs.add ((analyticAt_const (v := D)).div hp (prod_ne_zero_iff.mpr fun i _ ↦ hx i))

/-- A bound for the phase throughout the closed polydisc of radius `‖z‖ / 2` around the diagonal
point with coordinate `z`. -/
theorem norm_hyperKloostermanPhase_pow_succ_le {𝕜 : Type*} [NormedField 𝕜] {z : 𝕜}
    {x : ι → 𝕜} (hx : ‖x - fun _ ↦ z‖ ≤ ‖z‖ / 2) :
    ‖hyperKloostermanPhase (z ^ (Fintype.card ι + 1)) x‖ ≤
      (2 * (Fintype.card ι : ℝ) + 2 ^ Fintype.card ι) * ‖z‖ := by
  obtain rfl | hz := eq_or_ne z 0
  · have hx₀ : x = 0 := by simpa [← Pi.zero_def] using hx
    simp [hx₀]
  have hcoord (i : ι) : ‖x i - z‖ ≤ ‖z‖ / 2 :=
    (norm_le_pi_norm (x - fun _ ↦ z) i).trans hx
  have hlower (i : ι) : ‖z‖ / 2 ≤ ‖x i‖ := by
    linarith [(norm_sub_norm_le z (x i)).trans ((norm_sub_rev _ _).trans_le (hcoord i))]
  have hupper (i : ι) : ‖x i‖ ≤ 2 * ‖z‖ := by
    linarith [(norm_sub_norm_le (x i) z).trans (hcoord i), norm_nonneg z]
  have hsum : ‖∑ i, x i‖ ≤ (Fintype.card ι : ℝ) * (2 * ‖z‖) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using (sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) ↦ hupper i)
  have hprod : (‖z‖ / 2) ^ Fintype.card ι ≤ ‖∏ i, x i‖ := by
    rw [norm_prod]
    simpa only [prod_const, card_univ] using
      (prod_le_prod₀ (f := fun _ ↦ ‖z‖ / 2) (g := fun i ↦ ‖x i‖) (s := univ)
        (fun _ _ ↦ by positivity) (fun i _ ↦ hlower i))
  have hquot : ‖z ^ (Fintype.card ι + 1) / ∏ i, x i‖ ≤ 2 ^ Fintype.card ι * ‖z‖ := calc
    _ ≤ ‖z‖ ^ (Fintype.card ι + 1) / (‖z‖ / 2) ^ Fintype.card ι := by
      rw [norm_div, norm_pow]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by positivity) _) hprod
    _ = _ := by
      rw [pow_succ, div_pow]
      field_simp
  rw [hyperKloostermanPhase_apply]
  linarith [(norm_add_le _ _).trans (add_le_add hsum hquot)]

/-- Within radius `‖z‖ / (10 (n + 1))` of the diagonal critical point with coordinate `z`,
the distance to that point is at most `7 ‖z‖` times the sup norm of the gradient. -/
theorem norm_sub_le_mul_norm_hyperKloostermanPhaseGrad {z : ℂ} {x : ι → ℂ}
    (hx : ‖x - fun _ ↦ z‖ ≤ ‖z‖ / (10 * (Fintype.card ι + 1))) :
    ‖x - fun _ ↦ z‖ ≤
      7 * ‖z‖ * ‖hyperKloostermanPhaseGrad (z ^ (Fintype.card ι + 1)) x‖ := by
  by_contra! h
  set d := ‖x - fun _ ↦ z‖ with hd
  set m : ℝ := Fintype.card ι + 1 with hm
  have hm₁ : 1 ≤ m := by simp [hm]
  have hd₀ : 0 < d := lt_of_le_of_lt (by positivity) h
  have hz₀ : 0 < ‖z‖ := by
    by_contra! hzero
    simp only [le_antisymm hzero (norm_nonneg z), zero_div] at hx
    exact hd₀.not_ge hx
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have hzero : x - (fun _ ↦ z) = 0 := Subsingleton.elim _ _
    simp [hd, hzero] at hd₀
  set η := d / (7 * ‖z‖) with hη
  have hη₀ : 0 < η := by positivity
  have hηd : η * (7 * ‖z‖) = d := div_mul_cancel₀ _ (by positivity)
  have hd₁ : d * (10 * m) ≤ ‖z‖ := (le_div_iff₀ (by positivity)).mp hx
  have hdm : d * m ≤ ‖z‖ / 10 := by linarith
  have hη₁ : η ≤ 1 / 3 := by
    rw [hη, div_le_iff₀ (by positivity)]
    nlinarith only [hdm, mul_le_mul_of_nonneg_left hm₁ hd₀.le, hz₀]
  -- A gradient smaller than `η` gives a nearby root `w` of the same power equation.
  obtain ⟨w, hw, hnear⟩ := exists_pow_eq_norm_sub_le_of_norm_hyperKloostermanPhaseGrad_lt
    hη₁ ((pi_norm_lt_iff hη₀).mp ((lt_div_iff₀ (by positivity)).mpr (by linarith)))
  have hwz : ‖w‖ = ‖z‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (Nat.succ_ne_zero _)).mp
      (by simpa only [norm_pow] using congrArg norm hw)
  have hsep : ‖w - z‖ < ‖z‖ / m := calc
    _ ≤ ‖w - x i₀‖ + ‖x i₀ - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 6 * η * ‖z‖ + d := by
      rw [norm_sub_rev w, ← hwz]
      exact add_le_add (hnear i₀) (norm_le_pi_norm (x - fun _ ↦ z) i₀)
    _ ≤ 2 * d := by nlinarith only [hηd, mul_nonneg hη₀.le hz₀.le]
    _ < _ := (lt_div_iff₀ (by positivity)).mpr (by nlinarith only [hdm, hz₀])
  -- Separation forces this nearby root to be the prescribed one.
  have heq : w = z := Complex.eq_of_pow_eq_pow_of_norm_sub_lt hw (by simpa [hm] using hsep)
  have hd' : d ≤ 6 * η * ‖z‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    (fun i ↦ heq ▸ hnear i)
  nlinarith only [hd', hηd, hd₀]

/-- Uniform analyticity, phase bounds and distance control on the polydiscs used for stationary
phase at a diagonal critical point. The outer polydisc avoids the coordinate hyperplanes. -/
theorem exists_bound_hyperKloostermanPhase_near_critical (δ R : ℝ) :
    ∃ Λ > 0, ∀ z : ℂ, 100 * (Fintype.card ι + 1) * δ ≤ ‖z‖ → ‖z‖ ≤ R →
      let x₀ : ι → ℂ := fun _ ↦ z
      let D := z ^ (Fintype.card ι + 1)
      ball x₀ (4 * δ) ⊆ {x | ∀ i, x i ≠ 0} ∧
        AnalyticOnNhd ℂ (hyperKloostermanPhase D) (ball x₀ (4 * δ)) ∧
        (∀ x ∈ ball x₀ (4 * δ), ‖hyperKloostermanPhase D x‖ ≤ Λ) ∧
        ∀ x ∈ closedBall x₀ (2 * δ), ‖x - x₀‖ ≤ Λ * ‖hyperKloostermanPhaseGrad D x‖ := by
  let n : ℝ := Fintype.card ι
  let C : ℝ := 2 * n + 2 ^ Fintype.card ι
  refine ⟨max 1 (max (C * R) (7 * R)), by positivity, fun z hz hR ↦ ?_⟩
  have houter x (hx : x ∈ ball (fun _ : ι ↦ z) (4 * δ)) : ‖x - fun _ ↦ z‖ < ‖z‖ / 2 := by
    rw [mem_ball, dist_eq_norm] at hx
    have hδ : 0 < δ := by linarith [norm_nonneg (x - fun _ ↦ z)]
    nlinarith only [hz, hx, hδ, mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) hδ.le]
  have hsubset : ball (fun _ : ι ↦ z) (4 * δ) ⊆ {x | ∀ i, x i ≠ 0} := by
    intro x hx i hi
    have hi' := (norm_le_pi_norm (x - fun _ ↦ z) i).trans_lt (houter x hx)
    simp only [Pi.sub_apply, hi, zero_sub, norm_neg] at hi'
    linarith [norm_nonneg z]
  refine ⟨hsubset, (analyticOnNhd_hyperKloostermanPhase _).mono hsubset, ?_, ?_⟩
  · intro x hx
    exact (norm_hyperKloostermanPhase_pow_succ_le (houter x hx).le).trans
      ((mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ C)).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
  · intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    have hrad : ‖x - fun _ ↦ z‖ ≤ ‖z‖ / (10 * (Fintype.card ι + 1)) := by
      refine hx.trans ((le_div_iff₀ (by positivity)).mpr ?_)
      have hδ : 0 ≤ δ := by linarith [norm_nonneg (x - fun _ ↦ z)]
      nlinarith only [hz, hδ, mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) hδ]
    exact (norm_sub_le_mul_norm_hyperKloostermanPhaseGrad hrad).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hR (by norm_num)).trans
        ((le_max_right _ _).trans (le_max_right _ _))) (norm_nonneg _))

end TauCeti
