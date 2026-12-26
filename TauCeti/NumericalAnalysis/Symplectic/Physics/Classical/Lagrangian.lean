/-
Copyright (c) 2026 Mischa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mischa
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import TauCeti.NumericalAnalysis.Symplectic.Foundations.Units
public import Mathlib.Util.AssertNoSorry
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Lagrangian Mechanics

Defines polymorphic classical Lagrangian types alongside 1D autonomous scalar variational
calculus, proving the fundamental lemma.

## Implementation Notes

Textbooks differentiate under the action integral and localize on a single fixed interval [a, b]
for multi-DOF.
-/

@[expose] public section

namespace PhysProof

/-- Defines `ConfigurationSpace` (Configuration Space) in Lagrangian Mechanics. -/
structure ConfigurationSpace where
  Carrier : Type*
  [topInst     : TopologicalSpace Carrier]
  [normInst    : NormedAddCommGroup Carrier]

/-- Defines `Lagrangian` (Lagrangian) in Lagrangian Mechanics. -/
abbrev Lagrangian (Q : Type*) [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] :=
  Q × Q × ℝ → ℝ

/-- Defines `AutonomousLagrangian` (Autonomous Lagrangian) in Lagrangian Mechanics. -/
structure AutonomousLagrangian (Q : Type*) [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] where
  toFun : Q → Q → ℝ

/-- Defines `kineticMinusPotential` (kinetic Minus Potential) in Lagrangian Mechanics. -/
noncomputable def kineticMinusPotential (Q : Type*) [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (m : ℝ) (_hm : 0 < m)
    (V : Q → ℝ) : AutonomousLagrangian Q where
  toFun _q qdot := (1 / 2) * m * ‖qdot‖ ^ 2 - V _q

/-- Defines `SmoothPath` (Smooth Path) in Lagrangian Mechanics. -/
def SmoothPath (Q : Type*) [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] (_a _b : ℝ) :=
  { q : ℝ → Q // ContDiff ℝ ⊤ q }

/-- Defines `action` (action) in Lagrangian Mechanics. -/
noncomputable def action (Q : Type*) [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] [MeasurableSpace Q] [BorelSpace Q]
    (L : Lagrangian Q)
    (a b : ℝ) (q : ℝ → Q) (qdot : ℝ → Q) : ℝ :=
  ∫ t in a..b, L (q t, qdot t, t)

/-- Defines `isEulerLagrange` (is Euler Lagrange) in Lagrangian Mechanics. -/
def isEulerLagrange (L : AutonomousLagrangian ℝ)
    (q : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    deriv (fun s => deriv (L.toFun (q s)) (deriv q s)) t =
    deriv (fun x => L.toFun x (deriv q t)) (q t)

/-- Defines `autonomousAction` (autonomous Action) in Lagrangian Mechanics. -/
noncomputable def autonomousAction (L : AutonomousLagrangian ℝ)
    (a b : ℝ) (q : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, L.toFun (q t) (deriv q t)

/-- Defines `isActionStationary` (is Action Stationary) in Lagrangian Mechanics. -/
def isActionStationary (L : AutonomousLagrangian ℝ)
    (a b : ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → η a = 0 → η b = 0 →
    deriv (fun ε => ∫ t in a..b,
      L.toFun (q t + ε * η t) (deriv q t + ε * deriv η t)) 0 = 0

/-- Establishes `fundamental_lemma_calculus_of_variations` (fundamental lemma calculus of
variations) in Lagrangian Mechanics. -/
theorem fundamental_lemma_calculus_of_variations
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hint : ∀ η : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n η) → η a = 0 → η b = 0 →
      ∫ t in a..b, f t * η t = 0) :
    ∀ t ∈ Set.Icc a b, f t = 0 := by
  by_contra h
  push Not at h
  obtain ⟨t₀, ht₀, hft₀⟩ := h
  have hne : ∃ t₁ ∈ Set.Ioo a b, f t₁ ≠ 0 := by
    have hcwat : ContinuousWithinAt f (Set.Icc a b) t₀ := hf t₀ ht₀
    rw [Metric.continuousWithinAt_iff] at hcwat
    obtain ⟨δ, hδpos, hδball⟩ := hcwat (|f t₀| / 2) (by positivity)
    by_cases ht₀_int : t₀ ∈ Set.Ioo a b
    · exact ⟨t₀, ht₀_int, hft₀⟩
    · simp only [Set.mem_Ioo, not_and_or, not_lt] at ht₀_int
      have ht₀ab := ht₀
      have hε_pos : 0 < min (δ / 2) ((b - a) / 4) := lt_min (by linarith) (by linarith)
      have aux : ∀ x, x ∈ Set.Icc a b → dist x t₀ < δ → f x ≠ 0 := by
        intro x hxmem hxdist hfx
        have := hδball hxmem hxdist
        rw [hfx, Real.dist_eq, zero_sub, abs_neg] at this
        linarith [abs_nonneg (f t₀)]
      rcases ht₀_int with h_le_a | h_ge_b
      · have heq : t₀ = a := le_antisymm h_le_a ht₀ab.1
        have hε_le : min (δ / 2) ((b - a) / 4) ≤ (b - a) / 4 := min_le_right _ _
        have hε_le2 : min (δ / 2) ((b - a) / 4) < δ :=
          lt_of_le_of_lt (min_le_left _ _) (by linarith)
        refine ⟨t₀ + min (δ / 2) ((b - a) / 4),
          ⟨by linarith, by linarith⟩, ?_⟩
        exact aux _ ⟨by linarith, by linarith⟩ (by
          rw [Real.dist_eq,
            show t₀ + min (δ / 2) ((b - a) / 4) - t₀ = min (δ / 2) ((b - a) / 4) from by ring]
          rw [abs_of_pos hε_pos]; exact hε_le2)
      · have heq : t₀ = b := le_antisymm ht₀ab.2 h_ge_b
        have hε_le : min (δ / 2) ((b - a) / 4) ≤ (b - a) / 4 := min_le_right _ _
        have hε_le2 : min (δ / 2) ((b - a) / 4) < δ :=
          lt_of_le_of_lt (min_le_left _ _) (by linarith)
        refine ⟨t₀ - min (δ / 2) ((b - a) / 4),
          ⟨by linarith, by linarith⟩, ?_⟩
        exact aux _ ⟨by linarith, by linarith⟩ (by
          rw [Real.dist_eq,
            show t₀ - min (δ / 2) ((b - a) / 4) - t₀ = -(min (δ / 2) ((b - a) / 4)) from by ring]
          rw [abs_neg, abs_of_pos hε_pos]; exact hε_le2)
  obtain ⟨t₁, ht₁_ioo, hft₁_ne⟩ := hne
  have ht₁_icc : t₁ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht₁_ioo
  have hcont₁ : ContinuousAt f t₁ :=
    (hf t₁ ht₁_icc).continuousAt (Icc_mem_nhds ht₁_ioo.1 ht₁_ioo.2)
  rw [Metric.continuousAt_iff] at hcont₁
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := hcont₁ (|f t₁| / 2) (by positivity)
  have hδ₁_abs : ∀ x, dist x t₁ < δ₁ → |f x - f t₁| < |f t₁| / 2 := by
    intro x hx; rw [← Real.dist_eq]; exact hδ₁_ball hx
  set δ := min δ₁ (min (t₁ - a) (b - t₁))
  have hδ_pos : 0 < δ :=
    lt_min hδ₁_pos (lt_min (by linarith [ht₁_ioo.1]) (by linarith [ht₁_ioo.2]))
  have hball_sub_ioo : Metric.ball t₁ δ ⊆ Set.Ioo a b := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hd1 : δ ≤ t₁ - a := (min_le_right δ₁ _).trans (min_le_left _ _)
    have hd2 : δ ≤ b - t₁ := (min_le_right δ₁ _).trans (min_le_right _ _)
    exact ⟨by linarith [(abs_lt.mp (lt_of_lt_of_le hx hd1)).1],
           by linarith [(abs_lt.mp (lt_of_lt_of_le hx hd2)).2]⟩
  have hf_sign : ∀ x ∈ Metric.ball t₁ δ, |f x - f t₁| < |f t₁| / 2 := by
    intro x hx
    exact hδ₁_abs x (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _))
  have hrIn_pos : (0 : ℝ) < δ / 3 := by positivity
  have hrIn_lt_rOut : δ / 3 < δ / 2 := by linarith
  let bump : ContDiffBump t₁ := ⟨δ / 3, δ / 2, hrIn_pos, hrIn_lt_rOut⟩
  have hη_smooth : ∀ n : ℕ, ContDiff ℝ n (bump : ℝ → ℝ) := fun _ => bump.contDiff
  have hη_support_sub : Function.support (bump : ℝ → ℝ) ⊆ Metric.ball t₁ δ := by
    intro x hx
    rw [bump.support_eq] at hx
    exact Metric.ball_subset_ball (by linarith : δ / 2 ≤ δ) hx
  have hηa : (bump : ℝ → ℝ) a = 0 := by
    by_contra h_ne
    have hmem := hball_sub_ioo (hη_support_sub (Function.mem_support.mpr h_ne))
    exact absurd hmem.1 (lt_irrefl a)
  have hηb : (bump : ℝ → ℝ) b = 0 := by
    by_contra h_ne
    have hmem := hball_sub_ioo (hη_support_sub (Function.mem_support.mpr h_ne))
    exact absurd hmem.2 (lt_irrefl b)
  have hintegral := hint (bump : ℝ → ℝ) hη_smooth hηa hηb
  have hη_cont : Continuous (bump : ℝ → ℝ) := bump.continuous
  have hfη_cont : ContinuousOn (fun x => f x * (bump : ℝ → ℝ) x) (Set.Icc a b) :=
    hf.mul (hη_cont.continuousOn.mono (Set.subset_univ _))
  have hbump_pos_t₁ : 0 < (bump : ℝ → ℝ) t₁ :=
    bump.pos_of_mem_ball (Metric.mem_ball_self (show (0 : ℝ) < δ / 2 by positivity))
  rcases lt_or_gt_of_ne hft₁_ne with hfneg | hfpos
  · have hf_neg : ∀ x ∈ Metric.ball t₁ δ, f x < 0 := by
      intro x hx
      have hsign := hf_sign x hx
      have h_abs : |f t₁| = -f t₁ := abs_of_neg hfneg
      have := (abs_lt.mp hsign).2
      linarith
    have hprod_neg_nonneg : ∀ x, 0 ≤ -(f x * (bump : ℝ → ℝ) x) := by
      intro x
      by_cases hx : x ∈ Function.support (bump : ℝ → ℝ)
      · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (le_of_lt (hf_neg x (hη_support_sub hx))) bump.nonneg)
      · have : (bump : ℝ → ℝ) x = 0 := by rwa [Function.mem_support, not_not] at hx
        rw [this, mul_zero, neg_zero]
    have hprod_neg_pos : 0 < -(f t₁ * (bump : ℝ → ℝ) t₁) :=
      neg_pos.mpr (mul_neg_of_neg_of_pos hfneg hbump_pos_t₁)
    have hpos_integral : 0 < ∫ x in a..b, -(f x * (bump : ℝ → ℝ) x) :=
      intervalIntegral.integral_pos hab hfη_cont.neg
        (fun x _ => hprod_neg_nonneg x)
        ⟨t₁, Set.Ioo_subset_Icc_self ht₁_ioo, hprod_neg_pos⟩
    have hneg_eq : ∫ x in a..b, -(f x * (bump : ℝ → ℝ) x) =
        -(∫ x in a..b, f x * (bump : ℝ → ℝ) x) := intervalIntegral.integral_neg
    linarith
  · have hf_pos : ∀ x ∈ Metric.ball t₁ δ, 0 < f x := by
      intro x hx
      have hsign := hf_sign x hx
      have h_abs : |f t₁| = f t₁ := abs_of_pos hfpos
      linarith [(abs_lt.mp hsign).1]
    have hprod_nonneg : ∀ x, 0 ≤ f x * (bump : ℝ → ℝ) x := by
      intro x
      by_cases hx : x ∈ Function.support (bump : ℝ → ℝ)
      · exact mul_nonneg (le_of_lt (hf_pos x (hη_support_sub hx))) bump.nonneg
      · have : (bump : ℝ → ℝ) x = 0 := by rwa [Function.mem_support, not_not] at hx
        rw [this, mul_zero]
    have hprod_pos : 0 < f t₁ * (bump : ℝ → ℝ) t₁ :=
      mul_pos hfpos hbump_pos_t₁
    have hpos_integral : 0 < ∫ x in a..b, f x * (bump : ℝ → ℝ) x :=
      intervalIntegral.integral_pos hab hfη_cont
        (fun x _ => hprod_nonneg x)
        ⟨t₁, Set.Ioo_subset_Icc_self ht₁_ioo, hprod_pos⟩
    linarith

private lemma fderiv_uncurry_lagrangian_eq (L : AutonomousLagrangian ℝ) (qt vt ηt v't : ℝ)
    (hL : Differentiable ℝ (Function.uncurry L.toFun)) :
    fderiv ℝ (Function.uncurry L.toFun) (qt, vt) (ηt, v't) =
      deriv (fun x => L.toFun x vt) qt * ηt + deriv (L.toFun qt) vt * v't := by
  set Φ := Function.uncurry L.toFun
  rw [show (ηt, v't) = (ηt, (0 : ℝ)) + ((0 : ℝ), v't) from by simp]
  rw [map_add]; congr 1
  · have h1 : HasFDerivAt (fun x => L.toFun x vt)
        ((fderiv ℝ Φ (qt, vt)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) qt := by
      have := HasFDerivAt.comp qt hL.differentiableAt.hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) qt vt)
      convert this using 1; rfl
    rw [show ((ηt, (0 : ℝ)) : ℝ × ℝ) = ContinuousLinearMap.inl ℝ ℝ ℝ ηt from by
      simp [ContinuousLinearMap.inl_apply]]
    rw [← ContinuousLinearMap.comp_apply, h1.fderiv.symm]; exact fderiv_eq_deriv_mul
  · have h2 : HasFDerivAt (L.toFun qt)
        ((fderiv ℝ Φ (qt, vt)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) vt := by
      have := HasFDerivAt.comp vt hL.differentiableAt.hasFDerivAt
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) qt vt)
      convert this using 1; rfl
    rw [show (((0 : ℝ), v't) : ℝ × ℝ) = ContinuousLinearMap.inr ℝ ℝ ℝ v't from by
      simp [ContinuousLinearMap.inr_apply]]
    rw [← ContinuousLinearMap.comp_apply, h2.fderiv.symm]; exact fderiv_eq_deriv_mul
/-- Establishes `first_variation_formula` (first variation formula) in Lagrangian Mechanics. -/
theorem first_variation_formula
    (L : AutonomousLagrangian ℝ) (a b : ℝ) (_hab : a < b) (q η : ℝ → ℝ)
    (_hq : ContDiff ℝ 2 q) (_hη : ContDiff ℝ 2 η)
    (_hL : ContDiff ℝ 2 (fun p : ℝ × ℝ => L.toFun p.1 p.2)) :
    HasDerivAt (fun ε => ∫ t in a..b,
      L.toFun (q t + ε * η t) (deriv q t + ε * deriv η t))
      (∫ t in a..b,
        deriv (fun x => L.toFun x (deriv q t)) (q t) * η t +
        deriv (L.toFun (q t)) (deriv q t) * deriv η t) 0 := by
  set Φ := Function.uncurry L.toFun
  set F : ℝ → ℝ → ℝ := fun ε t => L.toFun (q t + ε * η t) (deriv q t + ε * deriv η t)
  set F' : ℝ → ℝ → ℝ := fun ε t =>
    deriv (fun x => L.toFun x (deriv q t + ε * deriv η t)) (q t + ε * η t) * η t +
    deriv (L.toFun (q t + ε * η t)) (deriv q t + ε * deriv η t) * deriv η t
  have hF0 : F' 0 = fun t =>
      deriv (fun x => L.toFun x (deriv q t)) (q t) * η t +
      deriv (L.toFun (q t)) (deriv q t) * deriv η t := by ext t; simp [F']
  have hΦ_diff : Differentiable ℝ Φ := _hL.differentiable (NeZero.ne 2)
  have hq_diff : Differentiable ℝ q := _hq.differentiable (NeZero.ne 2)
  have hη_diff : Differentiable ℝ η := _hη.differentiable (NeZero.ne 2)
  have hv_cont : Continuous (deriv q) :=
    ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1)).mp _hq).2.2.continuous
  have hv'_cont : Continuous (deriv η) :=
    ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1)).mp _hη).2.2.continuous
  have hq_cont := hq_diff.continuous
  have hη_cont := hη_diff.continuous
  have h_deriv : ∀ t ε, HasDerivAt (fun ε' => F ε' t) (F' ε t) ε := by
    intro t ε
    change HasDerivAt (fun ε' => L.toFun (q t + ε' * η t) (deriv q t + ε' * deriv η t))
      (deriv (fun x => L.toFun x (deriv q t + ε * deriv η t)) (q t + ε * η t) * η t +
       deriv (L.toFun (q t + ε * η t)) (deriv q t + ε * deriv η t) * deriv η t) ε
    have hg : HasDerivAt (fun ε' => q t + ε' * η t) (η t) ε := by
      simpa using ((hasDerivAt_id (𝕜 := ℝ) ε).mul_const (η t)).const_add (q t)
    have hh : HasDerivAt (fun ε' => deriv q t + ε' * deriv η t) (deriv η t) ε := by
      simpa using ((hasDerivAt_id (𝕜 := ℝ) ε).mul_const (deriv η t)).const_add (deriv q t)
    have hcomp : HasDerivAt (fun ε' => Φ (q t + ε' * η t, deriv q t + ε' * deriv η t))
        (fderiv ℝ Φ (q t + ε * η t, deriv q t + ε * deriv η t) (η t, deriv η t)) ε := by
      have h := (HasFDerivAt.comp (𝕜 := ℝ) ε
        hΦ_diff.differentiableAt.hasFDerivAt
        (hg.hasFDerivAt.prodMk hh.hasFDerivAt)).hasDerivAt
      refine h.congr_deriv ?_
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.toSpanSingleton_apply]
    rw [← fderiv_uncurry_lagrangian_eq L _ _ _ _ hΦ_diff]
    have : (fun ε' => L.toFun (q t + ε' * η t) (deriv q t + ε' * deriv η t)) =
           (fun ε' => Φ (q t + ε' * η t, deriv q t + ε' * deriv η t)) := by
      ext ε'; simp [Φ]
    rw [this]; exact hcomp
  have hF_cont_t : ∀ ε, Continuous (F ε) := by
    intro ε
    exact hΦ_diff.continuous.comp
      ((hq_cont.add (continuous_const.mul hη_cont)).prodMk
       (hv_cont.add (continuous_const.mul hv'_cont)))
  have hF'_cont : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) := by
    suffices h : (fun p : ℝ × ℝ => F' p.1 p.2) =
      (fun p : ℝ × ℝ => fderiv ℝ Φ (q p.2 + p.1 * η p.2, deriv q p.2 + p.1 * deriv η p.2)
        (η p.2, deriv η p.2)) by
      rw [h]
      have hg : Continuous (fun p : ℝ × ℝ =>
          ((q p.2 + p.1 * η p.2, deriv q p.2 + p.1 * deriv η p.2) : ℝ × ℝ)) :=
        ((hq_cont.comp continuous_snd).add
          (continuous_fst.mul (hη_cont.comp continuous_snd))).prodMk
        ((hv_cont.comp continuous_snd).add
          (continuous_fst.mul (hv'_cont.comp continuous_snd)))
      have hh : Continuous (fun p : ℝ × ℝ => ((η p.2, deriv η p.2) : ℝ × ℝ)) :=
        (hη_cont.comp continuous_snd).prodMk (hv'_cont.comp continuous_snd)
      exact ((_hL.continuous_fderiv (NeZero.ne 2)).comp hg).clm_apply hh
    ext p; exact (fderiv_uncurry_lagrangian_eq L _ _ _ _ hΦ_diff).symm
  set s := Metric.ball (0 : ℝ) 1
  have hs : s ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 one_pos
  have hK : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.Icc (min a b) (max a b)) :=
    (isCompact_closedBall 0 1).prod isCompact_Icc
  have hKne : (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.Icc (min a b) (max a b)).Nonempty :=
    ⟨(0, min a b), Metric.mem_closedBall_self zero_le_one, Set.left_mem_Icc.mpr min_le_max⟩
  set G := (fun p : ℝ × ℝ => ‖F' p.1 p.2‖)
  obtain ⟨p_max, _, hp_max⟩ := hK.exists_isMaxOn hKne
    (continuous_norm.comp hF'_cont).continuousOn
  set M := G p_max
  have hbound : ∀ t, t ∈ Set.uIoc a b → ∀ ε ∈ s, ‖F' ε t‖ ≤ M := by
    intro t ht ε hε
    exact isMaxOn_iff.mp hp_max (ε, t)
      (Set.mem_prod.mpr ⟨Metric.ball_subset_closedBall hε, Set.uIoc_subset_uIcc ht⟩)
  have result := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := MeasureTheory.volume) (E := ℝ)
    (F := F) (F' := F') (x₀ := 0) (s := s) (a := a) (b := b)
    (bound := fun _ => M)
    hs
    (Filter.Eventually.of_forall (fun ε => (hF_cont_t ε).aestronglyMeasurable))
    ((hF_cont_t 0).intervalIntegrable a b)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun t ht ε hε => hbound t ht ε hε))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun t _ ε _ => h_deriv t ε))
  rw [hF0] at result
  exact result.2

/-- Establishes `first_variation_by_parts` (first variation by parts) in Lagrangian Mechanics. -/
theorem first_variation_by_parts
    (L : AutonomousLagrangian ℝ) (a b : ℝ) (_hab : a < b) (q η : ℝ → ℝ)
    (_hq : ContDiff ℝ 2 q) (_hη : ContDiff ℝ 2 η) (hηa : η a = 0) (hηb : η b = 0)
    (_hL : ContDiff ℝ 2 (fun p : ℝ × ℝ => L.toFun p.1 p.2)) :
    (∫ t in a..b,
      deriv (fun x => L.toFun x (deriv q t)) (q t) * η t +
      deriv (L.toFun (q t)) (deriv q t) * deriv η t) =
    ∫ t in a..b,
      (deriv (fun x => L.toFun x (deriv q t)) (q t) -
       deriv (fun s => deriv (L.toFun (q s)) (deriv q s)) t) * η t := by
  set p : ℝ → ℝ := fun t => deriv (L.toFun (q t)) (deriv q t) with hp_def
  set p' : ℝ → ℝ := deriv p
  have hη_diff : Differentiable ℝ η :=
    _hη.differentiable (NeZero.ne 2)
  have hη_cont : Continuous η := hη_diff.continuous
  have hη'_cont : Continuous (deriv η) :=
    ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1)).mp _hη).2.2.continuous
  set Φ := Function.uncurry L.toFun
  have hΦ_diff : Differentiable ℝ Φ :=
    _hL.differentiable (NeZero.ne 2)
  set v : ℝ → ℝ := deriv q
  have hq_diff : Differentiable ℝ q :=
    _hq.differentiable (NeZero.ne 2)
  have hv_diff : Differentiable ℝ v :=
    ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1)).mp _hq).2.2.differentiable
      one_ne_zero
  have hp_eq : ∀ s, p s = fderiv ℝ Φ (q s, v s) (0, 1) := by
    intro s; dsimp only [p]
    rw [← fderiv_apply_one_eq_deriv (𝕜 := ℝ)]
    have hright : HasFDerivAt (fun y' => Φ (q s, y'))
        ((fderiv ℝ Φ (q s, v s)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) (v s) :=
      HasFDerivAt.comp (v s) hΦ_diff.differentiableAt.hasFDerivAt
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (q s) (v s))
    rw [show (fun y' => Φ (q s, y')) = L.toFun (q s) from rfl] at hright
    rw [hright.fderiv]; simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have hfderiv_diff : Differentiable ℝ (fun p => fderiv ℝ Φ p ((0 : ℝ), (1 : ℝ))) :=
    ((contDiff_succ_iff_fderiv_apply.mp _hL).2.2 ((0 : ℝ), (1 : ℝ))).differentiable one_ne_zero
  have hqv_diff : Differentiable ℝ (fun s => ((q s, v s) : ℝ × ℝ)) :=
    Differentiable.prodMk hq_diff hv_diff
  have hp_diff : Differentiable ℝ p := by
    have h_comp : Differentiable ℝ (fun s => fderiv ℝ Φ (q s, v s) ((0 : ℝ), (1 : ℝ))) :=
      hfderiv_diff.comp hqv_diff
    rwa [show (fun s => fderiv ℝ Φ (q s, v s) ((0 : ℝ), (1 : ℝ))) = p from
      funext (fun s => (hp_eq s).symm)] at h_comp
  have hp_cont : Continuous p := hp_diff.continuous
  have hp'_cont : Continuous p' := by
    have hg_c1 : ContDiff ℝ 1 (fun x : ℝ × ℝ => fderiv ℝ Φ x ((0 : ℝ), (1 : ℝ))) :=
      (contDiff_succ_iff_fderiv_apply.mp _hL).2.2 ((0 : ℝ), (1 : ℝ))
    have hv_cont : Continuous v :=
      ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1)).mp _hq).2.2.continuous
    have hq_c1 : ContDiff ℝ 1 q :=
      (contDiff_one_iff_deriv (𝕜 := ℝ)).mpr ⟨hq_diff, hv_cont⟩
    have hv_c1 : ContDiff ℝ 1 v :=
      ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1)).mp _hq).2.2
    have hh_c1 : ContDiff ℝ 1 (fun s => ((q s, v s) : ℝ × ℝ)) :=
      hq_c1.prodMk hv_c1
    have hp_c1_comp : ContDiff ℝ 1 (fun s => fderiv ℝ Φ (q s, v s) ((0 : ℝ), (1 : ℝ))) :=
      hg_c1.comp hh_c1
    have hp_c1 : ContDiff ℝ 1 p := by
      rwa [show (fun s => fderiv ℝ Φ (q s, v s) ((0 : ℝ), (1 : ℝ))) = p from
        funext (fun s => (hp_eq s).symm)] at hp_c1_comp
    exact hp_c1.continuous_deriv le_rfl
  have hibp : ∫ t in a..b, (p' t * η t + p t * deriv η t) =
      p b * η b - p a * η a := by
    exact intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
      hp_cont.continuousOn hη_cont.continuousOn
      (fun x _ => hp_diff.differentiableAt.hasDerivAt)
      (fun x _ => hη_diff.differentiableAt.hasDerivAt)
      (hp'_cont.intervalIntegrable a b) (hη'_cont.intervalIntegrable a b)
  have hibp_zero : ∫ t in a..b, (p' t * η t + p t * deriv η t) = 0 := by
    rw [hibp, hηa, hηb, mul_zero, mul_zero, sub_self]
  have hf_int : IntervalIntegrable (fun t => deriv (fun x => L.toFun x (v t)) (q t) * η t)
      MeasureTheory.volume a b := by
    have hg1_c1 : ContDiff ℝ 1 (fun x : ℝ × ℝ => fderiv ℝ Φ x ((1 : ℝ), (0 : ℝ))) :=
      (contDiff_succ_iff_fderiv_apply.mp _hL).2.2 ((1 : ℝ), (0 : ℝ))
    have hv_cont : Continuous v :=
      ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1)).mp _hq).2.2.continuous
    have hq_c1 : ContDiff ℝ 1 q :=
      (contDiff_one_iff_deriv (𝕜 := ℝ)).mpr ⟨hq_diff, hv_cont⟩
    have hv_c1 : ContDiff ℝ 1 v :=
      ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1)).mp _hq).2.2
    have hh_c1 : ContDiff ℝ 1 (fun s => ((q s, v s) : ℝ × ℝ)) :=
      hq_c1.prodMk hv_c1
    have hfderiv_cont : Continuous (fun t => fderiv ℝ Φ (q t, v t) ((1 : ℝ), (0 : ℝ))) :=
      (hg1_c1.comp hh_c1).continuous
    have hf_eq : ∀ t, deriv (fun x => L.toFun x (v t)) (q t) =
        fderiv ℝ Φ (q t, v t) ((1 : ℝ), (0 : ℝ)) := by
      intro t
      rw [← fderiv_apply_one_eq_deriv (𝕜 := ℝ)]
      have hleft : HasFDerivAt (fun x' => Φ (x', v t))
          ((fderiv ℝ Φ (q t, v t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) (q t) :=
        HasFDerivAt.comp (q t) hΦ_diff.differentiableAt.hasFDerivAt
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q t) (v t))
      rw [show (fun x' => Φ (x', v t)) = (fun x => L.toFun x (v t)) from rfl] at hleft
      rw [hleft.fderiv]; simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    have hf_cont : Continuous (fun t => deriv (fun x => L.toFun x (v t)) (q t)) :=
      hfderiv_cont.congr (fun t => (hf_eq t).symm)
    exact (hf_cont.mul hη_cont).intervalIntegrable a b
  have hp_η'_int : IntervalIntegrable (fun t => p t * deriv η t)
      MeasureTheory.volume a b :=
    (hp_cont.mul hη'_cont).intervalIntegrable a b
  have hp'_η_int : IntervalIntegrable (fun t => p' t * η t)
      MeasureTheory.volume a b :=
    (hp'_cont.mul hη_cont).intervalIntegrable a b
  rw [intervalIntegral.integral_add hf_int hp_η'_int]
  rw [show (fun t => (deriv (fun x => L.toFun x (v t)) (q t) -
    deriv (fun s => deriv (L.toFun (q s)) (v s)) t) * η t) =
    (fun t => deriv (fun x => L.toFun x (v t)) (q t) * η t - p' t * η t) from by
    ext t; ring]
  rw [intervalIntegral.integral_sub hf_int hp'_η_int]
  linarith [hibp_zero, intervalIntegral.integral_add hp'_η_int hp_η'_int]

/-- Establishes `action_stationary_iff_eulerLagrange` (action stationary iff euler Lagrange) in
Lagrangian Mechanics. -/
theorem action_stationary_iff_eulerLagrange
    (L : AutonomousLagrangian ℝ) (q : ℝ → ℝ)
    (hq : ContDiff ℝ 2 q)
    (hL : ContDiff ℝ 2 (fun p : ℝ × ℝ => L.toFun p.1 p.2)) :
    isEulerLagrange L q ↔ (∀ a b : ℝ, a < b → isActionStationary L a b q) := by
  constructor
  · intro hEL a b hab η hη hηa hηb
    have hfv := first_variation_formula L a b hab q η hq hη hL
    rw [hfv.deriv]
    rw [first_variation_by_parts L a b hab q η hq hη hηa hηb hL]
    have : (fun t => (deriv (fun x => L.toFun x (deriv q t)) (q t) -
        deriv (fun s => deriv (L.toFun (q s)) (deriv q s)) t) * η t) = fun _ => 0 := by
      ext t
      simp [hEL t, sub_self, zero_mul]
    rw [this, intervalIntegral.integral_zero]
  · intro hStat t
    set a := t - 1
    set b := t + 1
    have hab : a < b := by simp [a, b]; linarith
    have ht_mem : t ∈ Set.Icc a b := by
      constructor <;> simp [a, b]
    have hStat_ab := hStat a b hab
    set f : ℝ → ℝ := fun s =>
      deriv (fun x => L.toFun x (deriv q s)) (q s) -
      deriv (fun u => deriv (L.toFun (q u)) (deriv q u)) s with hf_def
    have hint : ∀ η : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n η) →
        η a = 0 → η b = 0 →
        ∫ s in a..b, f s * η s = 0 := by
      intro η hη_smooth hηa hηb
      have hη2 : ContDiff ℝ 2 η := (hη_smooth 2)
      have hfv := first_variation_formula L a b hab q η hq hη2 hL
      have hstat_η := hStat_ab η hη2 hηa hηb
      have hfv_zero : ∫ s in a..b,
          deriv (fun x => L.toFun x (deriv q s)) (q s) * η s +
          deriv (L.toFun (q s)) (deriv q s) * deriv η s = 0 := by
        rw [← hfv.deriv]; exact hstat_η
      rw [← first_variation_by_parts L a b hab q η hq hη2 hηa hηb hL]
      exact hfv_zero
    have hf_cont : ContinuousOn f (Set.Icc a b) := by
      set Φ := Function.uncurry L.toFun
      have hΦ_diff : Differentiable ℝ Φ :=
        hL.differentiable (NeZero.ne 2)
      set v : ℝ → ℝ := deriv q
      have hq_diff : Differentiable ℝ q :=
        hq.differentiable (NeZero.ne 2)
      have hv_cont : Continuous v :=
        ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1)).mp hq).2.2.continuous
      have hg1_c1 :
          ContDiff ℝ 1
            (fun x : ℝ × ℝ => fderiv ℝ Φ x ((1 : ℝ), (0 : ℝ))) :=
        (contDiff_succ_iff_fderiv_apply.mp hL).2.2 ((1 : ℝ), (0 : ℝ))
      have hq_c1 : ContDiff ℝ 1 q :=
        (contDiff_one_iff_deriv (𝕜 := ℝ)).mpr ⟨hq_diff, hv_cont⟩
      have hv_c1 : ContDiff ℝ 1 v :=
        ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1)).mp hq).2.2
      have hh_c1 : ContDiff ℝ 1 (fun s => ((q s, v s) : ℝ × ℝ)) :=
        hq_c1.prodMk hv_c1
      have hterm1_eq : ∀ s, deriv (fun x => L.toFun x (v s)) (q s) =
          fderiv ℝ Φ (q s, v s) ((1 : ℝ), (0 : ℝ)) := by
        intro s
        rw [← fderiv_apply_one_eq_deriv (𝕜 := ℝ)]
        have hleft : HasFDerivAt (fun x' => Φ (x', v s))
            ((fderiv ℝ Φ (q s, v s)).comp
              (ContinuousLinearMap.inl ℝ ℝ ℝ)) (q s) :=
          HasFDerivAt.comp (q s) hΦ_diff.differentiableAt.hasFDerivAt
            (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q s) (v s))
        rw [show (fun x' => Φ (x', v s)) =
          (fun x => L.toFun x (v s)) from rfl] at hleft
        rw [hleft.fderiv]
        simp [ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply]
      have hterm1_cont :
          Continuous (fun s =>
            deriv (fun x => L.toFun x (v s)) (q s)) :=
        ((hg1_c1.comp hh_c1).continuous).congr
          (fun s => (hterm1_eq s).symm)
      have hg2_c1 :
          ContDiff ℝ 1
            (fun x : ℝ × ℝ => fderiv ℝ Φ x ((0 : ℝ), (1 : ℝ))) :=
        (contDiff_succ_iff_fderiv_apply.mp hL).2.2 ((0 : ℝ), (1 : ℝ))
      have hp_eq : ∀ u,
          deriv (L.toFun (q u)) (v u) =
          fderiv ℝ Φ (q u, v u) ((0 : ℝ), (1 : ℝ)) := by
        intro u
        rw [← fderiv_apply_one_eq_deriv (𝕜 := ℝ)]
        have hright : HasFDerivAt (fun y' => Φ (q u, y'))
            ((fderiv ℝ Φ (q u, v u)).comp
              (ContinuousLinearMap.inr ℝ ℝ ℝ)) (v u) :=
          HasFDerivAt.comp (v u) hΦ_diff.differentiableAt.hasFDerivAt
            (hasFDerivAt_prodMk_right (𝕜 := ℝ) (q u) (v u))
        rw [show (fun y' => Φ (q u, y')) = L.toFun (q u) from rfl]
          at hright
        rw [hright.fderiv]
        simp [ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inr_apply]
      have hp_c1_comp : ContDiff ℝ 1
          (fun u => fderiv ℝ Φ (q u, v u) ((0 : ℝ), (1 : ℝ))) :=
        hg2_c1.comp hh_c1
      have hp_c1 : ContDiff ℝ 1
          (fun u => deriv (L.toFun (q u)) (v u)) := by
        rwa [show (fun u =>
          fderiv ℝ Φ (q u, v u) ((0 : ℝ), (1 : ℝ))) =
          (fun u => deriv (L.toFun (q u)) (v u)) from
          funext (fun u => (hp_eq u).symm)] at hp_c1_comp
      have hterm2_cont : Continuous
          (fun s => deriv
            (fun u => deriv (L.toFun (q u)) (v u)) s) :=
        hp_c1.continuous_deriv le_rfl
      exact (hterm1_cont.sub hterm2_cont).continuousOn
    have hf_zero := fundamental_lemma_calculus_of_variations hab hf_cont hint
    have := hf_zero t ht_mem
    linarith

end PhysProof

namespace PhysProof
end PhysProof

end
