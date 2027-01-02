/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Deriv.PositivePart
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Topology.Instances.AddCircle.Coe

/-!
# Comparison for periodic parabolic equations

A spatially periodic supersolution dominates a positive spatially constant
subsolution that it dominates initially, using only a lower reaction bound.
Periodicity replaces lateral boundary conditions. In the weighted diffusion equation
this gives an exponential lower bound from a positive initial bound.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Corollary 19.13.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions),
  [`MaximumPrinciple.lean`](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/CurveShortening/Ramp/Analysis/Periodic/MaximumPrinciple.lean).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Set
open scoped Topology

namespace TauCeti

private theorem reaction_mul_le_of_isLocalMin {u : ℝ → ℝ → ℝ}
    {s r A B C : ℝ} (hmin : IsLocalMin (u s) r) (hc : ContinuousAt (u s) r) (hA : 0 ≤ A)
    (hpde : A * deriv (deriv (u s)) r + B * deriv (u s) r + C * u s r ≤
      deriv (fun w ↦ u w r) s) : C * u s r ≤ deriv (fun w ↦ u w r) s := by
  rw [hmin.deriv_eq_zero, mul_zero, add_zero] at hpde
  exact (le_add_of_nonneg_left (mul_nonneg hA
    (deriv_deriv_nonneg_of_isLocalMin hc hmin))).trans hpde

-- Flat below half the barrier, where the reaction need not have the right sign.
private noncomputable def periodicBarrierDefect (y : ℝ) : ℝ := 1 / 4 - max (y - 1 / 2) 0 ^ 2

private theorem periodicBarrierDefect_nonpos_iff {y : ℝ} :
    periodicBarrierDefect y ≤ 0 ↔ 1 ≤ y := by
  constructor
  · intro h
    by_contra! hy
    have hcut : max (y - 1 / 2) 0 < 1 / 2 :=
      max_lt (by linarith only [hy]) (by norm_num)
    have hsquares := (sq_lt_sq₀ (le_max_right _ _) (by norm_num : 0 ≤ (1 : ℝ) / 2)).mpr hcut
    dsimp only [periodicBarrierDefect] at h
    linarith only [hsquares, h]
  · intro hy
    have hcut : 1 / 2 ≤ max (y - 1 / 2) 0 := by
      linarith only [hy, le_max_left (y - 1 / 2) 0]
    have hsquares := (sq_le_sq₀ (by norm_num : 0 ≤ (1 : ℝ) / 2) (le_max_right _ _)).mpr hcut
    dsimp only [periodicBarrierDefect]
    linarith only [hsquares]

private theorem le_of_periodicBarrierDefect_le {y w : ℝ} (hy : 0 < y - 1 / 2)
    (h : periodicBarrierDefect w ≤ periodicBarrierDefect y) : y ≤ w := by
  by_contra! hlt
  have hcut : max (w - 1 / 2) 0 < y - 1 / 2 := max_lt (sub_lt_sub_right hlt _) hy
  have hsquares := (sq_lt_sq₀ (le_max_right _ _) hy.le).mpr hcut
  dsimp only [periodicBarrierDefect] at h
  rw [max_eq_left hy.le] at h
  linarith only [h, hsquares]

private theorem hasDerivAt_periodicBarrierDefect_div {f φ : ℝ → ℝ} {f' φ' s : ℝ}
    (hf : HasDerivAt f f' s) (hφ : HasDerivAt φ φ' s) (hφ0 : φ s ≠ 0) :
    HasDerivAt (fun w ↦ periodicBarrierDefect (f w / φ w))
      (-(2 * max (f s / φ s - 1 / 2) 0 * ((f' * φ s - f s * φ') / φ s ^ 2))) s := by
  have hd := ((hf.fun_div hφ hφ0).sub_const (1 / 2)).max_zero_pow (n := 2) (by decide)
  simpa only [periodicBarrierDefect, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    using hd.const_sub (1 / 4 : ℝ)

private theorem barrierDerivative_nonpos {y φ y' φ' C k : ℝ} (hφ : 0 < φ)
    (hcut : 0 < y / φ - 1 / 2) (hC : k ≤ C) (htime : C * y ≤ y') (hsub : φ' ≤ k * φ) :
    -(2 * max (y / φ - 1 / 2) 0 * ((y' * φ - y * φ') / φ ^ 2)) ≤ 0 := by
  have hratio : 0 < y / φ := by linarith only [hcut]
  have hy : 0 ≤ y := (by simpa only [zero_mul] using (lt_div_iff₀ hφ).mp hratio : 0 < y).le
  have hnum : 0 ≤ y' * φ - y * φ' := by
    rw [sub_nonneg]
    calc
      _ ≤ y * (k * φ) := mul_le_mul_of_nonneg_left hsub hy
      _ = k * y * φ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hC hy).trans htime) hφ.le
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ))
    (le_max_right _ _)) (div_nonneg hnum (sq_nonneg _)))

/-- Comparison with a spatially constant subsolution for a periodic scalar parabolic
inequality. The reaction is bounded below by `k`, and the subsolution is strictly positive. -/
theorem le_of_periodic_of_mul_deriv_deriv_add_mul_deriv_add_mul_le_deriv_of_le_initial
    {u A B C : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {p a b k : ℝ} (hp : 0 < p)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hperiodic : ∀ t ∈ Icc a b, Function.Periodic (u t) p)
    (hφ : ContinuousOn φ (Icc a b))
    (hut : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hφt : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t)
    (hA : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ A t x)
    (hC : ∀ t ∈ Ioo a b, ∀ x, k ≤ C t x)
    (hpde : ∀ t ∈ Ioo a b, ∀ x,
      A t x * deriv (deriv (u t)) x + B t x * deriv (u t) x + C t x * u t x ≤
        deriv (fun s ↦ u s x) t)
    (hφpos : ∀ t ∈ Icc a b, 0 < φ t)
    (hsub : ∀ t ∈ Ioo a b, deriv φ t ≤ k * φ t)
    (hinit : ∀ x, φ a ≤ u a x) :
    ∀ t ∈ Icc a b, ∀ x, φ t ≤ u t x := by
  let : Fact (0 < p) := ⟨hp⟩
  -- Descend the spatial variable, then test local extrema on the compact circle.
  obtain ⟨v, hvc, hv⟩ := AddCircle.exists_continuousOn_periodic_lift hu hperiodic
  let q : ℝ → AddCircle p := QuotientAddGroup.mk
  have hq : IsOpenQuotientMap q := QuotientAddGroup.isOpenQuotientMap_mk
  let z (t : ℝ) (x : AddCircle p) := periodicBarrierDefect (v t x / φ t)
  have hzφ : ContinuousOn (fun x : ℝ × AddCircle p ↦ φ x.1) (Icc a b ×ˢ univ) :=
    hφ.comp continuousOn_fst fun _ hx ↦ hx.1
  have hdc : Continuous periodicBarrierDefect := by unfold periodicBarrierDefect; fun_prop
  have hz : ContinuousOn (Function.uncurry z) (Icc a b ×ˢ univ) :=
    hdc.comp_continuousOn (hvc.div hzφ fun y hy ↦ (hφpos y.1 hy.1).ne')
  have hzq (s : ℝ) (hs : s ∈ Icc a b) (r : ℝ) :
      z s (q r) = periodicBarrierDefect (u s r / φ s) := by
    dsimp only [z]
    rw [hv s hs r]
  have hdz (s : ℝ) (hs : s ∈ Ioo a b) (r : ℝ) : HasDerivAt (fun w ↦ z w (q r))
      (-(2 * max (u s r / φ s - 1 / 2) 0 *
        ((deriv (fun w ↦ u w r) s * φ s - u s r * deriv φ s) / φ s ^ 2))) s := by
    refine (hasDerivAt_periodicBarrierDefect_div (hut s hs r).hasDerivAt (hφt s hs).hasDerivAt
      (hφpos s (Ioo_subset_Icc_self hs)).ne').congr_of_eventuallyEq ?_
    have hnear : ∀ᶠ w in 𝓝 s, w ∈ Ioo a b := Ioo_mem_nhds hs.1 hs.2
    filter_upwards [hnear] with w hw
    exact hzq w (Ioo_subset_Icc_self hw) r
  have h : ∀ t ∈ Icc a b, ∀ x : AddCircle p, z t x ≤ 0 := by
    intro t ht x
    refine isCompact_univ.nonpos_of_hasDerivWithinAt_lower_contact_le_mul (L := 0) hz ?_
      (fun _ _ _ hy ↦ by simp at hy) ?_ t ht x (mem_univ x)
    · intro y _
      obtain ⟨r, rfl⟩ := hq.surjective y
      rw [hzq a ⟨le_rfl, ht.1.trans ht.2⟩ r]
      apply periodicBarrierDefect_nonpos_iff.mpr
      exact (le_div_iff₀ (hφpos a ⟨le_rfl, ht.1.trans ht.2⟩)).mpr
        (by simpa only [one_mul] using hinit r)
    · intro s hs y _ hy _
      obtain ⟨r, rfl⟩ := hq.surjective y
      have hsφ := hφpos s (Ioo_subset_Icc_self hs)
      refine ⟨_, _, rfl, Filter.Eventually.of_forall (fun _ ↦ le_rfl),
        (hdz s hs r).hasDerivWithinAt, ?_⟩
      rw [zero_mul]
      by_cases hcut : 0 < u s r / φ s - 1 / 2
      swap
      · rw [max_eq_right (le_of_not_gt hcut), mul_zero, zero_mul, neg_zero]
      have hmax := hy.comp_continuous hq.continuous.continuousAt
      have hmin : IsLocalMin (u s) r := by
        filter_upwards [hmax] with w hw
        rw [Function.comp_apply, Function.comp_apply, hzq s (Ioo_subset_Icc_self hs) w,
          hzq s (Ioo_subset_Icc_self hs) r] at hw
        exact (div_le_div_iff_of_pos_right hsφ).mp (le_of_periodicBarrierDefect_le hcut hw)
      have hslice : ContinuousAt (u s) r := by
        apply Continuous.continuousAt
        rw [← continuousOn_univ]
        exact hu.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ _ ↦ ⟨Ioo_subset_Icc_self hs, mem_univ _⟩)
      exact barrierDerivative_nonpos hsφ hcut (hC s hs r)
        (reaction_mul_le_of_isLocalMin hmin hslice (hA s hs r) (hpde s hs r)) (hsub s hs)
  intro t ht x
  have hnonpos := h t ht (q x)
  rw [hzq t ht x] at hnonpos
  simpa only [one_mul] using (le_div_iff₀ (hφpos t ht)).mp
    (periodicBarrierDefect_nonpos_iff.mp hnonpos)

/-- A periodic solution of a weighted diffusion equation with reaction bounded below by `k`
and positive initial lower bound `m` stays above `m * exp (k * (t - a))`. -/
theorem mul_exp_le_of_periodic_of_hasDerivAt_of_le_initial
    {u w C : ℝ → ℝ → ℝ} {p a b k m : ℝ} (hp : 0 < p) (hm : 0 < m)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hperiodic : ∀ t ∈ Icc a b, Function.Periodic (u t) p)
    (hw : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (w t) x)
    (hux : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (deriv (u t)) x)
    (hC : ∀ t ∈ Ioo a b, ∀ x, k ≤ C t x)
    (hstep : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s ↦ u s x)
      (w t x * deriv (fun y ↦ w t y * deriv (u t) y) x + C t x * u t x) t)
    (hinit : ∀ x, m ≤ u a x) :
    ∀ t ∈ Icc a b, ∀ x, m * Real.exp (k * (t - a)) ≤ u t x := by
  let φ (t : ℝ) := m * Real.exp (k * (t - a))
  have hφ (t : ℝ) : HasDerivAt φ (k * φ t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ k * (s - a)) k t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).sub_const a).const_mul k
    exact (hlin.exp.const_mul m).congr_deriv (by dsimp only [φ]; ring)
  refine le_of_periodic_of_mul_deriv_deriv_add_mul_deriv_add_mul_le_deriv_of_le_initial
    (A := fun t x ↦ w t x ^ 2)
    (B := fun t x ↦ w t x * deriv (w t) x) (φ := φ) hp hu hperiodic
    (show Continuous φ by unfold φ; fun_prop).continuousOn
    (fun t ht x ↦ (hstep t ht x).differentiableAt)
    (fun t _ ↦ (hφ t).differentiableAt) (fun t _ x ↦ sq_nonneg (w t x)) hC ?_
    (fun _ _ ↦ mul_pos hm (Real.exp_pos _)) ?_ ?_
  · intro t ht x
    rw [(hstep t ht x).deriv, ((hw t ht x).hasDerivAt.fun_mul (hux t ht x).hasDerivAt).deriv]
    apply le_of_eq
    ring
  · intro t _
    exact (hφ t).deriv.le
  · simpa [φ] using hinit

end TauCeti
