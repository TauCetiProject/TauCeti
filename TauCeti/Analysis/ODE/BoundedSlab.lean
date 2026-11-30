/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.ODE.Nonautonomous
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Bounded velocity fields on closed time slabs

A bounded locally Lipschitz field on a closed time slab admits a solution on the whole
slab through any prescribed state at any time. Clamping time and retracting space onto a
closed ball gives a uniformly Lipschitz spatial field. Its global solution cannot travel
farther than the speed bound times the slab length, so it solves the original equation.
-/

public section

open Set Metric
open scoped NNReal

namespace LocallyLipschitzOn

/-- A bounded, locally Lipschitz field on a closed time slab has a material curve on
the entire slab through any state at any prescribed time of the slab. -/
theorem exists_hasDerivWithinAt_Icc_of_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {v : ℝ × E → E} {a b t₀ : ℝ}
    (hv : LocallyLipschitzOn (Icc a b ×ˢ (univ : Set E)) v) (ht₀ : t₀ ∈ Icc a b) (M : ℝ≥0)
    (hM : ∀ t ∈ Icc a b, ∀ x, ‖v (t, x)‖ ≤ M) (x₀ : E) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt x (v (t, x t)) (Icc a b) t := by
  have hab := ht₀.1.trans ht₀.2
  let R := ‖x₀‖ + (M : ℝ) * (b - a)
  have hR : 0 ≤ R := add_nonneg (norm_nonneg _) (mul_nonneg M.coe_nonneg (sub_nonneg.mpr hab))
  let K := Icc a b ×ˢ closedBall (0 : E) R
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKsub : K ⊆ Icc a b ×ˢ univ := prod_mono_right (subset_univ _)
  obtain ⟨L, hL⟩ := (hv.mono hKsub).exists_lipschitzOnWith_of_compact hKc
  let cl (t : ℝ) := min (max t a) b
  have hcl (t : ℝ) : cl t ∈ Icc a b :=
    ⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩
  let w (t : ℝ) (x : E) := v (cl t, TauCeti.radialRetraction R x)
  have hwc (x : E) : Continuous (fun t ↦ w t x) := by
    have hcont : Continuous cl := (continuous_id.max continuous_const).min continuous_const
    exact hv.continuousOn.comp_continuous (hcont.prodMk continuous_const)
      (fun t ↦ ⟨hcl t, mem_univ _⟩)
  have hwL (t : ℝ) : LipschitzWith (L * 2) (w t) := by
    have hmap : MapsTo (fun x : E ↦ (cl t, TauCeti.radialRetraction R x)) univ K := fun x _ ↦
      ⟨hcl t, TauCeti.radialRetraction_mem_closedBall hR x⟩
    have hs : LipschitzWith 2 (fun x : E ↦ (cl t, TauCeti.radialRetraction R x)) := by
      simpa only [max_eq_right (show (0 : ℝ≥0) ≤ 2 by positivity)] using
        (LipschitzWith.const (cl t)).prodMk (TauCeti.lipschitzWith_radialRetraction (E := E) hR)
    exact lipschitzOnWith_univ.mp (hL.comp hs.lipschitzOnWith hmap)
  let x := ODE.nonautonomousSolution w hwc hwL t₀ x₀
  have hx₀ : x t₀ = x₀ := ODE.nonautonomousSolution_self w hwc hwL t₀ x₀
  have hx (t : ℝ) : HasDerivAt x (w t (x t)) t :=
    ODE.hasDerivAt_nonautonomousSolution w hwc hwL t₀ x₀ t
  have hLip : LipschitzWith M x := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hx t).differentiableAt)
    intro t
    rw [(hx t).deriv, ← NNReal.coe_le_coe]
    exact hM _ (hcl t) _
  refine ⟨x, hx₀, fun t ht ↦ ?_⟩
  have hΔ : dist t t₀ ≤ b - a := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
  have hball : ‖x t‖ ≤ R := calc
    ‖x t‖ ≤ ‖x₀‖ + dist (x t) x₀ := by
      rw [dist_eq_norm]
      simpa [add_comm] using (norm_add_le (x t - x₀) x₀)
    _ ≤ R := by
      have hd' : dist (x t) x₀ ≤ (M : ℝ) * (b - a) := by
        rw [← hx₀]
        exact (hLip.dist_le_mul t t₀).trans (mul_le_mul_of_nonneg_left hΔ M.coe_nonneg)
      exact add_le_add_right hd' _
  have hct : cl t = t := by simp [cl, max_eq_left ht.1, min_eq_left ht.2]
  have he : w t (x t) = v (t, x t) := by
    simp [w, hct, TauCeti.radialRetraction_of_norm_le hball]
  exact (he ▸ hx t).hasDerivWithinAt

end LocallyLipschitzOn
