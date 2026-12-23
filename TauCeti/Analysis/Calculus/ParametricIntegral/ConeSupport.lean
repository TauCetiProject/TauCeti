/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport

/-!
# Parametric integrals with support in a forward cone

Let `w : ℝ → E → F` vanish outside the forward cone `{‖x‖ ≤ R + t}` for all `t ≥ 0`. Then its
time derivative vanishes outside the same cone, its spatial integral is continuous on `[0, T]`
when `w` is jointly continuous on `[0, T] × E`, and when `w` is jointly `C¹` on `U × E` for a
neighbourhood `U` of a positive time `t₀` the integral has derivative at `t₀` equal to the
integral of its time derivative.

## Main statements

* `TauCeti.deriv_eq_zero_of_cone_support`: the time derivative vanishes outside the forward cone.
* `TauCeti.hasDerivAt_integral_of_cone_support`: differentiation under the integral sign at a
  positive time `t₀` for a function jointly `C¹` on `U × E` (`U ∈ 𝓝 t₀`) supported in a forward
  cone.
* `TauCeti.continuousOn_integral_of_cone_support`: continuity of the spatial integral on `[0, T]`
  for a function jointly continuous on `[0, T] × E` supported in a forward cone.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff

/-- If `w` vanishes outside the forward cone `{‖x‖ ≤ R + t}` for `t ≥ 0`, so does its time
derivative. -/
theorem deriv_eq_zero_of_cone_support {E F : Type*} [Norm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : ℝ → E → F} {R : ℝ}
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → w t x = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : R + t < ‖x‖) :
    deriv (fun s ↦ w s x) t = 0 :=
  ((hasDerivWithinAt_const t (Ici t) (0 : F)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ico_mem_nhdsGE (by linarith : t < ‖x‖ - R)) fun s hs' ↦
      hs s (ht.trans hs'.1) x (by linarith [hs'.2])) (hs t ht x hx)).deriv_eq_zero
    (uniqueDiffOn_Ici t t self_mem_Ici)

/-- The spatial integral of a function supported in a forward cone `{‖x‖ ≤ R + t}` (`t ≥ 0`) that
is jointly `C¹` on `U ×ˢ univ` for a neighbourhood `U` of a positive time `t₀` has derivative equal
to the integral of its time derivative at `t₀`. -/
theorem hasDerivAt_integral_of_cone_support {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ → E → F} {U : Set ℝ} {R t₀ : ℝ} (ht₀ : 0 < t₀) (hU : U ∈ 𝓝 t₀)
    (hw : ContDiffOn ℝ 1 (uncurry w) (U ×ˢ univ))
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → w t x = 0) :
    HasDerivAt (fun t ↦ ∫ x, w t x ∂μ) (∫ x, deriv (fun s ↦ w s x) t₀ ∂μ) t₀ := by
  let V : Set ℝ := interior U ∩ Ioo 0 (t₀ + 1)
  have hVopen : IsOpen V := isOpen_interior.inter isOpen_Ioo
  have hV : V ∈ 𝓝 t₀ := hVopen.mem_nhds ⟨mem_interior_iff_mem_nhds.2 hU, ht₀, by linarith⟩
  have hw_at (t : ℝ) (ht : t ∈ V) (x : E) : ContDiffAt ℝ 1 (uncurry w) (t, x) :=
    hw.contDiffAt (Filter.mem_of_superset ((hVopen.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
      (prod_mono (inter_subset_left.trans interior_subset) Subset.rfl))
  have hsupp : ∀ t ∈ V, ∀ x ∉ closedBall (0 : E) (R + (t₀ + 1)), w t x = 0 :=
    fun t ht x hx ↦ hs t ht.2.1.le x ((by linarith [ht.2.2] : R + t < R + (t₀ + 1)).trans
      (not_le.1 (mt mem_closedBall_zero_iff.2 hx)))
  have hderiv_cont : ContinuousOn (uncurry fun t x ↦ deriv (fun s ↦ w s x) t) (V ×ˢ univ) :=
    fun p hp ↦ ((hw_at p.1 hp.1 p.2).contDiffAt_deriv_fst (m := 0) (by simp))
      |>.continuousAt.continuousWithinAt
  exact hasDerivAt_integral_of_compact_support hV (isCompact_closedBall _ _)
    (fun t ht ↦ continuous_iff_continuousAt.2 fun x ↦ (hw_at t ht x).uncurry_left.continuousAt)
    hderiv_cont
    (fun t ht x ↦ (ContDiffAt.comp (g := uncurry w) (f := fun s : ℝ ↦ (s, x)) t
      (hw_at t ht x) (contDiff_prodMk_left x).contDiffAt
      |>.differentiableAt one_ne_zero).hasDerivAt)
    hsupp

/-- The spatial integral of a function supported in a forward cone `{‖x‖ ≤ R + t}` (`t ≥ 0`) that
is jointly continuous on `[0, T] ×ˢ univ` is continuous on `[0, T]`. -/
theorem continuousOn_integral_of_cone_support {E F : Type*}
    [SeminormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ → E → F} {R T : ℝ} (hw : ContinuousOn (uncurry w) (Icc 0 T ×ˢ univ))
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → w t x = 0) :
    ContinuousOn (fun t ↦ ∫ x, w t x ∂μ) (Icc 0 T) :=
  continuousOn_integral_of_compact_support (isCompact_closedBall (0 : E) (R + T))
    hw fun t x ht hx ↦ hs t ht.1 x
      ((by linarith [ht.2] : R + t ≤ R + T).trans_lt
        (not_le.1 (mt mem_closedBall_zero_iff.2 hx)))

end TauCeti
