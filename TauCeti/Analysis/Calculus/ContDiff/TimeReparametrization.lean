/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth real time maps

A point in the interior of a real time domain has a smooth reparametrization into the domain
that equals the identity near the point. On a closed interval, there is a smooth surjection
from the line with a continuous right inverse on the interval.

`TauCeti.continuousOn_prod_of_comp_time` transfers continuity after reparametrization to a
time set on which the time map has a continuous right inverse. Applied to metric-family
quantities, it gives joint continuity on closed time slabs.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace TauCeti

/-- A nonempty closed interval admits a smooth map from the line onto the interval, with a
continuous choice of preimage. -/
theorem exists_contDiff_surjOn_Icc_of_le {a b : ℝ} (hab : a ≤ b) :
    ∃ f k : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, f t ∈ Icc a b) ∧ Continuous k ∧
      ∀ t ∈ Icc a b, f (k t) = t := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨fun _ ↦ a, fun _ ↦ 0, contDiff_const, by simp, continuous_const,
      fun t ht ↦ (mem_Icc.mp ht).2.antisymm (mem_Icc.mp ht).1 |>.symm⟩
  let f (t : ℝ) := a + (b - a) * ((1 - Real.cos t) / 2)
  let k (t : ℝ) := Real.arccos (1 - 2 * ((t - a) / (b - a)))
  refine ⟨f, k, by dsimp only [f]; fun_prop, ?_, ?_, ?_⟩
  · intro t
    have h0 : 0 ≤ (1 - Real.cos t) / 2 := by linarith [Real.cos_le_one t]
    have h1 : (1 - Real.cos t) / 2 ≤ 1 := by linarith [Real.neg_one_le_cos t]
    refine ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab.le) h0), ?_⟩
    dsimp only [f]
    linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hab.le)]
  · exact Real.continuous_arccos.comp (by fun_prop)
  · intro t ht
    have h0 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le)
    have h1 : (t - a) / (b - a) ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith [ht.2])
    dsimp only [f, k]
    rw [Real.cos_arccos (by linarith) (by linarith)]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring

/-- Continuity after a time reparametrization descends to any time set on which
the reparametrization has a continuous right inverse. -/
theorem continuousOn_prod_of_comp_time {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {s : Set ℝ} {U C : Set X} {f k : ℝ → ℝ} {F : ℝ × X → Y}
    (hk : ContinuousOn k s) (hright : RightInvOn k f s) (hCU : C ⊆ U)
    (hF : ContinuousOn (fun p : ℝ × X ↦ F (f p.1, p.2)) (univ ×ˢ U)) :
    ContinuousOn F (s ×ˢ C) := by
  have hfst : MapsTo Prod.fst (s ×ˢ C) s := fun _ hp ↦ hp.1
  have hj : ContinuousOn (fun p : ℝ × X ↦ (k p.1, p.2)) (s ×ˢ C) :=
    (hk.comp continuousOn_fst hfst).prodMk continuousOn_snd
  refine (hF.comp hj (fun _ hp ↦ ⟨mem_univ _, hCU hp.2⟩)).congr fun p hp ↦ ?_
  exact congrArg (fun t ↦ F (t, p.2)) (hright hp.1).symm

/-- A time in the interior of a set admits a globally smooth time map into the set that
agrees with the identity on a neighborhood of that time. -/
theorem exists_contDiff_timeMap_of_mem_interior {s : Set ℝ} {t : ℝ} (ht : t ∈ interior s) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ q, f q ∈ s) ∧ f =ᶠ[𝓝 t] id := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  have : HasContDiffBump ℝ := hasContDiffBump_of_innerProductSpace ℝ
  obtain ⟨ρ, hρ, hid, hrange, -⟩ := exists_contDiff_eventuallyEq_id_forall_mem_ball
    (E := ℝ) hε
  let f (q : ℝ) := t + ρ (q - t)
  refine ⟨f, contDiff_const.add (hρ.comp (contDiff_id.sub contDiff_const)), ?_, ?_⟩
  · intro q
    apply hball
    simpa only [f, Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, sub_zero]
      using hrange (q - t)
  · have hsub : Tendsto (fun q : ℝ ↦ q - t) (𝓝 t) (𝓝 0) := by
      have hc : Continuous (fun q : ℝ ↦ q - t) := continuous_id.sub continuous_const
      simpa only [ContinuousAt, sub_self] using hc.continuousAt (x := t)
    filter_upwards [hsub.eventually hid] with q hq
    simp [f, hq]

end TauCeti
