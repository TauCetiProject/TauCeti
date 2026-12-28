/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.LoopLimit
public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Sphere.Basic

/-!
# The two halves of a map of the plumbed sphere, away from the neck and along their ends

A map `u` of the plumbed four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ(1)}`, for the plumbing map
`ψ = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L` of the input end `q ≠ ∞` and the neck
length `L`, is cut along the middle circle of the neck into a receiving half
`TauCeti.Floer.plumbedReceivingMap q L u` and an inserted half
`TauCeti.Floer.plumbedInsertedMap q L u`, two maps of the pair of pants. The radial clamps which
define them collapse everything beyond the middle circle onto it and are the identity on the other
side, off an annulus next to the circle. So away from the neck the halves are `u` and `u ∘ ψ`, also
near each point there. This file records these germs, which let integrals of
two-forms over the halves be computed from those of `u` on the parts of the pair of pants away
from the neck.

It also records the limits in `C¹` of the loops of the halves along their ends
(`TauCeti.Floer.HasLoopLimit`). Along the ends which are ends of `u` or `u ∘ ψ`, the loops converge
as those of `u` or `u ∘ ψ` do. Along the neck they are eventually the loop of `u` along the middle
circle, which is therefore their limit, whether or not it lies in a chart.

## Main results

* `TauCeti.Floer.plumbedReceivingMap_eventuallyEq`: near every point of the pair of pants of height
  at most `0` on the end `q`, the receiving half is `u`.
* `TauCeti.Floer.plumbedInsertedMap_eventuallyEq`: near every point of the pair of pants of height
  at most `0` on the output end, the inserted half is `u ∘ ψ`.
* `TauCeti.Floer.hasLoopLimit_plumbedReceivingMap_endChart_self`,
  `TauCeti.Floer.hasLoopLimit_plumbedInsertedMap_endChart_inf`: along the neck the loops of the
  halves converge in `C¹` to the loop of `u` along the middle circle.
* `TauCeti.Floer.hasLoopLimit_plumbedReceivingMap_endChart_of_ne`,
  `TauCeti.Floer.hasLoopLimit_plumbedReceivingMap_endChart_inf`,
  `TauCeti.Floer.hasLoopLimit_plumbedInsertedMap_endChart`: along their other ends the loops of the
  halves converge in `C¹` as those of `u` and `u ∘ ψ` do.
-/

public section

open Filter Topology TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped _root_.Manifold

namespace TauCeti.Floer

variable {X : Type*} {q : Puncture} {L : ℝ} {u : ℝ × ℝ → X}

/-- **Off the end `q` of the receiving pair of pants the receiving half is `u`**, also near every
point there. -/
theorem plumbedReceivingMap_eventuallyEq {z : ℝ × ℝ} (hq : q ≠ inf) (hL : 2 < L)
    (hz : z ∈ thricePuncturedSphereReal) (h : (positiveEndCoord q z).1 ≤ 0) :
    plumbedReceivingMap q L u =ᶠ[𝓝 z] u := by
  have hc := ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at h
  have hO : q.endRadius (L / 2 - 1) < ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ := by
    rw [← q.cylindricalEndLift_endCoord hc, norm_cylindricalEndLift_sub_endCenter]
    exact (q.endRadius_lt_endRadius_iff).2 (by linarith)
  filter_upwards [(isOpen_lt continuous_const (by fun_prop :
    Continuous fun z : ℝ × ℝ ↦ ‖Complex.equivRealProdCLM.symm z - q.endCenter‖)).mem_nhds hO]
    with y hy using plumbedReceivingMap_eq_of_le (le_of_lt hy)

/-- **Off the output end of the inserted pair of pants the inserted half is `u ∘ ψ`**, also near
every point there. -/
theorem plumbedInsertedMap_eventuallyEq {z : ℝ × ℝ} (hq : q ≠ inf) (hL : 2 < L)
    (hz : z ∈ thricePuncturedSphereReal) (h : (positiveEndCoord inf z).1 ≤ 0) :
    plumbedInsertedMap q L u =ᶠ[𝓝 z] u ∘ realChart (q.plumbingMap L) := by
  -- These points lie in the disc `‖w‖ ≤ 2`, which the plumbing map carries well inside the middle
  -- circle of the neck.
  have hw : ‖Complex.equivRealProdCLM.symm z‖ ≤ 2 := by
    simpa using not_lt.1 (mt (lt_fst_positiveEndCoord_inf_iff (r := 0)
      (mem_thricePuncturedSphereReal_iff.1 hz).1).2 h.not_gt)
  have hcont : Continuous fun z : ℝ × ℝ ↦
      ‖q.plumbingMap L (Complex.equivRealProdCLM.symm z) - q.endCenter‖ :=
    continuous_norm.comp (((q.contDiff_plumbingMap L (n := 0)).continuous.comp
      Complex.equivRealProdCLM.symm.continuous).sub continuous_const)
  filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds
    (norm_plumbingMap_sub_endCenter_lt hq hL hw)] with y hy
    using plumbedInsertedMap_eq_of_le (le_of_lt hy)

section LoopLimit

/-! ### The limit loops along the ends of the halves -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {q r : Puncture} {L : ℝ} {u : ℝ × ℝ → M} {g : ℝ → M}

/-- **The receiving half converges in `C¹` along the neck to the neck loop** `t ↦ u (φ_q (L/2, t))`:
beyond the middle circle its loops are the neck loop. This is the `C¹` form of
`TauCeti.Floer.tendsto_plumbedReceivingMap_endChart_self`. -/
theorem hasLoopLimit_plumbedReceivingMap_endChart_self
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) (hq : q ≠ inf) (hL : 0 < L) :
    HasLoopLimit I (plumbedReceivingMap q L u ∘ endChart q) fun t ↦ u (endChart q (L / 2, t)) :=
  .of_forall_lt (a := L / 2) (contMDiff_plumbedNeckLoop hu hq hL)
    (fun t ↦ by simp only [endChart_add_one])
    fun _ t hs ↦ plumbedReceivingMap_endChart_of_le hs.le t

/-- **The receiving half on another input end.** If the loops of `u` along the input end `r ≠ q`
converge in `C¹`, so do those of the receiving half, to the same loop. This is the `C¹` form of
`TauCeti.Floer.tendsto_plumbedReceivingMap_endChart_of_ne`. -/
theorem hasLoopLimit_plumbedReceivingMap_endChart_of_ne (hq : q ≠ inf) (hL : 2 < L)
    (hr : r ≠ inf) (hrq : r ≠ q) (hg : HasLoopLimit I (u ∘ endChart r) g) :
    HasLoopLimit I (plumbedReceivingMap q L u ∘ endChart r) g :=
  hg.congr (a := 0) fun _ _ hs ↦ plumbedReceivingMap_endChart_of_ne hq hL hr hrq (le_of_lt hs)

/-- **The receiving half on the output end.** If the loops of `u` along the output end converge in
`C¹`, so do those of the receiving half, to the same loop. This is the `C¹` form of
`TauCeti.Floer.tendsto_plumbedReceivingMap_endChart_inf`. -/
theorem hasLoopLimit_plumbedReceivingMap_endChart_inf
    (hg : HasLoopLimit I (fun z ↦ u (endChart inf (-z.1, z.2))) g) :
    HasLoopLimit I (fun z ↦ plumbedReceivingMap q L u (endChart inf (-z.1, z.2))) g :=
  hg.congr (a := -min 0 (L / 2 - 1)) fun _ _ hs ↦ plumbedReceivingMap_endChart_inf (neg_lt.1 hs).le

/-- **The inserted half on an input end.** If the loops of `u ∘ ψ` along the input end `r` of the
inserted pair of pants converge in `C¹`, so do those of the inserted half, to the same loop. This is
the `C¹` form of `TauCeti.Floer.tendsto_plumbedInsertedMap_endChart`. -/
theorem hasLoopLimit_plumbedInsertedMap_endChart (hq : q ≠ inf) (hL : 2 < L) (hr : r ≠ inf)
    (hg : HasLoopLimit I (u ∘ realChart (q.plumbingMap L) ∘ endChart r) g) :
    HasLoopLimit I (plumbedInsertedMap q L u ∘ endChart r) g :=
  hg.congr (a := 0) fun _ _ hs ↦ plumbedInsertedMap_endChart_of_nonneg hq hL hr (le_of_lt hs)

/-- **The inserted half converges in `C¹` along its output end to the neck loop**
`t ↦ u (φ_q (L/2, t))`: beyond the middle circle its loops are the neck loop. This is the `C¹` form
of `TauCeti.Floer.tendsto_plumbedInsertedMap_endChart_inf`. -/
theorem hasLoopLimit_plumbedInsertedMap_endChart_inf
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) (hq : q ≠ inf) (hL : 0 < L) :
    HasLoopLimit I (fun z ↦ plumbedInsertedMap q L u (endChart inf (-z.1, z.2)))
      fun t ↦ u (endChart q (L / 2, t)) :=
  .of_forall_lt (a := L / 2) (contMDiff_plumbedNeckLoop hu hq hL)
    (fun t ↦ by simp only [endChart_add_one])
    fun _ t hs ↦ plumbedInsertedMap_endChart_of_le (by linarith) t

end LoopLimit

end TauCeti.Floer
