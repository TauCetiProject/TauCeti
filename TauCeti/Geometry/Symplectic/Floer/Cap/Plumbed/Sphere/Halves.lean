/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Sphere.Basic

/-!
# The two halves of a map of the plumbed sphere away from the neck

A map `u` of the plumbed four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ(1)}`, for the plumbing map
`ψ = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L` of the input end `q ≠ ∞` and the neck
length `L`, is cut along the middle circle of the neck into a receiving half
`TauCeti.Floer.plumbedReceivingMap q L u` and an inserted half
`TauCeti.Floer.plumbedInsertedMap q L u`, two maps of the pair of pants. The radial clamps which
define them move only points near the middle circle, so away from the neck the halves are `u` and
`u ∘ ψ`, also near each point there. This file records these germs, which let integrals of
two-forms over the halves be computed from those of `u` on the parts of the pair of pants away
from the neck.

## Main results

* `TauCeti.Floer.plumbedReceivingMap_eventuallyEq`: near every point of the pair of pants of height
  at most `0` on the end `q`, the receiving half is `u`.
* `TauCeti.Floer.plumbedInsertedMap_eventuallyEq`: near every point of the pair of pants of height
  at most `0` on the output end, the inserted half is `u ∘ ψ`.
-/

public section

open Filter Topology TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)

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
  have hc := ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) inf
  rw [fst_positiveEndCoord, endSign_inf, neg_one_mul] at h
  -- These points lie in the disc `‖w‖ ≤ 2`, which the plumbing map carries well inside the middle
  -- circle of the neck.
  have hw : ‖Complex.equivRealProdCLM.symm z‖ ≤ 2 := by
    have := (inf.endRadius_le_endRadius_iff (x := (inf.endCoord _).re) (y := 0)).2 (by linarith)
    rw [← inf.cylindricalEndLift_endCoord hc, ← sub_zero (inf.cylindricalEndLift _),
      ← endCenter_inf, norm_cylindricalEndLift_sub_endCenter]
    simpa [endRadius_def] using this
  have hcont : Continuous fun z : ℝ × ℝ ↦
      ‖q.plumbingMap L (Complex.equivRealProdCLM.symm z) - q.endCenter‖ :=
    continuous_norm.comp (((q.contDiff_plumbingMap L (n := 0)).continuous.comp
      Complex.equivRealProdCLM.symm.continuous).sub continuous_const)
  filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds
    (norm_plumbingMap_sub_endCenter_lt hq hL hw)] with y hy
    using plumbedInsertedMap_eq_of_le (le_of_lt hy)

end TauCeti.Floer
