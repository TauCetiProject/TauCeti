/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ExitTime
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Exit times from a band of a function decreasing along a flow

Let `ϕ` be a flow of `ℝ` on a topological space `α` and `g : α → ℝ` a continuous function which
is antitone along every orbit, such as a Morse function along the flow of an adapted
pseudo-gradient. For `a ≤ b` the **band** `g⁻¹[a, b]` is closed, and its trajectories can only
leave it downwards, through the lower level `g⁻¹(a)`: an orbit starting in the band stays below
`b`. Suppose that the orbits through the lower level strictly decrease below it, as the orbits of
a pseudo-gradient through a regular level do. This file describes the exit times
`Flow.exitTime ϕ (g ⁻¹' Icc a b)` from the band.

* **Exits are through the lower level.** A point of the band leaves it at once exactly when it lies
  on the lower level (`Flow.exitTime_preimage_Icc_eq_zero_iff`). The exit time is the time at
  which the orbit reaches the lower level (`Flow.exitTime_preimage_Icc_eq_ofReal_iff`), so at a
  finite exit time the orbit lies on `g⁻¹(a)` (`Flow.apply_exitTime_preimage_Icc`). The exit time
  is infinite exactly when the orbit stays above `a` forever
  (`Flow.exitTime_preimage_Icc_eq_top_iff`).
* **Continuity.** The exit time is continuous on the band as a map to `[0, ∞]`
  (`Flow.continuousOn_exitTime_preimage_Icc`). At a time before its exit, the orbit of a point of
  the band is strictly above the lower level, so the orbits of the nearby points of the band are
  too, and they are still in the band. Nothing is assumed at the upper level `g⁻¹(b)`, which may
  contain rest points. If the orbits through it also strictly decrease, the orbit of a point of the
  band lies in the open band `g⁻¹(a, b)` at every positive time before its exit
  (`Flow.apply_mem_preimage_Ioo_of_lt_exitTime`).
* **The stopped flow.** Hence the flow stopped at the exit from the band
  (`Flow.stopAtExitMap`) is a continuous self-map of the band, homotopic to the identity relative
  to the lower level (`Flow.homotopicRel_stopAtExitMap_preimage_Icc`), which carries every point
  leaving the band by time `t` to the lower level (`Flow.mapsTo_stopAtExit_preimage_Icc`).

These are the stopped forward trajectories of the relative Morse theory of a cobordism
`(W; W₀, W₁)` cut out by `f⁻¹[0, 1]`: the negative pseudo-gradient flow enters through `W₁`, and
instead of assuming that the flow preserves `W`, each trajectory is stopped at its first exit
through `W₀`. The Morse-theoretic specialization is
`TauCeti.Geometry.Manifold.Morse.PseudoGradient.ExitTime`.

## Main results

* `Flow.exitTime_preimage_Icc_eq_zero_iff`: the points of exit time zero are those of the lower
  level.
* `Flow.exitTime_preimage_Icc_eq_ofReal_iff`, `Flow.apply_exitTime_preimage_Icc`: the exit time
  is the time of arrival at the lower level.
* `Flow.exitTime_preimage_Icc_eq_top_iff`: the orbits that never exit are those staying above the
  lower level.
* `Flow.continuousOn_exitTime_preimage_Icc`: the exit time is continuous on the band.
* `Flow.homotopicRel_stopAtExitMap_preimage_Icc`, `Flow.mapsTo_stopAtExit_preimage_Icc`: the flow
  stopped at the exit is homotopic to the identity of the band relative to the lower level, and at
  time `t` it sends the points that exit by time `t` to the lower level.

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §3
  (the flow of a gradient-like vector field on a cobordism).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Flow

variable {α : Type*} [TopologicalSpace α] {ϕ : Flow ℝ α} {g : α → ℝ} {a b : ℝ} {x : α}

/-- If `g` is antitone along the orbit of `x`, it is at most `g x` along the orbit at every time
`s ≥ 0`. -/
theorem apply_le_of_nonneg (hanti : Antitone fun t ↦ g (ϕ t x)) {s : ℝ} (hs : 0 ≤ s) :
    g (ϕ s x) ≤ g x :=
  (hanti hs).trans_eq (by simp only [map_zero_apply])

/-- An orbit starting in the band `g⁻¹[a, b]`, along which `g` is antitone, lies in the band
during `[0, t]` as long as it is at least `a` at time `t`. -/
theorem apply_mem_preimage_Icc (hanti : Antitone fun t ↦ g (ϕ t x))
    (hx : x ∈ g ⁻¹' Icc a b) {s t : ℝ} (hs : s ∈ Icc 0 t) (ht : a ≤ g (ϕ t x)) :
    ϕ s x ∈ g ⁻¹' Icc a b :=
  ⟨ht.trans (hanti hs.2), (apply_le_of_nonneg hanti hs.1).trans hx.2⟩

/-- An orbit strictly above `a` at time `0` is strictly above `a` at some positive time. -/
theorem exists_pos_lt_apply (hg : Continuous g) (h : a < g x) : ∃ δ > 0, a < g (ϕ δ x) := by
  have hc : Continuous fun t ↦ g (ϕ t x) := hg.comp (ϕ.continuous_eval_const x)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), a < g (ϕ t x) :=
    nhdsWithin_le_nhds <| (hc.tendsto 0).eventually (lt_mem_nhds (by rwa [map_zero_apply]))
  obtain ⟨δ, hδ, hδ'⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ', hδ⟩

/-- **The orbits that never exit.** A point of the band `g⁻¹[a, b]` along whose orbit `g` is
antitone never leaves the band exactly when its orbit stays above `a` forever. -/
theorem exitTime_preimage_Icc_eq_top_iff (hanti : Antitone fun t ↦ g (ϕ t x))
    (hx : x ∈ g ⁻¹' Icc a b) :
    ϕ.exitTime (g ⁻¹' Icc a b) x = ∞ ↔ ∀ t, 0 ≤ t → a ≤ g (ϕ t x) := by
  rw [exitTime_eq_top_iff]
  exact ⟨fun h t ht ↦ (h t ht).1,
    fun h t ht ↦ apply_mem_preimage_Icc hanti hx ⟨ht, le_rfl⟩ (h t ht)⟩

/-- **No arrival at the lower level before the exit.** If the orbits through the level `g⁻¹(a)`
strictly decrease below it, the orbit of a point is not on `g⁻¹(a)` at a time `s ≥ 0` before its
exit time from the band `g⁻¹[a, b]`: it would be below `a`, outside the band, right after `s`. -/
theorem apply_ne_of_ofReal_lt_exitTime (ha : ∀ y, g y = a → ∀ t, 0 < t → g (ϕ t y) < a)
    {s : ℝ} (hs : 0 ≤ s) (hlt : ENNReal.ofReal s < ϕ.exitTime (g ⁻¹' Icc a b) x) :
    g (ϕ s x) ≠ a := fun h ↦ by
  obtain ⟨r, -, hsr, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
  have hsr' : s < r := (ENNReal.ofReal_lt_ofReal_iff'.1 hsr).1
  have hmem := apply_mem_of_lt_exitTime (hs.trans hsr'.le) hr
  have := ha _ h (r - s) (sub_pos.2 hsr')
  rw [← map_add, sub_add_cancel] at this
  exact this.not_ge hmem.1

section LowerLevel

variable (hg : Continuous g) (hanti : ∀ y, Antitone fun t ↦ g (ϕ t y))
  (ha : ∀ y, g y = a → ∀ t, 0 < t → g (ϕ t y) < a)
include hg hanti ha

/-- **Exits are through the lower level.** If the orbits through the level `g⁻¹(a)` strictly
decrease below it, a point of the band `g⁻¹[a, b]` leaves the band at once exactly when it lies on
the lower level `g⁻¹(a)`. -/
theorem exitTime_preimage_Icc_eq_zero_iff (hx : x ∈ g ⁻¹' Icc a b) :
    ϕ.exitTime (g ⁻¹' Icc a b) x = 0 ↔ g x = a := by
  refine ⟨fun h ↦ ?_, fun h ↦ exitTime_eq_zero_of_eventually_notMem <|
    eventually_nhdsWithin_of_forall fun t ht hmem ↦ (ha x h t ht).not_ge hmem.1⟩
  -- a point strictly above `a` stays in the band for a positive time
  by_contra hne
  obtain ⟨δ, hδ, hδx⟩ := exists_pos_lt_apply (ϕ := ϕ) hg (lt_of_le_of_ne hx.1 (Ne.symm hne))
  have := ofReal_le_exitTime (ϕ := ϕ) (t := δ) fun s hs ↦
    apply_mem_preimage_Icc (hanti x) hx hs hδx.le
  rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  exact this.not_gt hδ

/-- **The exit time is the time of arrival at the lower level.** For a point of the band
`g⁻¹[a, b]` and a time `t ≥ 0`, the exit time from the band is `t` exactly when the orbit is on the
lower level `g⁻¹(a)` at time `t`. -/
theorem exitTime_preimage_Icc_eq_ofReal_iff (hx : x ∈ g ⁻¹' Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    ϕ.exitTime (g ⁻¹' Icc a b) x = ENNReal.ofReal t ↔ g (ϕ t x) = a := by
  have hP : IsClosed (g ⁻¹' Icc a b) := isClosed_Icc.preimage hg
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm ?_ <| ofReal_le_exitTime fun s hs ↦
    apply_mem_preimage_Icc (hanti x) hx hs h.ge⟩
  · -- at its exit time the orbit is at a point of the band of exit time zero
    have hfin : ϕ.exitTime (g ⁻¹' Icc a b) x ≠ ∞ := h ▸ ENNReal.ofReal_ne_top
    have hy := exitTime_flow_exitTime_eq_zero hfin
    rw [h, ENNReal.toReal_ofReal ht] at hy
    exact (exitTime_preimage_Icc_eq_zero_iff hg hanti ha
      (apply_mem_of_le_exitTime hP hx ht h.ge)).1 hy
  · by_contra! hlt
    exact apply_ne_of_ofReal_lt_exitTime ha ht hlt h

/-- **The exit is on the lower level.** At a finite exit time from the band `g⁻¹[a, b]`, the orbit
of a point of the band lies on the lower level `g⁻¹(a)`. -/
theorem apply_exitTime_preimage_Icc (hx : x ∈ g ⁻¹' Icc a b)
    (h : ϕ.exitTime (g ⁻¹' Icc a b) x ≠ ∞) :
    g (ϕ (ϕ.exitTime (g ⁻¹' Icc a b) x).toReal x) = a :=
  (exitTime_preimage_Icc_eq_ofReal_iff hg hanti ha hx ENNReal.toReal_nonneg).1
    (ENNReal.ofReal_toReal h).symm

/-- **The stopped flow ends on the lower level.** At time `t`, the flow stopped at the exit from
the band `g⁻¹[a, b]` sends the points of the band leaving it by time `t` to the lower level
`g⁻¹(a)`. -/
theorem mapsTo_stopAtExit_preimage_Icc (t : ℝ≥0) :
    MapsTo (ϕ.stopAtExit (g ⁻¹' Icc a b) t)
      {x ∈ g ⁻¹' Icc a b | ϕ.exitTime (g ⁻¹' Icc a b) x ≤ t} (g ⁻¹' {a}) := fun _ hx ↦ by
  obtain ⟨hy, hy0⟩ := mapsTo_stopAtExit_setOf_exitTime_le (isClosed_Icc.preimage hg) t hx
  exact (exitTime_preimage_Icc_eq_zero_iff hg hanti ha hy).1 hy0

/-- **Continuity of the exit time from a band.** If `g` is continuous and antitone along orbits,
and the orbits through the lower level `g⁻¹(a)` strictly decrease below it, the exit time from the
band `g⁻¹[a, b]` is continuous on the band as a map to `[0, ∞]`. -/
theorem continuousOn_exitTime_preimage_Icc :
    ContinuousOn (ϕ.exitTime (g ⁻¹' Icc a b)) (g ⁻¹' Icc a b) := by
  refine continuousOn_iff_lower_upperSemicontinuousOn.2 ⟨fun x _ r hr ↦ ?_,
    (upperSemicontinuous_exitTime (isClosed_Icc.preimage hg)).semicontinuousOn _⟩
  -- at a time `s` between `r` and the exit time of `x`, the orbit of `x` is strictly above `a`, and
  -- so are the orbits of the points near `x`, which then stay in the band until time `s`
  obtain ⟨s, -, hrs, hsx⟩ := ENNReal.lt_iff_exists_real_btwn.1 hr
  have hs : 0 ≤ s := (ENNReal.ofReal_pos.1 (bot_le.trans_lt hrs)).le
  have hlt : a < g (ϕ s x) := lt_of_le_of_ne (apply_mem_of_lt_exitTime hs hsx).1
    (apply_ne_of_ofReal_lt_exitTime ha hs hsx).symm
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (((hg.comp (ϕ.continuous_toFun s)).tendsto x).eventually (lt_mem_nhds hlt))] with y hyP hy
  exact hrs.trans_le (ofReal_le_exitTime fun q hq ↦
    apply_mem_preimage_Icc (hanti y) hyP hq hy.le)

/-- **The stopped flow is a deformation of the band relative to its lower level.** If `g` is
continuous and antitone along orbits, and the orbits through the lower level `g⁻¹(a)` strictly
decrease below it, the flow stopped at the exit from the band `g⁻¹[a, b]` is homotopic to the
identity of the band relative to the lower level. -/
theorem homotopicRel_stopAtExitMap_preimage_Icc (t : ℝ≥0) :
    (ContinuousMap.id (g ⁻¹' Icc a b)).HomotopicRel
      (ϕ.stopAtExitMap (isClosed_Icc.preimage hg)
        (continuousOn_exitTime_preimage_Icc hg hanti ha) t)
      {x | g x = a} :=
  homotopicRel_stopAtExitMap ϕ _ _ t (L := g ⁻¹' {a}) fun x hx ↦ by
    by_cases hxP : x ∈ g ⁻¹' Icc a b
    · exact (exitTime_preimage_Icc_eq_zero_iff hg hanti ha hxP).2 hx
    · exact exitTime_eq_zero_of_notMem hxP

end LowerLevel

section BothLevels

variable (hanti : ∀ y, Antitone fun t ↦ g (ϕ t y))
  (ha : ∀ y, g y = a → ∀ t, 0 < t → g (ϕ t y) < a)
  (hb : ∀ y, g y = b → ∀ t, 0 < t → g (ϕ t y) < b)
include hanti ha hb

/-- **Trajectories cross the open band.** If the orbits through both levels `g⁻¹(a)` and `g⁻¹(b)`
strictly decrease, the orbit of a point of the band `g⁻¹[a, b]` lies in the open band `g⁻¹(a, b)`
at every positive time before its exit time. -/
theorem apply_mem_preimage_Ioo_of_lt_exitTime (hx : x ∈ g ⁻¹' Icc a b) {s : ℝ} (hs : 0 < s)
    (hlt : ENNReal.ofReal s < ϕ.exitTime (g ⁻¹' Icc a b) x) : ϕ s x ∈ g ⁻¹' Ioo a b := by
  refine ⟨lt_of_le_of_ne (apply_mem_of_lt_exitTime hs.le hlt).1
    (apply_ne_of_ofReal_lt_exitTime ha hs.le hlt).symm, ?_⟩
  rcases hx.2.lt_or_eq with hxb | hxb
  · exact (apply_le_of_nonneg (hanti x) hs.le).trans_lt hxb
  · exact hb x hxb s hs

end BothLevels

end Flow
