/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Corners.CornerBall
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.TrajectorySpace
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Corner.Equations
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Breaks

/-!
# The trajectory spaces are manifolds with corners

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and record broken trajectories on countably many
levels `c i` that avoid the critical values and are dense between them. For critical points `p`
and `r`, let `L(p, r)` be the compactified space of trajectories from `p` to `r`
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`) and `∂L(p, r)` its boundary, the
trajectories that break (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary`).

This file charts `L(p, r)` near every point, in every index difference. If `w` breaks at exactly
`k` critical points, an open neighbourhood of `w` is homeomorphic to the corner ball
`[0, δ)^k × B(0, δ)` in `ℝ^k × ℝ^m` with `m = ind p - ind r - 1 - k`, where the coordinates in
`[0, δ)` belong to the breaks of `w`, and a trajectory near `w` breaks at one of them exactly when
its coordinate there vanishes
(`IsMorseSmale.exists_homeomorph_cornerBall_morseBrokenTrajectorySpace`). So `L(p, r)` is a
topological manifold with corners of dimension `ind p - ind r - 1`, whose strata are given by the
breaks. The broken trajectories near `w` are the faces of the corner ball, which have a collar in
it, so `∂L(p, r)` has a local collar in `L(p, r)` at each of its points
(`IsMorseSmale.isLocallyCollared_morseBrokenTrajectorySpaceBoundary`). The faces of a corner are
straightened by the projection along its diagonal, so `∂L(p, r)` is itself a topological manifold,
of dimension `ind p - ind r - 2`, also at the trajectories that break more than once
(`IsMorseSmale.nonempty_chartedSpace_morseBrokenTrajectorySpaceBoundary`).

The proof takes a point `m i` on each of the `k + 1` pieces of `w` and Morse boxes at the critical
points through which `w` runs (`TauCeti.MorseBoxChain`), and reads a trajectory by its points
`l i` on the levels of the `m i` (`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint`).

* Near `w`, a trajectory is determined by this reading, because the levels meet every gap between
  consecutive breaks (`IsMorseSmale.exists_isOpen_injOn_morseLevelPoint`).
* The reading of an unbroken trajectory near `w` solves the gluing equations
  (`TauCeti.MorseBoxChain.IsGlued`) with positive gluing parameters. The unbroken trajectories are
  dense, so every trajectory near `w` solves them with nonnegative parameters.
* The parameter at a critical point vanishes exactly when the trajectory breaks there.
* Conversely, a solution of the gluing equations with positive parameters lies on one trajectory,
  so it is the reading of an unbroken trajectory, which tends to `w` as the parameters and the
  other coordinates of the solution tend to `0`, since `L(p, r)` is compact.

As the solutions of the gluing equations have the gluing parameters and `m` further coordinates as
coordinates (`TauCeti.MorseBoxChain.exists_coordinates_isGlued`), the criterion
`TauCeti.exists_homeomorph_cornerBall_of_injOn` gives the chart.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `exists_homeomorph_cornerBall_morseBrokenTrajectorySpace`: near a trajectory broken at `k`
  critical points, the trajectory space is a corner ball of codimension `k`.
* `isLocallyCollared_morseBrokenTrajectorySpaceBoundary`: the boundary of a trajectory space is
  locally collared.
* `nonempty_chartedSpace_morseBrokenTrajectorySpaceBoundary`: the boundary of a trajectory space is
  a topological manifold of one dimension less, in every index difference.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5 (Theorem 5.2.1, the
  compactified trajectory spaces are manifolds with corners).
* L. Qin, *On moduli spaces and CW structures arising from Morse theory on Hilbert manifolds*,
  J. Topol. Anal. 2 (2010), 469–526.
* K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and associative
  gluing*, Geom. Topol. Monogr. 18 (2012), 369–450, arXiv:1205.0713, §§1–2 (corner charts of
  compactified Morse trajectory spaces whose corner coordinates are the gluing parameters `e^{-t}`
  at the breaks).
-/

public section

open Function Set Topology Filter Module Metric
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
  (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {p r : criticalPoints 𝓘(ℝ, E) f} {n : ℕ}

/-- The points of the trajectory `w` on the levels of the points `D.m i`. -/
private noncomputable def levels (D : MorseBoxChain hX n)
    (w : hX.morseBrokenTrajectorySpace c p r) (i : Fin (n + 1)) : M :=
  hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) w (f (D.m i))

private theorem levels_apply (D : MorseBoxChain hX n) (w : hX.morseBrokenTrajectorySpace c p r)
    (i : Fin (n + 1)) :
    levels D w i = hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) w (f (D.m i)) :=
  rfl

/-- The chain of Morse boxes `D` follows the trajectory `w`: it runs from `p` to `r`, its
intermediate critical points are the breaks of `w`, and its points `D.m i` lie on `w`. -/
private structure Follows (D : MorseBoxChain hX n) (w : hX.morseBrokenTrajectorySpace c p r) :
    Prop where
  x_zero : D.x 0 = p
  x_last : D.x (Fin.last (n + 1)) = r
  levels_eq : levels D w = D.m
  mem_range_iff : ∀ q : criticalPoints 𝓘(ℝ, E) f,
    w ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r) ↔ ∃ j : Fin n, D.x j.castSucc.succ = q

include hc hdense hf in
/-- **Every trajectory is followed by a chain of Morse boxes.** -/
private theorem exists_follows (w : hX.morseBrokenTrajectorySpace c p r) :
    ∃ (n : ℕ) (D : MorseBoxChain hX n), Follows hc D w := by
  have hd := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense p r)
  obtain ⟨hpr, hw⟩ := mem_morseBrokenTrajectorySpace.1 w.property
  obtain ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hrec⟩ := hX.mem_morseBrokenTrajectoryRecords.1 hw
  obtain _ | n := k
  · exact absurd (hx0.symm.trans hxk) hpr
  obtain ⟨D, rfl, rfl⟩ := hX.exists_morseBoxChain hf hz hxne
  have hanti := hX.strictAnti_apply_of_chain hxne hz
  have hlev : levels D w = D.m := funext fun i ↦
    hX.morseLevelPoint_eq hf hd hx0 hxk hxc hxne hz hrec
      (Or.inr ⟨i, 0, Flow.map_zero_apply _ _⟩)
  have hIoo (i) := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet (hxne i) (hz i)
  have hregz (i) (t) : hX.flow t (D.m i) ∉ criticalPoints 𝓘(ℝ, E) f := fun h ↦
    hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet (hxne i)
      (hX.flow.isInvariant_unstableSet_inter_stableSet _ _ t (hz i))
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 h)
  refine ⟨n, D, hx0, hxk, hlev, fun q ↦ ⟨fun hq ↦ ?_, ?_⟩⟩
  · -- The point of `w` at the level of a break is the break, so it is one of the `x j`.
    have hqI := value_mem_Ioo_of_mem_range_morseBrokenTrajectorySpaceComp hc hq
    have hqw := morseLevelPoint_eq_of_mem_range_morseBrokenTrajectorySpaceComp hc hdense hf hq
    rcases hX.exists_morseLevelPoint_eq hf hd hx0 hxk hxc hxne hz hrec (Ioo_subset_Icc_self hqI)
      with ⟨l, hl⟩ | ⟨i, t, ht⟩
    · rw [hqw] at hl
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (fun h0 : l = 0 ↦ hqI.2.ne
        (by rw [← hl, h0, hx0]))
      induction i using Fin.lastCases with
      | last => exact absurd (congrArg f (hl.symm.trans hxk)) hqI.1.ne'
      | cast j => exact ⟨j, hl⟩
    · exact absurd (ht.trans hqw ▸ q.property) (hregz i t)
  · rintro ⟨j, hj⟩
    have hj' : D.x j.succ.castSucc = q := by rw [← Fin.succ_castSucc]; exact hj
    have hlt : f q < f p := by rw [← hj, ← hx0]; exact hanti (Fin.succ_pos _)
    have hrm : f r < f (D.m j.succ) := by
      rw [← hxk]
      exact (hanti.antitone (Fin.le_last _)).trans_lt (hIoo j.succ).1
    refine mem_range_morseBrokenTrajectorySpaceComp_of_morseLevelPoint_mem_unstableSet hc hdense hf
      (a := f (D.m j.succ))
      (fun h ↦ hlt.ne (congrArg (fun q : criticalPoints 𝓘(ℝ, E) f ↦ f q) h))
      ⟨hrm, (hj' ▸ (hIoo j.succ).2).trans hlt⟩ (fun q' hq' hw' ↦ hregz j.succ 0 ?_) ?_
    · have := morseLevelPoint_eq_of_mem_range_morseBrokenTrajectorySpaceComp hc hdense hf hw'
      rw [hq', ← levels_apply, hlev] at this
      rw [Flow.map_zero_apply, this]
      exact q'.property
    · rw [← levels_apply, hlev, ← hj']
      exact (hz j.succ).1

include hf hdense in
/-- The points of a trajectory on the levels depend continuously on it. -/
private theorem continuous_levels (D : MorseBoxChain hX n) :
    Continuous (levels D : hX.morseBrokenTrajectorySpace c p r → _) :=
  continuous_pi fun _ ↦ (hX.continuousOn_morseLevelPoint hf
      (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense p r))).comp_continuous
    (continuous_subtypeVal.prodMk continuous_const) fun w ↦
      ⟨(mem_morseBrokenTrajectorySpace.1 w.property).2, mem_univ _⟩

namespace Follows

variable {hc} {w : hX.morseBrokenTrajectorySpace c p r}

/-- The levels of the points `D.m i` lie between those of `p` and `r`. -/
private theorem mem_Ioo {D : MorseBoxChain hX n} (h : Follows hc D w) (i : Fin (n + 1)) :
    f (D.m i) ∈ Ioo (f r) (f p) := by
  have hanti := hX.strictAnti_apply_of_chain D.ne D.mem
  have hi := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet (D.ne i) (D.mem i)
  rw [← h.x_zero, ← h.x_last]
  exact ⟨(hanti.antitone (Fin.le_last _)).trans_lt hi.1,
    hi.2.trans_le (hanti.antitone (Fin.zero_le _))⟩

/-- The levels of the points `D.m i` meet every gap between two of the breaks and ends of `w`. -/
private theorem nonempty_inter {D : MorseBoxChain hX n} (h : Follows hc D w)
    (q q' : criticalPoints 𝓘(ℝ, E) f)
    (hq : q = p ∨ w ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r))
    (hq' : q' = r ∨ w ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q' r))
    (hlt : f q' < f q) : (range (f ∘ D.m) ∩ Ioo (f q') (f q)).Nonempty := by
  have hanti := hX.strictAnti_apply_of_chain D.ne D.mem
  obtain ⟨j, hj⟩ : ∃ j, D.x j = q := hq.elim (fun h' ↦ ⟨0, h' ▸ h.x_zero⟩)
    fun h' ↦ ((h.mem_range_iff q).1 h').imp' (fun j : Fin n ↦ j.castSucc.succ) fun _ ↦ id
  obtain ⟨j', hj'⟩ : ∃ j, D.x j = q' := hq'.elim (fun h' ↦ ⟨_, h' ▸ h.x_last⟩)
    fun h' ↦ ((h.mem_range_iff q').1 h').imp' (fun j : Fin n ↦ j.castSucc.succ) fun _ ↦ id
  rw [← hj, ← hj'] at hlt ⊢
  have hjj' : j < j' := hanti.lt_iff_gt.1 hlt
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hjj'.trans_le (Fin.le_last _)).ne
  have hi := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet (D.ne i) (D.mem i)
  exact ⟨_, ⟨i, rfl⟩, (hanti.antitone (Fin.castSucc_lt_iff_succ_le.1 hjj')).trans_lt hi.1, hi.2⟩

/-- The levels of the points `D.m i` are not those of the breaks of `w`. -/
private theorem apply_m_ne {D : MorseBoxChain hX n} (h : Follows hc D w)
    (i : Fin (n + 1)) {q : criticalPoints 𝓘(ℝ, E) f}
    (hq : w ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r)) : f q ≠ f (D.m i) := by
  obtain ⟨j, hj⟩ := (h.mem_range_iff q).1 hq
  have hanti := hX.strictAnti_apply_of_chain D.ne D.mem
  have hi := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet (D.ne i) (D.mem i)
  rw [← hj]
  rcases le_or_gt j.castSucc.succ i.castSucc with hle | hlt
  · exact (hi.2.trans_le (hanti.antitone hle)).ne'
  · exact ((hanti.antitone (Fin.castSucc_lt_iff_succ_le.1 hlt)).trans_lt hi.1).ne

include hf hdense in
/-- The points of an unbroken trajectory on the levels lie on one orbit. -/
private theorem levels_mem {D : MorseBoxChain hX n} (h : Follows hc D w)
    {w' : hX.morseBrokenTrajectorySpace c p r}
    (hw' : w' ∉ hX.morseBrokenTrajectorySpaceBoundary c p r) :
    levels D w' 0 ∈ hX.flow.unstableSet (D.x 0) ∩ hX.flow.stableSet (D.x (Fin.last (n + 1))) ∧
      ∀ i, ∃ T, hX.flow T (levels D w' 0) = levels D w' i := by
  have hd := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense p r)
  obtain ⟨hpr, hw⟩ := mem_morseBrokenTrajectorySpace.1 w'.property
  have h0 := hX.morseLevelPoint_mem_of_notMem_morseBrokenTrajectorySpaceBoundary hf (hdense p r)
    hw' (h.mem_Ioo 0)
  refine ⟨by rw [h.x_zero, h.x_last]; exact h0, fun i ↦ ?_⟩
  obtain ⟨T, hT⟩ := (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet h0
    (h.mem_Ioo i).1 (h.mem_Ioo i).2).exists
  have := hX.morseLevelPoint_apply_flow hf hd hw (Ioo_subset_Icc_self (h.mem_Ioo 0))
    (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hpr h0) T
  rw [hT] at this
  exact ⟨T, this.symm⟩

include hf hdense in
/-- Points on one orbit from `p` to `r` are the points of an unbroken trajectory. -/
private theorem exists_levels_eq {D : MorseBoxChain hX n} (h : Follows hc D w) {l : Fin (n + 1) → M}
    (hl0 : l 0 ∈ hX.flow.unstableSet (D.x 0) ∩ hX.flow.stableSet (D.x (Fin.last (n + 1))))
    (hl : ∀ i, ∃ T, hX.flow T (l 0) = l i) (hfl : ∀ i, f (l i) = f (D.m i)) :
    ∃ w' : hX.morseBrokenTrajectorySpace c p r, levels D w' = l := by
  rw [h.x_zero, h.x_last] at hl0
  obtain ⟨w', -, hw'⟩ := hX.exists_notMem_morseBrokenTrajectorySpaceBoundary hf (hdense p r)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property)
    (mem_morseBrokenTrajectorySpace.1 w.property).1 hl0
  refine ⟨w', funext fun i ↦ ?_⟩
  obtain ⟨T, hT⟩ := hl i
  have := hw' T
  rwa [hT, hfl i] at this

include hf hdense in
/-- **The trajectories near `w` solve the gluing equations** with nonnegative parameters: the
unbroken ones do with positive parameters, and they are dense. -/
private theorem eventually_isGlued {D : MorseBoxChain hX n} (h : Follows hc D w)
    (hMS : hX.IsMorseSmale) :
    ∀ᶠ w' in 𝓝 w, D.IsNear (levels D w') ∧ (∀ j, 0 ≤ D.param (levels D w') j) ∧
      D.IsGlued (D.param (levels D w')) (levels D w') := by
  have hcont := continuous_levels hf hdense (p := p) (r := r) D
  have hlev : Tendsto (levels D) (𝓝 w) (𝓝 D.m) := h.levels_eq ▸ hcont.tendsto w
  filter_upwards [hlev.eventually D.isNear_m.eventually,
    (hlev.eventually (D.eventually_exists_isGlued hf)).eventually_nhds] with w' hn hw'
  refine ⟨hn, hn.isGlued_param_of_mem_closure ?_⟩
  -- Unbroken trajectories near `w'` solve them, and they are dense.
  refine mem_closure_of_frequently_of_tendsto ?_ (hcont.tendsto w')
  have hfr := mem_closure_iff_frequently.1
    (hMS.dense_compl_morseBrokenTrajectorySpaceBoundary hf p r w')
  exact (hfr.and_eventually hw').mono fun w'' ⟨hub, hw''⟩ ↦
    hw'' (h.levels_mem hf hdense hub).1 (h.levels_mem hf hdense hub).2

include hf hdense in
/-- **The gluing parameters vanish exactly at the breaks.** -/
private theorem mem_range_iff_param_eq_zero {D : MorseBoxChain hX n} (h : Follows hc D w)
    {w' : hX.morseBrokenTrajectorySpace c p r} (hn : D.IsNear (levels D w'))
    (hg : D.IsGlued (D.param (levels D w')) (levels D w'))
    (hsub : ∀ q : criticalPoints 𝓘(ℝ, E) f,
      w' ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r) →
        w ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r))
    {q : criticalPoints 𝓘(ℝ, E) f} {j : Fin n} (hj : D.x j.castSucc.succ = q) :
    w' ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r) ↔ D.param (levels D w') j = 0 := by
  have hqw := (h.mem_range_iff q).2 ⟨j, hj⟩
  have hqI := value_mem_Ioo_of_mem_range_morseBrokenTrajectorySpaceComp hc hqw
  have hanti := hX.strictAnti_apply_of_chain D.ne D.mem
  have hreg (q' : criticalPoints 𝓘(ℝ, E) f) (hq' : f q' = f (D.m j.succ)) :
      w' ∉ range (hX.morseBrokenTrajectorySpaceComp hc p q' r) :=
    fun hw' ↦ h.apply_m_ne _ (hsub q' hw') hq'
  have hlt : f (D.m j.succ) < f q := by
    rw [← hj]
    exact (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet (D.ne j.succ) (D.mem j.succ)).2
  rw [hg.param_eq_zero_iff hn j]
  refine ⟨fun hw' ↦ ?_, fun hw' ↦ ?_⟩
  · obtain ⟨⟨a, b⟩, rfl⟩ := hw'
    -- The points below `q` are those of the second factor, whose breaks lie below.
    have hlev := hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_ge hc (hdense p r)
      (hdense q r) hf (a, b) hlt.le
    obtain ⟨q₁, _, hq₁, -, ha, hm₁⟩ := exists_morseLevelPoint_mem_unstableSet_inter_stableSet hc
      hdense hf b ⟨(h.mem_Ioo j.succ).1, hlt⟩ fun q' hq' hb ↦ hreg q' hq'
        (hX.mem_range_morseBrokenTrajectorySpaceComp_of_snd hc hb)
    rw [levels_apply, hlev]
    rcases hq₁ with rfl | hq₁
    · rw [← Fin.succ_castSucc, hj]
      exact hm₁.1
    · obtain ⟨j', hj'⟩ := (h.mem_range_iff q₁).1
        (hsub q₁ (hX.mem_range_morseBrokenTrajectorySpaceComp_of_snd hc hq₁))
      have h₁ := (value_mem_Ioo_of_mem_range_morseBrokenTrajectorySpaceComp hc hq₁).2
      rw [← hj, ← hj', hanti.lt_iff_gt] at h₁
      have h₂ := (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet (D.ne j.succ) (D.mem j.succ)).1
      have h₃ := hanti.antitone (show j.succ.succ ≤ j'.castSucc.succ by
        simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at h₁ ⊢; omega)
      exact absurd ha.2 (by rw [← hj']; exact (h₃.trans_lt h₂).not_gt)
  · exact mem_range_morseBrokenTrajectorySpaceComp_of_morseLevelPoint_mem_unstableSet hc hdense hf
      (fun h' ↦ hqI.2.ne (congrArg (fun q : criticalPoints 𝓘(ℝ, E) f ↦ f q) h')) (h.mem_Ioo j.succ)
      hreg (hj ▸ hw')

/-- The breaks of `w`, listed along the chain. -/
private theorem exists_equiv {D : MorseBoxChain hX n} (h : Follows hc D w) :
    ∃ e : Fin n ≃ {q : criticalPoints 𝓘(ℝ, E) f //
        w ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r)},
      ∀ j, D.x j.castSucc.succ = (e j).val := by
  have hanti := hX.strictAnti_apply_of_chain D.ne D.mem
  have hcrit (j : Fin n) : D.x j.castSucc.succ ∈ criticalPoints 𝓘(ℝ, E) f :=
    mem_criticalPoints_iff_mfderiv_eq_zero.2
      (hX.mfderiv_eq_zero_of_mem_stableSet (D.mem j.castSucc).2)
  refine ⟨Equiv.ofBijective (fun j ↦ ⟨⟨_, hcrit j⟩, (h.mem_range_iff _).2 ⟨j, rfl⟩⟩)
    ⟨fun j j' hjj' ↦ ?_, fun q ↦ ?_⟩, fun _ ↦ rfl⟩
  · have : D.x j.castSucc.succ = D.x j'.castSucc.succ :=
      congrArg (fun q : {q : criticalPoints 𝓘(ℝ, E) f //
        w ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r)} ↦ (q.val : M)) hjj'
    exact Fin.castSucc_injective _ (Fin.succ_injective _ (hanti.injective (congrArg f this)))
  · obtain ⟨j, hj⟩ := (h.mem_range_iff q).1 q.property
    exact ⟨j, Subtype.ext (Subtype.ext hj)⟩

end Follows

include hf hc hdense in
/-- **Coordinates near a broken trajectory.** Let `D` be a chain of Morse boxes following a
trajectory `w` with `n` breaks. On a compact neighbourhood `N` of `w`, the gluing parameters and
a map `κ` to `F` are together continuous and injective, the parameters are nonnegative, a
trajectory breaks only where `w` does, and it breaks there exactly when the parameter vanishes. All
small coordinates with positive parameters are those of a trajectory `Λ s`, which tends to `w`. -/
private theorem exists_coordinates (hMS : hX.IsMorseSmale) [Countable ι]
    {w : hX.morseBrokenTrajectorySpace c p r} {D : MorseBoxChain hX n} (h : Follows hc D w)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F + n + 1 + manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f p) :
    ∃ (κ : hX.morseBrokenTrajectorySpace c p r → F) (N : Set (hX.morseBrokenTrajectorySpace c p r))
      (Λ : (Fin n → ℝ) × F → hX.morseBrokenTrajectorySpace c p r),
      N ∈ 𝓝 w ∧ IsCompact N ∧
      ContinuousOn (fun w' ↦ (D.param (levels D w'), κ w')) N ∧
      InjOn (fun w' ↦ (D.param (levels D w'), κ w')) N ∧
      (∀ w' ∈ N, (∀ j, 0 ≤ D.param (levels D w') j) ∧ (∀ q : criticalPoints 𝓘(ℝ, E) f,
        w' ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r) →
          w ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r)) ∧
        ∀ (q : criticalPoints 𝓘(ℝ, E) f) (j : Fin n), D.x j.castSucc.succ = q →
          (w' ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r) ↔
            D.param (levels D w') j = 0)) ∧
      Tendsto Λ (𝓝[{s | ∀ j, 0 < s.1 j}] 0) (𝓝 w) ∧
      ∀ᶠ s in 𝓝[{s | ∀ j, 0 < s.1 j}] 0, (D.param (levels D (Λ s)), κ (Λ s)) = s := by
  have := hMS.compactSpace_morseBrokenTrajectorySpace hf hc p r
  have hcont := continuous_levels hf hdense (p := p) (r := r) D
  have hlev : Tendsto (levels D) (𝓝 w) (𝓝 D.m) := h.levels_eq ▸ hcont.tendsto w
  obtain ⟨κ, L, U, hU, hκ, hinj, hL, hLs⟩ := D.exists_coordinates_isGlued hf hMS (F := F)
    (by rw [h.x_zero, h.x_last]; exact hF)
  have hA := fun (q q' : criticalPoints 𝓘(ℝ, E) f) hq hq' hlt
    (_ : ∀ z : criticalPoints 𝓘(ℝ, E) f, w ∈ range (hX.morseBrokenTrajectorySpaceComp hc p z r) →
      f z ∉ Ioo (f q') (f q)) ↦ h.nonempty_inter q q' hq hq' hlt
  obtain ⟨O, hO, hwO, hsub, hOinj⟩ :=
    hMS.exists_isOpen_injOn_morseLevelPoint hc hdense hf w (A := range (f ∘ D.m)) hA
  have hfl (w' : hX.morseBrokenTrajectorySpace c p r) (i) : f (levels D w' i) = f (D.m i) :=
    hX.apply_morseLevelPoint (mem_morseBrokenTrajectorySpace.1 w'.property).2
      (Ioo_subset_Icc_self (h.mem_Ioo i))
  obtain ⟨N, hN, hNsub, hNc⟩ := local_compact_nhds
    (inter_mem (hO.mem_nhds hwO) (inter_mem (hlev hU) (h.eventually_isGlued hf hdense hMS)))
  -- The trajectories through the solutions of the gluing equations.
  have : Nonempty (hX.morseBrokenTrajectorySpace c p r) := ⟨w⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (Fin n → ℝ) × F → hX.morseBrokenTrajectorySpace c p r,
      ∀ᶠ s in 𝓝[{s | ∀ j, 0 < s.1 j}] 0, levels D (Λ s) = L s := by
    refine (skolem (P := fun s w' ↦ levels D w' = L s)).1 ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hLs,
      nhdsWithin_le_nhds (hL.eventually D.isNear_m.eventually)] with s hs ⟨hg, hfs, _⟩ hn
    obtain ⟨h0, horb⟩ := hg.forall_exists_flow_eq hn hs
    exact h.exists_levels_eq hf hdense h0 horb hfs
  refine ⟨fun w' ↦ κ (levels D w'), N, Λ, hN, hNc, fun w' hw' ↦ ?_, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_,
    fun w' hw' ↦ ⟨(hNsub hw').2.2.2.1, hsub w' (hNsub hw').1, fun q j hj ↦
      h.mem_range_iff_param_eq_zero hf hdense (hNsub hw').2.2.1 (hNsub hw').2.2.2.2
        (hsub w' (hNsub hw').1) hj⟩, ?_, ?_⟩
  · obtain ⟨-, hwU, hn, -⟩ := hNsub hw'
    exact ((hn.continuousAt_param.comp hcont.continuousAt).continuousWithinAt).prodMk
      ((hκ _ hwU).comp hcont.continuousWithinAt fun w'' hw'' ↦ (hNsub hw'').2.1)
  · have hl : levels D w₁ = levels D w₂ := hinj ⟨(hNsub hw₁).2.1, (hNsub hw₁).2.2.2.2, hfl w₁⟩
      ⟨(hNsub hw₂).2.1, (hNsub hw₂).2.2.2.2, hfl w₂⟩ heq
    refine hOinj (hNsub hw₁).1 (hNsub hw₂).1 (funext fun ⟨_, i, rfl⟩ ↦ congrFun hl i)
  · -- A cluster point of `Λ` at `0` has the points of `w` on the levels, so it is `w`.
    refine tendsto_nhds_of_unique_mapClusterPt fun y hy ↦ ?_
    have hly : levels D y = D.m := by
      have h₁ := hy.continuousAt_comp hcont.continuousAt
      have h₂ : Tendsto (levels D ∘ Λ) (𝓝[{s | ∀ j, 0 < s.1 j}] 0) (𝓝 D.m) :=
        (hL.mono_left nhdsWithin_le_nhds).congr' (hΛ.mono fun _ hs ↦ hs.symm)
      have := h₁.clusterPt.neBot.mono (inf_le_inf_left _ h₂)
      exact eq_of_nhds_neBot this
    refine (eq_of_forall_morseLevelPoint_eq hc hdense hf hA (fun _ hq ↦ hq) ?_).symm
    rintro _ ⟨i, rfl⟩
    exact congrFun (h.levels_eq.trans hly.symm) i
  · filter_upwards [hΛ, nhdsWithin_le_nhds hLs,
      nhdsWithin_le_nhds (hL.eventually D.isNear_m.eventually)] with s hs ⟨hg, _, hκs⟩ hn
    rw [hs]
    exact Prod.ext (hg.param_eq hn) hκs

namespace IsMorseSmale

include hf hdense in
/-- **The trajectory spaces are manifolds with corners.** Let `X` satisfy the Morse–Smale condition,
and record broken trajectories on countably many levels that avoid the critical values and are
dense between them. Near every trajectory `w` from `p` to `r`, the compactified trajectory space
`L(p, r)` is homeomorphic to a corner ball `[0, δ)^k × B(0, δ)` in `ℝ^k × ℝ^m`, where `k` is the
number of breaks of `w` and `m + k + 1 + ind r = ind p`. A trajectory near `w` breaks only at breaks
`q` of `w`, and it breaks at `q` exactly when its coordinate at `q` vanishes. -/
theorem exists_homeomorph_cornerBall_morseBrokenTrajectorySpace (h : hX.IsMorseSmale) [Countable ι]
    (w : hX.morseBrokenTrajectorySpace c p r) :
    ∃ (m : ℕ) (O : Set (hX.morseBrokenTrajectorySpace c p r)) (δ : ℝ)
      (χ : O ≃ₜ cornerBall {q : criticalPoints 𝓘(ℝ, E) f //
        w ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r)} (EuclideanSpace ℝ (Fin m)) δ),
      m + Nat.card {q : criticalPoints 𝓘(ℝ, E) f //
          w ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r)} + 1 +
        manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f p ∧
      IsOpen O ∧ w ∈ O ∧ 0 < δ ∧
      (∀ w' ∈ O, ∀ q : criticalPoints 𝓘(ℝ, E) f,
        w' ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r) →
          w ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r)) ∧
      ∀ (w' : O) (q : {q : criticalPoints 𝓘(ℝ, E) f //
          w ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r)}),
        w'.val ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r) ↔ (χ w').val.1 q = 0 := by
  obtain ⟨n, D, hD⟩ := exists_follows hf hc hdense w
  obtain ⟨e, he⟩ := hD.exists_equiv
  have hcard := (Nat.card_congr e).symm.trans (Nat.card_fin n)
  have hle := h.add_manifoldMorseIndex_le_of_chain hf hD.x_zero hD.x_last D.ne D.mem
  obtain ⟨m, hm⟩ : ∃ m, m + n + 1 + manifoldMorseIndex 𝓘(ℝ, E) f r =
      manifoldMorseIndex 𝓘(ℝ, E) f p :=
    ⟨manifoldMorseIndex 𝓘(ℝ, E) f p - (n + 1 + manifoldMorseIndex 𝓘(ℝ, E) f r), by omega⟩
  obtain ⟨κ, N, Λ, hN, hNc, hcont, hinj, hprop, hΛ, hΞΛ⟩ := exists_coordinates hf hc hdense h hD
    (F := EuclideanSpace ℝ (Fin m)) (by rwa [finrank_euclideanSpace_fin])
  have := Finite.of_equiv _ e
  -- Index the gluing parameters by the breaks.
  let σ : (Fin n → ℝ) × EuclideanSpace ℝ (Fin m) ≃ₜ ({q : criticalPoints 𝓘(ℝ, E) f //
      w ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r)} → ℝ) × EuclideanSpace ℝ (Fin m) :=
    (Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) e).prodCongr (Homeomorph.refl _)
  have hσ (s) (q) : (σ s).1 q = s.1 (e.symm q) := by
    obtain ⟨j, rfl⟩ := e.surjective q
    rw [e.symm_apply_apply, Homeomorph.coe_prodCongr, Prod.map_fst]
    exact Homeomorph.piCongrLeft_apply_apply (Y := fun _ ↦ ℝ) e s.1 j
  have hσ0 : Tendsto σ.symm (𝓝[{s | ∀ q, 0 < s.1 q}] 0) (𝓝[{s | ∀ j, 0 < s.1 j}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(σ.symm.continuous.tendsto' 0 0 ?_).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs j ↦ ?_⟩
    · refine σ.symm_apply_eq.2 (Prod.ext (funext fun q ↦ ?_) rfl)
      rw [hσ]; rfl
    · have := hσ (σ.symm s) (e j)
      rw [σ.apply_symm_apply, e.symm_apply_apply] at this
      exact this ▸ hs (e j)
  obtain ⟨O, δ, χ, hO, hwO, hON, hδ, hχ⟩ := exists_homeomorph_cornerBall_of_injOn hN hNc
    (σ.continuous.comp_continuousOn hcont) (σ.injective.comp_injOn hinj)
    (fun w' hw' q ↦ (hσ _ q).symm ▸ (hprop w' hw').1 _) (hΛ.comp hσ0)
    ((hσ0.eventually hΞΛ).mono fun s hs ↦ (congrArg σ hs).trans (σ.apply_symm_apply s))
  refine ⟨m, O, δ, χ, by rw [hcard]; exact hm, hO, hwO, hδ,
    fun w' hw' ↦ (hprop w' (hON hw')).2.1, fun w' q ↦ ?_⟩
  rw [hχ, comp_apply, hσ]
  exact (hprop w' (hON w'.property)).2.2 q _ (by rw [he, e.apply_symm_apply])

include hc hdense in
/-- In the chart of `exists_homeomorph_cornerBall_morseBrokenTrajectorySpace` at `w`, the broken
trajectories are the faces of the corner ball. -/
private theorem mem_boundary_iff_exists_eq_zero {w : hX.morseBrokenTrajectorySpace c p r}
    {O : Set (hX.morseBrokenTrajectorySpace c p r)} {F : Type*} {g : O →
      ({q : criticalPoints 𝓘(ℝ, E) f //
        w ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r)} → ℝ) × F}
    (hsub : ∀ w' ∈ O, ∀ q : criticalPoints 𝓘(ℝ, E) f,
      w' ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r) →
        w ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r))
    (hg : ∀ (w' : O) (q : {q : criticalPoints 𝓘(ℝ, E) f //
        w ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r)}),
      w'.val ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r) ↔ (g w').1 q = 0) (w' : O) :
    w'.val ∈ hX.morseBrokenTrajectorySpaceBoundary c p r ↔ ∃ q, (g w').1 q = 0 := by
  refine ⟨fun hw' ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · obtain ⟨q, a, b, -, hab⟩ :=
      hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc hw'
    exact ⟨⟨q, hsub w' w'.property q ⟨_, hab⟩⟩, (hg w' _).1 ⟨_, hab⟩⟩
  · obtain ⟨ab, hab⟩ := (hg w' q).2 hq
    exact hab ▸ hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc
      hdense p q r ab

include hf hc hdense in
/-- **The boundary of a trajectory space is locally collared**, in every index difference: each
broken trajectory has an open neighbourhood `U` in `∂L(p, r)` with a collar, an open embedding
`U × [0, 1) → L(p, r)` which is the inclusion at depth `0`, whose points of positive depth are
unbroken. In a corner chart, `∂L(p, r)` consists of the faces of the corner ball. This is the
hypothesis of M. Brown's collaring theorem (`TauCeti.IsLocallyCollared.isCollared`). -/
theorem isLocallyCollared_morseBrokenTrajectorySpaceBoundary (h : hX.IsMorseSmale) [Countable ι] :
    IsLocallyCollared (Subtype.val : hX.morseBrokenTrajectorySpaceBoundary c p r →
      hX.morseBrokenTrajectorySpace c p r) := by
  refine isLocallyCollared_iff.2 fun w ↦ ?_
  have := hf.finite_criticalPoints.to_subtype
  obtain ⟨m, O, δ, χ, -, hO, hwO, -, hsub, hχ⟩ :=
    h.exists_homeomorph_cornerBall_morseBrokenTrajectorySpace hf hc hdense w.val
  have : Finite {q : criticalPoints 𝓘(ℝ, E) f //
    w.val ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r)} := inferInstance
  exact ⟨_, hO.preimage continuous_subtypeVal, hwO,
    hO.exists_isCollar_of_homeomorph_cornerBall χ
      (mem_boundary_iff_exists_eq_zero hc hdense hsub hχ)⟩

include hf hc hdense in
/-- **The boundary of a trajectory space is a manifold of dimension `ind p - ind r - 2`**, in every
index difference. For countably many levels that avoid the critical values and are dense between
them, the boundary `∂L(p, r)` of the compactified trajectory space, the trajectories that break, is
a topological manifold modelled on `ℝᵈ` with `d + ind r + 2 = ind p`, also at the trajectories that
break more than once: in a corner chart, `∂L(p, r)` consists of the faces of the corner ball, and
projecting the corner along its diagonal straightens them. When `ind p ≤ ind r + 1` the boundary is
empty, and every `d` serves. -/
theorem nonempty_chartedSpace_morseBrokenTrajectorySpaceBoundary (h : hX.IsMorseSmale)
    [Countable ι] {d : ℕ}
    (hd : manifoldMorseIndex 𝓘(ℝ, E) f r + 1 < manifoldMorseIndex 𝓘(ℝ, E) f p →
      d + manifoldMorseIndex 𝓘(ℝ, E) f r + 2 = manifoldMorseIndex 𝓘(ℝ, E) f p) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      (hX.morseBrokenTrajectorySpaceBoundary c p r)) := by
  have := hf.finite_criticalPoints.to_subtype
  let := ChartedSpace.empty (EuclideanSpace ℝ (Fin d))
    (∅ : Set (hX.morseBrokenTrajectorySpaceBoundary c p r))
  refine nonempty_chartedSpace_of_isOpen isOpen_empty fun w _ ↦ ?_
  obtain ⟨m, O, δ, χ, hm, hO, hwO, -, hsub, hχ⟩ :=
    h.exists_homeomorph_cornerBall_morseBrokenTrajectorySpace hf hc hdense w.val
  have hB := mem_boundary_iff_exists_eq_zero hc hdense hsub hχ
  have : Finite {q : criticalPoints 𝓘(ℝ, E) f //
    w.val ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r)} := inferInstance
  -- `w` breaks somewhere, so the corner has positive codimension.
  have : Nonempty {q : criticalPoints 𝓘(ℝ, E) f //
    w.val ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r)} :=
    ((hB ⟨w, hwO⟩).1 w.property).nonempty
  have hk := Nat.card_pos (α := {q : criticalPoints 𝓘(ℝ, E) f //
    w.val ∈ range (hX.morseBrokenTrajectorySpaceComp hc p q r)})
  exact hO.exists_openPartialHomeomorph_of_homeomorph_cornerBall χ hB
    (by rw [finrank_euclideanSpace_fin]; omega) hwO

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
