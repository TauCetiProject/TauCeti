/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Geometry.Manifold.Corners.CornerChart
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Crossing
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Boundary.Collar.Brown
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Breaks
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Breaks
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Equations
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Face
import TauCeti.Geometry.Manifold.TangentCone.Parametrization
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Order.OrderClosed

/-!
# The Latour cells are manifolds with corners

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and record broken half-trajectories on countably many
levels `c i` that avoid the critical values. For a critical point `x` such that the levels are dense
between `f x` and every lower critical value, let `Ū(x)` be its Latour cell, the compactified
unstable manifold of `x` (`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`), and `∂Ū(x)` its
boundary, the half-trajectories that break
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBoundary`).

This file charts `Ū(x)` near every point, in every index. If `w` breaks at exactly `k` critical
points, an open neighbourhood of `w` is homeomorphic to the corner ball `[0, δ)^k × B(0, δ)` in
`ℝ^k × ℝ^m` with `m = ind x - k`, where the coordinates in `[0, δ)` belong to the breaks of `w`, and
a half-trajectory near `w` breaks at one of them exactly when its coordinate there vanishes
(`IsMorseSmale.exists_isCornerChartAt_morseLatourCell`). So `Ū(x)` is a topological manifold with
corners of dimension `ind x`, whose strata are given by the breaks. In these charts the end of a
half-trajectory extends to a `C¹` map, whose derivative along the stratum of `w` reaches the tangent
space of the unstable manifold containing the end of `w`. This is what makes fibre products of
Latour cells along their ends manifolds with corners, such as the continuation spaces
(`TauCeti.IsCornerChartAt.exists_homeomorph_cornerBall_fiberProduct`). The faces of a corner ball
have a collar in it, so `∂Ū(x)` is locally collared
(`IsMorseSmale.isLocallyCollared_morseLatourCellBoundary`), and by M. Brown's collaring theorem it
is collared (`IsMorseSmale.isCollared_morseLatourCellBoundary`). Projecting a corner ball along the
diagonal of its corner straightens its faces, so `∂Ū(x)` is itself a topological manifold, of
dimension `ind x - 1` (`IsMorseSmale.nonempty_chartedSpace_morseLatourCellBoundary`). These are the
hypotheses on the boundary in the existence theorem for representing cell chain systems on the
Latour cells (`TauCeti.CellChainSystem.exists_isRepresenting_of_subsingleton_units`), which the
fibration theorem of Barraud, Damian, Humilière and Oancea uses.

## Proof

Away from `∂Ū(x)` the cell is a copy of the unstable manifold of `x`. Let `w` break at
`x 1, …, x (n + 1)`, in this order. Take one recorded point `m i` of `w` on a level in each gap
between `x i` and `x (i + 1)`, and read a half-trajectory by its points on these levels and its end.

* Near `w` the reading is injective: a half-trajectory near `w` breaks only where `w` does, and it
  is determined by its end and one recorded point in each gap
  (`TauCeti.IsAdaptedPseudoGradient.morseLatourCell_eq_of_forall_exists_snd_apply_eq`).
* The readings of unbroken half-trajectories are the pairs of a point `z` of the unstable manifold
  of `x` and points of its orbit on the levels, and the unbroken half-trajectories are dense in
  `Ū(x)`. So all readings near that of `w` have the coordinates of
  `TauCeti.MorseBoxChain.exists_coordinates_closure_unbrokenReadings`: `n + 1` nonnegative gluing
  parameters, which vanish exactly at the breaks, and `m` further coordinates.
* Small coordinates with positive gluing parameters come from unbroken half-trajectories. These
  tend to `w` as the coordinates tend to `0`, since `Ū(x)` is compact.

The criterion `TauCeti.exists_homeomorph_cornerBall_of_injOn` then gives the chart. Near an unbroken
half-trajectory the end is a coordinate on the cell with values in the unstable manifold of `x`, and
the chart comes from a chart of `M` that flattens this manifold.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `exists_isCornerChartAt_morseLatourCell`: near a half-trajectory broken at `k` critical points,
  the Latour cell is a corner ball of codimension `k`, in which the end is `C¹` and reaches the
  tangent space of the unstable manifold containing the end along the stratum.
* `isLocallyCollared_morseLatourCellBoundary`, `isCollared_morseLatourCellBoundary`: the boundary of
  a Latour cell is locally collared, and collared.
* `nonempty_chartedSpace_morseLatourCellBoundary`: the boundary of a Latour cell is a topological
  manifold of dimension `ind x - 1`.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7 (the Latour cells
  and the fibration theorem).
* M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. (2) **75** (1962),
  331–341 (the collaring theorem).
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS **80** (1994), §2 (compactified unstable manifolds).
* L. Qin, *On moduli spaces and CW structures arising from Morse theory on Hilbert manifolds*,
  J. Topol. Anal. 2 (2010), 469–526 (compactified unstable manifolds as manifolds with corners).
-/

open Function Set Topology Filter Module Metric
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

namespace IsAdaptedPseudoGradient

variable [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
  (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {x : criticalPoints 𝓘(ℝ, E) f}
  (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c)) {n : ℕ}

/-- The points of the half-trajectory `w` on the levels `c (μ i)`, and its end. -/
private def reading (μ : Fin (n + 1) → c ⁻¹' Iio (f x)) (w : hX.morseLatourCell c x) :
    (Fin (n + 1) → M) × M :=
  (fun i ↦ w.val.2 (μ i), w.val.1)

private theorem continuous_reading (μ : Fin (n + 1) → c ⁻¹' Iio (f x)) :
    Continuous (reading (hX := hX) μ) :=
  (continuous_pi fun i ↦ (continuous_apply (μ i)).comp
    (continuous_snd.comp continuous_subtypeVal)).prodMk (continuous_fst.comp continuous_subtypeVal)

/-- The chain of Morse boxes `D` follows the half-trajectory `w` up to its last break: it runs
through `x` and the breaks of `w`, its points `D.m i` are the points of `w` on the levels `c (μ i)`,
and the end of `w` comes from the last critical point of the chain. -/
private structure Follows (D : MorseBoxChain hX n) (μ : Fin (n + 1) → c ⁻¹' Iio (f x))
    (w : hX.morseLatourCell c x) : Prop where
  x_zero : D.x 0 = x
  fst_mem : w.val.1 ∈ hX.flow.unstableSet (D.x (Fin.last (n + 1)))
  snd_apply : ∀ i, w.val.2 (μ i) = D.m i
  mem_range_iff : ∀ q : criticalPoints 𝓘(ℝ, E) f,
    w ∈ range (hX.morseLatourCellComp hc x q) ↔ ∃ j : Fin (n + 1), D.x j.succ = q

namespace Follows

variable {hc} {D : MorseBoxChain hX n} {μ : Fin (n + 1) → c ⁻¹' Iio (f x)}
  {w w' : hX.morseLatourCell c x}

/-- The end of `w` lies below the levels `c (μ i)`. -/
private theorem apply_fst_lt (h : Follows hc D μ w) (i : Fin (n + 1)) :
    f w.val.1 < f (D.m i) := by
  have := hX.apply_flow_le_of_chain D.mem h.fst_mem i.succ 0
  rw [Flow.map_zero_apply] at this
  exact this.trans_lt (D.apply_m_mem_Ioo i).1

private theorem apply_m (h : Follows hc D μ w) (i : Fin (n + 1)) : f (D.m i) = c (μ i) := by
  have hval := hX.value_snd_apply_eq_max_of_mem_morseBrokenUnstableRecords
    (mem_morseLatourCell.1 w.property) (μ i)
  rw [h.snd_apply] at hval
  exact hval.trans (max_eq_right
    ((lt_max_iff.1 (hval ▸ h.apply_fst_lt i)).resolve_left (lt_irrefl _)).le)

private theorem reading_eq (h : Follows hc D μ w) : reading μ w = (D.m, w.val.1) :=
  Prod.ext (funext h.snd_apply) rfl

/-- A break of `w` does not lie strictly between two consecutive critical points of the chain. -/
private theorem notMem_Ioo (h : Follows hc D μ w) {q : criticalPoints 𝓘(ℝ, E) f}
    (hq : w ∈ range (hX.morseLatourCellComp hc x q)) (i : Fin (n + 1)) :
    f q ∉ Ioo (f (D.x i.succ)) (f (D.x i.castSucc)) := by
  obtain ⟨j, hj⟩ := (h.mem_range_iff q).1 hq
  rw [← hj]
  -- In the order dual, the values of the chain are monotone.
  exact fun ⟨h₁, h₂⟩ ↦ notMem_Ioo_castSucc_succ (β := ℝᵒᵈ)
    (fun k ↦ OrderDual.toDual (f (D.x k))) D.strictAnti_apply.antitone.dual_right i j.succ ⟨h₂, h₁⟩

/-- **Near `w` a half-trajectory is determined by its reading.** Let `w₁` break only at breaks of
`w` and end below the levels `c (μ i)`. If `w₂` has the same reading, it is `w₁`. -/
private theorem eq_of_reading_eq [Finite (criticalPoints 𝓘(ℝ, E) f)] (h : Follows hc D μ w)
    {w₁ w₂ : hX.morseLatourCell c x}
    (hsub : ∀ q : criticalPoints 𝓘(ℝ, E) f, w₁ ∈ range (hX.morseLatourCellComp hc x q) →
      w ∈ range (hX.morseLatourCellComp hc x q))
    (hlt : ∀ i, f w₁.val.1 < c (μ i)) (heq : reading μ w₁ = reading μ w₂) : w₁ = w₂ := by
  obtain ⟨hl, he⟩ := Prod.ext_iff.1 heq
  refine morseLatourCell_eq_of_forall_exists_snd_apply_eq hc he fun i q hq hqi ↦ ?_
  -- The level `c i` lies above the last critical point of the chain, so in one of the gaps.
  have hcrit (j : Fin (n + 2)) : D.x j ∈ criticalPoints 𝓘(ℝ, E) f :=
    Fin.cases (hX.mem_criticalPoints_of_mem_unstableSet (D.mem 0).1)
      (fun i ↦ hX.mem_criticalPoints_of_mem_stableSet (D.mem i).2) j
  obtain ⟨j, hj⟩ := (h.mem_range_iff q).1 (hsub q hq)
  obtain ⟨k, hk₁, hk₂⟩ := Fin.exists_succ_lt_lt_castSucc (g := fun j ↦ f (D.x j)) (c := c i)
    (fun j ↦ (hc i ⟨_, hcrit j⟩).symm) (by rw [h.x_zero]; exact i.property)
    ((D.strictAnti_apply.antitone (Fin.le_last j.succ)).trans_lt (hj ▸ hqi))
  have hk := D.apply_m_mem_Ioo k
  rw [h.apply_m] at hk
  exact ⟨μ k, hlt k, congrFun hl k, fun q' hq' hmem ↦
    h.notMem_Ioo (hsub q' hq') k (ordConnected_Ioo.uIcc_subset ⟨hk₁, hk₂⟩ hk hmem)⟩

/-- **A half-trajectory near `w` breaks at a critical point of the chain exactly when its next point
comes from there.** This is the case of a critical point before the last. -/
private theorem mem_range_iff_snd_apply [Finite (criticalPoints 𝓘(ℝ, E) f)]
    (h : Follows hc D μ w)
    (hsub : ∀ q : criticalPoints 𝓘(ℝ, E) f, w' ∈ range (hX.morseLatourCellComp hc x q) →
      w ∈ range (hX.morseLatourCellComp hc x q))
    (hlt : ∀ i, f w'.val.1 < c (μ i)) {q : criticalPoints 𝓘(ℝ, E) f} {j : Fin n}
    (hj : D.x j.castSucc.succ = q) :
    w' ∈ range (hX.morseLatourCellComp hc x q) ↔
      w'.val.2 (μ j.succ) ∈ hX.flow.unstableSet (D.x j.succ.castSucc) := by
  have hqx : q ≠ x := fun hqx ↦ (D.strictAnti_apply (Fin.succ_pos j.castSucc)).ne (by
    simp only [hj, h.x_zero, hqx])
  have hI := D.apply_m_mem_Ioo j.succ
  rw [← Fin.succ_castSucc, hj] at hI ⊢
  rw [h.apply_m] at hI
  refine ⟨fun hw' ↦ ?_, mem_range_morseLatourCellComp_of_snd_apply_mem_unstableSet hc hqx⟩
  have hval : f (w'.val.2 (μ j.succ)) = c (μ j.succ) :=
    (hX.value_snd_apply_eq_max_of_mem_morseBrokenUnstableRecords
      (mem_morseLatourCell.1 w'.property) _).trans (max_eq_right (hlt _).le)
  obtain ⟨⟨a, b⟩, rfl⟩ := hw'
  rw [snd_apply_morseLatourCellComp_of_gt hc _ hI.2] at hval ⊢
  obtain ⟨r, hr, hb⟩ := exists_snd_apply_morseLatourCell_mem_unstableSet hc b ⟨μ j.succ, hI.2⟩
  rcases hr with rfl | hr
  · exact hb
  · -- Another break above this point would lie between consecutive critical points of the chain.
    refine absurd ⟨?_, ?_⟩ (h.notMem_Ioo
      (hsub r (mem_range_morseLatourCellComp_of_snd hc hr)) j.succ)
    · exact hI.1.trans_le (hval ▸ Flow.le_of_mem_unstableSet_of_antitone hb
        hX.mdifferentiable.continuous.continuousAt (hX.antitone_flow _))
    · rw [← Fin.succ_castSucc, hj]
      exact value_lt_of_mem_range_morseLatourCellComp hc hr

/-- **A half-trajectory near `w` breaks at the last critical point of the chain exactly when its end
comes from there.** -/
private theorem mem_range_iff_fst [Finite (criticalPoints 𝓘(ℝ, E) f)] (h : Follows hc D μ w)
    (hsub : ∀ q : criticalPoints 𝓘(ℝ, E) f, w' ∈ range (hX.morseLatourCellComp hc x q) →
      w ∈ range (hX.morseLatourCellComp hc x q))
    {q : criticalPoints 𝓘(ℝ, E) f} (hq : D.x (Fin.last (n + 1)) = q) :
    w' ∈ range (hX.morseLatourCellComp hc x q) ↔
      w'.val.1 ∈ hX.flow.unstableSet (D.x (Fin.last (n + 1))) := by
  have hqx : q ≠ x := fun hqx ↦ (D.strictAnti_apply (Fin.succ_pos (Fin.last n))).ne (by
    simp only [Fin.succ_last, hq, h.x_zero, hqx])
  rw [hq]
  refine ⟨fun hw' ↦ ?_, mem_range_morseLatourCellComp_of_fst_mem_unstableSet hc hqx⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := hw'
  rw [fst_morseLatourCellComp]
  obtain ⟨r, rfl | hr, hb⟩ := exists_fst_morseLatourCell_mem_unstableSet hc b
  · exact hb
  · -- No break of `w` lies below the last critical point of the chain.
    obtain ⟨j, hj⟩ := (h.mem_range_iff r).1 (hsub r (mem_range_morseLatourCellComp_of_snd hc hr))
    have := value_lt_of_mem_range_morseLatourCellComp hc hr
    rw [← hq, ← hj] at this
    exact absurd (D.strictAnti_apply.antitone (Fin.le_last j.succ)) this.not_ge

/-- The reading of an unbroken half-trajectory near `w` is the reading of a point of the unstable
manifold of `x`. -/
private theorem reading_mem (h : Follows hc D μ w) (hlt : ∀ i, f w'.val.1 < c (μ i))
    (hw' : w' ∉ hX.morseLatourCellBoundary c x) : reading μ w' ∈ D.unbrokenReadings := by
  refine D.mem_unbrokenReadings.2
    ⟨h.x_zero ▸ hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hw', fun i ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨t, ht⟩ := hX.exists_upperLevelPoint_eq_flow (c (μ i)) w'.val.1
    exact ⟨t, ht.symm.trans
      (hX.apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary hw' (μ i)).symm⟩
  · exact (hX.value_snd_apply_eq_max_of_mem_morseBrokenUnstableRecords
      (mem_morseLatourCell.1 w'.property) (μ i)).trans
        ((max_eq_right (hlt i).le).trans (h.apply_m i).symm)

include hf in
/-- The readings near that of `w` are limits of readings of unbroken half-trajectories. -/
private theorem eventually_reading_mem_closure (h : Follows hc D μ w) (hMS : hX.IsMorseSmale)
    (hlt : ∀ᶠ w' in 𝓝 w, ∀ i, f (w' : hX.morseLatourCell c x).val.1 < c (μ i)) :
    ∀ᶠ w' in 𝓝 w, reading μ w' ∈ closure D.unbrokenReadings := by
  filter_upwards [hlt.eventually_nhds] with w' hw'
  refine mem_closure_of_frequently_of_tendsto ?_ ((continuous_reading μ).tendsto w')
  exact ((mem_closure_iff_frequently.1
    (hMS.dense_compl_morseLatourCellBoundary hc hf x w')).and_eventually hw').mono
      fun w'' ⟨hub, hw''⟩ ↦ h.reading_mem hw'' hub

/-- Points on one orbit from `x`, with the end below the levels, are the reading of a
half-trajectory. -/
private theorem exists_reading_eq (h : Follows hc D μ w) {p : (Fin (n + 1) → M) × M}
    (hp : p ∈ D.unbrokenReadings) (hlt : ∀ i, f p.2 < c (μ i)) :
    ∃ w' : hX.morseLatourCell c x, reading μ w' = p := by
  obtain ⟨hz, horb⟩ := D.mem_unbrokenReadings.1 hp
  rw [h.x_zero] at hz
  have hcoe := hX.coe_morseLatourCellOfMemUnstableSet c hz
  refine ⟨hX.morseLatourCellOfMemUnstableSet c hz,
    Prod.ext (funext fun i ↦ ?_) (congrArg Prod.fst hcoe)⟩
  obtain ⟨⟨t, ht⟩, hfi⟩ := horb i
  refine (congrFun (congrArg Prod.snd hcoe) (μ i)).trans ?_
  exact hX.upperLevelPoint_eq_of_apply_eq_max hz (μ i).property ht
    (hfi.trans ((h.apply_m i).trans (max_eq_right (hlt i).le).symm))

end Follows

include hf hdense in
/-- Let the chain `D` start at `x`, let the points of the half-trajectory `w` on the levels
`c (μ i)` lie on trajectories between consecutive critical points of `D`, and let the end of `w`
come from the last one. Then `w` breaks only at critical points of `D`. -/
private theorem exists_x_succ_eq_of_mem_range {w : hX.morseLatourCell c x}
    {D : MorseBoxChain hX n} {μ : Fin (n + 1) → c ⁻¹' Iio (f x)} (hx0 : D.x 0 = x)
    (hy : w.val.1 ∈ hX.flow.unstableSet (D.x (Fin.last (n + 1))))
    (hm : ∀ i, w.val.2 (μ i) ∈
      hX.flow.unstableSet (D.x i.castSucc) ∩ hX.flow.stableSet (D.x i.succ))
    {q : criticalPoints 𝓘(ℝ, E) f} (hq : w ∈ range (hX.morseLatourCellComp hc x q)) :
    ∃ j : Fin (n + 1), D.x j.succ = q := by
  have := hf.finite_criticalPoints.to_subtype
  by_contra! hno
  have hqx : f q < f (D.x 0) := by
    rw [hx0]
    exact value_lt_of_mem_range_morseLatourCellComp hc hq
  obtain ⟨⟨a, b⟩, rfl⟩ := hq
  -- The points of the second factor come from `q` or from below.
  have hle {r z : M} (hz' : z ∈ hX.flow.unstableSet r) (hr : ∃ r' : criticalPoints 𝓘(ℝ, E) f,
      (r' = q ∨ b ∈ range (hX.morseLatourCellComp hc q r')) ∧ z ∈ hX.flow.unstableSet r') :
      f r ≤ f q := by
    obtain ⟨r', hr', hzr'⟩ := hr
    obtain rfl : r = r' := by_contra fun hne ↦
      (Flow.disjoint_unstableSet hne).notMem_of_mem_left hz' hzr'
    exact hr'.elim (fun h ↦ h ▸ le_rfl) fun h ↦
      (value_lt_of_mem_range_morseLatourCellComp hc h).le
  -- So `q` lies in some gap of the chain, or at its lower end.
  have hlast : f (D.x (Fin.last (n + 1))) ≤ f q := hle hy (by
    rw [fst_morseLatourCellComp]
    exact exists_fst_morseLatourCell_mem_unstableSet hc b)
  obtain ⟨i, hi₂, hi₁⟩ :=
    Fin.exists_not_castSucc_and_succ (fun j ↦ f (D.x j) ≤ f q) hqx.not_ge hlast
  replace hi₂ := not_le.1 hi₂
  rcases (hc (μ i) q).lt_or_gt with hlt | hgt
  · -- Below `q` the point in the gap belongs to the second factor.
    have hmi := (hm i).1
    rw [snd_apply_morseLatourCellComp_of_gt hc _ hlt] at hmi
    exact hi₂.not_ge (hle hmi (exists_snd_apply_morseLatourCell_mem_unstableSet hc b _))
  · -- Above `q` it belongs to the first factor, whose points go to `q` or stop above.
    have hmi := (hm i).2
    rw [snd_apply_morseLatourCellComp_of_lt hc _ hgt] at hmi
    have hd := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense q)
    obtain ⟨_, r, -, hr, -, har⟩ := exists_morseLevelPoint_mem_unstableSet_inter_stableSet hc
      (hdense q) hf a ⟨hgt, (μ i).property⟩ fun q' hq' ↦ absurd hq'.symm (hc (μ i) q')
    have hlev := hX.morseLevelPoint_apply_level hf hd
      (mem_morseBrokenTrajectorySpace.1 a.property).2 ⟨μ i, hgt, (μ i).property⟩
    simp only [domRestrict_apply] at hlev
    rw [hlev] at har
    have hri : D.x i.succ = r := by_contra fun hne ↦
      (Flow.disjoint_stableSet hne).notMem_of_mem_left hmi har.2
    rcases hr with rfl | hr
    · exact hno i hri
    · exact ((value_mem_Ioo_of_mem_range_morseBrokenTrajectorySpaceComp hc hr).1.trans_le
        (hri ▸ hi₁)).false

include hf hdense in
/-- **Every broken half-trajectory is followed by a chain of Morse boxes.** -/
private theorem exists_follows {w : hX.morseLatourCell c x}
    (hw : w ∈ hX.morseLatourCellBoundary c x) :
    ∃ (n : ℕ) (D : MorseBoxChain hX n) (μ : Fin (n + 1) → c ⁻¹' Iio (f x)), Follows hc D μ w := by
  have := hf.finite_criticalPoints.to_subtype
  obtain ⟨k, xs, zs, hx0, hcrit, hne, hz, hy, hrec⟩ :=
    hX.mem_morseBrokenUnstableRecords.1 (mem_morseLatourCell.1 w.property)
  obtain _ | n := k
  · exact absurd (hX.mem_morseUnstableRecords_of_chain_zero (fun i ↦ i.property) hx0 hy hrec)
      (mem_morseLatourCellBoundary.1 hw)
  have hanti := hX.strictAnti_apply_of_chain hne hz
  have hcrit (j) : xs j ∈ criticalPoints 𝓘(ℝ, E) f :=
    mem_criticalPoints_iff_mfderiv_eq_zero.2 (hcrit j)
  -- A level in each gap of the chain.
  choose μ hμ using fun i : Fin (n + 1) ↦ exists_mem_Ioo_of_Ioo_subset_closure_range
    (hanti i.castSucc_lt_succ) ((Ioo_subset_Ioo_right (hx0 ▸ hanti.antitone (Fin.zero_le _))).trans
      (hdense ⟨_, hcrit i.succ⟩))
  have hμx (i) : c (μ i) < f x := by
    rw [← hx0]
    exact (hμ i).2.trans_le (hanti.antitone (Fin.zero_le _))
  have hm (i : Fin (n + 1)) : w.val.2 ⟨μ i, hμx i⟩ ∈
      hX.flow.unstableSet (xs i.castSucc) ∩ hX.flow.stableSet (xs i.succ) := by
    obtain ⟨hval, h⟩ := hrec ⟨μ i, hμx i⟩
    have hyi := hX.apply_flow_le_of_chain hz hy i.succ 0
    rw [Flow.map_zero_apply] at hyi
    replace hval : f (w.val.2 ⟨μ i, hμx i⟩) = c (μ i) :=
      hval.trans (max_eq_right (hyi.trans (hμ i).1.le))
    obtain ⟨j, t, ht⟩ : ∃ j t, hX.flow t (zs j) = w.val.2 ⟨μ i, hμx i⟩ := by
      refine h.resolve_right fun ⟨t, ht⟩ ↦ ?_
      have := hX.apply_flow_le_of_chain hz hy i.succ t
      rw [ht, hval] at this
      exact absurd (hμ i).1 this.not_gt
    obtain ⟨t, ht⟩ := hX.exists_flow_eq_of_mem_Ioo hz
      (w := fun _ : Unit ↦ w.val.2 ⟨μ i, hμx i⟩) (c := fun _ ↦ c (μ i))
      (fun _ ↦ ⟨hval, j, t, ht⟩) (i := ()) (hμ i)
    exact ht ▸ hX.flow.isInvariant_unstableSet_inter_stableSet _ _ t (hz i)
  obtain ⟨D, rfl, hDm⟩ := hX.exists_morseBoxChain hf hm hne
  refine ⟨n, D, fun i ↦ ⟨μ i, hμx i⟩, hx0, hy, fun i ↦ (congrFun hDm i).symm, fun q ↦
    ⟨fun hq ↦ ?_, ?_⟩⟩
  · exact exists_x_succ_eq_of_mem_range hf hc hdense hx0 hy hm hq
  · rintro ⟨j, hj⟩
    have hqx : q ≠ x := fun hqx ↦ (hanti (Fin.succ_pos j)).ne (by simp only [hj, hx0, hqx])
    induction j using Fin.lastCases with
    | last => exact mem_range_morseLatourCellComp_of_fst_mem_unstableSet hc hqx (hj ▸ hy)
    | cast j =>
      refine mem_range_morseLatourCellComp_of_snd_apply_mem_unstableSet hc hqx
        (i := ⟨μ j.succ, hμx j.succ⟩) ?_
      rw [← hj, Fin.succ_castSucc]
      exact (hm j.succ).1

include hf hc in
/-- **Coordinates near a broken half-trajectory.** Let `D` be a chain of Morse boxes following a
half-trajectory `w` with `n + 1` breaks. On a compact neighbourhood `N` of `w` there is a continuous
injective map `Ξ` with `Ξ w = 0`, whose first coordinates are nonnegative. A half-trajectory in `N`
breaks only where `w` does, and it breaks there exactly when the corresponding coordinate vanishes.
All small coordinates `s` with positive first coordinates are those of a half-trajectory `Λ s`,
which tends to `w`. The end of a half-trajectory in `N` is a function `G` of its coordinates. This
function is `C¹` at `0`, and its derivative along the stratum, the directions in `F`, reaches the
tangent space of the unstable manifold containing the end of `w`. -/
private theorem exists_coordinates (hMS : hX.IsMorseSmale) [Countable ι]
    {w : hX.morseLatourCell c x} {D : MorseBoxChain hX n} {μ : Fin (n + 1) → c ⁻¹' Iio (f x)}
    (h : Follows hc D μ w)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F + (n + 1) = manifoldMorseIndex 𝓘(ℝ, E) f x) :
    ∃ (Ξ : hX.morseLatourCell c x → (Fin (n + 1) → ℝ) × F) (N : Set (hX.morseLatourCell c x))
      (Λ : (Fin (n + 1) → ℝ) × F → hX.morseLatourCell c x) (G : (Fin (n + 1) → ℝ) × F → M),
      N ∈ 𝓝 w ∧ IsCompact N ∧ ContinuousOn Ξ N ∧ InjOn Ξ N ∧ Ξ w = 0 ∧
      (∀ w' ∈ N, (∀ j, 0 ≤ (Ξ w').1 j) ∧ (∀ q : criticalPoints 𝓘(ℝ, E) f,
        w' ∈ range (hX.morseLatourCellComp hc x q) → w ∈ range (hX.morseLatourCellComp hc x q)) ∧
        (∀ (q : criticalPoints 𝓘(ℝ, E) f) (j : Fin (n + 1)), D.x j.succ = q →
          (w' ∈ range (hX.morseLatourCellComp hc x q) ↔ (Ξ w').1 j = 0)) ∧
        w'.val.1 = G (Ξ w')) ∧
      Tendsto Λ (𝓝[{s | ∀ j, 0 < s.1 j}] 0) (𝓝 w) ∧
      (∀ᶠ s in 𝓝[{s | ∀ j, 0 < s.1 j}] 0, Ξ (Λ s) = s) ∧
      ContMDiffAt 𝓘(ℝ, (Fin (n + 1) → ℝ) × F) 𝓘(ℝ, E) 1 G 0 ∧
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          (hX.flow.unstableSet (D.x (Fin.last (n + 1)))) w.val.1) ≤
        LinearMap.range (((mfderiv 𝓘(ℝ, (Fin (n + 1) → ℝ) × F) 𝓘(ℝ, E) G 0).toLinearMap :
          (Fin (n + 1) → ℝ) × F →ₗ[ℝ] E).comp (.inr ℝ (Fin (n + 1) → ℝ) F)) := by
  have := hf.finite_criticalPoints.to_subtype
  have := hMS.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) x
  have hfc : Continuous f := hX.mdifferentiable.continuous
  have hcont := continuous_reading (hX := hX) (x := x) μ
  have hread : Tendsto (reading μ) (𝓝 w) (𝓝 (D.m, w.val.1)) := h.reading_eq ▸ hcont.tendsto w
  obtain ⟨U, hU, Ξ, L, hΞ, hinv, hpar, hL, hΞL, hLu, hLd, hLt⟩ :=
    D.exists_coordinates_closure_unbrokenReadings hf hMS h.fst_mem (F := F)
      (by rw [h.x_zero]; exact hF)
  have hlt : ∀ᶠ p in 𝓝 (D.m, w.val.1), ∀ i, f p.2 < c (μ i) := by
    refine eventually_all.2 fun i ↦ ((hfc.comp continuous_snd).tendsto _).eventually
      (gt_mem_nhds ?_)
    simpa only [comp_apply, ← h.apply_m] using h.apply_fst_lt i
  have hcl := h.eventually_reading_mem_closure hf hMS (hread.eventually hlt)
  obtain ⟨N, hN, hNsub, hNc⟩ := local_compact_nhds (inter_mem
    (hMS.eventually_forall_mem_range_imp_mem_range_morseLatourCellComp hc hf w)
    (inter_mem (hread hU) (inter_mem hcl (hread.eventually hlt))))
  -- The half-trajectories with given small coordinates.
  have : Nonempty (hX.morseLatourCell c x) := ⟨w⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (Fin (n + 1) → ℝ) × F → hX.morseLatourCell c x,
      ∀ᶠ s in 𝓝[{s | ∀ j, 0 < s.1 j}] 0, reading μ (Λ s) = L s := by
    refine (skolem (P := fun (s : (Fin (n + 1) → ℝ) × F) w' ↦ reading μ w' = L s)).1 ?_
    filter_upwards [hLu, nhdsWithin_le_nhds (hL.eventually hlt)] with s hs hs'
    exact h.exists_reading_eq hs hs'
  have hL0 : L 0 = reading μ w := h.reading_eq ▸ eq_of_tendsto_nhds hL
  refine ⟨fun w' ↦ Ξ (reading μ w'), N, Λ, fun s ↦ (L s).2, hN, hNc,
    hΞ.comp hcont.continuousOn fun w' hw' ↦ (hNsub hw').2.1, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_,
    (congrArg Ξ hL0).symm.trans hΞL.self_of_nhds, fun w' hw' ↦ ?_, ?_, ?_, hLd, hLt⟩
  · obtain ⟨hsub, hU₁, hcl₁, hlt₁⟩ := hNsub hw₁
    obtain ⟨-, hU₂, hcl₂, -⟩ := hNsub hw₂
    exact h.eq_of_reading_eq hsub hlt₁ (hinv.injOn ⟨hU₁, hcl₁⟩ ⟨hU₂, hcl₂⟩ heq)
  · obtain ⟨hsub, hU', hcl', hlt'⟩ := hNsub hw'
    obtain ⟨hnn, hcast, hlast⟩ := hpar _ ⟨hU', hcl'⟩
    refine ⟨hnn, hsub, fun q j hj ↦ ?_, (congrArg Prod.snd (hinv ⟨hU', hcl'⟩)).symm⟩
    induction j using Fin.lastCases with
    | last => exact (h.mem_range_iff_fst hsub hj).trans hlast.symm
    | cast j => exact (h.mem_range_iff_snd_apply hsub hlt' hj).trans (hcast j).symm
  · -- Only `w` has the reading of `w`, so `Λ` tends to `w` by compactness.
    exact isCompact_univ.tendsto_nhds_of_unique_preimage hcont.continuousOn
      (fun v _ hv ↦ (h.eq_of_reading_eq (fun _ hq ↦ hq) (hread.eventually hlt).self_of_nhds
        hv.symm).symm) (.of_forall fun _ ↦ mem_univ _) (h.reading_eq ▸
          (hL.mono_left nhdsWithin_le_nhds).congr' (hΛ.mono fun _ hs ↦ hs.symm))
  · filter_upwards [hΛ, nhdsWithin_le_nhds hΞL] with s hs hs'
    rw [hs]
    exact hs'

include hf in
/-- The unstable manifold of `x` near one of its points `y`, parametrized by a map `G` on
`ℝ^κ × F` that ignores the depth coordinates in `ℝ^κ`. The map `ρ` is the inverse coordinate, and
the derivative of `G` along `F` reaches the tangent space of the unstable manifold at `y`. -/
private theorem exists_parametrization_unstableSet (κ : Type*) [Fintype κ] {y : M}
    (hy : y ∈ hX.flow.unstableSet x) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hF : finrank ℝ F = manifoldMorseIndex 𝓘(ℝ, E) f x) :
    ∃ (V : Set M) (ρ : M → F) (G : (κ → ℝ) × F → M), IsOpen V ∧ y ∈ V ∧ ContinuousOn ρ V ∧
      ρ y = 0 ∧ ContMDiffAt 𝓘(ℝ, (κ → ℝ) × F) 𝓘(ℝ, E) 1 G 0 ∧ G 0 = y ∧
      (∀ᶠ s in 𝓝 0, G s ∈ hX.flow.unstableSet x ∧ ρ (G s) = s.2) ∧
      (∀ z ∈ V ∩ hX.flow.unstableSet x, G (0, ρ z) = z) ∧
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet x) y) ≤
        LinearMap.range (((mfderiv 𝓘(ℝ, (κ → ℝ) × F) 𝓘(ℝ, E) G 0).toLinearMap :
          (κ → ℝ) × F →ₗ[ℝ] E).comp (.inr ℝ (κ → ℝ) F)) := by
  obtain ⟨L, q, hL, hyq, hq, hs⟩ := hX.exists_isSliceChart_unstableSet hf
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property) hy
  obtain ⟨ρ, G, hρ, hρ0, hG, hGu, hGρ, hGt⟩ := hs.exists_parametrization
    (IsManifold.maximalAtlas_subset_of_le (n := ∞) (m := 1) (by simp) hq) one_ne_zero hyq hy
    (hF.trans hL.symm)
  have hsnd : HasMFDerivAt 𝓘(ℝ, (κ → ℝ) × F) 𝓘(ℝ, F) Prod.snd 0
      (ContinuousLinearMap.snd ℝ (κ → ℝ) F) := hasFDerivAt_snd.hasMFDerivAt
  refine ⟨q.source, ρ, G ∘ Prod.snd, q.open_source, hyq, hρ, hρ0,
    hG.comp 0 contDiff_snd.contMDiff.contMDiffAt, ?_,
    (continuous_snd.tendsto (0 : (κ → ℝ) × F)).eventually hGu, hGρ, ?_⟩
  · simpa only [comp_apply, Prod.snd_zero, hρ0] using hGρ y ⟨hyq, hy⟩
  · rw [((hG.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp 0 hsnd).mfderiv]
    exact hGt

public section

namespace IsMorseSmale

include hf hc hdense in
/-- Near an unbroken half-trajectory a Latour cell is a ball, a corner ball without depth
coordinates, and the ends parametrize the unstable manifold of `x`. -/
private theorem exists_isCornerChartAt_of_notMem_morseLatourCellBoundary
    (h : hX.IsMorseSmale) [Countable ι] {w : hX.morseLatourCell c x}
    (hw : w ∉ hX.morseLatourCellBoundary c x) (κ : Type*) [IsEmpty κ] [Fintype κ]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F = manifoldMorseIndex 𝓘(ℝ, E) f x) :
    ∃ (O : Set (hX.morseLatourCell c x)) (δ : ℝ) (χ : O ≃ₜ cornerBall κ F δ)
      (G : (κ → ℝ) × F → M), O ⊆ (hX.morseLatourCellBoundary c x)ᶜ ∧
      IsCornerChartAt 𝓘(ℝ, E) χ w (fun w' ↦ w'.val.1) G ∧
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet x) w.val.1) ≤
        LinearMap.range (((mfderiv 𝓘(ℝ, (κ → ℝ) × F) 𝓘(ℝ, E) G 0).toLinearMap :
          (κ → ℝ) × F →ₗ[ℝ] E).comp (.inr ℝ (κ → ℝ) F)) := by
  have := hf.finite_criticalPoints.to_subtype
  have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) x
  have hend : Continuous fun v : hX.morseLatourCell c x ↦ v.val.1 :=
    continuous_fst.comp continuous_subtypeVal
  have hy := hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hw
  obtain ⟨V, ρ, G, hV, hyV, hρ, hρ0, hG, hG0, hGu, hGρ, hGt'⟩ :=
    hX.exists_parametrization_unstableSet hf κ hy hF
  have hGt : Tendsto G (𝓝 0) (𝓝 w.val.1) := hG0 ▸ hG.continuousAt.tendsto
  obtain ⟨N, hN, hNsub, hNc⟩ := local_compact_nhds (inter_mem
    ((h.isClosed_morseLatourCellBoundary hc hf hdense).isOpen_compl.mem_nhds hw)
    (hend.continuousAt.preimage_mem_nhds (hV.mem_nhds hyV)))
  have hmem {v : hX.morseLatourCell c x} (hv : v ∈ N) :
      v.val.1 ∈ V ∩ hX.flow.unstableSet x :=
    ⟨(hNsub hv).2, hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary (hNsub hv).1⟩
  -- An unbroken half-trajectory is determined by its end.
  have heq {v v' : hX.morseLatourCell c x} (hv : v ∉ hX.morseLatourCellBoundary c x)
      (hvv' : v.val.1 = v'.val.1) : v = v' :=
    morseLatourCell_eq_of_forall_exists_snd_apply_eq hc hvv' fun _ q ⟨ab, hab⟩ ↦ absurd (hab ▸
      hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense q) ab) hv
  have : Nonempty (hX.morseLatourCell c x) := ⟨w⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (κ → ℝ) × F → hX.morseLatourCell c x,
      ∀ᶠ s in 𝓝[{s | ∀ j, 0 < s.1 j}] 0, (Λ s).val.1 = G s :=
    (skolem (P := fun (s : (κ → ℝ) × F) (v : hX.morseLatourCell c x) ↦ v.val.1 = G s)).1
      (nhdsWithin_le_nhds (hGu.mono fun s hs ↦ ⟨hX.morseLatourCellOfMemUnstableSet c hs.1,
        congrArg Prod.fst (hX.coe_morseLatourCellOfMemUnstableSet c hs.1)⟩))
  obtain ⟨O, δ, χ, hO, hwO, hON, -, hχ⟩ := exists_homeomorph_cornerBall_of_injOn (ι := κ)
    (Ξ := fun v : hX.morseLatourCell c x ↦ ((0 : κ → ℝ), ρ v.val.1)) (Λ := Λ) hN hNc
    (continuousOn_const.prodMk (hρ.comp (f := fun v : hX.morseLatourCell c x ↦ v.val.1)
      hend.continuousOn fun v hv ↦ (hNsub hv).2))
    (fun v hv v' hv' hvv' ↦ heq (hNsub hv).1 ((hGρ _ (hmem hv)).symm.trans
      ((congrArg G hvv').trans (hGρ _ (hmem hv'))))) (fun _ _ _ ↦ le_rfl)
    (isCompact_univ.tendsto_nhds_of_unique_preimage hend.continuousOn
      (fun v _ hv ↦ (heq hw hv.symm).symm) (.of_forall fun _ ↦ mem_univ _)
      ((hGt.mono_left nhdsWithin_le_nhds).congr' (hΛ.mono fun _ hs ↦ hs.symm)))
    (by
      filter_upwards [hΛ, nhdsWithin_le_nhds hGu] with s hs hs'
      exact Prod.ext (Subsingleton.elim _ _) ((congrArg ρ hs).trans hs'.2))
  exact ⟨O, δ, χ, G, fun v hv ↦ (hNsub (hON hv)).1, ⟨hO, hwO, (hχ _).trans (Prod.ext rfl hρ0), hG,
    fun v ↦ (hχ v).symm ▸ (hGρ _ (hmem (hON v.property))).symm⟩, hGt'⟩

include hf hdense in
/-- **The Latour cells are manifolds with corners.** Let `X` satisfy the Morse–Smale condition, and
record broken half-trajectories on countably many levels that avoid the critical values and are
dense between `f x` and every lower critical value. Near every half-trajectory `w` leaving `x`, the
Latour cell `Ū(x)` is homeomorphic to a corner ball `[0, δ)^k × B(0, δ)` in `ℝ^k × ℝ^m`, where `k`
is the number of breaks of `w` and `m + k = ind x`.

* A half-trajectory near `w` breaks only at breaks `q` of `w`, and it breaks at `q` exactly when its
  coordinate at `q` vanishes.
* In this chart the end of a half-trajectory is the restriction of a map `G` of class `C¹` at the
  centre. The derivative of `G` along the stratum of `w`, the directions in `ℝ^m`, reaches the
  tangent space of the unstable manifold containing the end of `w`. -/
theorem exists_isCornerChartAt_morseLatourCell (h : hX.IsMorseSmale) [Countable ι]
    (w : hX.morseLatourCell c x)
    [Fintype {q : criticalPoints 𝓘(ℝ, E) f // w ∈ range (hX.morseLatourCellComp hc x q)}] :
    ∃ (m : ℕ) (O : Set (hX.morseLatourCell c x)) (δ : ℝ)
      (χ : O ≃ₜ cornerBall {q : criticalPoints 𝓘(ℝ, E) f //
        w ∈ range (hX.morseLatourCellComp hc x q)} (EuclideanSpace ℝ (Fin m)) δ)
      (G : ({q : criticalPoints 𝓘(ℝ, E) f // w ∈ range (hX.morseLatourCellComp hc x q)} → ℝ) ×
        EuclideanSpace ℝ (Fin m) → M),
      m + Fintype.card {q : criticalPoints 𝓘(ℝ, E) f //
          w ∈ range (hX.morseLatourCellComp hc x q)} = manifoldMorseIndex 𝓘(ℝ, E) f x ∧
      IsCornerChartAt 𝓘(ℝ, E) χ w (fun w' ↦ w'.val.1) G ∧
      (∀ w' ∈ O, ∀ q : criticalPoints 𝓘(ℝ, E) f,
        w' ∈ range (hX.morseLatourCellComp hc x q) →
          w ∈ range (hX.morseLatourCellComp hc x q)) ∧
      (∀ (w' : O) (q : {q : criticalPoints 𝓘(ℝ, E) f //
          w ∈ range (hX.morseLatourCellComp hc x q)}),
        w'.val ∈ range (hX.morseLatourCellComp hc x q) ↔ (χ w').val.1 q = 0) ∧
      ∀ q : M, w.val.1 ∈ hX.flow.unstableSet q →
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) w.val.1) ≤
          LinearMap.range (((mfderiv 𝓘(ℝ, ({q : criticalPoints 𝓘(ℝ, E) f //
            w ∈ range (hX.morseLatourCellComp hc x q)} → ℝ) × EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E)
              G 0).toLinearMap : _ →ₗ[ℝ] E).comp (.inr ℝ _ (EuclideanSpace ℝ (Fin m)))) := by
  by_cases hw : w ∈ hX.morseLatourCellBoundary c x
  swap
  · have hno {w' : hX.morseLatourCell c x} (hw' : w' ∉ hX.morseLatourCellBoundary c x)
        (q : criticalPoints 𝓘(ℝ, E) f) : w' ∉ range (hX.morseLatourCellComp hc x q) :=
      fun ⟨ab, hab⟩ ↦ hw' (hab ▸
        hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense q) ab)
    have : IsEmpty {q : criticalPoints 𝓘(ℝ, E) f // w ∈ range (hX.morseLatourCellComp hc x q)} :=
      ⟨fun q ↦ hno hw q q.property⟩
    obtain ⟨O, δ, χ, G, hsub, hχ, hG⟩ :=
      h.exists_isCornerChartAt_of_notMem_morseLatourCellBoundary hf hc hdense hw
        {q : criticalPoints 𝓘(ℝ, E) f // w ∈ range (hX.morseLatourCellComp hc x q)}
        (F := EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))) finrank_euclideanSpace_fin
    refine ⟨_, O, δ, χ, G, by rw [Fintype.card_of_isEmpty, add_zero], hχ,
      fun w' hw' q hq ↦ absurd hq (hno (hsub hw') q), fun _ q ↦ isEmptyElim q, fun q hq ↦ ?_⟩
    obtain rfl : q = x := by_contra fun hne ↦ (Flow.disjoint_unstableSet hne).notMem_of_mem_left hq
      (hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hw)
    exact hG
  obtain ⟨n, D, μ, hD⟩ := exists_follows hf hc hdense hw
  obtain ⟨e, he⟩ :=
    MorseBoxChain.exists_equiv_of_injective (g := fun j ↦ j) injective_id hD.mem_range_iff
  have hcard := (Fintype.card_congr e).symm.trans (Fintype.card_fin (n + 1))
  have hle := h.add_manifoldMorseIndex_le_of_chain hf hD.x_zero rfl D.ne D.mem
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_right _ _).trans hle)
  obtain ⟨Ξ, N, Λ, G, hN, hNc, hcont, hinj, hΞw, hprop, hΛ, hΞΛ, hG, hGt⟩ :=
    exists_coordinates hf hc h hD (F := EuclideanSpace ℝ (Fin m))
      (by rw [finrank_euclideanSpace_fin, hm])
  -- Index the gluing parameters by the breaks.
  obtain ⟨O, δ, χ, hO, hwO, hON, -, hχ⟩ := exists_homeomorph_cornerBall_of_injOn hN hNc
    hcont hinj (fun w' hw' ↦ (hprop w' hw').1) hΛ hΞΛ
  have hC : IsCornerChartAt 𝓘(ℝ, E) χ w (fun w' ↦ w'.val.1) G :=
    ⟨hO, hwO, (hχ _).trans hΞw, hG, fun w' ↦ hχ w' ▸ (hprop w' (hON w'.property)).2.2.2⟩
  refine ⟨m, O, δ, χ.trans (cornerBallCongr e δ), _, by rw [hcard, hm], hC.trans_cornerBallCongr e,
    fun w' hw' ↦ (hprop w' (hON hw')).2.1, fun w' q ↦ ?_, fun q hq ↦ ?_⟩
  · rw [Homeomorph.trans_apply, coe_cornerBallCongr_apply, hχ]
    exact (hprop w' (hON w'.property)).2.2.1 q _ (by rw [he, e.apply_symm_apply])
  · obtain rfl : q = D.x (Fin.last (n + 1)) := by_contra fun hne ↦
      (Flow.disjoint_unstableSet hne).notMem_of_mem_left hq hD.fst_mem
    exact hGt.trans_eq (hC.range_mfderiv_reindex_comp_inr e).symm

include hf hc hdense in
/-- Around every half-trajectory `w`, the corner chart of
`exists_isCornerChartAt_morseLatourCell` carries `∂Ū(x)` onto the faces of the corner ball. -/
private theorem exists_homeomorph_cornerBall_mem_morseLatourCellBoundary_iff (h : hX.IsMorseSmale)
    [Countable ι] (w : hX.morseLatourCell c x) :
    ∃ (m : ℕ) (O : Set (hX.morseLatourCell c x)) (δ : ℝ)
      (χ : O ≃ₜ cornerBall {q : criticalPoints 𝓘(ℝ, E) f //
        w ∈ range (hX.morseLatourCellComp hc x q)} (EuclideanSpace ℝ (Fin m)) δ),
      m + Nat.card {q : criticalPoints 𝓘(ℝ, E) f //
          w ∈ range (hX.morseLatourCellComp hc x q)} = manifoldMorseIndex 𝓘(ℝ, E) f x ∧
      IsOpen O ∧ w ∈ O ∧
      ∀ w' : O, w'.val ∈ hX.morseLatourCellBoundary c x ↔ ∃ q, (χ w').val.1 q = 0 := by
  have := hf.finite_criticalPoints.to_subtype
  cases nonempty_fintype {q : criticalPoints 𝓘(ℝ, E) f //
    w ∈ range (hX.morseLatourCellComp hc x q)}
  obtain ⟨m, O, δ, χ, G, hm, hC, hsub, hχ, -⟩ :=
    h.exists_isCornerChartAt_morseLatourCell hf hc hdense w
  refine ⟨m, O, δ, χ, by rwa [Nat.card_eq_fintype_card], hC.isOpen, hC.mem, fun w' ↦ ?_⟩
  exact ((Set.ext_iff.1 (hX.morseLatourCellBoundary_eq_iUnion_range hc x hdense) _).trans
    mem_iUnion).trans ⟨fun ⟨q, hq⟩ ↦ ⟨⟨q, hsub w' w'.property q hq⟩, (hχ w' _).1 hq⟩,
      fun ⟨q, hq⟩ ↦ ⟨q, (hχ w' q).2 hq⟩⟩

include hf hc hdense in
/-- **The boundary of a Latour cell is locally collared**, in every index: each broken
half-trajectory has an open neighbourhood `U` in `∂Ū(x)` with a collar, an open embedding
`U × [0, 1) → Ū(x)` which is the inclusion at depth `0`, whose points of positive depth are
unbroken. In a corner chart, `∂Ū(x)` consists of the faces of the corner ball. -/
theorem isLocallyCollared_morseLatourCellBoundary (h : hX.IsMorseSmale) [Countable ι] :
    IsLocallyCollared (Subtype.val : hX.morseLatourCellBoundary c x → hX.morseLatourCell c x) := by
  refine isLocallyCollared_iff.2 fun w ↦ ?_
  have := hf.finite_criticalPoints.to_subtype
  obtain ⟨m, O, δ, χ, -, hO, hwO, hB⟩ :=
    h.exists_homeomorph_cornerBall_mem_morseLatourCellBoundary_iff hf hc hdense w.val
  exact ⟨_, hO.preimage continuous_subtypeVal, hwO,
    hO.exists_isCollar_of_homeomorph_cornerBall χ hB⟩

include hf hc hdense in
/-- **The boundary of a Latour cell is a manifold of dimension `ind x - 1`**, in every index. For
countably many levels that avoid the critical values and are dense between `f x` and every lower
critical value, the boundary `∂Ū(x)` of the Latour cell of `x`, the half-trajectories that break, is
a topological manifold modelled on `ℝᵈ` with `d + 1 = ind x`, also at the half-trajectories that
break more than once: in a corner chart, `∂Ū(x)` consists of the faces of the corner ball, and
projecting the corner along its diagonal straightens them. When `ind x = 0` the boundary is empty,
and every `d` serves. -/
theorem nonempty_chartedSpace_morseLatourCellBoundary (h : hX.IsMorseSmale) [Countable ι] {d : ℕ}
    (hd : 0 < manifoldMorseIndex 𝓘(ℝ, E) f x → d + 1 = manifoldMorseIndex 𝓘(ℝ, E) f x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) (hX.morseLatourCellBoundary c x)) := by
  have := hf.finite_criticalPoints.to_subtype
  refine nonempty_chartedSpace_of_forall_exists_mem_source fun w ↦ ?_
  obtain ⟨m, O, δ, χ, hm, hO, hwO, hB⟩ :=
    h.exists_homeomorph_cornerBall_mem_morseLatourCellBoundary_iff hf hc hdense w.val
  -- `w` breaks somewhere, so the corner has positive codimension.
  have : Nonempty {q : criticalPoints 𝓘(ℝ, E) f //
      w.val ∈ range (hX.morseLatourCellComp hc x q)} :=
    ((hB ⟨w, hwO⟩).1 w.property).nonempty
  have hk := Nat.card_pos (α := {q : criticalPoints 𝓘(ℝ, E) f //
    w.val ∈ range (hX.morseLatourCellComp hc x q)})
  exact hO.exists_openPartialHomeomorph_of_homeomorph_cornerBall χ hB
    (by rw [finrank_euclideanSpace_fin]; omega) hwO

/-- **The boundary of a Latour cell is collared**, in every index. Let `X` satisfy the Morse–Smale
condition, and record broken half-trajectories on countably many levels `c i` that avoid the
critical values and are dense between `f x` and every lower critical value. Then the boundary
`∂Ū(x)` of the Latour cell of `x`, its half-trajectories that break, has a collar: an open embedding
`∂Ū(x) × [0, 1) → Ū(x)` which is the inclusion at depth `0`. -/
theorem isCollared_morseLatourCellBoundary [Countable ι] (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    {x : criticalPoints 𝓘(ℝ, E) f}
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c)) :
    IsCollared (Subtype.val : hX.morseLatourCellBoundary c x → hX.morseLatourCell c x) := by
  have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) x
  have : CompactSpace (hX.morseLatourCellBoundary c x) :=
    isCompact_iff_compactSpace.1 (h.isClosed_morseLatourCellBoundary hc hf hdense).isCompact
  exact (h.isLocallyCollared_morseLatourCellBoundary hf hc hdense).isCollared
    Subtype.val_injective

end IsMorseSmale

end

end IsAdaptedPseudoGradient

end TauCeti
