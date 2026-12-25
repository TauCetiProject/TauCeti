/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Geometry.Manifold.Corners.CornerBall
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Boundary.Collar.Brown
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Breaks
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Breaks
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Equations
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Face
import TauCeti.Topology.Order.OrderClosed

/-!
# The Latour cells are manifolds with corners

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and record broken half-trajectories on countably many
levels `c i` that avoid the critical values and are dense between them. For a critical point `x`,
let `Ū(x)` be its Latour cell, the compactified unstable manifold of `x`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`), and `∂Ū(x)` its boundary, the half-trajectories
that break (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBoundary`).

This file charts `Ū(x)` near every point, in every index. If `w` breaks at exactly `k` critical
points, an open neighbourhood of `w` is homeomorphic to the corner ball `[0, δ)^k × B(0, δ)` in
`ℝ^k × ℝ^m` with `m = ind x - k`, where the coordinates in `[0, δ)` belong to the breaks of `w`, and
a half-trajectory near `w` breaks at one of them exactly when its coordinate there vanishes
(`IsMorseSmale.exists_homeomorph_cornerBall_morseLatourCell`). So `Ū(x)` is a topological manifold
with corners of dimension `ind x`, whose strata are given by the breaks. The faces of a corner ball
have a collar in it, so `∂Ū(x)` is locally collared
(`IsMorseSmale.isLocallyCollared_morseLatourCellBoundary`), and by M. Brown's collaring theorem it
is collared (`IsMorseSmale.isCollared_morseLatourCellBoundary`). This is the collar hypothesis of
the existence theorem for representing cell chain systems on the Latour cells
(`TauCeti.CellChainSystem.exists_isRepresenting_of_subsingleton_units`), which the fibration theorem
of Barraud, Damian, Humilière and Oancea uses.

## Proof

Away from `∂Ū(x)` the cell is a copy of the unstable manifold of `x`. Let `w` break at
`x 1, …, x (n + 1)`, in this order. Take one recorded point `m i` of `w` on a level in each gap
between `x i` and `x (i + 1)`, and read a half-trajectory by its points on these levels and its end.

* Near `w` the reading is injective: a half-trajectory near `w` breaks only where `w` does, and it
  is determined by its end and one recorded point in each gap
  (`TauCeti.IsAdaptedPseudoGradient.eq_of_forall_exists_snd_apply_eq`).
* The readings of unbroken half-trajectories are the pairs of a point `z` of the unstable manifold
  of `x` and points of its orbit on the levels, and the unbroken half-trajectories are dense in
  `Ū(x)`. So all readings near that of `w` have the coordinates of
  `TauCeti.MorseBoxChain.exists_coordinates_closure_unbrokenReadings`: `n + 1` nonnegative gluing
  parameters, which vanish exactly at the breaks, and `m` further coordinates.
* Small coordinates with positive gluing parameters come from unbroken half-trajectories. These
  tend to `w` as the coordinates tend to `0`, since `Ū(x)` is compact.

The criterion `TauCeti.exists_homeomorph_cornerBall_of_injOn` then gives the chart.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `exists_homeomorph_cornerBall_morseLatourCell`: near a half-trajectory broken at `k` critical
  points, the Latour cell is a corner ball of codimension `k`.
* `isLocallyCollared_morseLatourCellBoundary`, `isCollared_morseLatourCellBoundary`: the boundary of
  a Latour cell is locally collared, and collared.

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

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
  (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {x : criticalPoints 𝓘(ℝ, E) f} {n : ℕ}

/-- The points of the half-trajectory `w` on the levels `c (μ i)`, and its end. -/
private def reading (μ : Fin (n + 1) → c ⁻¹' Iio (f x)) (w : hX.morseLatourCell c x) :
    (Fin (n + 1) → M) × M :=
  (fun i ↦ w.val.2 (μ i), w.val.1)

private theorem continuous_reading (μ : Fin (n + 1) → c ⁻¹' Iio (f x)) :
    Continuous (reading (hX := hX) μ) :=
  (continuous_pi fun i ↦ (continuous_apply (μ i)).comp
    (continuous_snd.comp continuous_subtypeVal)).prodMk (continuous_fst.comp continuous_subtypeVal)

private theorem apply_snd_apply (w : hX.morseLatourCell c x) (i : c ⁻¹' Iio (f x)) :
    f (w.val.2 i) = max (f w.val.1) (c i) :=
  hX.value_snd_apply_eq_max_of_mem_morseBrokenUnstableRecords (mem_morseLatourCell.1 w.property) i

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

private theorem strictAnti (_h : Follows hc D μ w) : StrictAnti fun j ↦ f (D.x j) :=
  hX.strictAnti_apply_of_chain D.ne D.mem

private theorem mem_Ioo (_h : Follows hc D μ w) (i : Fin (n + 1)) :
    f (D.m i) ∈ Ioo (f (D.x i.succ)) (f (D.x i.castSucc)) :=
  hX.mem_Ioo_of_mem_unstableSet_inter_stableSet (D.ne i) (D.mem i)

/-- The end of `w` lies below the levels `c (μ i)`. -/
private theorem apply_fst_lt (h : Follows hc D μ w) (i : Fin (n + 1)) : f w.val.1 < f (D.m i) :=
  (Flow.le_of_mem_unstableSet_of_antitone h.fst_mem hX.mdifferentiable.continuous.continuousAt
    (hX.antitone_flow _)).trans_lt
      ((h.strictAnti.antitone (Fin.le_last i.succ)).trans_lt (h.mem_Ioo i).1)

private theorem apply_m (h : Follows hc D μ w) (i : Fin (n + 1)) : f (D.m i) = c (μ i) := by
  have hval := apply_snd_apply w (μ i)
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
  rintro ⟨h₁, h₂⟩
  have h₁ := h.strictAnti.lt_iff_gt.1 h₁
  have h₂ := h.strictAnti.lt_iff_gt.1 h₂
  simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at h₁ h₂
  omega

/-- **Near `w` a half-trajectory is determined by its reading.** Let `w₁` break only at breaks of
`w` and end below the levels `c (μ i)`. If `w₂` has the same reading, it is `w₁`. -/
private theorem eq_of_reading_eq [Finite (criticalPoints 𝓘(ℝ, E) f)] (h : Follows hc D μ w)
    {w₁ w₂ : hX.morseLatourCell c x}
    (hsub : ∀ q : criticalPoints 𝓘(ℝ, E) f, w₁ ∈ range (hX.morseLatourCellComp hc x q) →
      w ∈ range (hX.morseLatourCellComp hc x q))
    (hlt : ∀ i, f w₁.val.1 < c (μ i)) (heq : reading μ w₁ = reading μ w₂) : w₁ = w₂ := by
  obtain ⟨hl, he⟩ := Prod.ext_iff.1 heq
  refine eq_of_forall_exists_snd_apply_eq hc he fun i q hq hqi ↦ ?_
  -- The level `c i` lies above the last critical point of the chain, so in one of the gaps.
  have hcrit (j : Fin (n + 2)) : D.x j ∈ criticalPoints 𝓘(ℝ, E) f := by
    refine mem_criticalPoints_iff_mfderiv_eq_zero.2 (Fin.cases ?_ (fun i ↦ ?_) j)
    · exact hX.mfderiv_eq_zero_of_mem_unstableSet (D.mem 0).1
    · exact hX.mfderiv_eq_zero_of_mem_stableSet (D.mem i).2
  obtain ⟨j, hj⟩ := (h.mem_range_iff q).1 (hsub q hq)
  obtain ⟨k, hk₁, hk₂⟩ := Fin.exists_succ_lt_lt_castSucc (g := fun j ↦ f (D.x j)) (c := c i)
    (fun j ↦ (hc i ⟨_, hcrit j⟩).symm) (by rw [h.x_zero]; exact i.property)
    ((h.strictAnti.antitone (Fin.le_last j.succ)).trans_lt (hj ▸ hqi))
  have hk := h.mem_Ioo k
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
  have hqx : q ≠ x := fun hqx ↦ (h.strictAnti (Fin.succ_pos j.castSucc)).ne (by
    simp only [hj, h.x_zero, hqx])
  have hI := h.mem_Ioo j.succ
  rw [← Fin.succ_castSucc, hj] at hI ⊢
  rw [h.apply_m] at hI
  refine ⟨fun hw' ↦ ?_, mem_range_morseLatourCellComp_of_snd_apply_mem_unstableSet hc hqx⟩
  have hval := (apply_snd_apply w' (μ j.succ)).trans (max_eq_right (hlt _).le)
  obtain ⟨⟨a, b⟩, rfl⟩ := hw'
  rw [snd_apply_morseLatourCellComp_of_lt hc _ hI.2] at hval ⊢
  obtain ⟨r, hr, hb⟩ := exists_snd_apply_mem_unstableSet hc b ⟨μ j.succ, hI.2⟩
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
  have hqx : q ≠ x := fun hqx ↦ (h.strictAnti (Fin.succ_pos (Fin.last n))).ne (by
    simp only [Fin.succ_last, hq, h.x_zero, hqx])
  rw [hq]
  refine ⟨fun hw' ↦ ?_, mem_range_morseLatourCellComp_of_fst_mem_unstableSet hc hqx⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := hw'
  rw [fst_morseLatourCellComp]
  obtain ⟨r, rfl | hr, hb⟩ := exists_fst_mem_unstableSet hc b
  · exact hb
  · -- No break of `w` lies below the last critical point of the chain.
    obtain ⟨j, hj⟩ := (h.mem_range_iff r).1 (hsub r (mem_range_morseLatourCellComp_of_snd hc hr))
    have := value_lt_of_mem_range_morseLatourCellComp hc hr
    rw [← hq, ← hj] at this
    exact absurd (h.strictAnti.antitone (Fin.le_last j.succ)) this.not_ge

/-- The reading of an unbroken half-trajectory near `w` is the reading of a point of the unstable
manifold of `x`. -/
private theorem reading_mem (h : Follows hc D μ w) (hlt : ∀ i, f w'.val.1 < c (μ i))
    (hw' : w' ∉ hX.morseLatourCellBoundary c x) : reading μ w' ∈ D.unbrokenReadings := by
  refine D.mem_unbrokenReadings.2
    ⟨h.x_zero ▸ hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hw', fun i ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨t, ht⟩ := hX.exists_upperLevelPoint_eq_flow (c (μ i)) w'.val.1
    exact ⟨t, ht.symm.trans
      (hX.apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary hw' (μ i)).symm⟩
  · exact (apply_snd_apply w' (μ i)).trans ((max_eq_right (hlt i).le).trans (h.apply_m i).symm)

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

/-- The breaks of `w`, listed along the chain. -/
private theorem exists_equiv (h : Follows hc D μ w) :
    ∃ e : Fin (n + 1) ≃ {q : criticalPoints 𝓘(ℝ, E) f //
        w ∈ range (hX.morseLatourCellComp hc x q)}, ∀ j, D.x j.succ = (e j).val := by
  have hcrit (j : Fin (n + 1)) : D.x j.succ ∈ criticalPoints 𝓘(ℝ, E) f :=
    mem_criticalPoints_iff_mfderiv_eq_zero.2 (hX.mfderiv_eq_zero_of_mem_stableSet (D.mem j).2)
  refine ⟨Equiv.ofBijective (fun j ↦ ⟨⟨_, hcrit j⟩, (h.mem_range_iff _).2 ⟨j, rfl⟩⟩)
    ⟨fun j j' hjj' ↦ ?_, fun q ↦ ?_⟩, fun _ ↦ rfl⟩
  · have : D.x j.succ = D.x j'.succ := congrArg (fun q : {q : criticalPoints 𝓘(ℝ, E) f //
      w ∈ range (hX.morseLatourCellComp hc x q)} ↦ (q.val : M)) hjj'
    exact Fin.succ_injective _ (h.strictAnti.injective (congrArg f this))
  · obtain ⟨j, hj⟩ := (h.mem_range_iff q).1 q.property
    exact ⟨j, Subtype.ext (Subtype.ext hj)⟩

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
  obtain ⟨i, hi₁, hi₂⟩ : ∃ i : Fin (n + 1), f (D.x i.succ) ≤ f q ∧ f q < f (D.x i.castSucc) := by
    by_contra! hgap
    have hall (j : Fin (n + 2)) : f q < f (D.x j) := by
      induction j using Fin.induction with
      | zero => exact hqx
      | succ i ih => exact not_le.1 fun h ↦ (hgap i h).not_gt ih
    refine (hall (Fin.last _)).not_ge (hle hy ?_)
    rw [fst_morseLatourCellComp]
    exact exists_fst_mem_unstableSet hc b
  rcases (hc (μ i) q).lt_or_gt with hlt | hgt
  · -- Below `q` the point in the gap belongs to the second factor.
    have hmi := (hm i).1
    rw [snd_apply_morseLatourCellComp_of_lt hc _ hlt] at hmi
    exact hi₂.not_ge (hle hmi (exists_snd_apply_mem_unstableSet hc b _))
  · -- Above `q` it belongs to the first factor, whose points go to `q` or stop above.
    have hmi := (hm i).2
    rw [snd_apply_morseLatourCellComp_of_gt hc _ hgt] at hmi
    have hd := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x q)
    obtain ⟨_, r, -, hr, -, har⟩ := exists_morseLevelPoint_mem_unstableSet_inter_stableSet hc
      hdense hf a ⟨hgt, (μ i).property⟩ fun q' hq' ↦ absurd hq'.symm (hc (μ i) q')
    rw [show c (μ i) = (c ⁻¹' Ioo (f q) (f x)).domRestrict c ⟨μ i, hgt, (μ i).property⟩ from rfl,
      hX.morseLevelPoint_apply_level hf hd (mem_morseBrokenTrajectorySpace.1 a.property).2] at har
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
  have hyl : f w.val.1 ≤ f (xs (Fin.last (n + 1))) := Flow.le_of_mem_unstableSet_of_antitone hy
    hX.mdifferentiable.continuous.continuousAt (hX.antitone_flow _)
  -- A level in each gap of the chain.
  choose μ hμ using fun i : Fin (n + 1) ↦ exists_mem_Ioo_of_Ioo_subset_closure_range
    (hanti i.castSucc_lt_succ) (hdense ⟨_, hcrit i.castSucc⟩ ⟨_, hcrit i.succ⟩)
  have hμx (i) : c (μ i) < f x := by
    rw [← hx0]
    exact (hμ i).2.trans_le (hanti.antitone (Fin.zero_le _))
  have hm (i : Fin (n + 1)) : w.val.2 ⟨μ i, hμx i⟩ ∈
      hX.flow.unstableSet (xs i.castSucc) ∩ hX.flow.stableSet (xs i.succ) := by
    obtain ⟨hval, h⟩ := hrec ⟨μ i, hμx i⟩
    have hyi : f w.val.1 ≤ f (xs i.succ) := hyl.trans (hanti.antitone (Fin.le_last _))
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
injective map `Ξ`, whose first coordinates are nonnegative. A half-trajectory in `N` breaks only
where `w` does, and it breaks there exactly when the corresponding coordinate vanishes. All small
coordinates `s` with positive first coordinates are those of a half-trajectory `Λ s`, which tends to
`w`. -/
private theorem exists_coordinates (hMS : hX.IsMorseSmale) [Countable ι]
    {w : hX.morseLatourCell c x} {D : MorseBoxChain hX n} {μ : Fin (n + 1) → c ⁻¹' Iio (f x)}
    (h : Follows hc D μ w)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F + (n + 1) = manifoldMorseIndex 𝓘(ℝ, E) f x) :
    ∃ (Ξ : hX.morseLatourCell c x → (Fin (n + 1) → ℝ) × F) (N : Set (hX.morseLatourCell c x))
      (Λ : (Fin (n + 1) → ℝ) × F → hX.morseLatourCell c x),
      N ∈ 𝓝 w ∧ IsCompact N ∧ ContinuousOn Ξ N ∧ InjOn Ξ N ∧
      (∀ w' ∈ N, (∀ j, 0 ≤ (Ξ w').1 j) ∧ (∀ q : criticalPoints 𝓘(ℝ, E) f,
        w' ∈ range (hX.morseLatourCellComp hc x q) → w ∈ range (hX.morseLatourCellComp hc x q)) ∧
        ∀ (q : criticalPoints 𝓘(ℝ, E) f) (j : Fin (n + 1)), D.x j.succ = q →
          (w' ∈ range (hX.morseLatourCellComp hc x q) ↔ (Ξ w').1 j = 0)) ∧
      Tendsto Λ (𝓝[{s | ∀ j, 0 < s.1 j}] 0) (𝓝 w) ∧
      ∀ᶠ s in 𝓝[{s | ∀ j, 0 < s.1 j}] 0, Ξ (Λ s) = s := by
  have := hf.finite_criticalPoints.to_subtype
  have := hMS.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) x
  have hfc : Continuous f := hX.mdifferentiable.continuous
  have hcont := continuous_reading (hX := hX) (x := x) μ
  have hread : Tendsto (reading μ) (𝓝 w) (𝓝 (D.m, w.val.1)) := h.reading_eq ▸ hcont.tendsto w
  obtain ⟨U, hU, Ξ, L, hΞ, hinj, hpar, hL, hLs⟩ :=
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
    filter_upwards [hLs, nhdsWithin_le_nhds (hL.eventually hlt)] with s hs hs'
    exact h.exists_reading_eq hs.1 hs'
  refine ⟨fun w' ↦ Ξ (reading μ w'), N, Λ, hN, hNc,
    hΞ.comp hcont.continuousOn fun w' hw' ↦ (hNsub hw').2.1, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_,
    fun w' hw' ↦ ?_, ?_, ?_⟩
  · obtain ⟨hsub, hU₁, hcl₁, hlt₁⟩ := hNsub hw₁
    obtain ⟨-, hU₂, hcl₂, -⟩ := hNsub hw₂
    exact h.eq_of_reading_eq hsub hlt₁ (hinj ⟨hU₁, hcl₁⟩ ⟨hU₂, hcl₂⟩ heq)
  · obtain ⟨hsub, hU', hcl', hlt'⟩ := hNsub hw'
    obtain ⟨hnn, hcast, hlast⟩ := hpar _ ⟨hU', hcl'⟩
    refine ⟨hnn, hsub, fun q j hj ↦ ?_⟩
    induction j using Fin.lastCases with
    | last => exact (h.mem_range_iff_fst hsub hj).trans hlast.symm
    | cast j => exact (h.mem_range_iff_snd_apply hsub hlt' hj).trans (hcast j).symm
  · -- A cluster point of `Λ` at `0` has the reading of `w`, so it is `w`.
    refine tendsto_nhds_of_unique_mapClusterPt fun v hv ↦ ?_
    have h₁ := hv.continuousAt_comp hcont.continuousAt
    have h₂ : Tendsto (reading μ ∘ Λ) (𝓝[{s | ∀ j, 0 < s.1 j}] 0) (𝓝 (D.m, w.val.1)) :=
      (hL.mono_left nhdsWithin_le_nhds).congr' (hΛ.mono fun _ hs ↦ hs.symm)
    have hvr : reading μ v = (D.m, w.val.1) :=
      eq_of_nhds_neBot (h₁.clusterPt.neBot.mono (inf_le_inf_left _ h₂))
    exact (h.eq_of_reading_eq (fun _ hq ↦ hq) (hread.eventually hlt).self_of_nhds
      (h.reading_eq.trans hvr.symm)).symm
  · filter_upwards [hΛ, hLs] with s hs hs'
    rw [hs]
    exact hs'.2

public section

namespace IsMorseSmale

include hf hc in
/-- Near an unbroken half-trajectory a Latour cell is a ball, a corner ball without depth
coordinates. -/
private theorem exists_homeomorph_cornerBall_of_notMem_morseLatourCellBoundary
    (h : hX.IsMorseSmale) [Countable ι] {w : hX.morseLatourCell c x}
    (hw : w ∉ hX.morseLatourCellBoundary c x)
    (hcl : IsClosed (hX.morseLatourCellBoundary c x)) (κ : Type*) [IsEmpty κ] :
    ∃ (O : Set (hX.morseLatourCell c x)) (δ : ℝ) (_ : O ≃ₜ cornerBall κ
        (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))) δ),
      IsOpen O ∧ w ∈ O ∧ 0 < δ ∧ O ⊆ (hX.morseLatourCellBoundary c x)ᶜ := by
  have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) x
  obtain ⟨C⟩ := hX.nonempty_chartedSpace_compl_morseLatourCellBoundary (c := c) hf x
  -- A chart of the unbroken half-trajectories, as a partial homeomorphism of the cell.
  let : Nonempty ↥(hX.morseLatourCellBoundary c x)ᶜ := ⟨⟨w, hw⟩⟩
  let ψ := hcl.isOpen_compl.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ → hX.morseLatourCell c x)
  let φ := chartAt (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
    (⟨w, hw⟩ : ↥(hX.morseLatourCellBoundary c x)ᶜ)
  let Φ := ψ.symm.trans φ
  have hsrc : Φ.source = ψ.symm.source ∩ ψ.symm ⁻¹' φ.source := ψ.symm.trans_source φ
  have hψ : ψ.symm.source = (hX.morseLatourCellBoundary c x)ᶜ := by
    simp only [ψ, OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
      Subtype.range_coe]
  have hΦ : Φ.source ⊆ (hX.morseLatourCellBoundary c x)ᶜ := by
    rw [hsrc, hψ]
    exact inter_subset_left
  have hwΦ : w ∈ Φ.source := by
    have hψw : ψ.symm w = ⟨w, hw⟩ := ψ.left_inv (x := ⟨w, hw⟩) (mem_univ _)
    rw [hsrc, hψ]
    exact ⟨hw, by rw [mem_preimage, hψw]; exact mem_chart_source _ _⟩
  obtain ⟨N, hN, hNsub, hNc⟩ := local_compact_nhds (Φ.open_source.mem_nhds hwΦ)
  have hsnd : Tendsto (fun s : (κ → ℝ) × EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) ↦
      s.2 + Φ w) (𝓝 0) (𝓝 (Φ w)) :=
    (continuous_snd.add continuous_const).tendsto' _ _ (zero_add _)
  obtain ⟨O, δ, χ, hO, hwO, hON, hδ, -⟩ := exists_homeomorph_cornerBall_of_injOn (ι := κ)
    (Ξ := fun v ↦ (0, Φ v - Φ w)) (Λ := fun s ↦ Φ.symm (s.2 + Φ w)) hN hNc
    (continuousOn_const.prodMk ((Φ.continuousOn.mono hNsub).sub continuousOn_const))
    (fun v hv v' hv' heq ↦ Φ.injOn (hNsub hv) (hNsub hv')
      (sub_left_injective (congrArg Prod.snd heq))) (fun _ _ _ ↦ le_rfl)
    (by
      have := (Φ.continuousAt_symm (Φ.map_source hwΦ)).tendsto.comp hsnd
      rw [Φ.left_inv hwΦ] at this
      exact this.mono_left nhdsWithin_le_nhds)
    (nhdsWithin_le_nhds ((hsnd.eventually (Φ.open_target.mem_nhds (Φ.map_source hwΦ))).mono
      fun s hs ↦ Prod.ext (Subsingleton.elim _ _) (by
        dsimp only
        rw [Φ.right_inv hs, add_sub_cancel_right])))
  exact ⟨O, δ, χ, hO, hwO, hδ, (hON.trans hNsub).trans hΦ⟩

include hf hdense in
/-- **The Latour cells are manifolds with corners.** Let `X` satisfy the Morse–Smale condition, and
record broken half-trajectories on countably many levels that avoid the critical values and are
dense between them. Near every half-trajectory `w` leaving `x`, the Latour cell `Ū(x)` is
homeomorphic to a corner ball `[0, δ)^k × B(0, δ)` in `ℝ^k × ℝ^m`, where `k` is the number of breaks
of `w` and `m + k = ind x`. A half-trajectory near `w` breaks only at breaks `q` of `w`, and it
breaks at `q` exactly when its coordinate at `q` vanishes. -/
theorem exists_homeomorph_cornerBall_morseLatourCell (h : hX.IsMorseSmale) [Countable ι]
    (w : hX.morseLatourCell c x) :
    ∃ (m : ℕ) (O : Set (hX.morseLatourCell c x)) (δ : ℝ)
      (χ : O ≃ₜ cornerBall {q : criticalPoints 𝓘(ℝ, E) f //
        w ∈ range (hX.morseLatourCellComp hc x q)} (EuclideanSpace ℝ (Fin m)) δ),
      m + Nat.card {q : criticalPoints 𝓘(ℝ, E) f //
          w ∈ range (hX.morseLatourCellComp hc x q)} = manifoldMorseIndex 𝓘(ℝ, E) f x ∧
      IsOpen O ∧ w ∈ O ∧ 0 < δ ∧
      (∀ w' ∈ O, ∀ q : criticalPoints 𝓘(ℝ, E) f,
        w' ∈ range (hX.morseLatourCellComp hc x q) →
          w ∈ range (hX.morseLatourCellComp hc x q)) ∧
      ∀ (w' : O) (q : {q : criticalPoints 𝓘(ℝ, E) f //
          w ∈ range (hX.morseLatourCellComp hc x q)}),
        w'.val ∈ range (hX.morseLatourCellComp hc x q) ↔ (χ w').val.1 q = 0 := by
  by_cases hw : w ∈ hX.morseLatourCellBoundary c x
  swap
  · have hno {w' : hX.morseLatourCell c x} (hw' : w' ∉ hX.morseLatourCellBoundary c x)
        (q : criticalPoints 𝓘(ℝ, E) f) : w' ∉ range (hX.morseLatourCellComp hc x q) :=
      fun ⟨ab, hab⟩ ↦ hw' (hab ▸
        hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x q) ab)
    have : IsEmpty {q : criticalPoints 𝓘(ℝ, E) f // w ∈ range (hX.morseLatourCellComp hc x q)} :=
      ⟨fun q ↦ hno hw q q.property⟩
    obtain ⟨O, δ, χ, hO, hwO, hδ, hsub⟩ :=
      h.exists_homeomorph_cornerBall_of_notMem_morseLatourCellBoundary hf hc hw
        (h.isClosed_morseLatourCellBoundary hc hf hdense x)
        {q : criticalPoints 𝓘(ℝ, E) f // w ∈ range (hX.morseLatourCellComp hc x q)}
    exact ⟨_, O, δ, χ, by rw [Nat.card_of_isEmpty, add_zero], hO, hwO, hδ,
      fun w' hw' q hq ↦ absurd hq (hno (hsub hw') q), fun _ q ↦ isEmptyElim q⟩
  obtain ⟨n, D, μ, hD⟩ := exists_follows hf hc hdense hw
  obtain ⟨e, he⟩ := hD.exists_equiv
  have hcard := (Nat.card_congr e).symm.trans (Nat.card_fin (n + 1))
  have hle := h.add_manifoldMorseIndex_le_of_chain hf hD.x_zero rfl D.ne D.mem
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_right _ _).trans hle)
  obtain ⟨Ξ, N, Λ, hN, hNc, hcont, hinj, hprop, hΛ, hΞΛ⟩ := exists_coordinates hf hc h hD
    (F := EuclideanSpace ℝ (Fin m)) (by rw [finrank_euclideanSpace_fin, hm])
  have := Finite.of_equiv _ e
  -- Index the gluing parameters by the breaks.
  let σ : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin m) ≃ₜ ({q : criticalPoints 𝓘(ℝ, E) f //
      w ∈ range (hX.morseLatourCellComp hc x q)} → ℝ) × EuclideanSpace ℝ (Fin m) :=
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
  refine ⟨m, O, δ, χ, by rw [hcard, hm], hO, hwO, hδ,
    fun w' hw' ↦ (hprop w' (hON hw')).2.1, fun w' q ↦ ?_⟩
  rw [hχ, comp_apply, hσ]
  exact (hprop w' (hON w'.property)).2.2 q _ (by rw [he, e.apply_symm_apply])

include hf hc hdense in
/-- **The boundary of a Latour cell is locally collared**, in every index: each broken
half-trajectory has an open neighbourhood `U` in `∂Ū(x)` with a collar, an open embedding
`U × [0, 1) → Ū(x)` which is the inclusion at depth `0`, whose points of positive depth are
unbroken. In a corner chart, `∂Ū(x)` consists of the faces of the corner ball. -/
theorem isLocallyCollared_morseLatourCellBoundary (h : hX.IsMorseSmale) [Countable ι] :
    IsLocallyCollared (Subtype.val : hX.morseLatourCellBoundary c x → hX.morseLatourCell c x) := by
  refine isLocallyCollared_iff.2 fun w ↦ ?_
  have := hf.finite_criticalPoints.to_subtype
  obtain ⟨m, O, δ, χ, -, hO, hwO, -, hsub, hχ⟩ :=
    h.exists_homeomorph_cornerBall_morseLatourCell hf hc hdense w.val
  -- The faces of the corner ball are the broken half-trajectories.
  have hB (w' : O) : w'.val ∈ hX.morseLatourCellBoundary c x ↔ ∃ q, (χ w').val.1 q = 0 := by
    refine ((Set.ext_iff.1 (hX.morseLatourCellBoundary_eq_iUnion_range hc x (hdense x)) _).trans
      mem_iUnion).trans ⟨fun ⟨q, hq⟩ ↦ ⟨⟨q, hsub w' w'.property q hq⟩, (hχ w' _).1 hq⟩,
      fun ⟨q, hq⟩ ↦ ⟨q, (hχ w' q).2 hq⟩⟩
  exact ⟨_, hO.preimage continuous_subtypeVal, hwO,
    hO.exists_isCollar_of_homeomorph_cornerBall χ hB⟩

/-- **The boundary of a Latour cell is collared**, in every index. Let `X` satisfy the Morse–Smale
condition, and record broken half-trajectories on countably many levels `c i` that avoid the
critical values and are dense between them. Then the boundary `∂Ū(x)` of the Latour cell of `x`, its
half-trajectories that break, has a collar: an open embedding `∂Ū(x) × [0, 1) → Ū(x)` which is the
inclusion at depth `0`. -/
theorem isCollared_morseLatourCellBoundary [Countable ι] (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (x : criticalPoints 𝓘(ℝ, E) f) :
    IsCollared (Subtype.val : hX.morseLatourCellBoundary c x → hX.morseLatourCell c x) := by
  have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) x
  have : CompactSpace (hX.morseLatourCellBoundary c x) :=
    isCompact_iff_compactSpace.1 (h.isClosed_morseLatourCellBoundary hc hf hdense x).isCompact
  exact (h.isLocallyCollared_morseLatourCellBoundary hf hc hdense).isCollared
    Subtype.val_injective

end IsMorseSmale

end

end IsAdaptedPseudoGradient

end TauCeti
