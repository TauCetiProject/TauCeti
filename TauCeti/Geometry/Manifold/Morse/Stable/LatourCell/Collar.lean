/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Brown
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Face
import TauCeti.Dynamics.Flow.Basic
import TauCeti.Geometry.Manifold.Morse.Stable.OneDimensional
import TauCeti.Order.Interval.Set.Basic
import TauCeti.Topology.Order.OrderClosed

/-!
# Collars of the boundaries of the Latour cells

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale adapted
pseudo-gradient, and record broken half-trajectories on levels `c i` that avoid the critical
values. The Latour cell `Ū(x)` of a critical point `x`, the compactified unstable manifold
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`), has the boundary `∂Ū(x)` of the broken
half-trajectories that are not unbroken (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBoundary`).
Representing cell chain systems of fundamental classes
(`TauCeti.CellChainSystem.exists_isRepresenting_of_subsingleton_units`) ask for this boundary to
be a manifold of dimension `ind x - 1` with a collar in `Ū(x)`. This file supplies both in the
lowest index for which a boundary exists, `ind x = 1`, where it has no corners, on any family of
levels that is dense between `f x` and the lower critical values.

* A critical point `z` of index `0` has the single point `(z, z, …)` as Latour cell
  (`TauCeti.IsAdaptedPseudoGradient.morseLatourCell_eq_singleton_of_manifoldMorseIndex_eq_zero`):
  its unstable manifold is `{z}`.
* So for `ind x = 1` a boundary point of `Ū(x)` runs along a single trajectory from `x` to a
  critical point `z` of index `0` and stops there: it is recorded by `z` and by the points of the
  trajectory on the levels above `f z`
  (`IsMorseSmale.exists_eq_of_mem_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one`). Since
  `W^u(x)` is `x` together with two trajectories
  (`TauCeti.IsAdaptedPseudoGradient.exists_unstableSet_eq_insert_union_orbit`), the boundary has at
  most two points, and in particular it is discrete
  (`IsMorseSmale.finite_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one`), a manifold of
  dimension `0`.
* **The collar.** Along the trajectory through a point `p` ending at `z`, the records of the points
  `flow t p` converge, as `t → ∞`, to the boundary point stopping at `z`
  (`TauCeti.IsAdaptedPseudoGradient.tendsto_upperLevelPoint_flow_atTop`). Reparametrizing the time
  by `t = -log s` gives a path `[0, 1) → Ū(x)` starting at that boundary point. It is an open
  embedding: when `p` lies on a level `c j₀` of the family, its image is the set of points of the
  cell whose end lies below `c j₀` and whose point on `c j₀` avoids the other trajectory of
  `W^u(x)`. These local collars at the finitely many boundary points assemble, by Brown's collaring
  theorem (`TauCeti.IsLocallyCollared.isCollared`), into a collar of the boundary
  (`IsMorseSmale.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one`). For this the
  levels must be dense between `f x` and the lower critical values: for the height function of the
  circle recorded on no level at all, `Ū(x)` would be the whole circle, and the minimum, its only
  boundary point, would have no collar.

From index `2` on the boundary has corners, where a half-trajectory breaks several times. For
countably many levels with the same density, between `f x` and every lower critical value, the
boundary is collared in every index (`IsMorseSmale.isCollared_morseLatourCellBoundary`), by the
corner charts of `TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Corner`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseLatourCell_eq_singleton_of_manifoldMorseIndex_eq_zero`: the Latour cell of a critical
  point of index `0` is a point.
* `subsingleton_morseLatourCell_of_manifoldMorseIndex_eq_zero`: so it is a subsingleton.
* `IsMorseSmale.exists_eq_of_mem_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one`: a boundary
  point of an index-one Latour cell stops at the end of a single trajectory.
* `IsMorseSmale.finite_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one`: the boundary of an
  index-one Latour cell is finite.
* `IsMorseSmale.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one`: the boundary of
  an index-one Latour cell is collared.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7 (the Latour cells
  and their fundamental chains).
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS **80** (1994), §2 (compactified unstable manifolds).
* M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. (2) **75** (1962),
  331–341 (the collaring theorem).
-/

public section

open Set Filter Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ}

/-! ### The Latour cell of an index-zero critical point -/

/-- **The Latour cell of a critical point of index `0` is a single point**: the constant
half-trajectory at that point, recorded by the point itself on every level. The unstable manifold of
such a point is the point, so a half-trajectory leaving it neither moves nor breaks. -/
theorem morseLatourCell_eq_singleton_of_manifoldMorseIndex_eq_zero (hf : IsMorse 𝓘(ℝ, E) f)
    {z : M} (hz : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0) (hind : manifoldMorseIndex 𝓘(ℝ, E) f z = 0) :
    hX.morseLatourCell c z = {(z, fun _ ↦ z)} := by
  have hU := hX.unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero hf hz hind
  refine eq_singleton_iff_unique_mem.2 ⟨mem_morseLatourCell.2 <|
    hX.mem_morseBrokenUnstableRecords.2 ⟨0, fun _ ↦ z, Fin.elim0, rfl,
    fun _ ↦ hz, fun j ↦ j.elim0, fun j ↦ j.elim0, hU ▸ rfl, fun i ↦
      ⟨(max_eq_left i.property.le).symm, Or.inr ⟨0, Flow.map_zero_apply _ _⟩⟩⟩, fun yw hyw ↦ ?_⟩
  obtain ⟨k, xs, zs, hx0, -, hxne, hzs, hy, hrec⟩ :=
    hX.mem_morseBrokenUnstableRecords.1 (mem_morseLatourCell.1 hyw)
  cases k with
  | zero =>
    -- An unbroken half-trajectory leaving `z` stays at `z`.
    have hy' : yw.1 = z := by
      rw [Fin.last_zero, hx0, hU] at hy
      exact hy
    refine Prod.ext hy' (funext fun i ↦ ?_)
    obtain ⟨-, ⟨j, -⟩ | ⟨t, ht⟩⟩ := hrec i
    · exact j.elim0
    · rw [← ht, hy', hX.flow_apply_of_mfderiv_eq_zero hz]
  | succ k =>
    -- A first break would be a trajectory leaving the point `z`, which does not move.
    have h0 := hzs 0
    rw [Fin.castSucc_zero, hx0, hU, mem_inter_iff, mem_singleton_iff] at h0
    exact (hxne 0 (by
      rw [Fin.castSucc_zero, hx0]
      exact hX.eq_of_mem_stableSet_of_mfderiv_eq_zero hz (h0.1 ▸ h0.2))).elim

/-- **The Latour cell of a critical point of index `0` is a subsingleton**, since it is a single
point (`morseLatourCell_eq_singleton_of_manifoldMorseIndex_eq_zero`). -/
theorem subsingleton_morseLatourCell_of_manifoldMorseIndex_eq_zero (hf : IsMorse 𝓘(ℝ, E) f)
    {z : M} (hz : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0) (hind : manifoldMorseIndex 𝓘(ℝ, E) f z = 0) :
    Subsingleton (hX.morseLatourCell c z) := by
  rw [hX.morseLatourCell_eq_singleton_of_manifoldMorseIndex_eq_zero hf hz hind]
  infer_instance

/-! ### The path of records along a trajectory -/

variable (c) in
/-- The path of records along the trajectory through `p` from `x` to `z`: at `s ≠ 0` the record of
the point `flow (-log s) p`, and at `s = 0` the record of the broken half-trajectory that follows
the trajectory and stops at `z`. On `(0, 1]` the time `-log s` runs from `∞` down to `0`. -/
private noncomputable def endPath (x z p : M) (s : ℝ) : M × (c ⁻¹' Iio (f x) → M) :=
  if s = 0 then (z, fun i : c ⁻¹' Iio (f x) ↦ if f z < c i then hX.levelPoint (c i) p else z)
  else (hX.flow (-Real.log s) p,
    fun i : c ⁻¹' Iio (f x) ↦ hX.upperLevelPoint (c i) (hX.flow (-Real.log s) p))

private theorem endPath_zero (x z p : M) :
    hX.endPath c x z p 0 =
      (z, fun i : c ⁻¹' Iio (f x) ↦ if f z < c i then hX.levelPoint (c i) p else z) := by
  simp only [endPath, ↓reduceIte]

private theorem endPath_of_ne_zero (x z p : M) {s : ℝ} (hs : s ≠ 0) :
    hX.endPath c x z p s = (hX.flow (-Real.log s) p,
      fun i : c ⁻¹' Iio (f x) ↦ hX.upperLevelPoint (c i) (hX.flow (-Real.log s) p)) := by
  simp only [endPath, hs, ↓reduceIte]

/-- Away from `0`, the path consists of unbroken half-trajectories. -/
private theorem endPath_mem_morseUnstableRecords {x z p : M} (hp : p ∈ hX.flow.unstableSet x)
    {s : ℝ} (hs : s ≠ 0) :
    hX.endPath c x z p s ∈ hX.morseUnstableRecords x ((c ⁻¹' Iio (f x)).domRestrict c) := by
  rw [hX.endPath_of_ne_zero x z p hs]
  simpa only [Set.domRestrict_apply] using hX.mk_mem_morseUnstableRecords
    ((Flow.apply_mem_unstableSet_iff _ _).2 hp) ((c ⁻¹' Iio (f x)).domRestrict c)

/-- The start of the path of records does not depend on the point chosen on the trajectory. -/
private theorem endPath_flow_zero {x z p : M} (hxz : x ≠ z)
    (hp : p ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z) (t : ℝ) :
    hX.endPath c x z (hX.flow t p) 0 = hX.endPath c x z p 0 := by
  rw [hX.endPath_zero, hX.endPath_zero]
  refine Prod.ext rfl (funext fun i ↦ ?_)
  dsimp only
  split_ifs with hzi
  · exact hX.levelPoint_flow hxz hp
      (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hp hzi i.property).exists t
  · rfl

/-- **A trajectory is singled out by its point on one level.** If `W^u(x)` is `x` together with the
orbits of `p` and `q`, a trajectory from `x` to a critical point below the level `c` whose point on
`c` lies off the orbit of `q` is the orbit of `p`. -/
private theorem exists_flow_eq_of_levelPoint_notMem {x p q y a : M}
    (hW : hX.flow.unstableSet x = insert x (hX.flow.orbit p ∪ hX.flow.orbit q)) (hxa : x ≠ a)
    (hy : y ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet a) {c₀ : ℝ} (hac : f a < c₀)
    (hcx : c₀ < f x) (hO : hX.levelPoint c₀ y ∉ hX.flow.orbit q ∩ {y | f y = c₀}) :
    ∃ t, hX.flow t p = y := by
  have hex := (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hy hac hcx).exists
  have hyx : y ≠ x := ne_of_apply_ne f (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxa hy).2.ne
  have hyW := hy.1
  rw [hW] at hyW
  rcases hyW.resolve_left hyx with hyp | hyq
  · exact hyp
  · refine absurd ⟨?_, hX.apply_levelPoint hex⟩ hO
    rw [levelPoint_def]
    exact hX.flow.mem_orbit_of_mem_orbit _ hyq

/-- **The path of records is continuous on `[0, 1]`**: at `0` by the convergence of the records
of the points of the trajectory to the record of its end. -/
private theorem continuousOn_endPath {x z p : M}
    (hp : p ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z) (hcz : ∀ i, c i ≠ f z) :
    ContinuousOn (hX.endPath c x z p) (Icc 0 1) := by
  -- The records of the points of the trajectory, as a continuous function of the time.
  have hfl : Continuous fun t ↦ hX.flow t p := hX.flow.continuous continuous_id continuous_const
  have hR : Continuous fun t ↦ ((hX.flow t p, fun i : c ⁻¹' Iio (f x) ↦
      hX.upperLevelPoint (c i) (hX.flow t p)) : M × (c ⁻¹' Iio (f x) → M)) :=
    hfl.prodMk (continuous_pi fun i ↦ (hX.continuousOn_upperLevelPoint i.property).comp_continuous
      hfl fun t ↦ (Flow.apply_mem_unstableSet_iff _ t).2 hp.1)
  intro s hs
  rcases eq_or_ne s 0 with rfl | hs0
  · -- At `0`: as `s → 0⁺` the time `-log s` tends to `∞`.
    refine continuousWithinAt_sdiff_self.1
      ((?_ : ContinuousWithinAt (hX.endPath c x z p) (Ioi 0) 0).mono
        fun s' hs' ↦ lt_of_le_of_ne hs'.1.1 (Ne.symm hs'.2))
    have hlim := ((Flow.mem_stableSet.1 hp.2).prodMk_nhds (hX.tendsto_upperLevelPoint_flow_atTop
      (c := fun i : c ⁻¹' Iio (f x) ↦ c i) hp (fun i ↦ hcz i) fun i ↦ i.property)).comp
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    rw [ContinuousWithinAt, hX.endPath_zero]
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun s' hs' ↦ ?_)
    rw [hX.endPath_of_ne_zero x z p (ne_of_gt hs')]
    simp only [Function.comp_apply]
  · refine ((hR.continuousAt.comp (Real.continuousAt_log hs0).neg).congr ?_).continuousWithinAt
    filter_upwards [eventually_ne_nhds hs0] with s' hs'
    rw [hX.endPath_of_ne_zero x z p hs']
    simp only [Function.comp_apply, Pi.neg_apply]

/-- **The path of records is injective on `[0, ∞)`**: the ends of its records lie at distinct
levels. -/
private theorem injOn_endPath {x z p : M} (hxz : x ≠ z)
    (hp : p ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z) :
    InjOn (hX.endPath c x z p) (Ici 0) := by
  have hsa : StrictAnti fun t ↦ f (hX.flow t p) :=
    hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hxz hp
  -- Along the trajectory, `f` stays above `f z`.
  have hz (t : ℝ) : f z < f (hX.flow t p) := (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxz
    (Flow.isInvariant_unstableSet_inter_stableSet hX.flow x z t hp)).1
  intro s hs s' hs' he
  have h1 := congrArg (fun w ↦ f w.1) he
  rcases eq_or_ne s 0 with rfl | hs0 <;> rcases eq_or_ne s' 0 with rfl | hs0'
  · rfl
  · rw [hX.endPath_zero, hX.endPath_of_ne_zero x z p hs0'] at h1
    exact absurd h1 (hz _).ne
  · rw [hX.endPath_zero, hX.endPath_of_ne_zero x z p hs0] at h1
    exact absurd h1.symm (hz _).ne
  · rw [hX.endPath_of_ne_zero x z p hs0, hX.endPath_of_ne_zero x z p hs0'] at h1
    exact Real.log_injOn_pos (lt_of_le_of_ne hs (Ne.symm hs0)) (lt_of_le_of_ne hs' (Ne.symm hs0'))
      (neg_injective (hsa.injective h1))

/-- On the level `c j₀` of its point `p`, the path of records along the trajectory through `p`
reads `p` at every parameter in `[0, 1]`. -/
private theorem endPath_snd_eq {x z p : M} (hxz : x ≠ z)
    (hp : p ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z) {j₀ : c ⁻¹' Iio (f x)}
    (hpj : f p = c j₀) {s : ℝ} (hs : s ∈ Icc 0 1) : (hX.endPath c x z p s).2 j₀ = p := by
  have hIp := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxz hp
  rcases eq_or_ne s 0 with rfl | hs0
  · have hzj : f z < c j₀ := hpj ▸ hIp.1
    rw [hX.endPath_zero]
    simp only [hzj, ↓reduceIte]
    exact hX.levelPoint_eq_self hxz hp hpj
  · -- At the time `-log s ≥ 0`, the orbit lies at or below `p`, and reads `p` on its level.
    have ht : 0 ≤ -Real.log s := neg_nonneg.2 (Real.log_nonpos hs.1 hs.2)
    have hle : f (hX.flow (-Real.log s) p) ≤ c j₀ := by
      rw [← hpj, ← congrArg f (Flow.map_zero_apply hX.flow p)]
      exact (hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hxz hp).antitone ht
    rw [hX.endPath_of_ne_zero x z p hs0]
    dsimp only
    rcases hle.lt_or_eq with hlt | heq
    · rw [hX.upperLevelPoint_of_lt hlt, hX.levelPoint_flow hxz hp ⟨0, by
        rw [Flow.map_zero_apply]; exact hpj⟩, hX.levelPoint_eq_self hxz hp hpj]
    · rw [hX.upperLevelPoint_of_le heq.ge, ← hX.levelPoint_eq hxz hp heq,
        hX.levelPoint_eq_self hxz hp hpj]

/-- On `[0, 1)`, the path of records along the trajectory through a point `p ∈ O` on the level
`c j₀` stays in the set of records whose end lies below `c j₀` and whose reading on `c j₀` lies in
`O`. -/
private theorem endPath_mem_of_mem_Ico {x z p : M} (hxz : x ≠ z)
    (hp : p ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z) {j₀ : c ⁻¹' Iio (f x)}
    (hpj : f p = c j₀) {O : Set M} (hpO : p ∈ O) {s : ℝ} (hs : s ∈ Ico 0 1) :
    f (hX.endPath c x z p s).1 < c j₀ ∧ (hX.endPath c x z p s).2 j₀ ∈ O := by
  refine ⟨?_, by rwa [hX.endPath_snd_eq hxz hp hpj (Ico_subset_Icc_self hs)]⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [hX.endPath_zero]
    exact hpj ▸ (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxz hp).1
  · -- At the time `-log s > 0`, the orbit lies below `p`.
    have ht : 0 < -Real.log s := neg_pos.2 (Real.log_neg (lt_of_le_of_ne hs.1 (Ne.symm hs0)) hs.2)
    rw [hX.endPath_of_ne_zero x z p hs0, ← hpj, ← congrArg f (Flow.map_zero_apply hX.flow p)]
    exact hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hxz hp ht

/-- **An unbroken half-trajectory is a record along the trajectory through its reading.** If the
end of an unbroken half-trajectory `w` leaving `x` lies below a level `c j₀` of the family, and its
reading `q` on `c j₀` lies in the stable set of `z`, then `q` is a point of a trajectory from `x` to
`z` on `c j₀`, and `w` is the record `endPath c x z q s` at the depth `s = e^{-t} ∈ (0, 1)`, where
`t > 0` is the time from `q` down to the end of `w`. -/
private theorem exists_endPath_eq_of_mem_morseUnstableRecords {x z : M} (hxz : x ≠ z)
    {w : M × (c ⁻¹' Iio (f x) → M)}
    (hw : w.1 ∈ hX.flow.unstableSet x ∧
      ∀ i, w.2 i = hX.upperLevelPoint ((c ⁻¹' Iio (f x)).domRestrict c i) w.1)
    {j₀ : c ⁻¹' Iio (f x)} (hwy : f w.1 < c j₀) (hwz : w.2 j₀ ∈ hX.flow.stableSet z) :
    w.2 j₀ ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z ∧ f (w.2 j₀) = c j₀ ∧
      ∃ s ∈ Ico (0 : ℝ) 1, hX.endPath c x z (w.2 j₀) s = w := by
  obtain ⟨hy, hwrec⟩ := hw
  have hex := hX.exists_flow_eq_of_mem_unstableSet hy j₀.property hwy
  have hq : w.2 j₀ = hX.flow (Flow.levelCrossingTime hX.flow f (c j₀) w.1) w.1 := by
    rw [hwrec j₀, Set.domRestrict_apply, hX.upperLevelPoint_of_lt hwy, levelPoint_def]
  set τ := Flow.levelCrossingTime hX.flow f (c j₀) w.1
  have hqj : f (w.2 j₀) = c j₀ := by rw [hq, ← levelPoint_def]; exact hX.apply_levelPoint hex
  have hqS : w.2 j₀ ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z :=
    ⟨hq ▸ (Flow.apply_mem_unstableSet_iff _ _).2 hy, hwz⟩
  have hw1 : hX.flow (-τ) (w.2 j₀) = w.1 := by rw [hq, Flow.map_neg_apply_map]
  have ht₀ : 0 < -τ := (hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hxz hqS).lt_iff_gt.1
    (by rwa [Flow.map_zero_apply, hqj, hw1])
  refine ⟨hqS, hqj, Real.exp (-(-τ)),
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht₀)⟩, ?_⟩
  rw [hX.endPath_of_ne_zero x z _ (Real.exp_pos _).ne', Real.log_exp, neg_neg, hw1]
  exact Prod.ext rfl (funext fun i ↦ ((hwrec i).trans (by rw [Set.domRestrict_apply])).symm)

/-! ### The boundary of an index-one Latour cell -/

namespace IsMorseSmale

variable {hX} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

include hf hc in
/-- **A half-trajectory stopping at a sink is a record at depth `0`.** If `z` has index `0`, an
unbroken trajectory `a` from `x` to `z`, through `p'`, followed by the half-trajectory of `Ū(z)`,
which stays at `z`, is the record at depth `0` along the trajectory through any point of the orbit
of `p'`. -/
private theorem coe_morseLatourCellComp_eq_endPath {x z : criticalPoints 𝓘(ℝ, E) f}
    (hz : manifoldMorseIndex 𝓘(ℝ, E) f z = 0) {a : hX.morseBrokenTrajectorySpace c x z} {p' : M}
    (hp' : p' ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z)
    (hap : ∀ i, f ((a : c ⁻¹' Ioo (f z) (f x) → M) i) = (c ⁻¹' Ioo (f z) (f x)).domRestrict c i ∧
      ∃ t, hX.flow t p' = (a : c ⁻¹' Ioo (f z) (f x) → M) i)
    (b : hX.morseLatourCell c z) (t : ℝ) :
    ((hX.morseLatourCellComp hc x z (a, b) : hX.morseLatourCell c x) :
      M × (c ⁻¹' Iio (f x) → M)) = hX.endPath c x z (hX.flow t p') 0 := by
  have hxz := (mem_morseBrokenTrajectorySpace.1 a.property).1
  have hb : (b : M × (c ⁻¹' Iio (f z) → M)) = ((z : M), fun _ ↦ (z : M)) :=
    (hX.morseLatourCell_eq_singleton_of_manifoldMorseIndex_eq_zero hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property) hz).subset b.property
  rw [hX.endPath_zero, coe_morseLatourCellComp_apply, hb]
  refine Prod.ext rfl (funext fun i ↦ ?_)
  dsimp only
  split_ifs with hzi
  · obtain ⟨hai, s, hs⟩ := hap ⟨i, hzi, i.property⟩
    rw [concatUnstableRecords_of_lt _ _ _ hzi, ← hs,
      hX.levelPoint_flow hxz hp' ⟨s, by rw [hs]; exact hai⟩,
      hX.levelPoint_eq hxz hp' (t := s) (by rw [hs]; exact hai)]
  · rw [concatUnstableRecords_of_gt _ _ _ (lt_of_le_of_ne (not_lt.1 hzi) (hc i z))]

include h hf hc in
/-- **A boundary point of an index-one Latour cell is the end of a single trajectory.** Under the
Morse–Smale condition, a broken half-trajectory leaving a critical point `x` of index `1` that is
not unbroken runs along one trajectory from `x` to a critical point `z` of index `0` and stops at
`z`: it is recorded by `z` and the points of the trajectory on the levels above `f z`. -/
theorem exists_eq_of_mem_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one
    {x : criticalPoints 𝓘(ℝ, E) f} (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = 1)
    {w : hX.morseLatourCell c x} (hw : w ∈ hX.morseLatourCellBoundary c x) :
    ∃ (z : criticalPoints 𝓘(ℝ, E) f) (p : M), manifoldMorseIndex 𝓘(ℝ, E) f z = 0 ∧
      (x : M) ≠ z ∧ p ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z ∧
      (w : M × (c ⁻¹' Iio (f x) → M)) =
        ((z : M), fun i : c ⁻¹' Iio (f x) ↦
          if f z < c i then hX.levelPoint (c i) p else (z : M)) := by
  obtain ⟨z, a, b, ha, rfl⟩ :=
    hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc hw
  obtain ⟨hxz, -⟩ := mem_morseBrokenTrajectorySpace.1 a.property
  have hzind : manifoldMorseIndex 𝓘(ℝ, E) f z = 0 := by
    have := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property
    omega
  obtain ⟨p, hp, hap⟩ :=
    hX.mem_morseTrajectoryRecords.1 (notMem_morseBrokenTrajectorySpaceBoundary.1 ha)
  refine ⟨z, p, hzind, hxz, hp, ?_⟩
  rw [coe_morseLatourCellComp_eq_endPath hf hc hzind hp hap b 0, Flow.map_zero_apply,
    hX.endPath_zero]

include h hf hc in
/-- **Near the end of a trajectory, an index-one Latour cell is cut out by one reading.** Let `x`
have index `1`, let `p` lie on a trajectory from `x` to a critical point `z`, and let `f p` be the
level `c j₀`. There is an open set `O ∋ p` such that every point of the Latour cell of `x` whose end
lies below `c j₀` and whose reading on the level `c j₀` lies in `O` is either the broken
half-trajectory stopping at `z`, or an unbroken half-trajectory ending at `flow t p` for some
`t > 0`. The set `O` avoids the point of the other orbit of `W^u(x)` on the level `c j₀`. -/
private theorem exists_isOpen_forall_mem_morseLatourCell
    {x : criticalPoints 𝓘(ℝ, E) f} (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = 1) {z p : M}
    (hxz : (x : M) ≠ z) (hp : p ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z)
    {j₀ : c ⁻¹' Iio (f x)} (hpj : f p = c j₀) :
    ∃ O : Set M, IsOpen O ∧ p ∈ O ∧ ∀ w ∈ hX.morseLatourCell c x, f w.1 < c j₀ → w.2 j₀ ∈ O →
      ∃ s ∈ Ico (0 : ℝ) 1, hX.endPath c x z p s = w := by
  have hx := mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property
  have hIp := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxz hp
  have hj₀x : c j₀ < f x := j₀.property
  -- `p` lies on one of the two orbits of `W^u(x) ∖ {x}`; call a point of the other one `q`.
  obtain ⟨q, hqx, hpq, hW⟩ := hX.exists_unstableSet_eq_insert_orbit_union_orbit hf hx hind hp.1
    (ne_of_apply_ne f hIp.2.ne)
  -- The other orbit meets the level `c j₀` at most once.
  obtain ⟨a, hxa, hqa⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet
    (hW ▸ Or.inr (Or.inr (Flow.mem_orbit_self _ _))) hqx
  have hS : (hX.flow.orbit q ∩ {y | f y = c j₀}).Subsingleton := by
    rintro _ ⟨⟨t, rfl⟩, ht⟩ _ ⟨⟨s, rfl⟩, hs⟩
    rw [(hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hxa hqa).injective
      ((ht : f (hX.flow t q) = c j₀).trans (hs : f (hX.flow s q) = c j₀).symm)]
  refine ⟨(hX.flow.orbit q ∩ {y | f y = c j₀})ᶜ, hS.finite.isClosed.isOpen_compl,
    fun hp' ↦ hpq hp'.1, fun w hw hwy hwj ↦ ?_⟩
  by_cases hb : (⟨w, hw⟩ : hX.morseLatourCell c x) ∈ hX.morseLatourCellBoundary c x
  · -- A broken half-trajectory stops at the end of a trajectory, here the one through `p`.
    obtain ⟨z₁, p₁, -, hxz₁, hp₁, hw₁⟩ :=
      h.exists_eq_of_mem_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one hf hc hind hb
    obtain rfl : w = _ := hw₁
    have hz₁ : f z₁ < c j₀ := hwy
    simp only [hz₁, ↓reduceIte] at hwj
    obtain ⟨t, rfl⟩ := hX.exists_flow_eq_of_levelPoint_notMem hW hxz₁ hp₁ hz₁ hj₀x hwj
    obtain rfl : (z₁ : M) = z := by
      by_contra hne
      exact (Flow.disjoint_stableSet hne).notMem_of_mem_left hp₁.2
        ((Flow.apply_mem_stableSet_iff _ t).2 hp.2)
    exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by rw [← hX.endPath_flow_zero hxz hp t, hX.endPath_zero]⟩
  · -- An unbroken half-trajectory ends on the orbit of `p`, below `p`.
    obtain ⟨hy, hwrec⟩ := hX.mem_morseUnstableRecords.1 (notMem_morseLatourCellBoundary.1 hb)
    obtain ⟨a', hxa', hy'⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet hy
      (Set.ne_of_mem_Ioo_apply ⟨hwy, hj₀x⟩).symm
    rw [hwrec j₀] at hwj
    obtain ⟨t, ht⟩ := hX.exists_flow_eq_of_levelPoint_notMem hW hxa' hy'
      ((hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxa' hy').1.trans hwy) hj₀x
      (by rwa [← hX.upperLevelPoint_of_lt hwy])
    -- Its reading on `c j₀` is `p`, so it is a record along the trajectory through `p`.
    have hwp : w.2 j₀ = p := by
      rw [hwrec j₀, Set.domRestrict_apply, hX.upperLevelPoint_of_lt hwy, ← ht,
        hX.levelPoint_flow hxz hp ⟨0, by rw [Flow.map_zero_apply]; exact hpj⟩,
        hX.levelPoint_eq_self hxz hp hpj]
    obtain ⟨-, -, s, hs, hsw⟩ :=
      hX.exists_endPath_eq_of_mem_morseUnstableRecords hxz ⟨hy, hwrec⟩ hwy (hwp ▸ hp.2)
    exact ⟨s, hs, hwp ▸ hsw⟩

include h hf hc in
/-- **Every boundary point of an index-one Latour cell starts a path of records**, along a
trajectory from `x` through a point `p` on a level `c j₀` of the family. -/
private theorem exists_endPath_zero_eq {x : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = 1)
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (b : hX.morseLatourCellBoundary c x) :
    ∃ (z : criticalPoints 𝓘(ℝ, E) f) (p : M) (j₀ : c ⁻¹' Iio (f x)), (x : M) ≠ z ∧
      p ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z ∧ f p = c j₀ ∧
      hX.endPath c x z p 0 = ((b : hX.morseLatourCell c x) : M × (c ⁻¹' Iio (f x) → M)) := by
  obtain ⟨z, p₁, -, hxz, hp₁, hb⟩ :=
    h.exists_eq_of_mem_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one hf hc hind b.property
  have hIp₁ := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxz hp₁
  obtain ⟨j, hj⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range (hIp₁.1.trans hIp₁.2) (hdense z)
  obtain ⟨T, hT⟩ :=
    (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hp₁ hj.1 hj.2).exists
  exact ⟨z, hX.flow T p₁, ⟨j, hj.2⟩, hxz,
    Flow.isInvariant_unstableSet_inter_stableSet hX.flow x z T hp₁, hT,
    by rw [hX.endPath_flow_zero hxz hp₁, hX.endPath_zero, hb]⟩

include h hf hc in
/-- **A local collar at each boundary point of an index-one Latour cell.** The path of records along
the trajectory ending at a boundary point `b`, read on `[0, 1)`, is an open embedding into the cell
that starts at `b` and meets the boundary only there. -/
private theorem exists_isOpenEmbedding_of_mem_morseLatourCellBoundary
    {x : criticalPoints 𝓘(ℝ, E) f} (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = 1)
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (b : hX.morseLatourCellBoundary c x) :
    ∃ ψ : Ico (0 : ℝ) 1 → hX.morseLatourCell c x, IsOpenEmbedding ψ ∧
      ψ ⟨0, le_rfl, zero_lt_one⟩ = b ∧ ∀ s, ψ s ∈ hX.morseLatourCellBoundary c x → (s : ℝ) = 0 := by
  obtain ⟨z, p, j₀, hxz, hp, hpj, hb⟩ := h.exists_endPath_zero_eq hf hc hind hdense b
  obtain ⟨O, hO, hpO, hOw⟩ := h.exists_isOpen_forall_mem_morseLatourCell hf hc hind hxz hp hpj
  have hV : IsOpen {w : M × (c ⁻¹' Iio (f x) → M) | f w.1 < c j₀ ∧ w.2 j₀ ∈ O} :=
    (isOpen_lt (hX.mdifferentiable.continuous.comp continuous_fst) continuous_const).inter
      (hO.preimage ((continuous_apply _).comp continuous_snd))
  -- Away from `0` the path consists of unbroken half-trajectories.
  have hunb {s : ℝ} (hs : s ≠ 0) :=
    hX.endPath_mem_morseUnstableRecords (c := c) (z := (z : M)) hp.1 hs
  have hmaps : MapsTo (hX.endPath c x (z : M) p) (Icc 0 1) (hX.morseLatourCell c x) := fun s _ ↦ by
    rcases eq_or_ne s 0 with rfl | hs0
    · exact hb ▸ (b : hX.morseLatourCell c x).property
    · exact mem_morseLatourCell.2 (hX.morseUnstableRecords_subset_morseBrokenUnstableRecords
        (fun i ↦ i.property) (hunb hs0))
  -- On the compact interval `[0, 1]` the path is a closed embedding.
  have hcl : IsClosedEmbedding (hmaps.restrict _ _ _) :=
    ((hX.continuousOn_endPath hp fun i ↦ hc i z).mapsToRestrict hmaps).isClosedEmbedding
      fun s s' he ↦ Subtype.ext (hX.injOn_endPath hxz hp s.property.1 s'.property.1
        (congrArg Subtype.val he))
  refine ⟨hmaps.restrict _ _ _ ∘ inclusion Ico_subset_Icc_self,
    ⟨hcl.isEmbedding.comp (IsEmbedding.inclusion _), ?_⟩, Subtype.ext hb, fun s hs ↦ ?_⟩
  · -- The range of the path on `[0, 1)` is cut out by the same open set.
    convert hV.preimage continuous_subtypeVal
    ext w
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨s, rfl⟩
      exact hX.endPath_mem_of_mem_Ico hxz hp hpj hpO s.property
    obtain ⟨s, hs, hsw⟩ := hOw _ w.property hw.1 hw.2
    exact ⟨⟨s, hs⟩, Subtype.ext hsw⟩
  · by_contra hs0
    exact mem_morseLatourCellBoundary.1 hs (hunb hs0)

include h hf hc in
/-- **The boundary of an index-one Latour cell is finite.** Under the Morse–Smale condition, a
broken half-trajectory leaving a critical point `x` of index `1` that is not unbroken stops at the
end of one of the two trajectories that make up `W^u(x) ∖ {x}`, so there are at most two of them. In
particular the boundary is discrete (`Finite.instDiscreteTopology`). -/
theorem finite_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one
    {x : criticalPoints 𝓘(ℝ, E) f} (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = 1) :
    (hX.morseLatourCellBoundary c x).Finite := by
  have hx := mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property
  obtain ⟨y₁, y₂, -, -, -, hW⟩ := hX.exists_unstableSet_eq_insert_union_orbit hf hx hind
  obtain ⟨z₁, -, hz₁⟩ := hX.exists_tendsto_atTop y₁
  obtain ⟨z₂, -, hz₂⟩ := hX.exists_tendsto_atTop y₂
  refine ((toFinite {hX.endPath c x z₁ y₁ 0, hX.endPath c x z₂ y₂ 0}).preimage
    (Subtype.val_injective.injOn (s := _))).subset fun b hb ↦ ?_
  -- A boundary record is the start of the path along the trajectory of `y₁` or of `y₂`.
  obtain ⟨z, p, -, hxz, hp, hb'⟩ :=
    h.exists_eq_of_mem_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one hf hc hind hb
  have hpW := hp.1
  rw [hW] at hpW
  have key {y z' : M} (hz' : Tendsto (fun t ↦ hX.flow t y) atTop (𝓝 z'))
      (hpy : p ∈ hX.flow.orbit y) :
      ((b : hX.morseLatourCell c x) : M × (c ⁻¹' Iio (f x) → M)) = hX.endPath c x z' y 0 := by
    obtain ⟨t, rfl⟩ := (hX.flow.mem_orbit_iff).1 hpy
    have hy : y ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z :=
      (Flow.isInvariant_unstableSet_inter_stableSet hX.flow x z).flow_apply_mem_iff t |>.1 hp
    obtain rfl : z' = z := tendsto_nhds_unique hz' (Flow.mem_stableSet.1 hy.2)
    rw [hb', ← hX.endPath_zero x z (hX.flow t y), hX.endPath_flow_zero hxz hy]
  rcases hpW.resolve_left (ne_of_apply_ne f (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxz
    hp).2.ne) with hp₁ | hp₂
  · exact Or.inl (key hz₁ hp₁)
  · exact Or.inr (key hz₂ hp₂)

include h hf hc in
/-- **The boundary of an index-one Latour cell is collared.** Under the Morse–Smale condition, for
levels avoiding the critical values and dense between the value at a critical point `x` of index `1`
and those of the other critical points, the boundary `∂Ū(x)` of the Latour cell of `x` has a collar:
an open embedding `∂Ū(x) × [0, 1) → Ū(x)` which is the inclusion at depth `0`. This is the collar
hypothesis of `TauCeti.CellChainSystem.exists_isRepresenting_of_subsingleton_units` for the
critical points of index `1`. -/
theorem isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one
    {x : criticalPoints 𝓘(ℝ, E) f} (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = 1)
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c)) :
    IsCollared (Subtype.val : hX.morseLatourCellBoundary c x → hX.morseLatourCell c x) := by
  -- The boundary is finite, hence compact and discrete.
  have := (h.finite_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one hf hc hind).to_subtype
  -- Brown's theorem assembles the local collars at the isolated boundary points.
  refine IsLocallyCollared.isCollared (isLocallyCollared_iff.2 fun b ↦ ?_) Subtype.val_injective
  obtain ⟨ψ, hψ, hψ0, hψb⟩ :=
    h.exists_isOpenEmbedding_of_mem_morseLatourCellBoundary hf hc hind hdense b
  have : Unique ({b} : Set (hX.morseLatourCellBoundary c x)) := Set.uniqueSingleton b
  refine ⟨{b}, isOpen_discrete _, rfl, ψ ∘ Prod.snd,
    ⟨hψ.comp (Homeomorph.uniqueProd _ (Ico (0 : ℝ) 1)).isOpenEmbedding, fun u ↦ ?_⟩,
    fun q ⟨w, hw⟩ ↦ hψb q.2 ?_⟩
  · rw [Function.comp_apply, hψ0, Function.comp_apply, Subsingleton.elim u ⟨b, rfl⟩]
  simpa only [hw, Function.comp_apply] using w.property

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
