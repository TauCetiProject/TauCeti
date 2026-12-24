/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Brown
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Face
import TauCeti.Dynamics.Flow.Basic
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.UniformConvergence
import TauCeti.Geometry.Manifold.Morse.Stable.Manifold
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
lowest index for which a boundary exists, `ind x = 1`, where it has no corners, and in every index
it supplies the local collars at the boundary points that stop at a critical point of index `0`.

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
* **Local collars at a sink, in every index.** Let `z` be a critical point of index `0` and
  `w ∈ ∂Ū(x)` the half-trajectory that runs along an unbroken trajectory from `x` to `z` and stops
  at `z`, a point of the interior of the face `L(x, z) × Ū(z)`, since `Ū(z)` is a point. If the
  levels `c i` are dense between `f z` and `f x`, the paths of records along all the trajectories
  from `x` to `z` near that of `w` form a local collar at `w`, an open embedding
  `U × [0, 1) → Ū(x)` of a neighbourhood `U` of `w` in `∂Ū(x)` meeting the boundary only at
  depth `0`
  (`IsMorseSmale.exists_isCollar_morseLatourCellComp_of_manifoldMorseIndex_eq_zero`). The paths
  depend continuously on the trajectory, also at depth `0`, because the trajectories through a
  compact part of the open stable manifold `W^s(z)` converge to `z` uniformly
  (`TauCeti.IsAdaptedPseudoGradient.tendsto_flow_atTop_prod_principal`). Their image is open:
  near `w` the cell is cut out by the reading on one level `c j₀` between `f z` and `f x`, which
  the density of the levels supplies, since the readings on `c j₀` of the half-trajectories
  breaking above `c j₀` form a compact set of points on the unstable manifolds of critical points
  below `x`, away from the reading of `w`. This is the local collar of Brown's collaring theorem
  at these points. In index `1` every boundary point is of this kind.

From index `2` on the boundary has other points: the half-trajectories that stop at a critical
point of positive index or at a point of its unstable manifold, and the corners where a
half-trajectory breaks several times. Their local collars need the gluing of broken trajectories
through Morse boxes, and are not treated here.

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
* `IsMorseSmale.isCollared_morseLatourCellBoundary_of_pos_imp`: the boundary of a Latour cell
  collared in positive index is collared in every index, being empty in index `0`.
* `IsMorseSmale.exists_isCollar_morseLatourCellComp_of_manifoldMorseIndex_eq_zero`: in every
  index, if the levels are dense between `f z` and `f x`, the boundary of a Latour cell has a local
  collar at each half-trajectory that runs along an unbroken trajectory into a critical point `z`
  of index `0` and stops there.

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

/-- The level points of the trajectories from `x` to `z` above `f z` converge along every filter on
pairs `(q, s)` whose first component tends to a point of such a trajectory. -/
private theorem tendsto_levelPoint_fst {x z : M} (i : c ⁻¹' Iio (f x)) (hzi : f z < c i) {q₀ : M}
    (hq₀ : q₀ ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z) {l : Filter (M × ℝ)}
    (hl : Tendsto Prod.fst l (𝓝 q₀))
    (hlS : ∀ᶠ qs in l, qs.1 ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z) :
    Tendsto (fun qs ↦ hX.levelPoint (c i) qs.1) l (𝓝 (hX.levelPoint (c i) q₀)) :=
  hX.tendsto_levelPoint hq₀ hzi i.property hl (hlS.mono fun _ hqs ↦
    (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hqs hzi i.property).exists)

/-- **At depth `0`, the paths of records into a sink converge uniformly in the trajectory.** If
the stable set of `z` is open, as for a critical point of index `0`, the record
`endPath c x z q s` tends to `endPath c x z q₀ 0` as `q` tends to a point `q₀` of a trajectory from
`x` to `z` along such trajectories and `s ∈ [0, 1]` tends to `0`: the trajectories through a
compact neighbourhood of `q₀` in `W^s(z)` converge to `z` uniformly
(`TauCeti.IsAdaptedPseudoGradient.tendsto_flow_atTop_prod_principal`). -/
private theorem tendsto_endPath_zero {x z : M} (hxz : x ≠ z)
    (hzo : IsOpen (hX.flow.stableSet z)) (hcz : ∀ i, c i ≠ f z) {q₀ : M}
    (hq₀ : q₀ ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z) :
    Tendsto (fun qs : M × ℝ ↦ hX.endPath c x z qs.1 qs.2)
      (𝓝[(hX.flow.unstableSet x ∩ hX.flow.stableSet z) ×ˢ Icc 0 1] (q₀, 0))
      (𝓝 (hX.endPath c x z q₀ 0)) := by
  have hcont : Continuous f := hX.mdifferentiable.continuous
  set S := hX.flow.unstableSet x ∩ hX.flow.stableSet z
  have hlT : ∀ᶠ qs in 𝓝[S ×ˢ Icc 0 1] (q₀, (0 : ℝ)), qs ∈ S ×ˢ Icc (0 : ℝ) 1 :=
    self_mem_nhdsWithin
  have hfst : Tendsto Prod.fst (𝓝[S ×ˢ Icc 0 1] (q₀, (0 : ℝ))) (𝓝 q₀) :=
    (continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds
  obtain ⟨K, hK, hq₀K, hKs⟩ := exists_compact_subset hzo hq₀.2
  -- Split the filter according to `s = 0` and `s ≠ 0`.
  simp only [endPath]
  refine Tendsto.if ?_ ?_
  · refine tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun i ↦ ?_)
    split_ifs with hzi
    · exact hX.tendsto_levelPoint_fst i hzi hq₀ (hfst.mono_left inf_le_left)
        ((hlT.filter_mono inf_le_left).mono fun _ h ↦ h.1)
    · exact tendsto_const_nhds
  -- For `s ≠ 0`, the time `-log s` tends to `∞` and the point stays in `K`.
  set l := 𝓝[S ×ˢ Icc 0 1] (q₀, (0 : ℝ)) ⊓ 𝓟 {qs : M × ℝ | ¬qs.2 = 0}
  have hlT' : ∀ᶠ qs in l, qs ∈ S ×ˢ Icc (0 : ℝ) 1 := hlT.filter_mono inf_le_left
  have hs : Tendsto (fun qs : M × ℝ ↦ qs.2) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_snd.tendsto _).mono_left
      nhdsWithin_le_nhds).mono_left inf_le_left,
      (hlT'.and (eventually_inf_principal.2 (Eventually.of_forall fun _ h ↦ h))).mono
        fun qs h ↦ lt_of_le_of_ne h.1.2.1 (Ne.symm h.2)⟩
  have hflow : Tendsto (fun qs : M × ℝ ↦ hX.flow (-Real.log qs.2) qs.1) l (𝓝 z) :=
    (hX.tendsto_flow_atTop_prod_principal hK hKs).comp
      ((tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hs)).prodMk
        (tendsto_principal.2 ((hfst.mono_left inf_le_left).eventually
          (mem_interior_iff_mem_nhds.1 hq₀K))))
  refine hflow.prodMk_nhds (tendsto_pi_nhds.2 fun i ↦ ?_)
  split_ifs with hzi
  · -- Above the level of `z`, the record is eventually the level point of the trajectory.
    refine (hX.tendsto_levelPoint_fst i hzi hq₀ (hfst.mono_left inf_le_left)
      (hlT'.mono fun _ h ↦ h.1)).congr' ?_
    filter_upwards [((hcont.tendsto z).comp hflow).eventually (gt_mem_nhds hzi), hlT']
      with qs hlt hqs
    rw [Function.comp_apply] at hlt
    rw [hX.upperLevelPoint_of_lt hlt, hX.levelPoint_flow hxz hqs.1
      (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hqs.1 hzi i.property).exists]
  · -- Below the level of `z`, the record is the point of the trajectory itself.
    have hiz : c i < f z := lt_of_le_of_ne (not_lt.1 hzi) (hcz i)
    refine hflow.congr' ?_
    filter_upwards [hlT'] with qs hqs
    exact (hX.upperLevelPoint_of_le (hiz.le.trans (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet
      hxz (Flow.isInvariant_unstableSet_inter_stableSet hX.flow x z _ hqs.1)).1.le)).symm

/-- **The paths of records along the trajectories into a sink depend continuously on the
trajectory.** If the stable set of `z` is open, as for a critical point of index `0`, the record
`endPath c x z q s` is continuous in the pair `(q, s)`, for `q` on a trajectory from `x` to `z` and
`s ∈ [0, 1]`. -/
private theorem continuousOn_endPath_prod {x z : M} (hxz : x ≠ z)
    (hzo : IsOpen (hX.flow.stableSet z)) (hcz : ∀ i, c i ≠ f z) :
    ContinuousOn (fun qs : M × ℝ ↦ hX.endPath c x z qs.1 qs.2)
      ((hX.flow.unstableSet x ∩ hX.flow.stableSet z) ×ˢ Icc 0 1) := by
  set S := hX.flow.unstableSet x ∩ hX.flow.stableSet z
  rintro ⟨q₀, s₀⟩ ⟨hq₀, hs₀⟩
  rcases eq_or_ne s₀ 0 with rfl | hs0
  · exact hX.tendsto_endPath_zero hxz hzo hcz hq₀
  -- Away from `s = 0`, the record is that of a point of the flow, continuous in `(q, s)`.
  have hlog : ContinuousAt (fun qs : M × ℝ ↦ -Real.log qs.2) (q₀, s₀) :=
    ((Real.continuousAt_log hs0).comp (continuous_snd.continuousAt (x := (q₀, s₀)))).neg
  have hfl : ContinuousAt (fun qs : M × ℝ ↦ hX.flow (-Real.log qs.2) qs.1) (q₀, s₀) :=
    hX.flow.cont'.continuousAt.comp (f := fun qs : M × ℝ ↦ (-Real.log qs.2, qs.1))
      (hlog.prodMk continuous_fst.continuousAt)
  have hmaps : MapsTo (fun qs : M × ℝ ↦ hX.flow (-Real.log qs.2) qs.1) (S ×ˢ Icc 0 1)
      (hX.flow.unstableSet x) := fun qs hqs ↦ (Flow.apply_mem_unstableSet_iff _ _).2 hqs.1.1
  have hB : ContinuousWithinAt (fun qs : M × ℝ ↦ ((hX.flow (-Real.log qs.2) qs.1,
      fun i : c ⁻¹' Iio (f x) ↦ hX.upperLevelPoint (c i) (hX.flow (-Real.log qs.2) qs.1)) :
        M × (c ⁻¹' Iio (f x) → M))) (S ×ˢ Icc 0 1) (q₀, s₀) :=
    hfl.continuousWithinAt.prodMk (continuousWithinAt_pi.2 fun i ↦
      ((hX.continuousOn_upperLevelPoint i.property) _ (hmaps ⟨hq₀, hs₀⟩)).comp
        (f := fun qs : M × ℝ ↦ hX.flow (-Real.log qs.2) qs.1) hfl.continuousWithinAt hmaps)
  refine hB.congr_of_eventuallyEq ?_ (hX.endPath_of_ne_zero x z q₀ hs0)
  filter_upwards [((continuous_snd.tendsto (q₀, s₀)).eventually (eventually_ne_nhds hs0)
    ).filter_mono nhdsWithin_le_nhds] with qs hqs
  exact hX.endPath_of_ne_zero x z qs.1 hqs

/-- The record at depth `0` along a trajectory from `x` to a different critical point `z` stops at
`z`, so it is not the record of a point of `W^u(x)`. -/
private theorem endPath_zero_notMem_morseUnstableRecords {x z : M}
    (hz : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0) (hxz : x ≠ z) (q : M) :
    hX.endPath c x z q 0 ∉ hX.morseUnstableRecords x ((c ⁻¹' Iio (f x)).domRestrict c) := by
  intro hu
  rw [hX.endPath_zero] at hu
  exact hxz (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero hz
    (hX.mem_morseUnstableRecords.1 hu).1).symm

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

include h hf hc in
/-- **Collared in positive index, the boundary of a Latour cell is collared in every index**: in
index `0` it is empty, hence collared. -/
theorem isCollared_morseLatourCellBoundary_of_pos_imp {x : criticalPoints 𝓘(ℝ, E) f}
    (hcol : 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      IsCollared (Subtype.val : ↥(hX.morseLatourCellBoundary c x) → hX.morseLatourCell c x)) :
    IsCollared (Subtype.val : ↥(hX.morseLatourCellBoundary c x) → hX.morseLatourCell c x) := by
  rcases Nat.eq_zero_or_pos (manifoldMorseIndex 𝓘(ℝ, E) f x) with hx | hx
  · have := h.isEmpty_morseLatourCellBoundary_of_manifoldMorseIndex_eq_zero hc hf hx
    exact isCollared_of_isEmpty _
  · exact hcol hx

/-! ### Local collars at the half-trajectories stopping at a sink -/

include h hf hc in
/-- The records along a trajectory from `x` into a point `z` lie in the Latour cell of `x`: at
positive depth they are unbroken half-trajectories, and at depth `0` their limit, since the cell is
closed. -/
private theorem endPath_mem_morseLatourCell [Countable ι] {x z q : M} (hcz : ∀ i, c i ≠ f z)
    (hq : q ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    hX.endPath c x z q s ∈ hX.morseLatourCell c x := by
  have hIoc (s' : ℝ) (hs' : s' ∈ Ioc (0 : ℝ) 1) : hX.endPath c x z q s' ∈ hX.morseLatourCell c x :=
    mem_morseLatourCell.2 (hX.morseUnstableRecords_subset_morseBrokenUnstableRecords
      (fun i ↦ i.property) (hX.endPath_mem_morseUnstableRecords hq.1 hs'.1.ne'))
  rcases eq_or_ne s 0 with rfl | hs0
  · refine closure_minimal (image_subset_iff.2 hIoc)
      (h.isCompact_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) x).isClosed
      ((((hX.continuousOn_endPath hq hcz) 0 ⟨le_rfl, zero_le_one⟩).mono
        Ioc_subset_Icc_self).mem_closure_image ?_)
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  · exact hIoc s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩

include h hf hc in
/-- **Near a half-trajectory stopping at a sink, a Latour cell is cut out by one reading.** Let
`z` be a critical point of index `0`, `p` a point of a trajectory from `x` to `z`, and `c j₀` the
level of `p`. There is an open set `O ∋ p` such that every point `w` of the Latour cell of `x`
whose end lies below `c j₀` and whose reading `q` on the level `c j₀` lies in `O` is the record
`endPath c x z q s` for some `s ∈ [0, 1)`, with `q` a point of a trajectory from `x` to `z` on that
level. The set `O` avoids the readings on `c j₀` of the half-trajectories breaking above `c j₀`, a
compact set of points on the unstable manifolds of critical points below `x`. -/
private theorem exists_isOpen_forall_mem_morseLatourCell_of_manifoldMorseIndex_eq_zero
    [Countable ι] {x z : criticalPoints 𝓘(ℝ, E) f} (hz : manifoldMorseIndex 𝓘(ℝ, E) f z = 0)
    (hxz : (x : M) ≠ z) {p : M} (hp : p ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z)
    {j₀ : c ⁻¹' Iio (f x)} :
    ∃ O : Set M, IsOpen O ∧ p ∈ O ∧
      ∀ w ∈ hX.morseLatourCell c x, f w.1 < c j₀ → w.2 j₀ ∈ O →
        w.2 j₀ ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z ∧ f (w.2 j₀) = c j₀ ∧
          ∃ s ∈ Ico (0 : ℝ) 1, hX.endPath c x z (w.2 j₀) s = w := by
  -- The readings on `c j₀` of the half-trajectories whose first break lies above `c j₀`.
  set R : Set M := ⋃ (z' : criticalPoints 𝓘(ℝ, E) f) (_ : c j₀ < f z'),
    (fun w : hX.morseLatourCell c x ↦ (w : M × (c ⁻¹' Iio (f x) → M)).2 j₀) ''
      range (hX.morseLatourCellComp hc x z') with hR
  have hRc : IsClosed R := by
    have := hf.finite_criticalPoints.to_subtype
    refine isClosed_iUnion_of_finite fun z' ↦ isClosed_iUnion_of_finite fun _ ↦ ?_
    have := h.compactSpace_morseBrokenTrajectorySpace hf hc x z'
    have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) z'
    exact ((isCompact_range (map_continuous _)).image
      ((continuous_apply j₀).comp (continuous_snd.comp continuous_subtypeVal))).isClosed
  have hpR : p ∉ R := by
    simp only [hR, mem_iUnion, mem_image, mem_range]
    rintro ⟨z', hz'j, w, ⟨ab, rfl⟩, hw⟩
    simp only [coe_morseLatourCellComp_apply] at hw
    rw [concatUnstableRecords_of_gt _ _ _ hz'j] at hw
    exact hX.snd_apply_notMem_unstableSet_of_mem_morseBrokenUnstableRecords
      (mem_morseLatourCell.1 ab.2.property)
      (value_lt_of_mem_morseBrokenTrajectorySpace ab.1.property) _ (hw ▸ hp.1)
  refine ⟨hX.flow.stableSet z ∩ Rᶜ, (hX.isOpen_stableSet_of_manifoldMorseIndex_eq_zero
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property) hz).inter hRc.isOpen_compl,
    ⟨hp.2, hpR⟩, fun w hw hwy hwO ↦ ?_⟩
  by_cases hb : (⟨w, hw⟩ : hX.morseLatourCell c x) ∈ hX.morseLatourCellBoundary c x
  · -- A broken half-trajectory first breaks below `c j₀`, so at `z`, and then stops there.
    obtain ⟨z', a, b, ha, hab⟩ :=
      hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc hb
    rcases (hc j₀ z').lt_or_gt with hjz | hjz
    · refine absurd ?_ hwO.2
      rw [hR]
      exact mem_iUnion.2 ⟨z', mem_iUnion.2 ⟨hjz, ⟨w, hw⟩, ⟨(a, b), hab⟩, rfl⟩⟩
    obtain ⟨p', hp', hap⟩ :=
      hX.mem_morseTrajectoryRecords.1 (notMem_morseBrokenTrajectorySpaceBoundary.1 ha)
    obtain ⟨haj, t, ht⟩ := hap ⟨j₀, hjz, j₀.property⟩
    have hab' : ((hX.morseLatourCellComp hc x z' (a, b) : hX.morseLatourCell c x) :
        M × (c ⁻¹' Iio (f x) → M)) = w := congrArg Subtype.val hab
    have hw2 : w.2 j₀ = hX.flow t p' := by
      rw [ht, ← hab', coe_morseLatourCellComp_apply]
      exact concatUnstableRecords_of_lt _ _ _ hjz
    obtain rfl : z = z' := Subtype.ext <| by
      by_contra hne
      exact (Flow.disjoint_stableSet hne).notMem_of_mem_left (hw2 ▸ hwO.1)
        ((Flow.apply_mem_stableSet_iff _ t).2 hp'.2)
    refine ⟨hw2 ▸ Flow.isInvariant_unstableSet_inter_stableSet hX.flow x z t hp',
      by rw [hw2, ht]; exact haj, 0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
    rw [hw2, ← coe_morseLatourCellComp_eq_endPath hf hc hz hp' hap b t, hab']
  · -- An unbroken half-trajectory ends on the trajectory through its reading, below it.
    exact hX.exists_endPath_eq_of_mem_morseUnstableRecords hxz
      (hX.mem_morseUnstableRecords.1 (notMem_morseLatourCellBoundary.1 hb)) hwy hwO.1

include h hf hc in
/-- **The records on a compact family of trajectories into a sink form an open embedding.** Let
`K` be a compact set of points of trajectories from `x` to a sink `z` on one level `c j₀`, and `W`
an open set with `W ∩ S ⊆ K`, where `S` is the set of all such points, such that the reading on
`c j₀` cuts the Latour cell out near `S ∩ W` as in
`exists_isOpen_forall_mem_morseLatourCell_of_manifoldMorseIndex_eq_zero`. Then
`(q, s) ↦ endPath c x z q s` is an open embedding of `(S ∩ W) × [0, 1)` into the Latour cell. On
the compact `K × [0, 1]` it is a closed embedding, since the reading recovers `q` and the end
recovers `s`, and its image on `(S ∩ W) × [0, 1)` is cut out by the reading. -/
private theorem exists_isOpenEmbedding_endPath [Countable ι] {x z : criticalPoints 𝓘(ℝ, E) f}
    (hz : manifoldMorseIndex 𝓘(ℝ, E) f z = 0) (hxz : (x : M) ≠ z) {j₀ : c ⁻¹' Iio (f x)}
    {K W : Set M} (hK : IsCompact K)
    (hKS : K ⊆ hX.flow.unstableSet x ∩ hX.flow.stableSet z ∩ {y | f y = c j₀}) (hW : IsOpen W)
    (hWK : W ∩ (hX.flow.unstableSet x ∩ hX.flow.stableSet z ∩ {y | f y = c j₀}) ⊆ K)
    (hcut : ∀ w ∈ hX.morseLatourCell c x, f w.1 < c j₀ → w.2 j₀ ∈ W →
      w.2 j₀ ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z ∧ f (w.2 j₀) = c j₀ ∧
        ∃ s ∈ Ico (0 : ℝ) 1, hX.endPath c x z (w.2 j₀) s = w) :
    ∃ ψ : ↥((hX.flow.unstableSet x ∩ hX.flow.stableSet z ∩ {y | f y = c j₀}) ∩ W) ×
        Ico (0 : ℝ) 1 → hX.morseLatourCell c x,
      IsOpenEmbedding ψ ∧ ∀ r, (ψ r : M × (c ⁻¹' Iio (f x) → M)) = hX.endPath c x z r.1 r.2 := by
  set S := hX.flow.unstableSet x ∩ hX.flow.stableSet z ∩ {y | f y = c j₀}
  have hcz : ∀ i, c i ≠ f z := fun i ↦ hc i z
  have := isCompact_iff_compactSpace.1 (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  -- On the compact set `K × [0, 1]` the records form a closed embedding `Φ`.
  set Φ : ↥(K ×ˢ Icc (0 : ℝ) 1) → hX.morseLatourCell c x := fun d ↦
    ⟨hX.endPath c x z d.val.1 d.val.2, h.endPath_mem_morseLatourCell hf hc hcz
      (hKS d.property.1).1 d.property.2⟩
  have hΦ : IsClosedEmbedding Φ := by
    refine Continuous.isClosedEmbedding (((hX.continuousOn_endPath_prod hxz
      (hX.isOpen_stableSet_of_manifoldMorseIndex_eq_zero (mem_criticalPoints_iff_mfderiv_eq_zero.1
        z.property) hz) hcz).mono (prod_mono (fun q hq ↦ (hKS hq).1) subset_rfl)).domRestrict
          |>.subtype_mk _) fun d d' hdd' ↦ ?_
    have he := congrArg Subtype.val hdd'
    have hq : d.val.1 = d'.val.1 :=
      (hX.endPath_snd_eq hxz (hKS d.property.1).1 (hKS d.property.1).2 d.property.2).symm.trans
        ((congrArg (fun w : M × (c ⁻¹' Iio (f x) → M) ↦ w.2 j₀) he).trans
          (hX.endPath_snd_eq hxz (hKS d'.property.1).1 (hKS d'.property.1).2 d'.property.2))
    exact Subtype.ext (Prod.ext hq (hX.injOn_endPath hxz (hKS d.property.1).1 d.property.2.1
      d'.property.2.1 (he.trans (congrArg (fun q ↦ hX.endPath c x z q d'.val.2) hq.symm))))
  -- Include `(S ∩ W) × [0, 1)` into `K × [0, 1]`.
  set ι₀ : ↥(S ∩ W) × Ico (0 : ℝ) 1 → ↥(K ×ˢ Icc (0 : ℝ) 1) := fun r ↦
    ⟨(r.1.val, r.2.val), hWK ⟨r.1.property.2, r.1.property.1⟩, Ico_subset_Icc_self r.2.property⟩
  have hι₀ : IsEmbedding ι₀ :=
    .of_comp ((continuous_subtypeVal.prodMap continuous_subtypeVal).subtype_mk _)
      continuous_subtypeVal (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)
  refine ⟨Φ ∘ ι₀, ⟨hΦ.isEmbedding.comp hι₀, ?_⟩, fun _ ↦ rfl⟩
  -- The image is cut out by the reading on `c j₀`.
  have hrange : range (Φ ∘ ι₀) = {w : hX.morseLatourCell c x |
      f (w : M × (c ⁻¹' Iio (f x) → M)).1 < c j₀ ∧ (w : M × (c ⁻¹' Iio (f x) → M)).2 j₀ ∈ W} := by
    refine subset_antisymm ?_ fun w hw ↦ ?_
    · rintro _ ⟨r, rfl⟩
      exact hX.endPath_mem_of_mem_Ico hxz r.1.property.1.1 r.1.property.1.2 r.1.property.2
        r.2.property
    obtain ⟨hqS, hqj, s, hs, hsw⟩ := hcut _ w.property hw.1 hw.2
    exact ⟨(⟨_, ⟨hqS, hqj⟩, hw.2⟩, ⟨s, hs⟩), Subtype.ext hsw⟩
  rw [hrange, ofPred_and]
  have hfc : Continuous f := hX.mdifferentiable.continuous
  refine (isOpen_lt ?_ continuous_const).inter (hW.preimage
    (f := fun w : hX.morseLatourCell c x ↦ (w : M × (c ⁻¹' Iio (f x) → M)).2 j₀) ?_) <;>
    fun_prop

include h hf hc in
/-- **The boundary points cut out by a reading are a copy of the trajectories they follow.** In
the setting of `exists_isOpenEmbedding_endPath`, the points of `∂Ū(x)` that end below `c j₀` and
read a point of `W` on `c j₀` are, through that reading, a copy of the points of trajectories from
`x` to `z` on `c j₀` in `W`; each is the record at depth `0` along the trajectory through its
reading. -/
private theorem exists_homeomorph_morseLatourCellBoundary [Countable ι]
    {x z : criticalPoints 𝓘(ℝ, E) f} (hz0 : manifoldMorseIndex 𝓘(ℝ, E) f z = 0)
    (hxz : (x : M) ≠ z) {j₀ : c ⁻¹' Iio (f x)} {W : Set M}
    (hcut : ∀ w ∈ hX.morseLatourCell c x, f w.1 < c j₀ → w.2 j₀ ∈ W →
      w.2 j₀ ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z ∧ f (w.2 j₀) = c j₀ ∧
        ∃ s ∈ Ico (0 : ℝ) 1, hX.endPath c x z (w.2 j₀) s = w) :
    ∃ e : ↥{β : hX.morseLatourCellBoundary c x | f (β : hX.morseLatourCell c x).val.1 < c j₀ ∧
        (β : hX.morseLatourCell c x).val.2 j₀ ∈ W} ≃ₜ
        ↥((hX.flow.unstableSet x ∩ hX.flow.stableSet z ∩ {y | f y = c j₀}) ∩ W),
      ∀ β, hX.endPath c x z (e β) 0 = ((β : hX.morseLatourCellBoundary c x) :
        hX.morseLatourCell c x) := by
  have hz := mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property
  -- Every such boundary point is the record at depth `0` along the trajectory through its reading.
  have hcut₀ (β : hX.morseLatourCellBoundary c x)
      (hβ : f (β : hX.morseLatourCell c x).val.1 < c j₀ ∧
        (β : hX.morseLatourCell c x).val.2 j₀ ∈ W) :
      (β : hX.morseLatourCell c x).val.2 j₀ ∈
          hX.flow.unstableSet x ∩ hX.flow.stableSet z ∩ {y | f y = c j₀} ∧
        hX.endPath c x z ((β : hX.morseLatourCell c x).val.2 j₀) 0 =
          (β : hX.morseLatourCell c x) := by
    obtain ⟨hqS, hqj, s, hs, hsβ⟩ := hcut _ (β : hX.morseLatourCell c x).property hβ.1 hβ.2
    refine ⟨⟨hqS, hqj⟩, ?_⟩
    rcases eq_or_ne s 0 with rfl | hs0
    · exact hsβ
    · exact absurd (hsβ ▸ hX.endPath_mem_morseUnstableRecords hqS.1 hs0)
        (mem_morseLatourCellBoundary.1 β.property)
  refine ⟨{
    toFun β := ⟨(β : hX.morseLatourCellBoundary c x).val.val.2 j₀, (hcut₀ β β.property).1,
      β.property.2⟩
    invFun q := ⟨⟨⟨hX.endPath c x z q 0, h.endPath_mem_morseLatourCell hf hc (fun i ↦ hc i z)
      q.property.1.1 ⟨le_rfl, zero_le_one⟩⟩,
        mem_morseLatourCellBoundary.2 (hX.endPath_zero_notMem_morseUnstableRecords hz hxz q)⟩,
      by
        refine ⟨?_, ?_⟩ <;> dsimp only
        · rw [hX.endPath_zero]
          exact (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxz q.property.1.1).1.trans_eq
            q.property.1.2
        · rw [hX.endPath_snd_eq hxz q.property.1.1 q.property.1.2 ⟨le_rfl, zero_le_one⟩]
          exact q.property.2⟩
    left_inv β := Subtype.ext (Subtype.ext (Subtype.ext (hcut₀ β β.property).2))
    right_inv q := Subtype.ext
      (hX.endPath_snd_eq hxz q.property.1.1 q.property.1.2 ⟨le_rfl, zero_le_one⟩)
    continuous_toFun := (((continuous_apply j₀).comp (continuous_snd.comp
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp
        continuous_subtypeVal)))).subtype_mk _)
    continuous_invFun := by
      refine .subtype_mk (.subtype_mk (.subtype_mk ?_ _) _) _
      exact (hX.continuousOn_endPath_prod hxz (hX.isOpen_stableSet_of_manifoldMorseIndex_eq_zero hz
        hz0) (fun i ↦ hc i z)).comp_continuous (continuous_subtypeVal.prodMk continuous_const)
          fun q ↦ ⟨q.property.1.1, ⟨le_rfl, zero_le_one⟩⟩ }, fun β ↦ (hcut₀ β β.property).2⟩

include h hf hc in
/-- **The boundary of a Latour cell is locally collared at the half-trajectories stopping at a
sink.** Let `z` be a critical point of index `0`, `a` an unbroken trajectory from `x` to `z`, and
`w` the point of the boundary `∂Ū(x)` that follows `a` and stops at `z`, a point of the interior
of the face at `z` (the Latour cell of `z` is a single point). If the levels `c i` are dense
between `f z` and `f x`, then the inclusion of the boundary is collared near `w`: there is an open
neighbourhood `U` of `w` in `∂Ū(x)` with a collar, an open embedding `U × [0, 1) → Ū(x)` which is
the inclusion at depth `0` and meets the boundary only at depth `0`. This is the local collar of
Brown's collaring theorem (`TauCeti.IsLocallyCollared`) at these points, in every index.

The collar runs each half-trajectory of `U`, which stops at `z` after a trajectory through a point
`q` on a level `c j₀` below `f x`, back up that trajectory: at depth `s ∈ (0, 1)` it is the
unbroken half-trajectory ending at `flow (-log s) q`. -/
theorem exists_isCollar_morseLatourCellComp_of_manifoldMorseIndex_eq_zero [Countable ι]
    {x z : criticalPoints 𝓘(ℝ, E) f} (hz : manifoldMorseIndex 𝓘(ℝ, E) f z = 0)
    (hdense : Ioo (f z) (f x) ⊆ closure (range c)) {a : hX.morseBrokenTrajectorySpace c x z}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z) (b : hX.morseLatourCell c z) :
    ∃ U : Set (hX.morseLatourCellBoundary c x), IsOpen U ∧
      ⟨hX.morseLatourCellComp hc x z (a, b),
        hX.morseLatourCellComp_mem_morseLatourCellBoundary hc hdense _⟩ ∈ U ∧
      ∃ ψ : U × Ico (0 : ℝ) 1 → hX.morseLatourCell c x,
        IsCollar (Subtype.val ∘ ((↑) : U → hX.morseLatourCellBoundary c x)) ψ ∧
          ∀ r, ψ r ∈ range (Subtype.val : hX.morseLatourCellBoundary c x → _) →
            (r.2 : ℝ) = 0 := by
  obtain ⟨hxz, -⟩ := mem_morseBrokenTrajectorySpace.1 a.property
  obtain ⟨p₁, hp₁, hap⟩ :=
    hX.mem_morseTrajectoryRecords.1 (notMem_morseBrokenTrajectorySpaceBoundary.1 ha)
  -- A level `c j₀` below `f x`, crossed by the trajectory of `a` at the point `p`.
  have hIp₁ := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxz hp₁
  obtain ⟨j, hj⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range (hIp₁.1.trans hIp₁.2) hdense
  obtain ⟨T, hT⟩ :=
    (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hp₁ hj.1 hj.2).exists
  set j₀ : c ⁻¹' Iio (f x) := ⟨j, hj.2⟩
  have hp := Flow.isInvariant_unstableSet_inter_stableSet hX.flow x z T hp₁
  set S := hX.flow.unstableSet x ∩ hX.flow.stableSet z ∩ {y | f y = c j₀}
  have hpS : hX.flow T p₁ ∈ S := ⟨hp, hT⟩
  obtain ⟨O, hO, hpO, hcut⟩ :=
    h.exists_isOpen_forall_mem_morseLatourCell_of_manifoldMorseIndex_eq_zero hf hc hz hxz hp
      (j₀ := j₀)
  -- The point of `∂Ū(x)` is the record at depth `0` along the trajectory through `p`.
  have hw := coe_morseLatourCellComp_eq_endPath hf hc hz hp₁ hap b T
  -- A compact neighbourhood `K` of `p` in the level slice `S`, a manifold.
  obtain ⟨L, -, C, -, -⟩ := h.exists_unstableSet_inter_stableSet_level_isManifold hf hxz ⟨_, hpS⟩
  let _ : ChartedSpace L S := C
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace L S
  obtain ⟨K', hK', hK'n⟩ := exists_compact_mem_nhds (⟨_, hpS⟩ : S)
  obtain ⟨V₀, hV₀, hV₀K⟩ := (mem_nhds_subtype _ _ _).1 hK'n
  obtain ⟨V, hVV₀, hV, hpV⟩ := mem_nhds_iff.1 hV₀
  have hKS : Subtype.val '' K' ⊆ S := by rintro _ ⟨q, -, rfl⟩; exact q.property
  have hWK : (O ∩ V) ∩ S ⊆ Subtype.val '' K' := fun q hq ↦ ⟨⟨q, hq.2⟩, hV₀K (hVV₀ hq.1.2), rfl⟩
  have hcut' := fun w hw hwy (hwW : w.2 j₀ ∈ O ∩ V) ↦ hcut w hw hwy hwW.1
  obtain ⟨ψ, hψ, hψeq⟩ := h.exists_isOpenEmbedding_endPath hf hc hz hxz
    (hK'.image continuous_subtypeVal) hKS (hO.inter hV) hWK hcut'
  obtain ⟨e, he⟩ := h.exists_homeomorph_morseLatourCellBoundary hf hc hz hxz hcut'
  have hfc : Continuous f := hX.mdifferentiable.continuous
  refine ⟨{β | f (β : hX.morseLatourCell c x).val.1 < c j₀ ∧
    (β : hX.morseLatourCell c x).val.2 j₀ ∈ O ∩ V}, ?_, ⟨?_, ?_⟩, ψ ∘ Prod.map e id,
    ⟨hψ.comp (e.prodCongr (.refl _)).isOpenEmbedding,
    fun β ↦ Subtype.ext ((hψeq _).trans (he β))⟩, ?_⟩
  · rw [ofPred_and]
    refine (isOpen_lt ?_ continuous_const).inter ((hO.inter hV).preimage
      (f := fun β : hX.morseLatourCellBoundary c x ↦ (β : hX.morseLatourCell c x).val.2 j₀) ?_) <;>
      fun_prop
  · rw [hw, hX.endPath_zero]
    exact hj.1
  · rw [hw, hX.endPath_snd_eq hxz hp hT ⟨le_rfl, zero_le_one⟩]
    exact ⟨hpO, hpV⟩
  · -- At positive depth the collar consists of unbroken half-trajectories.
    rintro r ⟨w, hw'⟩
    by_contra hs0
    refine mem_morseLatourCellBoundary.1 w.property ?_
    rw [hw', Function.comp_apply, hψeq]
    exact hX.endPath_mem_morseUnstableRecords (e r.1).property.1.1.1 hs0

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
