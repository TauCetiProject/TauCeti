/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Geometry.Manifold.Morse.Boundary.Gluing
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Basic
import TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall
import TauCeti.Geometry.Manifold.Morse.Stable.Manifold
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Order.OrderClosed
import TauCeti.Topology.Separation.InvFunOn

/-!
# Local collars of the index-two Latour cells along their faces

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale adapted
pseudo-gradient, and record broken half-trajectories on countably many levels `c i` that avoid the
critical values and are dense between them. Representing cell chain systems of the
Latour cells (`TauCeti.CellChainSystem.exists_isRepresenting_of_subsingleton_units`) ask for the
boundary `∂Ū(x)` of each Latour cell (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBoundary`)
to be collared in `Ū(x)`. By Brown's collaring theorem (`TauCeti.IsLocallyCollared.isCollared`) it
suffices to collar it near each of its points. In index one the boundary is finite and collared
(`IsMorseSmale.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one`); this file treats
the points of the index-two cells broken once at a critical point of index one, away from it, where
the collar glues broken trajectories.

Let `x` have index `2` and `z` index `1`, let `a` be an unbroken trajectory from `x` to `z`, and `b`
an unbroken half-trajectory leaving `z` that does not stay at `z`. Its end `y` lies on a trajectory
from `z` to a critical point `r` of index `0`. The point `a ⋆ b` of `∂Ū(x)` lies in the interior of
the face at `z`. The main theorem
(`exists_isCollar_morseLatourCellComp_of_manifoldMorseIndex_eq_two_of_manifoldMorseIndex_eq_one`
in `IsMorseSmale`) gives an open neighbourhood of `a ⋆ b` in `∂Ū(x)` and a collar of that
neighbourhood in `Ū(x)` that meets the boundary only at depth `0`. In the construction below, the
boundary near `a ⋆ b` is the arc of the points `a ⋆ b_v` that follow `a` and then the orbit of `y`,
ending on the levels `v` near `f y`.

The collar glues the broken trajectory from `x` through `z` to `r`. Choose a level `c j₀` between
`f z` and `f x`, and a level `c j₂` between `f y` and `f z`, each above all the critical values
below `f x`, respectively `f z`. Let `a₁` be the point of `a` on `c j₀` and `y₂` that of the orbit
of `y` on `c j₂`. The pairs of points on these two levels of the trajectories from `x` to `r`
accumulate at `(a₁, y₂)` along a half-open arc `γ`
(`IsMorseSmale.exists_homeomorph_Ico_of_mem_unstableSet_inter_stableSet`), and near `(a₁, y₂)`
nothing else of their closure is found. At depth `s > 0` and level `v`, the glued half-trajectory
is the unbroken one ending on the level `v` of the trajectory of `γ s`; at depth `0` it is
`a ⋆ b_v`.

These glued half-trajectories are all the points of `Ū(x)` near the arc. A point of `Ū(x)` is a
limit of unbroken ones, so its readings on `c j₀` and `c j₂` lie on the compact arc as soon as they
are close to `(a₁, y₂)`. A point whose readings are an unbroken pair `γ s` cannot break, since its
first break would come at `r`, below its end; and a point whose readings are `(a₁, y₂)` follows `a`
to `z` and then the orbit of `y₂`. So a point near the arc is determined by its end level and its
two readings, and is the glued half-trajectory with these readings. On a compact box of levels and
depths these readings are continuous and injective on a compact set of `Ū(x)`, so they invert
continuously there (`IsCompact.tendsto_nhds_of_tendsto_comp`), which makes the glued family
continuous. Reading the points near `a ⋆ b_v` by their depth on the arc and their end level is
therefore a half-ball chart (`TauCeti.exists_homeomorph_Ico_prod_ball_of_injOn`) in which the
boundary is the face of depth `0`, and pushing the face along the depth is the collar
(`IsOpen.exists_isCollar_of_homeomorph_Ico_prod_ball`).

The local collars of `∂Ū(x)` at its other points are proved elsewhere. At the half-trajectories
stopping at a critical point of index `0` it is
`IsMorseSmale.exists_isCollar_morseLatourCellComp_of_manifoldMorseIndex_eq_zero`, at those
stopping at `z` itself it is `IsMorseSmale.exists_isCollar_morseLatourCellComp_morseLatourCellBase`,
and at the corners, where the half-trajectory breaks twice, it is
`IsMorseSmale.exists_isCollar_morseLatourCellComp_morseLatourCellComp_of_manifoldMorseIndex_eq_two`.
Brown's theorem assembles the four kinds of local collar into a collar of `∂Ū(x)`
(`IsMorseSmale.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_two`, in
`TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.IndexTwo`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_isCollar_morseLatourCellComp_of_manifoldMorseIndex_eq_two_of_manifoldMorseIndex_eq_one`
  in `IsMorseSmale`: the boundary of an index-two Latour cell is locally collared at the
  half-trajectories broken once at a critical point of index one, away from that critical point.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7 (the Latour cells
  and their fundamental chains).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories).
* M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. (2) **75** (1962),
  331–341 (the collaring theorem).
-/

public section

open Set Filter Topology
open scoped ContDiff Manifold


namespace TauCeti

section Readings

variable {M ι : Type*} {f : M → ℝ} {c : ι → ℝ} {x : M}

/-- **The readings of a record on two levels.** The points on the levels `c j₀` and `c j₂` of a
record `w` of the Latour cell of `x`, by which it is compared with the pairs of a gluing arc. -/
private def readings (j₀ j₂ : c ⁻¹' Iio (f x)) (w : M × (c ⁻¹' Iio (f x) → M)) : M × M :=
  (w.2 j₀, w.2 j₂)

private theorem readings_def (j₀ j₂ : c ⁻¹' Iio (f x)) (w : M × (c ⁻¹' Iio (f x) → M)) :
    readings j₀ j₂ w = (w.2 j₀, w.2 j₂) :=
  rfl

@[simp]
private theorem fst_readings (j₀ j₂ : c ⁻¹' Iio (f x)) (w : M × (c ⁻¹' Iio (f x) → M)) :
    (readings j₀ j₂ w).1 = w.2 j₀ :=
  rfl

@[simp]
private theorem snd_readings (j₀ j₂ : c ⁻¹' Iio (f x)) (w : M × (c ⁻¹' Iio (f x) → M)) :
    (readings j₀ j₂ w).2 = w.2 j₂ :=
  rfl

end Readings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ}

/-- **A half-trajectory read on a trajectory to a lower critical point is unbroken.** If every
critical value below `f x` lies below the level `c j`, a point `w` of the Latour cell of `x` whose
point on `c j` lies in `W^s(r)`, and whose point on a level `c j'` is a point `q` of a trajectory
from `x` to `r`, ending between `f r` and `c j'`, is the unbroken half-trajectory along the
trajectory of `q`: a break would come at `r`, below its end. -/
private theorem coe_eq_of_apply_mem_stableSet (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    {x r : criticalPoints 𝓘(ℝ, E) f} {j j' : c ⁻¹' Iio (f x)}
    (hj : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y < f x → f y < c j) (w : hX.morseLatourCell c x)
    (hwj : (w : M × (c ⁻¹' Iio (f x) → M)).2 j ∈ hX.flow.stableSet r) {q : M}
    (hq : q ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet r)
    (hv : f (w : M × (c ⁻¹' Iio (f x) → M)).1 ∈ Ioo (f r) (c j'))
    (hw : (w : M × (c ⁻¹' Iio (f x) → M)).2 j' = q) :
    (w : M × (c ⁻¹' Iio (f x) → M)) =
      (hX.levelPoint (f (w : M × (c ⁻¹' Iio (f x) → M)).1) q, fun i : c ⁻¹' Iio (f x) ↦
        hX.upperLevelPoint (c i) (hX.levelPoint (f (w : M × (c ⁻¹' Iio (f x) → M)).1) q)) := by
  have hwB : w ∉ hX.morseLatourCellBoundary c x := fun hwB ↦ by
    obtain ⟨a', b', -, rfl⟩ := hX.exists_morseLatourCellComp_eq_of_apply_mem_stableSet hc hj hwB hwj
    rw [coe_morseLatourCellComp_apply] at hv
    exact (hX.value_fst_le_of_mem_morseBrokenUnstableRecords
      (mem_morseLatourCell.1 b'.property)).not_gt hv.1
  obtain ⟨t, ht⟩ := hX.exists_flow_upperLevelPoint_eq (c j') (w : M × (c ⁻¹' Iio (f x) → M)).1
  have hxr : (x : M) ≠ r := ne_of_apply_ne f (hv.1.trans (hv.2.trans j'.property)).ne'
  have hq' : q = hX.upperLevelPoint (c j') (w : M × (c ⁻¹' Iio (f x) → M)).1 :=
    hw.symm.trans (hX.apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary hwB j')
  have hlev : hX.levelPoint (f (w : M × (c ⁻¹' Iio (f x) → M)).1) q =
      (w : M × (c ⁻¹' Iio (f x) → M)).1 := by
    rw [hX.levelPoint_eq hxr hq (t := t) (by rw [hq', ht]), hq', ht]
  rw [hlev]
  exact (congrArg Subtype.val
    (hX.eq_morseLatourCellOfMemUnstableSet_of_notMem_morseLatourCellBoundary hwB)).trans
    (hX.coe_morseLatourCellOfMemUnstableSet c _)

/-- The base of the face at `z`: the unbroken half-trajectory leaving `z` along the orbit of `y₂`
and ending on the level `v`. -/
private noncomputable def gluedBase {z y₂ : M} (hy₂ : y₂ ∈ hX.flow.unstableSet z) (v : ℝ) :
    hX.morseLatourCell c z :=
  hX.morseLatourCellOfMemUnstableSet c (q := hX.levelPoint v y₂) <|
    (hX.levelPoint_mem_unstableSet_iff v).2 hy₂

/-- **The glued half-trajectories.** Given an unbroken trajectory `a` from `x` to `z`, a point `y₂`
of `W^u(z)` and a path `γ` of pairs of points of trajectories leaving `x`, the half-trajectory of
the Latour cell of `x` at depth `s` ending on the level `v`: for `0 < s ≤ s₁` the unbroken
half-trajectory along the trajectory of `γ s`, and otherwise the broken half-trajectory following
`a` and then the orbit of `y₂`. -/
private noncomputable def gluedRecord (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    {x z : criticalPoints 𝓘(ℝ, E) f} (a : hX.morseBrokenTrajectorySpace c x z) {y₂ : M}
    (hy₂ : y₂ ∈ hX.flow.unstableSet z) {s₁ : ℝ} {γ : ℝ → M × M}
    (hγ : ∀ s ∈ Ioc 0 s₁, (γ s).2 ∈ hX.flow.unstableSet x) (v s : ℝ) : hX.morseLatourCell c x :=
  if hs : s ∈ Ioc 0 s₁ then
    hX.morseLatourCellOfMemUnstableSet c (q := hX.levelPoint v (γ s).2) <|
      (hX.levelPoint_mem_unstableSet_iff v).2 (hγ s hs)
  else hX.morseLatourCellComp hc x z (a, hX.gluedBase hy₂ v)

/-- **A half-trajectory leaving `z` along the orbit of `y₂` is the base on its level.** If every
critical value below `f z` lies below the level `c j`, and `y₂` is a point of a trajectory from `z`
to `r`, then a point `b` of the Latour cell of `z` ending between `f r` and `c j`
whose point on the level `c j` is `y₂` is the base of the face on the level of its end: it is
unbroken, since a break would come at `r`, below its end. -/
private theorem gluedBase_eq (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    {z r : criticalPoints 𝓘(ℝ, E) f} {j : c ⁻¹' Iio (f z)}
    (hj : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y < f z → f y < c j) {y₂ : M}
    (hy₂ : y₂ ∈ hX.flow.unstableSet z ∩ hX.flow.stableSet r) (b : hX.morseLatourCell c z)
    (hv : f (b : M × (c ⁻¹' Iio (f z) → M)).1 ∈ Ioo (f r) (c j))
    (hb : (b : M × (c ⁻¹' Iio (f z) → M)).2 j = y₂) :
    hX.gluedBase hy₂.1 (f (b : M × (c ⁻¹' Iio (f z) → M)).1) = b := by
  refine Subtype.ext ?_
  rw [gluedBase, coe_morseLatourCellOfMemUnstableSet]
  exact (hX.coe_eq_of_apply_mem_stableSet hc hj b (hb ▸ hy₂.2) hy₂ hv hb).symm

section Glued

variable (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {x z r : criticalPoints 𝓘(ℝ, E) f} {j₀ j₂ : c ⁻¹' Iio (f x)}
  (a : hX.morseBrokenTrajectorySpace c x z) {y₂ : M} (hy₂ : y₂ ∈ hX.flow.unstableSet z)
  {s₁ : ℝ} {γ : ℝ → M × M} (hγ : ∀ s ∈ Ioc 0 s₁, (γ s).2 ∈ hX.flow.unstableSet x)

private theorem gluedRecord_of_mem {v s : ℝ} (hs : s ∈ Ioc 0 s₁) :
    (hX.gluedRecord hc a hy₂ hγ v s : M × (c ⁻¹' Iio (f x) → M)) =
      (hX.levelPoint v (γ s).2, fun i : c ⁻¹' Iio (f x) ↦
        hX.upperLevelPoint (c i) (hX.levelPoint v (γ s).2)) := by
  simp only [gluedRecord, hs, ↓reduceDIte, coe_morseLatourCellOfMemUnstableSet]

private theorem gluedRecord_zero {v : ℝ} :
    hX.gluedRecord hc a hy₂ hγ v 0 = hX.morseLatourCellComp hc x z (a, hX.gluedBase hy₂ v) := by
  simp only [gluedRecord, left_notMem_Ioc, ↓reduceDIte]

/-- At positive depth the glued half-trajectories are unbroken. -/
private theorem gluedRecord_notMem_morseLatourCellBoundary {v s : ℝ} (hs : s ∈ Ioc 0 s₁) :
    hX.gluedRecord hc a hy₂ hγ v s ∉ hX.morseLatourCellBoundary c x := by
  simp only [gluedRecord, hs, ↓reduceDIte]
  exact hX.morseLatourCellOfMemUnstableSet_notMem_morseLatourCellBoundary c _

/-- On depths in `[0, s₁)`, a glued half-trajectory is broken exactly at depth `0`, when the levels
are dense between `f z` and `f x`. -/
private theorem gluedRecord_mem_morseLatourCellBoundary_iff
    (hdense : Ioo (f z) (f x) ⊆ closure (range c)) {v s : ℝ} (hs : s ∈ Ico 0 s₁) :
    hX.gluedRecord hc a hy₂ hγ v s ∈ hX.morseLatourCellBoundary c x ↔ s = 0 := by
  refine ⟨fun hB ↦ by_contra fun hs0 ↦ hX.gluedRecord_notMem_morseLatourCellBoundary hc a hy₂ hγ
    ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2.le⟩ hB, ?_⟩
  rintro rfl
  rw [hX.gluedRecord_zero hc a hy₂ hγ]
  exact hX.morseLatourCellComp_mem_morseLatourCellBoundary hc hdense _

/-- **A half-trajectory read on an unbroken pair is unbroken and glued.** A point `w` of the
Latour cell of `x` ending between `f r` and `c j₂`, whose points on the levels `c j₀` and `c j₂`
are the unbroken pair `γ s`, `0 < s ≤ s₁`, is the glued half-trajectory at depth `s` on its
level. -/
private theorem gluedRecord_eq_of_mem_Ioc
    (hj₀ : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y < f x → f y < c j₀)
    (hγS : ∀ s ∈ Ioc 0 s₁, γ s ∈ hX.morseTrajectoryPairs x r (c j₀) (c j₂))
    (w : hX.morseLatourCell c x) (hv : f (w : M × (c ⁻¹' Iio (f x) → M)).1 ∈ Ioo (f r) (c j₂))
    {s : ℝ} (hs : s ∈ Ioc 0 s₁) (hw : readings j₀ j₂ w = γ s) :
    hX.gluedRecord hc a hy₂ hγ (f (w : M × (c ⁻¹' Iio (f x) → M)).1) s = w := by
  have hS := hX.mem_morseTrajectoryPairs.1 (hγS s hs)
  rw [← hw, fst_readings] at hS
  refine Subtype.ext ?_
  rw [hX.gluedRecord_of_mem hc a hy₂ hγ hs]
  exact (hX.coe_eq_of_apply_mem_stableSet hc hj₀ w hS.1.2
    (hX.snd_mem_unstableSet_inter_stableSet_of_mem_morseTrajectoryPairs (hγS s hs)) hv
    ((snd_readings j₀ j₂ _).symm.trans (congrArg Prod.snd hw))).symm

/-- **A half-trajectory read on the broken pair is glued.** A point `w` of the Latour cell of `x`
ending between `f r` and `c j₂`, whose points on the levels `c j₀` and `c j₂` are the broken pair
`γ 0`, follows `a` and then the orbit of `y₂`: it is the glued half-trajectory at depth `0`. -/
private theorem gluedRecord_eq_of_eq_zero (hzj₀ : f z < c j₀) (hj₂z : c j₂ < f z)
    (hj₀ : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y < f x → f y < c j₀)
    (hj₂ : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y < f z → f y < c j₂)
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z) (hy₂r : y₂ ∈ hX.flow.stableSet r)
    (hγ₀ : γ 0 = ((a : c ⁻¹' Ioo (f z) (f x) → M) ⟨j₀, hzj₀, j₀.property⟩, y₂))
    (w : hX.morseLatourCell c x) (hv : f (w : M × (c ⁻¹' Iio (f x) → M)).1 ∈ Ioo (f r) (c j₂))
    (hw : readings j₀ j₂ w = γ 0) :
    hX.gluedRecord hc a hy₂ hγ (f (w : M × (c ⁻¹' Iio (f x) → M)).1) 0 = w := by
  rw [hγ₀, readings_def] at hw
  obtain ⟨hw₀, hw₂⟩ := Prod.mk.inj hw
  have ha₁ := hX.apply_mem_unstableSet_inter_stableSet_of_mem_morseTrajectoryRecords
    (notMem_morseBrokenTrajectorySpaceBoundary.1 ha) ⟨j₀, hzj₀, j₀.property⟩
  have hxz : (x : M) ≠ z := (mem_morseBrokenTrajectorySpace.1 a.property).1
  -- An unbroken `w` would end above `f z`, on the trajectory of `a`.
  have hwB : w ∈ hX.morseLatourCellBoundary c x := by
    by_contra hwB
    obtain ⟨t, ht⟩ := hX.exists_flow_upperLevelPoint_eq (c j₀) (w : M × (c ⁻¹' Iio (f x) → M)).1
    have hmem : (w : M × (c ⁻¹' Iio (f x) → M)).1 ∈
        hX.flow.unstableSet x ∩ hX.flow.stableSet z := by
      rw [← ht, ← hX.apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary hwB j₀, hw₀]
      exact Flow.isInvariant_unstableSet_inter_stableSet hX.flow x z t ha₁
    exact (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxz hmem).1.not_gt (hv.2.trans hj₂z)
  obtain ⟨a', b', -, rfl⟩ :=
    hX.exists_morseLatourCellComp_eq_of_apply_mem_stableSet hc hj₀ hwB (hw₀ ▸ ha₁.2)
  simp only [coe_morseLatourCellComp_apply] at hv hw₀ hw₂
  rw [concatUnstableRecords_of_lt _ _ _ hzj₀] at hw₀
  rw [concatUnstableRecords_of_gt _ _ _ hj₂z] at hw₂
  -- The trajectory is `a`: both pass through the point of `a` on the level `c j₀`.
  obtain rfl : a' = a := Subtype.ext <| funext fun i ↦
    hX.apply_eq_apply_of_apply_eq_of_mem (mem_morseBrokenTrajectorySpace.1 a'.property).2
      (mem_morseBrokenTrajectorySpace.1 a.property).2 hw₀ (hw₀ ▸ ha₁) i.property
  -- The half-trajectory `b'` is the base of the face on its level.
  have hbase := hX.gluedBase_eq hc (j := ⟨j₂, hj₂z⟩) hj₂ ⟨hy₂, hy₂r⟩ b' hv hw₂
  rw [hX.gluedRecord_zero hc _ hy₂ hγ, coe_morseLatourCellComp_apply]
  dsimp only
  rw [hbase]

end Glued

/-- **A gluing arc.** The data along which the boundary of the Latour cell of `x` is collared at
a half-trajectory broken once, at `z`: an unbroken trajectory `a` from `x` to `z`, a point `y₂` of a
trajectory from `z` to `r` on a level `c j₂` below `f z`, and a level `c j₀` above `f z`, each level
above every critical value below `f x`, respectively `f z`; a continuous path `γ` of pairs on these
levels, injective on `[0, s₁]`, starting at the broken pair of `a` and `y₂` and made of unbroken
pairs from `x` to `r` at positive depth; and an open window `W` of pairs ending in `W^s(r)`, which
contains the path before `s₁` and meets the compactified space of trajectory pairs only along it. -/
private structure IsGluingArc {x z : criticalPoints 𝓘(ℝ, E) f}
    (a : hX.morseBrokenTrajectorySpace c x z) (r : criticalPoints 𝓘(ℝ, E) f)
    (j₀ j₂ : c ⁻¹' Iio (f x)) (y₂ : M) (s₁ : ℝ) (γ : ℝ → M × M) (W : Set (M × M)) : Prop where
  lt_level₀ : f z < c j₀
  level₂_lt : c j₂ < f z
  lt_level₀_of_lt : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y < f x → f y < c j₀
  lt_level₂_of_lt : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y < f z → f y < c j₂
  notMem_boundary : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z
  mem : y₂ ∈ hX.flow.unstableSet z ∩ hX.flow.stableSet r
  value_eq : f y₂ = c j₂
  pos : 0 < s₁
  continuous : Continuous γ
  injOn : InjOn γ (Icc 0 s₁)
  mem_pairs : ∀ s ∈ Ioc 0 s₁, γ s ∈ hX.morseTrajectoryPairs x r (c j₀) (c j₂)
  apply_zero : γ 0 = ((a : c ⁻¹' Ioo (f z) (f x) → M) ⟨j₀, lt_level₀, j₀.property⟩, y₂)
  isOpen : IsOpen W
  snd_mem_stableSet : ∀ w ∈ W, w.2 ∈ hX.flow.stableSet r
  mem_window : ∀ s ∈ Ico 0 s₁, γ s ∈ W
  exists_eq : ∀ w ∈ W, w ∈ insert (γ 0) (hX.morseTrajectoryPairs x r (c j₀) (c j₂)) →
    ∃ s ∈ Ico 0 s₁, γ s = w

section GluingArc

variable {hX} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {x z r : criticalPoints 𝓘(ℝ, E) f} {j₀ j₂ : c ⁻¹' Iio (f x)}
  {a : hX.morseBrokenTrajectorySpace c x z} {y₂ : M} {s₁ : ℝ} {γ : ℝ → M × M} {W : Set (M × M)}

/-- At positive depth, the second points of a gluing arc lie in `W^u(x)`. -/
private theorem IsGluingArc.snd_mem_unstableSet (G : hX.IsGluingArc a r j₀ j₂ y₂ s₁ γ W) :
    ∀ s ∈ Ioc 0 s₁, (γ s).2 ∈ hX.flow.unstableSet x := fun s hs ↦
  (hX.snd_mem_unstableSet_inter_stableSet_of_mem_morseTrajectoryPairs (G.mem_pairs s hs)).1

/-- **The ends and the two readings of the glued half-trajectories.** On a level `v` between
`f r` and `c j₂`, the glued half-trajectory at depth `s ∈ [0, s₁]` ends on the level `v`, and its
points on the levels `c j₀` and `c j₂` are the pair `γ s`. -/
private theorem value_and_readings_gluedRecord (G : hX.IsGluingArc a r j₀ j₂ y₂ s₁ γ W)
    {v s : ℝ} (hv : v ∈ Ioo (f r) (c j₂)) (hs : s ∈ Icc 0 s₁) :
    f (hX.gluedRecord hc a G.mem.1 G.snd_mem_unstableSet v s :
        M × (c ⁻¹' Iio (f x) → M)).1 = v ∧
      readings j₀ j₂ (hX.gluedRecord hc a G.mem.1 G.snd_mem_unstableSet v s) = γ s := by
  have h₂₀ : c j₂ < c j₀ := G.level₂_lt.trans G.lt_level₀
  rcases hs.1.eq_or_lt with rfl | hs0
  · -- At depth `0`: the broken half-trajectory through `a` and the orbit of `y₂`.
    have hzr : (z : M) ≠ r := ne_of_apply_ne f (hv.1.trans (hv.2.trans G.level₂_lt)).ne'
    have hv' := (hX.mapsTo_levelPoint hzr hv.1 (hv.2.trans G.level₂_lt) G.mem).2
    rw [hX.gluedRecord_zero hc a G.mem.1 G.snd_mem_unstableSet, G.apply_zero]
    simp only [readings_def, coe_morseLatourCellComp_apply, gluedBase,
      coe_morseLatourCellOfMemUnstableSet]
    refine ⟨hv', Prod.ext ?_ ?_⟩
    · exact concatUnstableRecords_of_lt _ _ _ G.lt_level₀
    · dsimp only
      rw [concatUnstableRecords_of_gt _ _ _ G.level₂_lt]
      dsimp only
      rw [hX.upperLevelPoint_levelPoint G.mem hv.1 hv.2 G.level₂_lt,
        hX.levelPoint_eq_self hzr G.mem G.value_eq]
  · -- At positive depth: the unbroken half-trajectory along the trajectory of `γ s`.
    have hS := hX.mem_morseTrajectoryPairs.1 (G.mem_pairs s ⟨hs0, hs.2⟩)
    obtain ⟨t, ht⟩ := hS.2.2.2
    have hq₀ := hX.snd_mem_unstableSet_inter_stableSet_of_mem_morseTrajectoryPairs
      (G.mem_pairs s ⟨hs0, hs.2⟩)
    have hxr : (x : M) ≠ r := ne_of_apply_ne f (hv.1.trans (hv.2.trans j₂.property)).ne'
    have hv' := (hX.mapsTo_levelPoint hxr hv.1 (hv.2.trans j₂.property) hq₀).2
    rw [hX.gluedRecord_of_mem hc a G.mem.1 G.snd_mem_unstableSet ⟨hs0, hs.2⟩, readings_def]
    refine ⟨hv', Prod.ext ?_ ?_⟩
    · dsimp only
      have h₁ : hX.flow (-t) (γ s).2 = (γ s).1 := by rw [← ht, Flow.map_neg_apply_map]
      rw [hX.upperLevelPoint_levelPoint hq₀ hv.1 (hv.2.trans h₂₀) j₀.property,
        hX.levelPoint_eq hxr hq₀ (t := -t) (by rw [h₁]; exact hS.2.1), h₁]
    · dsimp only
      rw [hX.upperLevelPoint_levelPoint hq₀ hv.1 hv.2 j₂.property,
        hX.levelPoint_eq_self hxr hq₀ hS.2.2.1]

/-- **The glued half-trajectories exhaust the gluing region.** A point `w` of the Latour cell of
`x` ending between `f r` and `c j₂`, whose points on the levels `c j₀` and `c j₂` are the pair
`γ s` of the arc, `0 ≤ s ≤ s₁`, is the glued half-trajectory at depth `s` on its level. -/
private theorem gluedRecord_eq (G : hX.IsGluingArc a r j₀ j₂ y₂ s₁ γ W) (w : hX.morseLatourCell c x)
    (hv : f (w : M × (c ⁻¹' Iio (f x) → M)).1 ∈ Ioo (f r) (c j₂)) {s : ℝ} (hs : s ∈ Icc 0 s₁)
    (hw : γ s = readings j₀ j₂ w) :
    hX.gluedRecord hc a G.mem.1 G.snd_mem_unstableSet (f (w : M × (c ⁻¹' Iio (f x) → M)).1) s =
      w := by
  rcases hs.1.eq_or_lt with rfl | hs0
  · exact hX.gluedRecord_eq_of_eq_zero hc a G.mem.1 G.snd_mem_unstableSet G.lt_level₀ G.level₂_lt
      G.lt_level₀_of_lt G.lt_level₂_of_lt G.notMem_boundary G.mem.2 G.apply_zero w hv hw.symm
  · exact hX.gluedRecord_eq_of_mem_Ioc hc a G.mem.1 G.snd_mem_unstableSet G.lt_level₀_of_lt
      G.mem_pairs w hv ⟨hs0, hs.2⟩ hw.symm

end GluingArc

namespace IsMorseSmale

variable {hX} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)

include h hf in
/-- **The gluing arc at a broken trajectory, as a path.** For a trajectory broken once, at `q`,
through the points `a₁` and `a₂`, the half-open gluing arc of
`IsMorseSmale.exists_homeomorph_Ico_of_mem_unstableSet_inter_stableSet` is read here as a continuous
path `γ` of trajectory pairs, injective on `[0, s₁]` and starting at the broken pair, together with
an open set `W` around the broken pair in which the arc on `[0, s₁)` is the only part of the
compactified space of trajectory pairs. -/
private theorem exists_gluingPath {p q r a₁ a₂ : M}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (hqr : manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
    (ha₁ : a₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
    (ha₂ : a₂ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet r) :
    ∃ (s₁ : ℝ) (γ : ℝ → M × M) (W : Set (M × M)), 0 < s₁ ∧ Continuous γ ∧
      InjOn γ (Icc 0 s₁) ∧ γ 0 = (a₁, a₂) ∧
      (∀ s ∈ Ioc 0 s₁, γ s ∈ hX.morseTrajectoryPairs p r (f a₁) (f a₂)) ∧ IsOpen W ∧
      (∀ s ∈ Ico 0 s₁, γ s ∈ W) ∧
      ∀ w ∈ W, w ∈ insert (a₁, a₂) (hX.morseTrajectoryPairs p r (f a₁) (f a₂)) →
        ∃ s ∈ Ico 0 s₁, γ s = w := by
  obtain ⟨N, δ, hδ, e, he₀, hN, hNw⟩ :=
    h.exists_homeomorph_Ico_of_mem_unstableSet_inter_stableSet hf hpq hqr ha₁ ha₂
  obtain ⟨W₁, hW₁, haW₁, hW₁N⟩ := mem_nhdsWithin.1 hNw
  -- The arc, clamped to `[0, δ / 2]`.
  have hcl (s : ℝ) : max 0 (min s (δ / 2)) ∈ Ico 0 δ :=
    ⟨le_max_left _ _, max_lt hδ ((min_le_right _ _).trans_lt (half_lt_self hδ))⟩
  set γ : ℝ → M × M := fun s ↦ (e ⟨_, hcl s⟩ : M × M)
  have hγ : Continuous γ := continuous_subtypeVal.comp (e.continuous.comp
    ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _))
  have hγs {s : ℝ} (hs : s ∈ Icc 0 (δ / 2)) : max 0 (min s (δ / 2)) = s := by
    rw [min_eq_left hs.2, max_eq_right hs.1]
  have hγ0 : γ 0 = (a₁, a₂) := by simpa only [γ, hγs ⟨le_rfl, (half_pos hδ).le⟩] using he₀
  -- Near `0` the arc stays in `W₁`.
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 (hγ.continuousAt.preimage_mem_nhds
    (x := 0) (hW₁.mem_nhds (hγ0 ▸ haW₁)))
  set s₁ := min (ε / 2) (δ / 2)
  have hs₁ : 0 < s₁ := lt_min (half_pos hε) (half_pos hδ)
  have hs₁δ {s : ℝ} (hs : s ∈ Icc 0 s₁) : s ∈ Icc 0 (δ / 2) := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  -- The part of the arc before `s₁` is open in the arc.
  obtain ⟨W₂, hW₂, hW₂e⟩ := isOpen_induced_iff.1 (e.isOpenMap {s | (s : ℝ) < s₁}
    (isOpen_lt continuous_subtypeVal continuous_const))
  refine ⟨s₁, γ, W₁ ∩ W₂, hs₁, hγ, fun s hs s' hs' hss' ↦ ?_, ?_, fun s hs ↦ ?_,
    hW₁.inter hW₂, fun s hs ↦ ⟨?_, ?_⟩, fun w hw hwS ↦ ?_⟩
  · have := e.injective (Subtype.val_injective hss')
    simpa only [Subtype.mk.injEq, hγs (hs₁δ hs), hγs (hs₁δ hs')] using this
  · exact hγ0
  · -- Away from `0` the arc consists of unbroken pairs.
    refine ((hN (e _).property).resolve_left fun h0 ↦ hs.1.ne' ?_)
    have := e.injective (Subtype.val_injective (h0.trans he₀.symm))
    simpa only [Subtype.mk.injEq, hγs (hs₁δ (Ioc_subset_Icc_self hs))] using this
  · refine hεW ?_
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg hs.1]
    exact hs.2.trans_le ((min_le_left _ _).trans (half_lt_self hε).le)
  · have : e ⟨_, hcl s⟩ ∈ e '' {s | (s : ℝ) < s₁} :=
      ⟨_, by simpa only [mem_ofPred_eq, hγs (hs₁δ (Ico_subset_Icc_self hs))] using hs.2, rfl⟩
    rw [← hW₂e] at this
    exact this
  · -- A pair of the compactified space in `W` lies on the arc before `s₁`.
    have hwN : w ∈ N := hW₁N ⟨hw.1, hwS⟩
    have : (⟨w, hwN⟩ : N) ∈ Subtype.val ⁻¹' W₂ := hw.2
    rw [hW₂e] at this
    obtain ⟨s, hs, hsw⟩ := this
    refine ⟨s, ⟨s.property.1, hs⟩, ?_⟩
    have hs' : (s : ℝ) ∈ Icc 0 (δ / 2) := hs₁δ ⟨s.property.1, (le_of_lt hs)⟩
    simp only [γ, hγs hs']
    exact congrArg Subtype.val hsw

include h hf in
/-- **Near the broken pair, the readings of the Latour cell lie on the gluing arc.** Let `W` be an
open set of pairs whose second points lie in `W^s(r)`, in which every pair of the compactified
space of trajectory pairs from `x` to `r` on the levels `c j₀` and `c j₂` lies on the arc `γ`
before `s₁`. Then so do the readings on these levels of every point of the Latour cell of `x`
ending below `c j₂` whose readings lie in `W`. For an unbroken point this is the definition of `W`,
and every point of the Latour cell is a limit of unbroken ones, whose readings stay on the compact
arc. -/
private theorem exists_mem_Ico_eq_readings [Countable ι]
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {x r : criticalPoints 𝓘(ℝ, E) f}
    {j₀ j₂ : c ⁻¹' Iio (f x)} (h₂₀ : c j₂ < c j₀) {s₁ : ℝ} {γ : ℝ → M × M}
    (hγ : Continuous γ) (hγS : ∀ s ∈ Ioc 0 s₁, γ s ∈ hX.morseTrajectoryPairs x r (c j₀) (c j₂))
    {W : Set (M × M)} (hW : IsOpen W) (hWr : ∀ w ∈ W, w.2 ∈ hX.flow.stableSet r)
    (hWγ : ∀ w ∈ W, w ∈ insert (γ 0) (hX.morseTrajectoryPairs x r (c j₀) (c j₂)) →
      ∃ s ∈ Ico 0 s₁, γ s = w)
    (w : hX.morseLatourCell c x) (hv : f (w : M × (c ⁻¹' Iio (f x) → M)).1 < c j₂)
    (hwW : readings j₀ j₂ w ∈ W) :
    ∃ s ∈ Ico 0 s₁, γ s = readings j₀ j₂ w := by
  have hP : Continuous (readings j₀ j₂ : M × (c ⁻¹' Iio (f x) → M) → M × M) := by
    rw [funext (readings_def j₀ j₂)]
    fun_prop
  set K := γ '' Icc 0 s₁
  have hK : IsClosed K := (isCompact_Icc.image hγ).isClosed
  set A := {w : M × (c ⁻¹' Iio (f x) → M) | f w.1 < c j₂ ∧ readings j₀ j₂ w ∈ W}
  have hA : IsOpen A :=
    (isOpen_lt (hX.mdifferentiable.continuous.comp continuous_fst) continuous_const).inter
      (hW.preimage hP)
  -- The readings of an unbroken point of `A` lie on the arc.
  have hunb : A ∩ hX.morseUnstableRecords x ((c ⁻¹' Iio (f x)).domRestrict c) ⊆
      readings j₀ j₂ ⁻¹' K := by
    rintro u ⟨⟨hu, huW⟩, hurec⟩
    obtain ⟨hu1, hu2⟩ := hX.mem_morseUnstableRecords.1 hurec
    simp only [Set.domRestrict_apply] at hu2
    have hur : u.1 ∈ hX.flow.stableSet r := by
      have hu₂ := hWr _ huW
      rw [snd_readings, hu2 j₂] at hu₂
      exact (hX.upperLevelPoint_mem_stableSet_iff _ _).1 hu₂
    have hPu : readings j₀ j₂ u =
        (hX.upperLevelPoint (c j₀) u.1, hX.upperLevelPoint (c j₂) u.1) := by
      rw [readings_def, hu2 j₀, hu2 j₂]
    obtain ⟨s, hs, hsu⟩ := hWγ _ huW (Or.inr (hPu ▸
      hX.mk_upperLevelPoint_mem_morseTrajectoryPairs ⟨hu1, hur⟩ (hu.trans h₂₀).le hu.le
        j₀.property j₂.property))
    exact ⟨s, Ico_subset_Icc_self hs, hsu⟩
  -- Every point of the Latour cell is a limit of unbroken ones.
  have hcl := h.closure_morseUnstableRecords hf (c := (c ⁻¹' Iio (f x)).domRestrict c)
    (mfderiv_ne_zero_of_apply_eq fun i ↦ hc i.val) (fun i ↦ i.property)
  have hwK : readings j₀ j₂ w ∈ K := by
    have hw : (w : M × (c ⁻¹' Iio (f x) → M)) ∈
        A ∩ closure (hX.morseUnstableRecords x ((c ⁻¹' Iio (f x)).domRestrict c)) :=
      ⟨⟨hv, hwW⟩, hcl.symm ▸ mem_morseLatourCell.1 w.property⟩
    exact closure_minimal hunb (hK.preimage hP) (hA.inter_closure hw)
  obtain ⟨s, hs, hsw⟩ := hwK
  refine hWγ _ hwW ?_
  rcases hs.1.eq_or_lt with rfl | hs0
  · exact Or.inl hsw.symm
  · exact Or.inr (hsw ▸ hγS s ⟨hs0, hs.2⟩)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- Near `0`, the points of positive first coordinate have first coordinate in `(0, s₁]` and
second coordinate in `(v₁ - v₀, v₂ - v₀)`. -/
private theorem eventually_mem_Ioc_and_add_mem_Ioo {s₁ v₀ v₁ v₂ : ℝ} (hs₁ : 0 < s₁)
    (hv₀ : v₀ ∈ Ioo v₁ v₂) :
    ∀ᶠ s : ℝ × ℝ in 𝓝[{s | 0 < s.1}] 0, s.1 ∈ Ioc 0 s₁ ∧ v₀ + s.2 ∈ Ioo v₁ v₂ := by
  have : {s : ℝ × ℝ | s.1 < s₁ ∧ v₀ + s.2 ∈ Ioo v₁ v₂} ∈ 𝓝 0 :=
    ((isOpen_lt continuous_fst continuous_const).inter (isOpen_Ioo.preimage
      (continuous_const.add continuous_snd))).mem_nhds ⟨hs₁, by simpa using hv₀⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds this] with s hs₀ hs
  exact ⟨⟨hs₀, hs.1.le⟩, hs.2⟩

section GluingArc

variable [Countable ι] (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {x z r : criticalPoints 𝓘(ℝ, E) f} {j₀ j₂ : c ⁻¹' Iio (f x)}
  {a : hX.morseBrokenTrajectorySpace c x z} {y₂ : M} {s₁ : ℝ} {γ : ℝ → M × M} {W : Set (M × M)}

include h hf in
/-- **The glued half-trajectories depend continuously on their level and depth.** On a compact box
`[v₁, v₂] × [0, s₁]` of levels between `f r` and `c j₂` and depths, the glued half-trajectories form
a continuous family. The readings that determine them, their end level and their points on the
levels `c j₀` and `c j₂`, depend continuously on the record, and are injective on the compact set of
records whose readings lie on the arc; so they invert continuously there. -/
private theorem continuousOn_gluedRecord (G : hX.IsGluingArc a r j₀ j₂ y₂ s₁ γ W)
    {v₁ v₂ : ℝ} (hv₁ : f r < v₁) (hv₂ : v₂ < c j₂) :
    ContinuousOn (fun d : ℝ × ℝ ↦ hX.gluedRecord hc a G.mem.1 G.snd_mem_unstableSet d.1 d.2)
      (Icc v₁ v₂ ×ˢ Icc 0 s₁) := by
  have : CompactSpace (hX.morseLatourCell c x) := h.compactSpace_morseLatourCell hf
    (mfderiv_ne_zero_of_apply_eq hc) x
  -- The readings of a record: its end level and its points on the levels `c j₀` and `c j₂`.
  set Φ : hX.morseLatourCell c x → ℝ × (M × M) := fun w ↦
    (f (w : M × (c ⁻¹' Iio (f x) → M)).1, readings j₀ j₂ w)
  have hΦ : Continuous Φ := by
    have := hX.mdifferentiable.continuous
    simp only [Φ, readings_def]
    fun_prop
  set C := {w | (Φ w).1 ∈ Icc v₁ v₂ ∧ (Φ w).2 ∈ γ '' Icc 0 s₁}
  have hC : IsClosed C := (isClosed_Icc.preimage (continuous_fst.comp hΦ)).inter
    ((isCompact_Icc.image G.continuous).isClosed.preimage (continuous_snd.comp hΦ))
  have hv {v : ℝ} (hv : v ∈ Icc v₁ v₂) : v ∈ Ioo (f r) (c j₂) :=
    ⟨hv₁.trans_le hv.1, hv.2.trans_lt hv₂⟩
  have hread {d : ℝ × ℝ} (hd : d ∈ Icc v₁ v₂ ×ˢ Icc 0 s₁) :=
    value_and_readings_gluedRecord hc G (hv hd.1) hd.2
  -- Records of `C` with the same readings are the same glued half-trajectory.
  have hinj : InjOn Φ C := by
    rintro w ⟨hw₁, s, hs, hsw⟩ w' ⟨hw₁', s', hs', hsw'⟩ hΦw
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hΦw
    obtain rfl : s = s' := G.injOn hs hs' (hsw.trans (h₂.trans hsw'.symm))
    rw [← gluedRecord_eq hc G w (hv hw₁) hs hsw, ← gluedRecord_eq hc G w' (hv hw₁') hs hsw']
    exact congrArg (hX.gluedRecord hc a G.mem.1 G.snd_mem_unstableSet · s) h₁
  -- `show` unfolds the local `Φ` in the membership in `C`, so that `rw` can reach the end level.
  have hmaps {d : ℝ × ℝ} (hd : d ∈ Icc v₁ v₂ ×ˢ Icc 0 s₁) :
      hX.gluedRecord hc a G.mem.1 G.snd_mem_unstableSet d.1 d.2 ∈ C :=
    ⟨show f _ ∈ _ by rw [(hread hd).1]; exact hd.1, d.2, hd.2, (hread hd).2.symm⟩
  have hcomp : ContinuousOn (fun d : ℝ × ℝ ↦
      Φ (hX.gluedRecord hc a G.mem.1 G.snd_mem_unstableSet d.1 d.2)) (Icc v₁ v₂ ×ˢ Icc 0 s₁) :=
    (continuous_fst.prodMk (G.continuous.comp continuous_snd)).continuousOn.congr fun d hd ↦
      Prod.ext (hread hd).1 (hread hd).2
  -- The readings are injective on the compact set `C`, so they invert continuously there.
  exact fun d hd ↦ hC.isCompact.tendsto_nhds_of_tendsto_comp hΦ.continuousOn hinj
    (eventually_nhdsWithin_of_forall fun _ ↦ hmaps) (hmaps hd) (hcomp d hd)

include h hf in
/-- **The glued half-trajectories near a level tend to the broken one.** As the depth `s.1 > 0`
tends to `0` and the level `v₀ + s.2` tends to `v₀`, the glued half-trajectories tend to the one of
depth `0` on the level `v₀`. -/
private theorem tendsto_gluedRecord (G : hX.IsGluingArc a r j₀ j₂ y₂ s₁ γ W)
    {v₀ v₁ v₂ : ℝ} (hv₁ : f r < v₁) (hv₀ : v₀ ∈ Ioo v₁ v₂) (hv₂ : v₂ < c j₂) :
    Tendsto (fun s : ℝ × ℝ ↦ hX.gluedRecord hc a G.mem.1 G.snd_mem_unstableSet (v₀ + s.2) s.1)
      (𝓝[{s | 0 < s.1}] 0) (𝓝 (hX.gluedRecord hc a G.mem.1 G.snd_mem_unstableSet v₀ 0)) := by
  have hg : Tendsto (fun s : ℝ × ℝ ↦ (v₀ + s.2, s.1)) (𝓝[{s | 0 < s.1}] 0)
      (𝓝[Icc v₁ v₂ ×ˢ Icc 0 s₁] (v₀, 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using ((by fun_prop : Continuous fun s : ℝ × ℝ ↦
      (v₀ + s.2, s.1)).tendsto 0).mono_left nhdsWithin_le_nhds,
      (eventually_mem_Ioc_and_add_mem_Ioo G.pos hv₀).mono
        fun s hs ↦ ⟨Ioo_subset_Icc_self hs.2, Ioc_subset_Icc_self hs.1⟩⟩
  exact (h.continuousOn_gluedRecord hf hc G hv₁ hv₂ (v₀, 0)
    ⟨Ioo_subset_Icc_self hv₀, left_mem_Icc.2 G.pos.le⟩).tendsto.comp hg

include h hf in
/-- **In the gluing window, a point is glued at its end level and its depth.** Let `σ` read the
depth of the pairs of the arc `γ`. A point `w` of the Latour cell of `x` ending between `f r` and
`c j₂`, with readings on the levels `c j₀` and `c j₂` in the open set `W`, has readings on the arc
before `s₁`, at the depth they read, and is the glued half-trajectory at its end level and that
depth. -/
private theorem gluedRecord_eq_of_readings_mem (G : hX.IsGluingArc a r j₀ j₂ y₂ s₁ γ W)
    {σ : M × M → ℝ} (hσγ : ∀ s ∈ Icc 0 s₁, σ (γ s) = s) (w : hX.morseLatourCell c x)
    (hv : f (w : M × (c ⁻¹' Iio (f x) → M)).1 ∈ Ioo (f r) (c j₂)) (hwW : readings j₀ j₂ w ∈ W) :
    σ (readings j₀ j₂ w) ∈ Ico 0 s₁ ∧ γ (σ (readings j₀ j₂ w)) = readings j₀ j₂ w ∧
      hX.gluedRecord hc a G.mem.1 G.snd_mem_unstableSet (f (w : M × (c ⁻¹' Iio (f x) → M)).1)
        (σ (readings j₀ j₂ w)) = w := by
  obtain ⟨s, hs, hsw⟩ := h.exists_mem_Ico_eq_readings hf hc (G.level₂_lt.trans G.lt_level₀)
    G.continuous G.mem_pairs G.isOpen G.snd_mem_stableSet G.exists_eq w hv.2 hwW
  rw [← hsw, hσγ s (Ico_subset_Icc_self hs)]
  exact ⟨hs, rfl, gluedRecord_eq hc G w hv (Ico_subset_Icc_self hs) hsw⟩

include h hf in
/-- **The half-ball chart at a glued half-trajectory of depth `0`.** Let `σ` read the depth of the
pairs of the arc `γ`. Near the glued half-trajectory of depth `0` on a level `v₀` between `f r` and
`c j₂`, the points of the Latour cell of `x` are read homeomorphically onto a half-ball of
`ℝ × ℝ` by their depth on the arc and their end level minus `v₀`, and the boundary of the cell is
the face of depth `0` (`TauCeti.exists_homeomorph_Ico_prod_ball_of_injOn`). -/
private theorem exists_homeomorph_Ico_prod_ball_gluedRecord (G : hX.IsGluingArc a r j₀ j₂ y₂ s₁ γ W)
    (hdense : Ioo (f z) (f x) ⊆ closure (range c)) {σ : M × M → ℝ}
    (hσ : ContinuousOn σ (γ '' Icc 0 s₁)) (hσγ : ∀ s ∈ Icc 0 s₁, σ (γ s) = s) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (f r) (c j₂)) :
    ∃ (O : Set (hX.morseLatourCell c x)) (δ : ℝ)
      (χ : O ≃ₜ (Ico 0 δ ×ˢ Metric.ball (0 : ℝ) δ : Set (ℝ × ℝ))), IsOpen O ∧
        hX.gluedRecord hc a G.mem.1 G.snd_mem_unstableSet v₀ 0 ∈ O ∧
        ∀ ρ : O, (ρ : hX.morseLatourCell c x) ∈ hX.morseLatourCellBoundary c x ↔
          (χ ρ : ℝ × ℝ).1 = 0 := by
  have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) x
  -- The readings: the points on the levels `c j₀` and `c j₂`, and the end level.
  have hP : Continuous fun w : hX.morseLatourCell c x ↦ readings j₀ j₂ w := by
    simp only [readings_def]; fun_prop
  have hℓ : Continuous fun w : hX.morseLatourCell c x ↦ f (w : M × (c ⁻¹' Iio (f x) → M)).1 :=
    hX.mdifferentiable.continuous.comp (continuous_fst.comp continuous_subtypeVal)
  obtain ⟨v₁, v₂, hv₁, hv₀', hv₂⟩ : ∃ v₁ v₂, f r < v₁ ∧ v₀ ∈ Ioo v₁ v₂ ∧ v₂ < c j₂ :=
    ⟨(f r + v₀) / 2, (v₀ + c j₂) / 2, by linarith [hv₀.1], ⟨by linarith [hv₀.1],
      by linarith [hv₀.2]⟩, by linarith [hv₀.2]⟩
  have hv {v : ℝ} (hv : v ∈ Ioo v₁ v₂) : v ∈ Ioo (f r) (c j₂) := ⟨hv₁.trans hv.1, hv.2.trans hv₂⟩
  -- In the window of points ending between `v₁` and `v₂` with readings in `W`, a point is the
  -- glued half-trajectory at its end level and its depth on the arc.
  have hVg (w : hX.morseLatourCell c x)
      (hw : f (w : M × (c ⁻¹' Iio (f x) → M)).1 ∈ Ioo v₁ v₂ ∧ readings j₀ j₂ w ∈ W) :=
    h.gluedRecord_eq_of_readings_mem hf hc G hσγ w (hv hw.1) hw.2
  -- The glued half-trajectories are read by their depth and their level.
  have hΞ {v s : ℝ} (hv' : v ∈ Ioo v₁ v₂) (hs : s ∈ Icc 0 s₁) :
      (σ (readings j₀ j₂ (hX.gluedRecord hc a G.mem.1 G.snd_mem_unstableSet v s)),
        f (hX.gluedRecord hc a G.mem.1 G.snd_mem_unstableSet v s :
          M × (c ⁻¹' Iio (f x) → M)).1 - v₀) = (s, v - v₀) ∧
      readings j₀ j₂ (hX.gluedRecord hc a G.mem.1 G.snd_mem_unstableSet v s) = γ s ∧
      f (hX.gluedRecord hc a G.mem.1 G.snd_mem_unstableSet v s :
        M × (c ⁻¹' Iio (f x) → M)).1 = v := by
    obtain ⟨h₁, h₂⟩ := value_and_readings_gluedRecord hc G (hv hv') hs
    exact ⟨by rw [h₂, hσγ s hs, h₁], h₂, h₁⟩
  -- A compact neighbourhood of the glued half-trajectory of depth `0` inside the window.
  have h0 : (0 : ℝ) ∈ Icc 0 s₁ := left_mem_Icc.2 G.pos.le
  obtain ⟨N, hNw, hNc, hNV⟩ := exists_mem_nhds_isClosed_subset
    (((isOpen_Ioo.preimage hℓ).inter (G.isOpen.preimage hP)).mem_nhds
      ⟨(hΞ hv₀' h0).2.2 ▸ hv₀',
        mem_preimage.2 ((hΞ hv₀' h0).2.1 ▸ G.mem_window 0 (left_mem_Ico.2 G.pos))⟩)
  obtain ⟨O, δ, χ, hO, hβO, hON, -, hχ⟩ := exists_homeomorph_Ico_prod_ball_of_injOn
    (Ξ := fun w : hX.morseLatourCell c x ↦
      (σ (readings j₀ j₂ w), f (w : M × (c ⁻¹' Iio (f x) → M)).1 - v₀)) hNw hNc.isCompact
    ((hσ.comp hP.continuousOn fun w hw ↦
      ⟨_, Ico_subset_Icc_self (hVg w (hNV hw)).1, (hVg w (hNV hw)).2.1⟩).prodMk
      (hℓ.sub continuous_const).continuousOn)
    (fun w hw w' hw' hww' ↦ by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj hww'
      rw [← (hVg w (hNV hw)).2.2, ← (hVg w' (hNV hw')).2.2, h₁, sub_left_inj.1 h₂])
    (fun w hw ↦ (hVg w (hNV hw)).1.1)
    ((hΞ hv₀' h0).1.trans (by rw [sub_self, Prod.mk_zero_zero]))
    (h.tendsto_gluedRecord hf hc G hv₁ hv₀' hv₂)
    ((eventually_mem_Ioc_and_add_mem_Ioo G.pos hv₀').mono fun s hs ↦
      (hΞ hs.2 (Ioc_subset_Icc_self hs.1)).1.trans (by rw [add_sub_cancel_left]))
  -- In the chart, the boundary is the face of depth `0`.
  refine ⟨O, δ, χ, hO, hβO, fun ρ ↦ ?_⟩
  obtain ⟨hρs, -, hρ⟩ := hVg ρ.val (hNV (hON ρ.property))
  rw [hχ, ← hX.gluedRecord_mem_morseLatourCellBoundary_iff hc a G.mem.1 G.snd_mem_unstableSet
    hdense hρs (v := f (ρ.val : M × (c ⁻¹' Iio (f x) → M)).1), hρ]

include h hf in
/-- **The glued half-trajectories form a local collar.** Given a gluing arc `γ` of a broken
trajectory from `x` through `z` to `r`, read on the levels `c j₀` and `c j₂`, and an open set `W` in
which it is the only part of the compactified space of trajectory pairs, the boundary of the Latour
cell of `x` has a local collar at the glued half-trajectory of depth `0` on a level `v₀` between
`f r` and `c j₂`: the half-ball chart of `exists_homeomorph_Ico_prod_ball_gluedRecord` pushes the
boundary into the cell along the depth (`IsOpen.exists_isCollar_of_homeomorph_Ico_prod_ball`). -/
private theorem exists_isCollar_gluedRecord (G : hX.IsGluingArc a r j₀ j₂ y₂ s₁ γ W)
    (hdense : Ioo (f z) (f x) ⊆ closure (range c)) {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (f r) (c j₂)) :
    ∃ U : Set (hX.morseLatourCellBoundary c x), IsOpen U ∧
      ⟨hX.morseLatourCellComp hc x z (a, hX.gluedBase G.mem.1 v₀),
        hX.morseLatourCellComp_mem_morseLatourCellBoundary hc hdense _⟩ ∈ U ∧
      ∃ ψ : U × Ico (0 : ℝ) 1 → hX.morseLatourCell c x,
        IsCollar (Subtype.val ∘ ((↑) : U → hX.morseLatourCellBoundary c x)) ψ ∧
          ∀ q, ψ q ∈ range (Subtype.val : hX.morseLatourCellBoundary c x → _) →
            (q.2 : ℝ) = 0 := by
  -- The depth of a pair of the arc, continuous on the arc.
  classical
  obtain ⟨O, δ, χ, hO, hβO, hB⟩ := h.exists_homeomorph_Ico_prod_ball_gluedRecord hf hc G hdense
    (σ := Function.invFunOn γ (Icc 0 s₁))
    (G.continuous.continuousOn.continuousOn_invFunOn_image_of_isCompact isCompact_Icc subset_rfl
      G.injOn (by simp))
    (fun _ hs ↦ G.injOn.leftInvOn_invFunOn hs) hv₀
  obtain ⟨col, hcol, hcolB⟩ := hO.exists_isCollar_of_homeomorph_Ico_prod_ball χ hB
  have hβO' : hX.morseLatourCellComp hc x z (a, hX.gluedBase G.mem.1 v₀) ∈ O :=
    hX.gluedRecord_zero hc a G.mem.1 G.snd_mem_unstableSet (v := v₀) ▸ hβO
  exact ⟨Subtype.val ⁻¹' O, hO.preimage continuous_subtypeVal, hβO', col, hcol, hcolB⟩

end GluingArc

include h hf in
/-- **The local collar at a once-broken half-trajectory, from its two levels.** Let `a` be an
unbroken trajectory from `x` to `z` and `y₂` a point of a trajectory from `z` to a critical point
`r` of index `0`, with `ind x = ind z + 1 = ind r + 2`, on a level `c j₂`, and let `c j₀` be a level
between `f z` and `f x`. If every critical value below `f x`, respectively `f z`, lies below `c j₀`,
respectively `c j₂`, the boundary of the Latour cell of `x` has a local collar at the
half-trajectory following `a` and then the orbit of `y₂`, ending on a level `v₀` between `f r` and
`c j₂`. The collar is glued along the arc of
`IsMorseSmale.exists_homeomorph_Ico_of_mem_unstableSet_inter_stableSet` at the broken trajectory
through the point of `a` on `c j₀` and `y₂`, restricted to the pairs ending in the open set
`W^s(r)`. -/
private theorem exists_isCollar_gluedRecord_of_mem [Countable ι]
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {x z r : criticalPoints 𝓘(ℝ, E) f}
    {j₀ j₂ : c ⁻¹' Iio (f x)}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + 1)
    (hzr : manifoldMorseIndex 𝓘(ℝ, E) f z = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = 0) {a : hX.morseBrokenTrajectorySpace c x z}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z) {y₂ : M}
    (hy₂ : y₂ ∈ hX.flow.unstableSet z ∩ hX.flow.stableSet r) (hfy₂ : f y₂ = c j₂)
    (hzj₀ : f z < c j₀) (hj₂z : c j₂ < f z)
    (hj₀ : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y < f x → f y < c j₀)
    (hj₂ : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y < f z → f y < c j₂)
    (hdense : Ioo (f z) (f x) ⊆ closure (range c)) {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (f r) (c j₂)) :
    ∃ U : Set (hX.morseLatourCellBoundary c x), IsOpen U ∧
      ⟨hX.morseLatourCellComp hc x z (a, hX.gluedBase hy₂.1 v₀),
        hX.morseLatourCellComp_mem_morseLatourCellBoundary hc hdense _⟩ ∈ U ∧
      ∃ ψ : U × Ico (0 : ℝ) 1 → hX.morseLatourCell c x,
        IsCollar (Subtype.val ∘ ((↑) : U → hX.morseLatourCellBoundary c x)) ψ ∧
          ∀ q, ψ q ∈ range (Subtype.val : hX.morseLatourCellBoundary c x → _) →
            (q.2 : ℝ) = 0 := by
  -- The point `a₁` of `a` on the level `c j₀`.
  have hrec := notMem_morseBrokenTrajectorySpaceBoundary.1 ha
  obtain ⟨_, -, hap⟩ := hX.mem_morseTrajectoryRecords.1 hrec
  obtain ⟨hfa₁, -⟩ := hap ⟨j₀, hzj₀, j₀.property⟩
  rw [Set.domRestrict_apply] at hfa₁
  set a₁ := (a : c ⁻¹' Ioo (f z) (f x) → M) ⟨j₀, hzj₀, j₀.property⟩
  have ha₁ : a₁ ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z :=
    hX.apply_mem_unstableSet_inter_stableSet_of_mem_morseTrajectoryRecords hrec _
  -- The gluing arc at the broken trajectory through `a₁` and `y₂`.
  obtain ⟨s₁, γ, W, hs₁, hγ, hγi, hγ₀, hγS, hW, hγW, hWγ⟩ :=
    h.exists_gluingPath hf hxz hzr ha₁ hy₂
  rw [hfa₁, hfy₂] at hγS hWγ
  have hγr (s : ℝ) (hs : s ∈ Icc 0 s₁) : (γ s).2 ∈ hX.flow.stableSet r := by
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [hγ₀]
      exact hy₂.2
    · exact (hX.snd_mem_unstableSet_inter_stableSet_of_mem_morseTrajectoryPairs
        (hγS s ⟨hs0, hs.2⟩)).2
  -- The window, restricted to the pairs ending in the open set `W^s(r)`.
  have G : hX.IsGluingArc a r j₀ j₂ y₂ s₁ γ (W ∩ Prod.snd ⁻¹' hX.flow.stableSet r) :=
    { lt_level₀ := hzj₀, level₂_lt := hj₂z, lt_level₀_of_lt := hj₀, lt_level₂_of_lt := hj₂
      notMem_boundary := ha, mem := hy₂, value_eq := hfy₂, pos := hs₁, continuous := hγ
      injOn := hγi, mem_pairs := hγS, apply_zero := hγ₀
      isOpen := hW.inter ((hX.isOpen_stableSet_of_manifoldMorseIndex_eq_zero
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property) hr).preimage continuous_snd)
      snd_mem_stableSet := fun w hw ↦ hw.2
      mem_window := fun s hs ↦ ⟨hγW s hs, hγr s (Ico_subset_Icc_self hs)⟩
      exists_eq := fun w hw hwS ↦ hWγ w hw.1 (hγ₀ ▸ hwS) }
  exact h.exists_isCollar_gluedRecord hf hc G hdense hv₀

omit [FiniteDimensional ℝ E] [T2Space M] in
include hf in
/-- The levels of the local collar: a level `c j₀` between `f z` and `f x` above every critical
value below `f x`, and a level `c j₂` between `f y` and `f z` above every critical value below
`f z`. -/
private theorem exists_levels {x z r : criticalPoints 𝓘(ℝ, E) f} {y : M}
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (hzx : f z < f x) (hry : f r < f y) (hyz : f y < f z) :
    ∃ j₀ j₂ : c ⁻¹' Iio (f x), f z < c j₀ ∧ c j₂ < f z ∧ f y < c j₂ ∧
      (∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y < f x → f y < c j₀) ∧
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y < f z → f y < c j₂ := by
  obtain ⟨c₀, hc₀x, hc₀⟩ := hf.exists_lt_forall_lt (f x)
  obtain ⟨i₀, hi₀⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range (max_lt hc₀x hzx)
    ((Ioo_subset_Ioo_left (le_max_right _ _)).trans (hdense z))
  obtain ⟨c₂, hc₂z, hc₂⟩ := hf.exists_lt_forall_lt (f z)
  obtain ⟨i₂, hi₂⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range (max_lt hc₂z hyz)
    ((Ioo_subset_Ioo (hry.le.trans (le_max_right _ _)) hzx.le).trans (hdense r))
  exact ⟨⟨i₀, hi₀.2⟩, ⟨i₂, hi₂.2.trans hzx⟩, (le_max_right _ _).trans_lt hi₀.1, hi₂.2,
    (le_max_right _ _).trans_lt hi₂.1,
    fun y hy hyx ↦ (hc₀ y hy hyx).trans ((le_max_left _ _).trans_lt hi₀.1),
    fun y hy hyz ↦ (hc₂ y hy hyz).trans ((le_max_left _ _).trans_lt hi₂.1)⟩

include h hf in
/-- **The boundary of an index-two Latour cell is locally collared along the faces of index-one
critical points.** Let `x` be a critical point of index `2` and `z` one of index `1`, `a` an
unbroken trajectory from `x` to `z`, and `b` an unbroken half-trajectory leaving `z` that does not
stay at `z`. The point `a ⋆ b` of the boundary `∂Ū(x)` lies in the interior of the face at `z`.
If no level `c i` is a critical value and the levels are dense below `f x`, then the inclusion of
the boundary is collared near `a ⋆ b`: there is an open neighbourhood `U` of `a ⋆ b` in `∂Ū(x)`
with a collar, an open embedding `U × [0, 1) → Ū(x)` which is the inclusion at depth `0` and meets
the boundary only at depth `0`. This is the local collar of Brown's collaring theorem
(`TauCeti.IsLocallyCollared`) at these points. -/
theorem
    exists_isCollar_morseLatourCellComp_of_manifoldMorseIndex_eq_two_of_manifoldMorseIndex_eq_one
    [Countable ι]
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {x z : criticalPoints 𝓘(ℝ, E) f}
    (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 2) (hz : manifoldMorseIndex 𝓘(ℝ, E) f z = 1)
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {a : hX.morseBrokenTrajectorySpace c x z} (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z)
    {b : hX.morseLatourCell c z} (hb : b ∉ hX.morseLatourCellBoundary c z)
    (hbz : (b : M × (c ⁻¹' Iio (f z) → M)).1 ≠ z) :
    ∃ U : Set (hX.morseLatourCellBoundary c x), IsOpen U ∧
      ⟨hX.morseLatourCellComp hc x z (a, b),
        hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense z) _⟩ ∈ U ∧
      ∃ ψ : U × Ico (0 : ℝ) 1 → hX.morseLatourCell c x,
        IsCollar (Subtype.val ∘ ((↑) : U → hX.morseLatourCellBoundary c x)) ψ ∧
          ∀ q, ψ q ∈ range (Subtype.val : hX.morseLatourCellBoundary c x → _) →
            (q.2 : ℝ) = 0 := by
  have hzx : f z < f x := value_lt_of_mem_morseBrokenTrajectorySpace a.property
  have hy := hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hb
  set y := (b : M × (c ⁻¹' Iio (f z) → M)).1
  -- The orbit of `y` runs from `z` to a critical point `r` of index `0`.
  obtain ⟨r, hzr, hyr⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet hy hbz
  have hr := hX.mfderiv_eq_zero_of_mem_stableSet hyr.2
  have hrind : manifoldMorseIndex 𝓘(ℝ, E) f r = 0 := by
    have := h.manifoldMorseIndex_lt hf hzr ⟨y, hyr⟩
    omega
  have hfy := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hzr hyr
  set r' : criticalPoints 𝓘(ℝ, E) f := ⟨r, mem_criticalPoints_iff_mfderiv_eq_zero.2 hr⟩
  have hr'ind : manifoldMorseIndex 𝓘(ℝ, E) f r' = 0 := hrind
  obtain ⟨j₀, j₂, hzj₀, hj₂z, hyj₂, hj₀, hj₂⟩ := exists_levels hf (r := r') hdense hzx hfy.1 hfy.2
  -- The point `y₂` of the orbit of `y` on the level `c j₂`.
  set y₂ := hX.levelPoint (c j₂) y
  obtain ⟨hy₂, hfy₂⟩ := hX.mapsTo_levelPoint hzr (hfy.1.trans hyj₂) hj₂z hyr
  have hbase := hX.gluedBase_eq hc (r := r') (j := ⟨j₂, hj₂z⟩) hj₂ hy₂ b ⟨hfy.1, hyj₂⟩
    ((hX.apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary hb _).trans
      (hX.upperLevelPoint_of_lt hyj₂))
  obtain ⟨U, hU, hβU, ψ, hψ, hψB⟩ := h.exists_isCollar_gluedRecord_of_mem hf hc (r := r')
    (by omega) (by omega) hr'ind ha hy₂ hfy₂ hzj₀ hj₂z
    hj₀ hj₂ (hdense z) (v₀ := f y) ⟨hfy.1, hyj₂⟩
  -- The glued point of depth `0` on the level of `y` is `a ⋆ b`.
  have hβ : (⟨hX.morseLatourCellComp hc x z (a, hX.gluedBase hy₂.1 (f y)),
      hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense z) _⟩ :
        hX.morseLatourCellBoundary c x) =
      ⟨hX.morseLatourCellComp hc x z (a, b),
        hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense z) _⟩ :=
    Subtype.ext (by rw [hbase])
  exact ⟨U, hU, hβ ▸ hβU, ψ, hψ, hψB⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
