/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Collar
import TauCeti.Geometry.Manifold.Boundary.Collar.Quadrant
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Chart
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Slide.Basic
import TauCeti.Order.Interval.Set.Basic
import TauCeti.Topology.Closure
import TauCeti.Topology.Order.OrderClosed

/-!
# Local collars of the Latour cells at the corners over a sink

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale adapted
pseudo-gradient, and record broken half-trajectories on countably many levels `c i` that avoid the
critical values and are dense between them. Let `r` be a critical point of index `0`, a sink, whose
Latour cell is the single half-trajectory that stays at `r`. For a critical point `x`, a broken
trajectory `a` from `x` to `r` followed by the stay at `r` is the point `a ⋆ u` of the boundary
`∂Ū(x)` of the Latour cell of `x` (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellComp`). When `a`
itself breaks, `a ⋆ u` is a corner of `∂Ū(x)`. This file shows that `∂Ū(x)` is locally collared at
`a ⋆ u`, in the sense of M. Brown's collaring theorem (`TauCeti.IsLocallyCollaredAt`), as soon as
the boundary `∂L(x, r)` of the trajectory space is locally collared at `a`, in every index
(`IsMorseSmale.isLocallyCollaredAt_morseLatourCellComp_of_manifoldMorseIndex_eq_zero`).

Near `a ⋆ u`, the Latour cell is the product of the trajectory space `L(x, r)` with an interval.

* **Stopping broken trajectories.** A broken trajectory `ρ` from `x` to `r` stopped at a level `τ`
  (`TauCeti.IsAdaptedPseudoGradient.morseStopRecord`) is the broken half-trajectory that runs along
  `ρ` down to its point on the level `τ` and stops there. It depends continuously on `ρ` and `τ`
  together, and `a ⋆ u` is `a` stopped at the level of `r`.
* **The product chart.** Choose a level `c j` of the family below the critical values strictly
  between `f r` and `f x`. Below `c j` a broken trajectory into `r` runs along its last piece, an
  unbroken trajectory into `r`, so stopping is injective on `L(x, r) × [f r, c j]`, hence a closed
  embedding of this compact space. Conversely, a point of `Ū(x)` that ends below `c j` and reads on
  `c j` a point of the open stable manifold of the sink `r` is a stopped broken trajectory into `r`,
  by induction on the index along its first breaks. So stopping is an open embedding of
  `L(x, r) × [f r, c j)` into `Ū(x)`.
* **The boundary in the chart.** A stopped trajectory is broken exactly when the trajectory is
  broken or it stops at `r`. So in the chart, `∂Ū(x)` is the boundary `∂L(x, r) × [f r, c j) ∪
  L(x, r) × {f r}` of a product, which is locally collared at `(a, f r)` as soon as `∂L(x, r)` is
  locally collared at `a` (`TauCeti.IsLocallyCollaredAt.subtypeVal_prod_univ_union_univ_prod`).

The boundary of a trajectory space is locally collared at its once-broken trajectories in every
index (`IsMorseSmale.exists_isCollar_of_mem_morseBrokenTrajectorySpaceFaceInterior`), so `∂Ū(x)` is
locally collared at the half-trajectories that break once on the way to a sink and stop there (in
the namespace `IsMorseSmale`,
`isLocallyCollaredAt_morseLatourCellComp_of_mem_morseBrokenTrajectorySpaceFaceInterior`).
These are the corners of the index-two Latour cells, and the local collars there complete the
collar of their boundaries (`TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.IndexTwo`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `isLocallyCollaredAt_morseLatourCellComp_of_manifoldMorseIndex_eq_zero`: the boundary of a
  Latour cell is locally collared at a broken trajectory into a sink followed by the stay there,
  if the boundary of the trajectory space is locally collared at that trajectory.
* `isLocallyCollaredAt_morseLatourCellComp_of_mem_morseBrokenTrajectorySpaceFaceInterior`: the
  boundary of a Latour cell is locally collared at a once-broken trajectory into a sink followed by
  the stay there.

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

open Function Set Filter Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ}

section Stop

variable {hX} (hf : IsMorse 𝓘(ℝ, E) f) {x r : M} (hdense : Ioo (f r) (f x) ⊆ closure (range c))
  {ρ : c ⁻¹' Ioo (f r) (f x) → M}
  (hρ : ρ ∈ hX.morseBrokenTrajectoryRecords x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c))

include hf hdense hρ in
/-- **A broken trajectory contains the orbits of its recorded points.** -/
private theorem morseLevelPoint_flow_apply (hc : ∀ i (y : criticalPoints 𝓘(ℝ, E) f), c i ≠ f y)
    (j : c ⁻¹' Ioo (f r) (f x)) (t : ℝ) :
    hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ (f (hX.flow t (ρ j))) =
      hX.flow t (ρ j) := by
  have hd := subset_closure_range_domRestrict_preimage isOpen_Ioo hdense
  have hj : hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ (c j) = ρ j :=
    hX.morseLevelPoint_apply_level hf hd hρ j
  have hreg : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (hX.morseLevelPoint x r
      ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ (c j)) ≠ 0 := by
    rw [hj]
    exact mfderiv_ne_zero_of_apply_eq hc j (ρ j)
      (hX.value_apply_eq_of_mem_morseBrokenTrajectoryRecords hρ j)
  have h := hX.morseLevelPoint_apply_flow hf hd hρ (Ioo_subset_Icc_self j.property) hreg t
  rwa [hj] at h

/-- **A point of a Latour cell lying on a broken trajectory is a stopped record.** If the end of
`w` and all its recorded points are points of the broken trajectory recorded by `ρ`, then `w` is
`ρ` stopped at the level of its end. -/
private theorem morseStopRecord_eq {w : M × (c ⁻¹' Iio (f x) → M)} (hw : w ∈ hX.morseLatourCell c x)
    (h₁ : hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ (f w.1) = w.1)
    (h₂ : ∀ i, hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ (f (w.2 i)) =
      w.2 i) :
    hX.morseStopRecord c x r ρ (f w.1) = w := by
  refine Prod.ext (by rwa [morseStopRecord_fst]) (funext fun i ↦ ?_)
  have hv := hX.value_snd_apply_eq_max_of_mem_morseBrokenUnstableRecords
    (mem_morseLatourCell.1 hw) i
  rw [Set.domRestrict_apply] at hv
  rw [morseStopRecord_snd_apply, ← hv]
  exact h₂ i

include hf hdense in
/-- **An unbroken trajectory stopped above `r` is an unbroken half-trajectory.** -/
private theorem morseStopRecord_mem_morseUnstableRecords (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0)
    (hr : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f r = 0) (hxr : x ≠ r)
    (hρ : ρ ∈ hX.morseTrajectoryRecords x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c)) {τ : ℝ}
    (hτ : τ ∈ Ioo (f r) (f x)) :
    hX.morseStopRecord c x r ρ τ ∈ hX.morseUnstableRecords x ((c ⁻¹' Iio (f x)).domRestrict c) := by
  obtain ⟨y₀, hy₀, hρy⟩ := hX.mem_morseTrajectoryRecords.1 hρ
  have horb (s : ℝ) : hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ
      (f (hX.flow s y₀)) = hX.flow s y₀ :=
    hX.morseLevelPoint_eq_of_orbit hf (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
      hx hr hxr hy₀ hρy (Or.inr (Or.inr ⟨s, rfl⟩))
  obtain ⟨t, ht⟩ :=
    (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hy₀ hτ.1 hτ.2).exists
  have hyU : hX.flow t y₀ ∈ hX.flow.unstableSet x := (Flow.apply_mem_unstableSet_iff _ _).2 hy₀.1
  have h₁ : (hX.morseStopRecord c x r ρ τ).1 = hX.flow t y₀ := by
    rw [morseStopRecord_fst, ← ht]
    exact horb t
  refine hX.mem_morseUnstableRecords.2 ⟨h₁ ▸ hyU, fun i ↦ ?_⟩
  rw [h₁]
  obtain ⟨s, hs⟩ := hX.exists_upperLevelPoint_eq_flow (c i) (hX.flow t y₀)
  rw [← Flow.map_add] at hs
  have hv : f (hX.upperLevelPoint (c i) (hX.flow t y₀)) = max τ (c i) := by
    rw [hX.apply_upperLevelPoint_eq_max hyU i.property, ht]
  rw [morseStopRecord_snd_apply, Set.domRestrict_apply, ← hv, hs, horb]

include hf hdense hρ in
/-- **A broken trajectory contains the upper level points of the orbits of its recorded
points.** -/
private theorem morseLevelPoint_upperLevelPoint_flow_apply
    (hc : ∀ i (y : criticalPoints 𝓘(ℝ, E) f), c i ≠ f y) (j : c ⁻¹' Ioo (f r) (f x)) (t a : ℝ) :
    hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ
        (f (hX.upperLevelPoint a (hX.flow t (ρ j)))) = hX.upperLevelPoint a (hX.flow t (ρ j)) := by
  obtain ⟨s, hs⟩ := hX.exists_upperLevelPoint_eq_flow a (hX.flow t (ρ j))
  rw [hs, ← Flow.map_add]
  exact hX.morseLevelPoint_flow_apply hf hdense hρ hc j _

end Stop

/-- **A point of a trajectory on a level of the family is the reading of its record.** A point `q`
of a trajectory from `p` to `r` on the level `c j` is the point on `c j` of the record of that
trajectory in the trajectory space `L(p, r)`. -/
private theorem exists_mem_morseTrajectoryRecords_apply_eq {p r : criticalPoints 𝓘(ℝ, E) f}
    {j : c ⁻¹' Ioo (f r) (f p)} {q : M} (hq : q ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r)
    (hqj : f q = c j) :
    ∃ ρ : hX.morseBrokenTrajectorySpace c p r, (ρ : c ⁻¹' Ioo (f r) (f p) → M) ∈
        hX.morseTrajectoryRecords p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) ∧
      (ρ : c ⁻¹' Ioo (f r) (f p) → M) j = q := by
  have hpr : (p : M) ≠ r := ne_of_mem_preimage_Ioo j
  obtain ⟨Φ, hΦ⟩ := hX.exists_homeomorph_morseTrajectoryRecords hpr
    (c := (c ⁻¹' Ioo (f r) (f p)).domRestrict c) (fun i ↦ i.property) j
  set ρ := Φ.symm ⟨q, hq, hqj⟩
  exact ⟨⟨ρ, mem_morseBrokenTrajectorySpace.2 ⟨hpr,
    hX.morseTrajectoryRecords_subset_morseBrokenTrajectoryRecords
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property) hpr _ ρ.property⟩⟩,
    ρ.property, by rw [← hΦ, Homeomorph.apply_symm_apply]⟩

/-! ### Stopping at a sink -/

variable {hX} (hf : IsMorse 𝓘(ℝ, E) f) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

include hf in
/-- **The Latour cell of a critical point of index `0` is its trivial half-trajectory.** -/
private theorem coe_eq_of_manifoldMorseIndex_eq_zero {r : criticalPoints 𝓘(ℝ, E) f}
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = 0) (u : hX.morseLatourCell c r) :
    (u : M × (c ⁻¹' Iio (f r) → M)) = ((r : M), fun _ ↦ (r : M)) :=
  (hX.morseLatourCell_eq_singleton_of_manifoldMorseIndex_eq_zero hf
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property) hr).subset u.property

/-- **An unbroken trajectory into `z` meets the stable set of no other critical point.** If a
recorded point of an unbroken trajectory from `p` to `z` lies in the stable set of `r`, then
`r = z`. -/
private theorem eq_of_apply_mem_stableSet {p z r : criticalPoints 𝓘(ℝ, E) f}
    {a : hX.morseBrokenTrajectorySpace c p z} (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c p z)
    (j : c ⁻¹' Ioo (f z) (f p)) (hS : (a : c ⁻¹' Ioo (f z) (f p) → M) j ∈ hX.flow.stableSet r) :
    r = z := by
  obtain ⟨y₀, hy₀, hay⟩ :=
    hX.mem_morseTrajectoryRecords.1 (notMem_morseBrokenTrajectorySpaceBoundary.1 ha)
  obtain ⟨-, t, ht⟩ := hay j
  refine Subtype.ext ?_
  by_contra hne
  exact (Flow.disjoint_stableSet hne).notMem_of_mem_left (ht ▸ hS)
    ((Flow.apply_mem_stableSet_iff _ t).2 hy₀.2)

include hf hc in
/-- **Following a broken trajectory into a sink and staying there is stopping it at the sink.** If
`r` has index `0`, its Latour cell is a single point, and the composite of a broken trajectory `ρ`
from `x` to `r` with it is `ρ` stopped at the level of `r`. -/
private theorem coe_morseLatourCellComp_eq_morseStopRecord {x r : criticalPoints 𝓘(ℝ, E) f}
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = 0) (hdense : Ioo (f r) (f x) ⊆ closure (range c))
    (ρ : hX.morseBrokenTrajectorySpace c x r) (u : hX.morseLatourCell c r) :
    (hX.morseLatourCellComp hc x r (ρ, u) : M × (c ⁻¹' Iio (f x) → M)) =
      hX.morseStopRecord c x r ρ (f r) := by
  obtain rfl : u = hX.morseLatourCellBase c r :=
    Subtype.ext ((coe_eq_of_manifoldMorseIndex_eq_zero hf hr u).trans
      (hX.coe_morseLatourCellBase c r).symm)
  exact hX.coe_morseLatourCellComp_morseLatourCellBase hc hf hdense ρ

include hf hc in
/-- **An unbroken half-trajectory into `r` is an unbroken trajectory stopped above `r`.** If the
end of an unbroken half-trajectory `w` leaving `x` lies below a level `c j₂` of the family, and its
reading on `c j₂` lies in the stable set of `r`, then `w` is the trajectory from `x` to `r` through
its end, stopped at its end. -/
private theorem exists_morseStopRecord_eq_of_mem_morseUnstableRecords
    {x r : criticalPoints 𝓘(ℝ, E) f}
    (hdense : Ioo (f r) (f x) ⊆ closure (range c)) {j₁ j₂ : c ⁻¹' Ioo (f r) (f x)}
    (h₂₁ : c j₂ < c j₁) {w : M × (c ⁻¹' Iio (f x) → M)}
    (hw : w ∈ hX.morseUnstableRecords x ((c ⁻¹' Iio (f x)).domRestrict c)) (hw₁ : f w.1 < c j₂)
    (hwS : w.2 ⟨j₂, j₂.property.2⟩ ∈ hX.flow.stableSet r) :
    ∃ ρ ∈ hX.morseBrokenTrajectorySpace c x r,
      f r ≤ f w.1 ∧ hX.morseStopRecord c x r ρ (f w.1) = w := by
  obtain ⟨hyU, hrec⟩ := hX.mem_morseUnstableRecords.1 hw
  have hxr : (x : M) ≠ r := ne_of_mem_preimage_Ioo j₂
  -- The end lies on the trajectory through its reading on `c j₂`, which runs into `r`.
  have hyS : w.1 ∈ hX.flow.stableSet r :=
    (hX.upperLevelPoint_mem_stableSet_iff _ _).1 ((hrec ⟨j₂, j₂.property.2⟩) ▸ hwS)
  -- The record `ρ` of that trajectory, through the reading of the end on `c j₁`.
  obtain ⟨s₁, hs₁⟩ := hX.exists_flow_upperLevelPoint_eq (c j₁) w.1
  obtain ⟨ρ, -, hρ₁⟩ := hX.exists_mem_morseTrajectoryRecords_apply_eq
    (hX.upperLevelPoint_mem_unstableSet_inter_stableSet ⟨hyU, hyS⟩ (c j₁))
    (hX.apply_upperLevelPoint_of_mem_unstableSet hyU j₁.property.2 (hw₁.trans h₂₁))
  have hρB := (mem_morseBrokenTrajectorySpace.1 ρ.property).2
  have hy₁ : w.1 = hX.flow s₁ ((ρ : c ⁻¹' Ioo (f r) (f x) → M) j₁) := by rw [hρ₁, hs₁]
  refine ⟨ρ, ρ.property, (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxr ⟨hyU, hyS⟩).1.le,
    hX.morseStopRecord_eq (mem_morseLatourCell.2
      (hX.morseUnstableRecords_subset_morseBrokenUnstableRecords (fun i ↦ i.property) hw)) ?_
      fun i ↦ ?_⟩
  · rw [hy₁]
    exact hX.morseLevelPoint_flow_apply hf hdense hρB hc j₁ s₁
  · rw [hrec i, Set.domRestrict_apply, hy₁]
    exact hX.morseLevelPoint_upperLevelPoint_flow_apply hf hdense hρB hc j₁ s₁ _


include hf hc in
/-- **A trajectory into `r` followed by the stay at `r`.** If the first break of a point of the
Latour cell of `x` lies at a critical point `z` below a level `c j₂` and its reading on `c j₂` lies
in the stable set of `r`, a critical point of index `0`, then `z = r`, and the point is its
trajectory stopped at `r`. -/
private theorem exists_morseStopRecord_eq_of_lt {x z r : criticalPoints 𝓘(ℝ, E) f}
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = 0) (hdense : Ioo (f r) (f x) ⊆ closure (range c))
    {j₂ : c ⁻¹' Ioo (f r) (f x)} (h₂ : f z < c j₂) {a : hX.morseBrokenTrajectorySpace c x z}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z) (b : hX.morseLatourCell c z)
    (hS : (hX.morseLatourCellComp hc x z (a, b) : M × (c ⁻¹' Iio (f x) → M)).2
      ⟨j₂, j₂.property.2⟩ ∈ hX.flow.stableSet r) :
    ∃ ρ ∈ hX.morseBrokenTrajectorySpace c x r,
      f r ≤ f (hX.morseLatourCellComp hc x z (a, b) : M × (c ⁻¹' Iio (f x) → M)).1 ∧
      hX.morseStopRecord c x r ρ
          (f (hX.morseLatourCellComp hc x z (a, b) : M × (c ⁻¹' Iio (f x) → M)).1)
        = hX.morseLatourCellComp hc x z (a, b) := by
  rw [coe_morseLatourCellComp_apply] at hS ⊢
  dsimp only at hS ⊢
  rw [concatUnstableRecords_of_lt _ _ _ h₂] at hS
  obtain rfl : r = z := eq_of_apply_mem_stableSet ha ⟨j₂, h₂, j₂.property.2⟩ hS
  have hu := coe_eq_of_manifoldMorseIndex_eq_zero hf hr b
  have he := coe_morseLatourCellComp_eq_morseStopRecord hf hc hr hdense a b
  rw [coe_morseLatourCellComp_apply] at he
  refine ⟨a, a.property, by rw [hu], ?_⟩
  rw [hu] at he ⊢
  exact he.symm


include hf hc in
/-- **Stopping a composite below its break.** A broken trajectory `ρ₁ ⋆ ρ₂` from `x` through `z`
to `r`, stopped at a level `τ ≤ f z`, is `ρ₁` followed by `ρ₂` stopped at `τ`. -/
private theorem morseStopRecord_morseBrokenTrajectorySpaceComp {x z r : criticalPoints 𝓘(ℝ, E) f}
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (ρ₁ : hX.morseBrokenTrajectorySpace c x z) (ρ₂ : hX.morseBrokenTrajectorySpace c z r)
    {τ : ℝ} (hτ : τ ≤ f z) :
    hX.morseStopRecord c x r (hX.morseBrokenTrajectorySpaceComp hc x z r (ρ₁, ρ₂)) τ =
      ((hX.morseStopRecord c z r ρ₂ τ).1, concatUnstableRecords c (fun i ↦ hc i z) ρ₁.val
        (hX.morseStopRecord c z r ρ₂ τ).2) := by
  have hρ₁ := (mem_morseBrokenTrajectorySpace.1 ρ₁.property).2
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · simp only [morseStopRecord_fst]
    exact hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_ge hc (hdense x r) (hdense z r) hf
      (ρ₁, ρ₂) hτ
  dsimp only
  rcases (hc i z).lt_or_gt with hi | hi
  · -- Below the level of `z`, the stopped records are those of `ρ₂`.
    rw [concatUnstableRecords_of_gt _ _ _ hi, morseStopRecord_snd_apply, morseStopRecord_snd_apply]
    exact hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_ge hc (hdense x r) (hdense z r) hf
      (ρ₁, ρ₂) (max_le hτ hi.le)
  · -- Above the level of `z`, they are the records of `ρ₁`.
    rw [concatUnstableRecords_of_lt _ _ _ hi, morseStopRecord_snd_apply,
      max_eq_right (hτ.trans hi.le),
      hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_le hc (hdense x r) (hdense x z) hf
        (ρ₁, ρ₂) hi.le]
    exact hX.morseLevelPoint_apply_level hf
      (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x z)) hρ₁ ⟨i, hi, i.property⟩

namespace IsMorseSmale

variable (h : hX.IsMorseSmale)

include h hf hc in
/-- **A broken trajectory breaks last at a critical point.** A broken trajectory of `∂L(x, r)` is
the concatenation, at some critical point `z`, of a broken trajectory from `x` to `z` and an
unbroken trajectory from `z` to `r`. -/
private theorem exists_last_morseBrokenTrajectorySpaceComp_eq {x r : criticalPoints 𝓘(ℝ, E) f}
    {ρ : hX.morseBrokenTrajectorySpace c x r}
    (hρ : ρ ∈ hX.morseBrokenTrajectorySpaceBoundary c x r) :
    ∃ (z : criticalPoints 𝓘(ℝ, E) f) (ρ₁ : hX.morseBrokenTrajectorySpace c x z)
      (b : hX.morseBrokenTrajectorySpace c z r), b ∉ hX.morseBrokenTrajectorySpaceBoundary c z r ∧
        hX.morseBrokenTrajectorySpaceComp hc x z r (ρ₁, b) = ρ := by
  obtain ⟨n, hn⟩ : ∃ n, manifoldMorseIndex 𝓘(ℝ, E) f x = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  -- Split off the first break, at `z`, and find the last break of the rest.
  obtain ⟨z, a, ρ', -, rfl⟩ :=
    hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc hρ
  by_cases hρ' : ρ' ∈ hX.morseBrokenTrajectorySpaceBoundary c z r
  · obtain ⟨z', ρ₁, b, hb, rfl⟩ := ih _
      (hn ▸ h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property) hρ' rfl
    exact ⟨z', hX.morseBrokenTrajectorySpaceComp hc x z z' (a, ρ₁), b, hb,
      hX.morseBrokenTrajectorySpaceComp_assoc hc x z z' r a ρ₁ b⟩
  · exact ⟨z, a, ρ', hρ', rfl⟩

include h hf hc in
/-- **Below the critical values between its ends, a broken trajectory runs along its last piece.**
If every critical value strictly between `f r` and `f x` lies above `τ`, the point on the level
`τ` of a broken trajectory from `x` to `r` lies on a trajectory into `r` from a critical point
above `τ`. -/
private theorem exists_morseLevelPoint_mem
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x r : criticalPoints 𝓘(ℝ, E) f} (ρ : hX.morseBrokenTrajectorySpace c x r) {τ : ℝ}
    (hτ : τ ∈ Ioo (f r) (f x))
    (hgap : ∀ y : criticalPoints 𝓘(ℝ, E) f, f y ∈ Ioo (f r) (f x) → τ < f y) :
    ∃ q : M, τ < f q ∧ q ≠ r ∧
      hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ τ ∈
        hX.flow.unstableSet q ∩ hX.flow.stableSet r := by
  have hd (p q : criticalPoints 𝓘(ℝ, E) f) :=
    subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense p q)
  have hr := mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property
  by_cases hρ : ρ ∈ hX.morseBrokenTrajectorySpaceBoundary c x r
  · obtain ⟨z, ρ₁, b, hb, rfl⟩ := h.exists_last_morseBrokenTrajectorySpaceComp_eq hf hc hρ
    have hτz := hgap z ⟨value_lt_of_mem_morseBrokenTrajectorySpace b.property,
      value_lt_of_mem_morseBrokenTrajectorySpace ρ₁.property⟩
    refine ⟨z, hτz, (mem_morseBrokenTrajectorySpace.1 b.property).1, ?_⟩
    rw [hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_ge hc (hdense x r) (hdense z r) hf
      (ρ₁, b) hτz.le]
    exact hX.morseLevelPoint_mem_of_mem_morseTrajectoryRecords hf (hd z r)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property) hr
      (mem_morseBrokenTrajectorySpace.1 b.property).1
      (notMem_morseBrokenTrajectorySpaceBoundary.1 hb) ⟨hτ.1, hτz⟩
  · exact ⟨x, hτ.2, (mem_morseBrokenTrajectorySpace.1 ρ.property).1,
      hX.morseLevelPoint_mem_of_mem_morseTrajectoryRecords hf (hd x r)
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property) hr
        (mem_morseBrokenTrajectorySpace.1 ρ.property).1
        (notMem_morseBrokenTrajectorySpaceBoundary.1 hρ) hτ⟩

include h hf hc in
/-- **A stopped broken trajectory is a point of the Latour cell, broken exactly when the trajectory
is broken or stops at its end.** If every critical value strictly between `f r` and `f x` lies
above `τ ∈ [f r, f x)`, then `ρ` stopped at `τ` lies in `Ū(x)`, and it is an unbroken
half-trajectory exactly when `ρ` is unbroken and `τ ≠ f r`. -/
private theorem morseStopRecord_mem_morseLatourCell
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x r : criticalPoints 𝓘(ℝ, E) f} (ρ : hX.morseBrokenTrajectorySpace c x r) {τ : ℝ}
    (hτ : τ ∈ Ico (f r) (f x))
    (hgap : ∀ y : criticalPoints 𝓘(ℝ, E) f, f y ∈ Ioo (f r) (f x) → τ < f y) :
    hX.morseStopRecord c x r ρ τ ∈ hX.morseLatourCell c x ∧
      (hX.morseStopRecord c x r ρ τ ∈ hX.morseUnstableRecords x ((c ⁻¹' Iio (f x)).domRestrict c) ↔
        ρ ∉ hX.morseBrokenTrajectorySpaceBoundary c x r ∧ τ ≠ f r) := by
  have hr := mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property
  rcases eq_or_lt_of_le hτ.1 with hτr | hτr
  · -- Stopped at `r`, it is `ρ` followed by the stay at `r`.
    rw [← hτr, ← hX.coe_morseLatourCellComp_morseLatourCellBase hc hf (hdense x r) ρ]
    exact ⟨Subtype.property _, iff_of_false (mem_morseLatourCellBoundary.1
      (hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x r) _))
      fun h' ↦ h'.2 rfl⟩
  by_cases hρ : ρ ∈ hX.morseBrokenTrajectorySpaceBoundary c x r
  · -- Broken, it breaks last at some `z` above `τ`, and it is its first part followed by the last
    -- part stopped at `τ`.
    obtain ⟨z, ρ₁, b, hb, rfl⟩ := h.exists_last_morseBrokenTrajectorySpaceComp_eq hf hc hρ
    have hτz := hgap z ⟨value_lt_of_mem_morseBrokenTrajectorySpace b.property,
      value_lt_of_mem_morseBrokenTrajectorySpace ρ₁.property⟩
    have hbu := hX.morseStopRecord_mem_morseUnstableRecords hf (hdense z r)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property) hr
      (mem_morseBrokenTrajectorySpace.1 b.property).1
      (notMem_morseBrokenTrajectorySpaceBoundary.1 hb) ⟨hτr, hτz⟩
    have he : (hX.morseLatourCellComp hc x z (ρ₁, ⟨_, mem_morseLatourCell.2
        (hX.morseUnstableRecords_subset_morseBrokenUnstableRecords (fun i ↦ i.property) hbu)⟩) :
          M × (c ⁻¹' Iio (f x) → M)) =
        hX.morseStopRecord c x r (hX.morseBrokenTrajectorySpaceComp hc x z r (ρ₁, b)) τ := by
      rw [coe_morseLatourCellComp_apply,
        morseStopRecord_morseBrokenTrajectorySpaceComp hf hc hdense ρ₁ b hτz.le]
    rw [← he]
    exact ⟨Subtype.property _, iff_of_false (mem_morseLatourCellBoundary.1
      (hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x z) _))
      fun h' ↦ h'.1 (hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc
        hdense x z r _)⟩
  · -- Unbroken and stopped above `r`, it is an unbroken half-trajectory.
    have hu := hX.morseStopRecord_mem_morseUnstableRecords hf (hdense x r)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property) hr
      (mem_morseBrokenTrajectorySpace.1 ρ.property).1
      (notMem_morseBrokenTrajectorySpaceBoundary.1 hρ) ⟨hτr, hτ.2⟩
    exact ⟨mem_morseLatourCell.2
      (hX.morseUnstableRecords_subset_morseBrokenUnstableRecords (fun i ↦ i.property) hu),
      iff_of_true hu ⟨hρ, hτr.ne'⟩⟩

include h hf hc in
/-- **Stopping is injective below the critical values between the ends.** If every critical value
strictly between `f r` and `f x` lies above `τ₀ < f x`, two broken trajectories from `x` to `r`
stopped at levels in `[f r, τ₀]` give the same record only if they are equal and stop at the same
level. -/
private theorem eq_and_eq_of_morseStopRecord_eq
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x r : criticalPoints 𝓘(ℝ, E) f} {τ₀ : ℝ} (hτ₀ : τ₀ < f x)
    (hgap : ∀ y : criticalPoints 𝓘(ℝ, E) f, f y ∈ Ioo (f r) (f x) → τ₀ < f y)
    {ρ ρ' : hX.morseBrokenTrajectorySpace c x r} {τ τ' : ℝ} (hτ : τ ∈ Icc (f r) τ₀)
    (hτ' : τ' ∈ Icc (f r) τ₀)
    (he : hX.morseStopRecord c x r ρ τ = hX.morseStopRecord c x r ρ' τ') : ρ = ρ' ∧ τ = τ' := by
  have hd := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x r)
  have hρR := (mem_morseBrokenTrajectorySpace.1 ρ.property).2
  have hρR' := (mem_morseBrokenTrajectorySpace.1 ρ'.property).2
  have hlev (σ : hX.morseBrokenTrajectorySpace c x r) (i : c ⁻¹' Ioo (f r) (f x)) :
      hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) σ (c i) = (σ : _ → M) i :=
    hX.morseLevelPoint_apply_level hf hd (mem_morseBrokenTrajectorySpace.1 σ.property).2 i
  -- The level of the stop is the level of the end.
  obtain rfl : τ = τ' := by
    rw [← hX.apply_morseStopRecord_fst hρR ⟨hτ.1, hτ.2.trans hτ₀.le⟩, he,
      hX.apply_morseStopRecord_fst hρR' ⟨hτ'.1, hτ'.2.trans hτ₀.le⟩]
  refine ⟨Subtype.ext (funext fun i ↦ ?_), rfl⟩
  rcases le_or_gt τ (c i) with hi | hi
  · -- At or above the stop, the stopped records are those of the trajectories.
    have hi' := congrArg (fun v : M × (c ⁻¹' Iio (f x) → M) ↦ v.2 ⟨i, i.property.2⟩) he
    simp only [morseStopRecord_snd_apply, max_eq_right hi] at hi'
    rwa [hlev ρ i, hlev ρ' i] at hi'
  · -- Below the stop, both run along a trajectory into `r` through the common end.
    have hτr : f r < τ := i.property.1.trans hi
    obtain ⟨q, hτq, hqr, hm⟩ := h.exists_morseLevelPoint_mem hf hc hdense ρ
      ⟨hτr, hτ.2.trans_lt hτ₀⟩ fun y hy ↦ hτ.2.trans_lt (hgap y hy)
    have hi' := hX.morseLevelPoint_eq_of_morseLevelPoint_eq hf hd hρR hρR'
      ⟨hτr.le, (hτ.2.trans hτ₀.le)⟩ (by simpa only [morseStopRecord_fst] using congrArg Prod.fst he)
      hqr hm (b := c i) ⟨i.property.1, hi.trans hτq⟩
    rwa [hlev ρ i, hlev ρ' i] at hi'

include h hf hc in
/-- **Near the bottom of a Latour cell, every point running into a sink is a stopped broken
trajectory.** Let `r` have index `0`, and let `c j` be a level between `f r` and `f x` below every
critical value strictly between them. A point `v` of the Latour cell of `x` that ends below `c j`
and reads on `c j` a point of the stable set of `r` is some broken trajectory from `x` to `r`
stopped at the level of its end. -/
private theorem exists_morseStopRecord_eq_of_apply_mem_stableSet
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {r : criticalPoints 𝓘(ℝ, E) f} (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = 0) {j : ι}
    {x : criticalPoints 𝓘(ℝ, E) f} (hj : c j ∈ Ioo (f r) (f x))
    (hgap : ∀ y : criticalPoints 𝓘(ℝ, E) f, f y ∈ Ioo (f r) (f x) → c j < f y)
    {v : hX.morseLatourCell c x} (hv₁ : f (v : M × (c ⁻¹' Iio (f x) → M)).1 < c j)
    (hvS : (v : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j, hj.2⟩ ∈ hX.flow.stableSet r) :
    ∃ ρ : hX.morseBrokenTrajectorySpace c x r, f r ≤ f (v : M × (c ⁻¹' Iio (f x) → M)).1 ∧
      hX.morseStopRecord c x r ρ (f (v : M × (c ⁻¹' Iio (f x) → M)).1) = v := by
  obtain ⟨n, hn⟩ : ∃ n, manifoldMorseIndex 𝓘(ℝ, E) f x = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hb : v ∈ hX.morseLatourCellBoundary c x
  swap
  · -- An unbroken half-trajectory is an unbroken trajectory stopped at its end.
    obtain ⟨j₁, hj₁⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range hj.2
      fun t ht ↦ hdense x r ⟨hj.1.trans ht.1, ht.2⟩
    obtain ⟨ρ, hρ, hle, he⟩ := hX.exists_morseStopRecord_eq_of_mem_morseUnstableRecords hf hc
      (hdense x r) (j₁ := ⟨j₁, hj.1.trans hj₁.1, hj₁.2⟩) (j₂ := ⟨j, hj⟩) hj₁.1
      (notMem_morseLatourCellBoundary.1 hb) hv₁ hvS
    exact ⟨⟨ρ, hρ⟩, hle, he⟩
  -- A broken half-trajectory breaks first at some `z`.
  obtain ⟨z, a, b, ha, rfl⟩ := hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc hb
  have hzx := value_lt_of_mem_morseBrokenTrajectorySpace a.property
  rcases (hc j z).lt_or_gt with hjz | hzj
  · -- Above `c j`: the rest is a stopped trajectory from `z` to `r`, by induction.
    rw [coe_morseLatourCellComp_apply] at hv₁ hvS ⊢
    dsimp only at hv₁ hvS ⊢
    rw [concatUnstableRecords_of_gt _ _ _ hjz] at hvS
    obtain ⟨ρ', hle, he⟩ := ih _
      (hn ▸ h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property)
      ⟨hj.1, hjz⟩ (fun y hy ↦ hgap y ⟨hy.1, hy.2.trans hzx⟩) hv₁ hvS rfl
    refine ⟨hX.morseBrokenTrajectorySpaceComp hc x z r (a, ρ'), hle, ?_⟩
    rw [morseStopRecord_morseBrokenTrajectorySpaceComp hf hc hdense a ρ' (hv₁.trans hjz).le, he]
  · -- Below `c j`: the first break is at `r`, followed by the stay there.
    obtain ⟨ρ, hρ, hle, he⟩ :=
      hX.exists_morseStopRecord_eq_of_lt hf hc hr (hdense x r) (j₂ := ⟨j, hj⟩) hzj ha b hvS
    exact ⟨⟨ρ, hρ⟩, hle, he⟩

include h hf hc in
/-- **The points of a Latour cell near the bottom over a sink are the stopped broken trajectories.**
Let `r` have index `0`, and let `c j` be a level between `f r` and `f x` below every critical value
strictly between them. The broken trajectories from `x` to `r` stopped at the levels
`f r + s (c j - f r)`, `s ∈ [0, 1)`, are exactly the points of `Ū(x)` that end below `c j` and read
on `c j` a point of the stable set of `r`. -/
private theorem range_morseStopRecord
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x r : criticalPoints 𝓘(ℝ, E) f} (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = 0) {j : ι}
    (hj : c j ∈ Ioo (f r) (f x))
    (hgap : ∀ y : criticalPoints 𝓘(ℝ, E) f, f y ∈ Ioo (f r) (f x) → c j < f y)
    (v : hX.morseLatourCell c x) :
    (∃ q : hX.morseBrokenTrajectorySpace c x r × Ico (0 : ℝ) 1,
        hX.morseStopRecord c x r q.1 (f r + q.2 * (c j - f r)) = v) ↔
      f (v : M × (c ⁻¹' Iio (f x) → M)).1 < c j ∧
        (v : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j, hj.2⟩ ∈ hX.flow.stableSet r := by
  have hrj := sub_pos.2 hj.1
  refine ⟨?_, fun ⟨hv₁, hvS⟩ ↦ ?_⟩
  · rintro ⟨⟨ρ, s⟩, he⟩
    have hρR := (mem_morseBrokenTrajectorySpace.1 ρ.property).2
    have hs : f r + s * (c j - f r) < c j := by nlinarith [s.property.2]
    rw [← he, hX.apply_morseStopRecord_fst hρR ⟨by nlinarith [s.property.1], (hs.trans hj.2).le⟩,
      hX.morseStopRecord_snd_of_lt hf (hdense x r) hρR ⟨j, hj⟩ hs,
      ← hX.morseLevelPoint_apply_level hf
        (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x r)) hρR ⟨j, hj⟩]
    -- The point of `ρ` on `c j` lies on its last piece, which runs into `r`.
    exact ⟨hs, (h.exists_morseLevelPoint_mem hf hc hdense ρ hj hgap).choose_spec.2.2.2⟩
  · obtain ⟨ρ, hle, he⟩ :=
      h.exists_morseStopRecord_eq_of_apply_mem_stableSet hf hc hdense hr hj hgap hv₁ hvS
    have hs : (f (v : M × (c ⁻¹' Iio (f x) → M)).1 - f r) / (c j - f r) ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hle) hrj.le, (div_lt_one hrj).2 (sub_lt_sub_right hv₁ _)⟩
    refine ⟨(ρ, ⟨_, hs⟩), (congrArg _ ?_).trans he⟩
    field_simp
    ring

include h hf hc in
/-- **Stopping the broken trajectories into a sink is an open embedding.** Let `r` have index `0`,
and let `c j` be a level between `f r` and `f x` below every critical value strictly between them.
Stopping the broken trajectories from `x` to `r` at the levels `f r + s (c j - f r)`, `s ∈ [0, 1)`,
is an open embedding `L(x, r) × [0, 1) → Ū(x)`. Extended to `s ∈ [0, 1]`, stopping is a continuous
injection of a compact space; its image for `s < 1` is open by `range_morseStopRecord`. -/
private theorem exists_isOpenEmbedding_morseStopRecord [Countable ι]
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x r : criticalPoints 𝓘(ℝ, E) f} (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = 0) {j : ι}
    (hj : c j ∈ Ioo (f r) (f x))
    (hgap : ∀ y : criticalPoints 𝓘(ℝ, E) f, f y ∈ Ioo (f r) (f x) → c j < f y) :
    ∃ Ψ : hX.morseBrokenTrajectorySpace c x r × Ico (0 : ℝ) 1 → hX.morseLatourCell c x,
      IsOpenEmbedding Ψ ∧ ∀ q, (Ψ q : M × (c ⁻¹' Iio (f x) → M)) =
        hX.morseStopRecord c x r q.1 (f r + q.2 * (c j - f r)) := by
  have hrj := sub_pos.2 hj.1
  have hτ (s : Icc (0 : ℝ) 1) : f r + s * (c j - f r) ∈ Icc (f r) (c j) :=
    ⟨by nlinarith [s.property.1], by nlinarith [s.property.2]⟩
  have hstop (q : hX.morseBrokenTrajectorySpace c x r × Icc (0 : ℝ) 1) :=
    (h.morseStopRecord_mem_morseLatourCell hf hc hdense q.1 ⟨(hτ q.2).1, (hτ q.2).2.trans_lt hj.2⟩
      fun y hy ↦ (hτ q.2).2.trans_lt (hgap y hy)).1
  -- Stopping at the levels of `[f r, c j]` is a closed embedding of a compact space.
  let Φ : hX.morseBrokenTrajectorySpace c x r × Icc (0 : ℝ) 1 → hX.morseLatourCell c x :=
    fun q ↦ ⟨hX.morseStopRecord c x r q.1 (f r + q.2 * (c j - f r)), hstop q⟩
  have hΦc : Continuous Φ :=
    ((continuousOn_morseStopRecord hf (hdense x r)).comp_continuous
      ((continuous_subtypeVal.comp continuous_fst).prodMk (by fun_prop))
      fun q ↦ ⟨(mem_morseBrokenTrajectorySpace.1 q.1.property).2, mem_univ _⟩).subtype_mk _
  have hΦi : Injective Φ := fun q q' hq ↦ by
    obtain ⟨h₁, h₂⟩ := h.eq_and_eq_of_morseStopRecord_eq hf hc hdense hj.2 hgap (hτ q.2)
      (hτ q'.2) (congrArg Subtype.val hq)
    exact Prod.ext h₁ (Subtype.ext (mul_right_cancel₀ hrj.ne' (add_left_cancel h₂)))
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc x r
  -- Its restriction to the levels of `[f r, c j)` has open image.
  refine ⟨Φ ∘ Prod.map id (inclusion Ico_subset_Icc_self),
    ⟨(hΦc.isClosedEmbedding hΦi).isEmbedding.comp
      (IsEmbedding.id.prodMap (IsEmbedding.inclusion _)), ?_⟩, fun _ ↦ (rfl)⟩
  have hrange : range (Φ ∘ Prod.map id (inclusion Ico_subset_Icc_self)) =
      {v : hX.morseLatourCell c x | f (v : M × (c ⁻¹' Iio (f x) → M)).1 < c j ∧
        (v : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j, hj.2⟩ ∈ hX.flow.stableSet r} :=
    ext fun v ↦ (exists_congr fun _ ↦ Subtype.ext_iff).trans
      (h.range_morseStopRecord hf hc hdense hr hj hgap v)
  rw [hrange]
  exact (isOpen_lt
    (hX.mdifferentiable.continuous.comp (continuous_fst.comp continuous_subtypeVal))
    continuous_const).inter ((hX.isOpen_stableSet_of_manifoldMorseIndex_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property) hr).preimage
      ((continuous_apply _).comp (continuous_snd.comp continuous_subtypeVal)))

include h hf hc in
/-- **The boundary of a Latour cell is locally collared at a broken trajectory into a sink.** Let
`r` be a critical point of index `0`, `a` a broken trajectory from `x` to `r`, and `u` the point of
the Latour cell of `r`. If the boundary `∂L(x, r)` of the trajectory space is locally collared at
`a`, in the sense of M. Brown (`TauCeti.IsLocallyCollaredAt`), then the boundary `∂Ū(x)` of the
Latour cell of `x` is locally collared at the corner `a ⋆ u`, the half-trajectory that follows `a`
and stops at `r`: it has an open neighbourhood `U` in `∂Ū(x)` with a collar, an open embedding
`U × [0, 1) → Ū(x)` which is the inclusion at depth `0` and meets the boundary only at depth `0`.
Near the corner, stopping the broken trajectories into `r` at the levels just above `f r`
identifies `Ū(x)` with the product of `L(x, r)` and an interval. -/
theorem isLocallyCollaredAt_morseLatourCellComp_of_manifoldMorseIndex_eq_zero [Countable ι]
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x r : criticalPoints 𝓘(ℝ, E) f} (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = 0)
    {a : hX.morseBrokenTrajectorySpace c x r} (ha : a ∈ hX.morseBrokenTrajectorySpaceBoundary c x r)
    (H : IsLocallyCollaredAt (Subtype.val : hX.morseBrokenTrajectorySpaceBoundary c x r →
      hX.morseBrokenTrajectorySpace c x r) ⟨a, ha⟩)
    (u : hX.morseLatourCell c r) :
    IsLocallyCollaredAt (Subtype.val : hX.morseLatourCellBoundary c x → hX.morseLatourCell c x)
      ⟨hX.morseLatourCellComp hc x r (a, u),
        hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x r) _⟩ := by
  -- A level `c j` below the critical values strictly between `f r` and `f x`.
  obtain ⟨j₁, j, -, hgap⟩ := hf.exists_lt_forall_mem_Ioo_of_Ioo_subset_closure_range
    (value_lt_of_mem_morseBrokenTrajectorySpace a.property) (hdense x r)
  have hgap' (y : criticalPoints 𝓘(ℝ, E) f) (hy : f y ∈ Ioo (f r) (f x)) : c j < f y :=
    (hgap y y.property hy).1
  have hrj := sub_pos.2 j.property.1
  obtain ⟨Ψ, hΨ, hΨ_apply⟩ :=
    h.exists_isOpenEmbedding_morseStopRecord hf hc hdense hr j.property hgap'
  -- In the chart `Ψ`, the boundary of the Latour cell is the boundary of a product.
  have hpre : hX.morseBrokenTrajectorySpaceBoundary c x r ×ˢ univ ∪
      univ ×ˢ {(⟨0, by norm_num⟩ : Ico (0 : ℝ) 1)} = Ψ ⁻¹' (hX.morseLatourCellBoundary c x) := by
    ext ⟨ρ, s⟩
    have hs0 : f r + s * (c j - f r) = f r ↔ s = ⟨0, by norm_num⟩ := by
      simp only [add_eq_left, mul_eq_zero, hrj.ne', or_false]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simp only [mem_preimage, mem_morseLatourCellBoundary, mem_union, mem_prod, mem_univ, and_true,
      true_and, mem_singleton_iff]
    rw [hΨ_apply, (h.morseStopRecord_mem_morseLatourCell hf hc hdense ρ
      ⟨by nlinarith [s.property.1], by nlinarith [s.property.2, j.property.2]⟩
      fun y hy ↦ by nlinarith [s.property.2, hgap' y hy]).2, ← hs0]
    tauto
  -- There it is locally collared at `(a, 0)`, the boundary of `∂L(x, r)` being collared at `a`.
  have hcorner : ∀ D : Set (hX.morseBrokenTrajectorySpace c x r × Ico (0 : ℝ) 1),
      hX.morseBrokenTrajectorySpaceBoundary c x r ×ˢ univ ∪
        univ ×ˢ {(⟨0, by norm_num⟩ : Ico (0 : ℝ) 1)} = D →
      ∀ hp : (a, (⟨0, by norm_num⟩ : Ico (0 : ℝ) 1)) ∈ D,
        IsLocallyCollaredAt (Subtype.val : D → _) ⟨_, hp⟩ := by
    rintro D rfl _
    exact H.subtypeVal_prod_univ_union_univ_prod (b := ⟨_, rfl⟩)
      (isLocallyCollaredAt_iff.2 (isLocallyCollared_iff.1
        isCollared_subtypeVal_singleton_zero.isLocallyCollared _))
  have hcol := (hcorner _ hpre (by
    rw [← hpre]
    exact Or.inl ⟨ha, mem_univ _⟩)).subtypeVal_of_preimage hΨ
  -- The chart sends `(a, 0)` to the corner `a ⋆ u`.
  have hw : Ψ (a, ⟨0, by norm_num⟩) = hX.morseLatourCellComp hc x r (a, u) := by
    refine Subtype.ext ((hΨ_apply _).trans ((congrArg (hX.morseStopRecord c x r a) ?_).trans
      (coe_morseLatourCellComp_eq_morseStopRecord hf hc hr (hdense x r) a u).symm))
    simp
  convert hcol using 2
  exact hw.symm

include h hf hc in
/-- **The boundary of a Latour cell is locally collared at a once-broken trajectory into a sink.**
Let `r` be a critical point of index `0`, `a` a trajectory from `x` to `r` broken exactly once, and
`u` the point of the Latour cell of `r`. Then the boundary `∂Ū(x)` of the Latour cell of `x` is
locally collared at the corner `a ⋆ u`, in the sense of M. Brown (`TauCeti.IsLocallyCollaredAt`),
in every index: the boundary of the trajectory space is locally collared at `a`
(`IsMorseSmale.exists_isCollar_of_mem_morseBrokenTrajectorySpaceFaceInterior`). -/
theorem isLocallyCollaredAt_morseLatourCellComp_of_mem_morseBrokenTrajectorySpaceFaceInterior
    [Countable ι] (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x r : criticalPoints 𝓘(ℝ, E) f} (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = 0)
    {a : hX.morseBrokenTrajectorySpaceBoundary c x r}
    (ha : a ∈ hX.morseBrokenTrajectorySpaceFaceInterior hc x r) (u : hX.morseLatourCell c r) :
    IsLocallyCollaredAt (Subtype.val : hX.morseLatourCellBoundary c x → hX.morseLatourCell c x)
      ⟨hX.morseLatourCellComp hc x r (a, u),
        hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x r) _⟩ :=
  h.isLocallyCollaredAt_morseLatourCellComp_of_manifoldMorseIndex_eq_zero hf hc hdense hr a.property
    (isLocallyCollaredAt_iff.2
      (h.exists_isCollar_of_mem_morseBrokenTrajectorySpaceFaceInterior hf hc hdense ha)) u

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
