/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Collar
import TauCeti.Geometry.Manifold.Boundary.Collar.Quadrant
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Collar
import TauCeti.Geometry.Manifold.Morse.Stable.LevelPath
import TauCeti.Topology.Closure
import TauCeti.Topology.Maps.IsInducing

/-!
# Local collars at the corners of the index-two Latour cells

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale adapted
pseudo-gradient, and record broken half-trajectories on countably many levels `c i` that avoid the
critical values and are dense between them. Let `x` be a critical point of index `2`. A
**corner** of the boundary `∂Ū(x)` of its Latour cell
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`) is a half-trajectory that breaks twice: it runs
along a trajectory `a` from `x` to a critical point `z` of index `1`, then along a trajectory `b`
from `z` to a critical point `r` of index `0`, and stops at `r`. It is the composite
`a ⋆ (b ⋆ u)` of the composition maps (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellComp`),
with `u` the single point of the Latour cell of `r`, and it lies on two faces of `∂Ū(x)`: the face
`L(x, z) × Ū(z)` and the face `L(x, r) × Ū(r)`. This file shows that `∂Ū(x)` has a local collar
there: an open neighbourhood `U` of the corner in `∂Ū(x)` and an
open embedding `U × [0, 1) → Ū(x)` that is the inclusion at depth `0` and meets the boundary only
at depth `0`. This is the local condition of Brown's collaring theorem
(`TauCeti.IsLocallyCollared`) at the corners, one of the local collars from which the collar of
`∂Ū(x)` is assembled, and which the representing cell chain systems of the Latour cells ask for.

Near the corner, `Ū(x)` is a quadrant whose two faces are the two faces of `∂Ū(x)` through it.

* **Stopping broken trajectories.** A broken trajectory `ρ` from `x` to `r` stopped at a level `τ`
  is the broken half-trajectory that runs along `ρ` down to its point on the level `τ`
  (`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint`) and stops there. It depends continuously on
  `ρ` and `τ` together. The corner is `a ⋆ b` stopped at the level of `r`.
* **Every point near the corner is a stopped trajectory.** Choose levels `c j₂ < c j₁` separating
  the critical values strictly between `f r` and `f x` from `f r` and `f x`. A point of `Ū(x)`
  near the corner ends below `c j₂`, reads on `c j₁` no point of a half-trajectory breaking above
  `c j₁`, and reads on `c j₂` a point of the open stable manifold of `r`. Following its first
  breaks shows that it is a broken trajectory from `x` to `r` stopped at the level of its end.
* **The arc of `a ⋆ b`.** The trajectory space `L(x, r)` has index difference two, so near
  `a ⋆ b` it is a half-open arc, the collar of its boundary
  (`IsMorseSmale.isCollared_morseBrokenTrajectorySpaceBoundary`), and reading the two levels is a
  homeomorphism onto the compactified trajectory pairs
  (`IsMorseSmale.exists_homeomorph_closure_morseTrajectoryPairs`). So the trajectories of the
  points near the corner lie on the arc.
* **The quadrant chart.** A point near the corner is read by the parameter on the arc of its
  trajectory, which vanishes exactly on the face of `z`, and by the height of its end above `f r`,
  which vanishes exactly on the face of `r`. This reading is continuous and injective, and the arc
  stopped at small heights fills the open quadrant, so the quadrant criterion
  `TauCeti.exists_isCollar_of_injOn_quadrant` gives the local collar.

## Main results

* `exists_isCollar_morseLatourCellComp_morseLatourCellComp_of_manifoldMorseIndex_eq_two` in
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`: the boundary of an index-two Latour cell is
  locally collared at its corners.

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

/-! ### Stopping a broken trajectory on a level -/

variable (c) in
/-- The broken half-trajectory that runs along the broken trajectory from `x` to `r` recorded by
`ρ` down to the level `τ` and stops there, as a record on the levels of `c` below `f x`: its end is
the point of `ρ` on the level `τ`, and its point on the level `c i` is the point of `ρ` on the level
`max τ (c i)`. -/
private noncomputable def stopRecord (x r : M) (ρ : c ⁻¹' Ioo (f r) (f x) → M) (τ : ℝ) :
    M × (c ⁻¹' Iio (f x) → M) :=
  (hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ τ,
    fun i ↦ hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ (max τ (c i)))

variable (c) in
/-- **The reading of the corner chart.** For a family `g` of broken trajectories from `x` to `r`
parametrized by `[0, 1)`, a record `v` is read by the parameter of a member of `g` with the same
points as `v` on the levels `c j₁` and `c j₂`, and by the height of its end above `f r`. -/
private noncomputable def cornerReading {x r : M} (j₁ j₂ : c ⁻¹' Ioo (f r) (f x))
    (g : Ico (0 : ℝ) 1 → c ⁻¹' Ioo (f r) (f x) → M) (v : M × (c ⁻¹' Iio (f x) → M)) :
    ℝ × (ℝ × (Fin 0 → ℝ)) :=
  haveI : Nonempty (Ico (0 : ℝ) 1) := ⟨⟨0, left_mem_Ico.2 zero_lt_one⟩⟩
  (((invFunOn (fun s : Ico (0 : ℝ) 1 ↦ (g s j₁, g s j₂)) univ
    (v.2 ⟨j₁, j₁.property.2⟩, v.2 ⟨j₂, j₂.property.2⟩) : Ico (0 : ℝ) 1) : ℝ), f v.1 - f r, 0)

section Reading

variable {x r : M} {j₁ j₂ : c ⁻¹' Ioo (f r) (f x)} {g : Ico (0 : ℝ) 1 → c ⁻¹' Ioo (f r) (f x) → M}

omit [TopologicalSpace M] [CompactSpace M] [T2Space M] in
/-- The parameter read by the corner chart is nonnegative. -/
private theorem cornerReading_fst_nonneg (v : M × (c ⁻¹' Iio (f x) → M)) :
    0 ≤ (cornerReading c j₁ j₂ g v).1 := by
  unfold cornerReading
  exact (fun s : Ico (0 : ℝ) 1 ↦ s.property.1) _

omit [TopologicalSpace M] [CompactSpace M] [T2Space M] in
/-- **On a record with the readings of a member of the family, the corner chart reads its
parameter**, when the readings of the family are injective. -/
private theorem cornerReading_eq (hg : Injective fun s ↦ (g s j₁, g s j₂))
    {v : M × (c ⁻¹' Iio (f x) → M)} {s : Ico (0 : ℝ) 1}
    (hv : (v.2 ⟨j₁, j₁.property.2⟩, v.2 ⟨j₂, j₂.property.2⟩) = (g s j₁, g s j₂)) :
    cornerReading c j₁ j₂ g v = ((s : ℝ), f v.1 - f r, 0) := by
  unfold cornerReading
  rw [hv, hg.injOn.leftInvOn_invFunOn (mem_univ s)]

omit [CompactSpace M] [T2Space M] in
/-- **The corner chart is continuous where the readings are those of the family**, when the
readings of the family are inducing. -/
private theorem continuousOn_cornerReading (hfc : Continuous f)
    (hg : IsInducing fun s ↦ (g s j₁, g s j₂)) {O : Set (M × (c ⁻¹' Iio (f x) → M))}
    (hO : MapsTo (fun v : M × (c ⁻¹' Iio (f x) → M) ↦
      (v.2 ⟨j₁, j₁.property.2⟩, v.2 ⟨j₂, j₂.property.2⟩)) O (range fun s ↦ (g s j₁, g s j₂))) :
    ContinuousOn (cornerReading c j₁ j₂ g) O := by
  have : Nonempty (Ico (0 : ℝ) 1) := ⟨⟨0, left_mem_Ico.2 zero_lt_one⟩⟩
  have hinv := IsInducing.continuousOn_invFunOn (f := fun s : Ico (0 : ℝ) 1 ↦ (g s j₁, g s j₂))
    (s := univ) (hg.comp IsInducing.subtypeVal)
  rw [image_univ] at hinv
  have hread : Continuous fun v : M × (c ⁻¹' Iio (f x) → M) ↦
      (v.2 ⟨j₁, j₁.property.2⟩, v.2 ⟨j₂, j₂.property.2⟩) :=
    ((continuous_apply _).comp continuous_snd).prodMk ((continuous_apply _).comp continuous_snd)
  unfold cornerReading
  exact (continuous_subtypeVal.comp_continuousOn (hinv.comp hread.continuousOn hO)).prodMk
    (((hfc.comp continuous_fst).sub continuous_const).continuousOn.prodMk continuousOn_const)

end Reading

section Stop

variable {hX} (hf : IsMorse 𝓘(ℝ, E) f) {x r : M} (hdense : Ioo (f r) (f x) ⊆ closure (range c))
  {ρ : c ⁻¹' Ioo (f r) (f x) → M}
  (hρ : ρ ∈ hX.morseBrokenTrajectoryRecords x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c))

include hf hdense in
/-- The stopped records depend continuously on the broken trajectory and the level together. -/
private theorem continuousOn_stopRecord :
    ContinuousOn (fun q : (c ⁻¹' Ioo (f r) (f x) → M) × ℝ ↦ hX.stopRecord c x r q.1 q.2)
      (hX.morseBrokenTrajectoryRecords x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ×ˢ univ) := by
  have hL := hX.continuousOn_morseLevelPoint hf
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
  simp only [stopRecord]
  refine hL.prodMk (continuousOn_pi.2 fun i ↦ ?_)
  exact hL.comp (f := fun q : (c ⁻¹' Ioo (f r) (f x) → M) × ℝ ↦ (q.1, max q.2 (c i)))
    (continuous_fst.prodMk (continuous_snd.max continuous_const)).continuousOn
    fun q hq ↦ ⟨(mem_prod.1 hq).1, mem_univ _⟩

include hρ in
/-- The end of a stopped record lies on the level at which it stops. -/
private theorem apply_stopRecord_fst {τ : ℝ} (hτ : τ ∈ Icc (f r) (f x)) :
    f (hX.stopRecord c x r ρ τ).1 = τ :=
  hX.apply_morseLevelPoint hρ hτ

include hf hdense hρ in
/-- Above the level at which it stops, a stopped record reads the broken trajectory. -/
private theorem stopRecord_snd_of_lt {τ : ℝ} (j : c ⁻¹' Ioo (f r) (f x)) (hτ : τ < c j) :
    (hX.stopRecord c x r ρ τ).2 ⟨j, j.property.2⟩ = ρ j := by
  simp only [stopRecord]
  rw [max_eq_right hτ.le]
  exact hX.morseLevelPoint_apply_level hf
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense) hρ j

include hρ in
/-- Stopped at the level of `r`, a stopped record ends at `r`. -/
private theorem stopRecord_fst_of_le {τ : ℝ} (hτ : τ ≤ f r) : (hX.stopRecord c x r ρ τ).1 = r :=
  hX.morseLevelPoint_of_le_apply hρ hτ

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
private theorem stopRecord_eq {w : M × (c ⁻¹' Iio (f x) → M)} (hw : w ∈ hX.morseLatourCell c x)
    (h₁ : hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ (f w.1) = w.1)
    (h₂ : ∀ i, hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ (f (w.2 i)) =
      w.2 i) :
    hX.stopRecord c x r ρ (f w.1) = w := by
  refine Prod.ext h₁ (funext fun i ↦ ?_)
  have hv := hX.value_snd_apply_eq_max_of_mem_morseBrokenUnstableRecords
    (mem_morseLatourCell.1 hw) i
  rw [Set.domRestrict_apply] at hv
  simp only [stopRecord]
  rw [← hv]
  exact h₂ i

include hf hdense in
/-- **An unbroken trajectory stopped above `r` is an unbroken half-trajectory.** -/
private theorem stopRecord_mem_morseUnstableRecords (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0)
    (hr : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f r = 0) (hxr : x ≠ r)
    (hρ : ρ ∈ hX.morseTrajectoryRecords x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c)) {τ : ℝ}
    (hτ : τ ∈ Ioo (f r) (f x)) :
    hX.stopRecord c x r ρ τ ∈ hX.morseUnstableRecords x ((c ⁻¹' Iio (f x)).domRestrict c) := by
  obtain ⟨y₀, hy₀, hρy⟩ := hX.mem_morseTrajectoryRecords.1 hρ
  have horb (s : ℝ) : hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ
      (f (hX.flow s y₀)) = hX.flow s y₀ :=
    hX.morseLevelPoint_eq_of_orbit hf (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
      hx hr hxr hy₀ hρy (Or.inr (Or.inr ⟨s, rfl⟩))
  obtain ⟨t, ht⟩ :=
    (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hy₀ hτ.1 hτ.2).exists
  have hyU : hX.flow t y₀ ∈ hX.flow.unstableSet x := (Flow.apply_mem_unstableSet_iff _ _).2 hy₀.1
  have h₁ : (hX.stopRecord c x r ρ τ).1 = hX.flow t y₀ := by
    simp only [stopRecord]
    rw [← ht]
    exact horb t
  refine hX.mem_morseUnstableRecords.2 ⟨h₁ ▸ hyU, fun i ↦ ?_⟩
  rw [h₁]
  obtain ⟨s, hs⟩ := hX.exists_flow_upperLevelPoint_eq (c i) (hX.flow t y₀)
  have hm := congrArg (hX.flow (-s)) hs
  rw [Flow.map_neg_apply_map, ← Flow.map_add] at hm
  have hv : f (hX.upperLevelPoint (c i) (hX.flow t y₀)) = max τ (c i) := by
    rw [hX.apply_upperLevelPoint_eq_max hyU i.property, ht]
  simp only [stopRecord, Set.domRestrict_apply]
  rw [← hv, hm, horb]

include hf hdense hρ in
/-- **A broken trajectory contains the upper level points of the orbits of its recorded
points.** -/
private theorem morseLevelPoint_upperLevelPoint_flow_apply
    (hc : ∀ i (y : criticalPoints 𝓘(ℝ, E) f), c i ≠ f y) (j : c ⁻¹' Ioo (f r) (f x)) (t a : ℝ) :
    hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ
        (f (hX.upperLevelPoint a (hX.flow t (ρ j)))) = hX.upperLevelPoint a (hX.flow t (ρ j)) := by
  obtain ⟨s, hs⟩ := hX.exists_flow_upperLevelPoint_eq a (hX.flow t (ρ j))
  have hm := congrArg (hX.flow (-s)) hs
  rw [Flow.map_neg_apply_map, ← Flow.map_add] at hm
  rw [hm]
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
  have hpr : (p : M) ≠ r := ne_of_apply_ne f (j.property.1.trans j.property.2).ne'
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

include hf hc in
/-- **Following a broken trajectory into a sink and staying there is stopping it at the sink.** If
`r` has index `0`, its Latour cell is a single point, and the composite of a broken trajectory `ρ`
from `x` to `r` with it is `ρ` stopped at the level of `r`. -/
private theorem coe_morseLatourCellComp_eq_stopRecord {x r : criticalPoints 𝓘(ℝ, E) f}
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = 0) (hdense : Ioo (f r) (f x) ⊆ closure (range c))
    (ρ : hX.morseBrokenTrajectorySpace c x r) (u : hX.morseLatourCell c r) :
    (hX.morseLatourCellComp hc x r (ρ, u) : M × (c ⁻¹' Iio (f x) → M)) =
      hX.stopRecord c x r ρ (f r) := by
  have hρ := (mem_morseBrokenTrajectorySpace.1 ρ.property).2
  have hu : (u : M × (c ⁻¹' Iio (f r) → M)) = ((r : M), fun _ ↦ (r : M)) :=
    (hX.morseLatourCell_eq_singleton_of_manifoldMorseIndex_eq_zero hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property) hr).subset u.property
  rw [coe_morseLatourCellComp_apply, hu]
  refine Prod.ext (hX.stopRecord_fst_of_le hρ le_rfl).symm (funext fun i ↦ ?_)
  dsimp only
  rcases (hc i r).lt_or_gt with hi | hi
  · rw [concatUnstableRecords_of_gt _ _ _ hi]
    simp only [stopRecord]
    rw [max_eq_left hi.le]
    exact (hX.morseLevelPoint_of_le_apply hρ le_rfl).symm
  · rw [concatUnstableRecords_of_lt _ _ _ hi]
    exact (hX.stopRecord_snd_of_lt hf hdense hρ ⟨i, hi, i.property⟩ hi).symm

include hf hc in
/-- **An unbroken half-trajectory into `r` is an unbroken trajectory stopped above `r`.** If the
end of an unbroken half-trajectory `w` leaving `x` lies below a level `c j₂` of the family, and its
reading on `c j₂` lies in the stable set of `r`, then `w` is the trajectory from `x` to `r` through
its end, stopped at its end. -/
private theorem exists_stopRecord_eq_of_mem_morseUnstableRecords {x r : criticalPoints 𝓘(ℝ, E) f}
    (hdense : Ioo (f r) (f x) ⊆ closure (range c)) {j₁ j₂ : c ⁻¹' Ioo (f r) (f x)}
    (h₂₁ : c j₂ < c j₁) {w : M × (c ⁻¹' Iio (f x) → M)}
    (hw : w ∈ hX.morseUnstableRecords x ((c ⁻¹' Iio (f x)).domRestrict c)) (hw₁ : f w.1 < c j₂)
    (hwS : w.2 ⟨j₂, j₂.property.2⟩ ∈ hX.flow.stableSet r) :
    ∃ ρ ∈ hX.morseBrokenTrajectorySpace c x r, f r ≤ f w.1 ∧ hX.stopRecord c x r ρ (f w.1) = w := by
  obtain ⟨hyU, hrec⟩ := hX.mem_morseUnstableRecords.1 hw
  have hxr : (x : M) ≠ r := ne_of_apply_ne f (j₂.property.1.trans j₂.property.2).ne'
  -- The end lies on the trajectory through its reading on `c j₂`, which runs into `r`.
  obtain ⟨s₂, hs₂⟩ := hX.exists_flow_upperLevelPoint_eq (c j₂) w.1
  have hyS : w.1 ∈ hX.flow.stableSet r := hs₂ ▸ (Flow.apply_mem_stableSet_iff _ _).2
    ((hrec ⟨j₂, j₂.property.2⟩) ▸ hwS)
  -- The record `ρ` of that trajectory, through the reading of the end on `c j₁`.
  obtain ⟨s₁, hs₁⟩ := hX.exists_flow_upperLevelPoint_eq (c j₁) w.1
  have hq₁ : hX.upperLevelPoint (c j₁) w.1 ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet r := by
    have h := hX.flow.isInvariant_unstableSet_inter_stableSet _ _ (-s₁) ⟨hyU, hyS⟩
    rwa [← hs₁, Flow.map_neg_apply_map] at h
  obtain ⟨ρ, -, hρ₁⟩ := hX.exists_mem_morseTrajectoryRecords_apply_eq hq₁
    (hX.apply_upperLevelPoint_of_mem_unstableSet hyU j₁.property.2 (hw₁.trans h₂₁))
  have hρB := (mem_morseBrokenTrajectorySpace.1 ρ.property).2
  have hy₁ : w.1 = hX.flow s₁ ((ρ : c ⁻¹' Ioo (f r) (f x) → M) j₁) := by rw [hρ₁, hs₁]
  refine ⟨ρ, ρ.property, (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxr ⟨hyU, hyS⟩).1.le,
    hX.stopRecord_eq (mem_morseLatourCell.2
      (hX.morseUnstableRecords_subset_morseBrokenUnstableRecords (fun i ↦ i.property) hw)) ?_
      fun i ↦ ?_⟩
  · rw [hy₁]
    exact hX.morseLevelPoint_flow_apply hf hdense hρB hc j₁ s₁
  · rw [hrec i, Set.domRestrict_apply, hy₁]
    exact hX.morseLevelPoint_upperLevelPoint_flow_apply hf hdense hρB hc j₁ s₁ _

include hf hc in
/-- **A trajectory into a critical point `z` of the gap followed by an unbroken half-trajectory
into `r` is a broken trajectory stopped above `r`.** Let `c j₂ < f z < c j₁`, let `a` be an unbroken
trajectory from `x` to `z`, and `b` an unbroken half-trajectory leaving `z` whose end lies below
`c j₂` and whose reading on `c j₂` lies in the stable set of `r`. Then `a` followed by `b` is the
broken trajectory from `x` through `z` to `r` that continues `b`, stopped at the end of `b`. -/
private theorem exists_stopRecord_eq_morseLatourCellComp {x z r : criticalPoints 𝓘(ℝ, E) f}
    (hdense : Ioo (f r) (f x) ⊆ closure (range c)) {j₁ j₂ : c ⁻¹' Ioo (f r) (f x)}
    (h₁ : f z < c j₁) (h₂ : c j₂ < f z) {a : hX.morseBrokenTrajectorySpace c x z}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z) {b : hX.morseLatourCell c z}
    (hb : (b : M × (c ⁻¹' Iio (f z) → M)) ∈
      hX.morseUnstableRecords z ((c ⁻¹' Iio (f z)).domRestrict c))
    (hb₁ : f (b : M × (c ⁻¹' Iio (f z) → M)).1 < c j₂)
    (hbS : (b : M × (c ⁻¹' Iio (f z) → M)).2 ⟨j₂, h₂⟩ ∈ hX.flow.stableSet r) :
    ∃ ρ ∈ hX.morseBrokenTrajectorySpace c x r, f r ≤ f (b : M × (c ⁻¹' Iio (f z) → M)).1 ∧
      hX.stopRecord c x r ρ (f (b : M × (c ⁻¹' Iio (f z) → M)).1) =
        hX.morseLatourCellComp hc x z (a, b) := by
  obtain ⟨hyU, hrec⟩ := hX.mem_morseUnstableRecords.1 hb
  set y := (b : M × (c ⁻¹' Iio (f z) → M)).1 with hy
  have hzr : (z : M) ≠ r := ne_of_apply_ne f (j₂.property.1.trans h₂).ne'
  -- The end `y` lies on the trajectory `b'` from `z` to `r` through its reading on `c j₂`.
  obtain ⟨s₂, hs₂⟩ := hX.exists_flow_upperLevelPoint_eq (c j₂) y
  have hyS : y ∈ hX.flow.stableSet r := hs₂ ▸ (Flow.apply_mem_stableSet_iff _ _).2
    ((hrec ⟨j₂, h₂⟩) ▸ hbS)
  have hq₂ : hX.upperLevelPoint (c j₂) y ∈ hX.flow.unstableSet z ∩ hX.flow.stableSet r := by
    have h := hX.flow.isInvariant_unstableSet_inter_stableSet _ _ (-s₂) ⟨hyU, hyS⟩
    rwa [← hs₂, Flow.map_neg_apply_map] at h
  obtain ⟨b', -, hb'₂⟩ := hX.exists_mem_morseTrajectoryRecords_apply_eq (c := c)
    (j := ⟨j₂, j₂.property.1, h₂⟩) hq₂ (hX.apply_upperLevelPoint_of_mem_unstableSet hyU h₂ hb₁)
  -- The broken trajectory `ρ = a ⋆ b'`, which reads `a` on `c j₁` and `b'` on `c j₂`.
  set ρ := hX.morseBrokenTrajectorySpaceComp hc x z r (a, b')
  have hρB := (mem_morseBrokenTrajectorySpace.1 ρ.property).2
  have hy₂ : y = hX.flow s₂ ((ρ : c ⁻¹' Ioo (f r) (f x) → M) j₂) := by
    rw [coe_morseBrokenTrajectorySpaceComp_apply, concatLevelRecords_of_gt _ _ _ h₂]
    exact hs₂.symm.trans (by rw [← hb'₂])
  obtain ⟨y₀, -, hay⟩ :=
    hX.mem_morseTrajectoryRecords.1 (notMem_morseBrokenTrajectorySpaceBoundary.1 ha)
  refine ⟨ρ, ρ.property,
    (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hzr ⟨hyU, hyS⟩).1.le, ?_⟩
  have h := hX.stopRecord_eq (ρ := (ρ : c ⁻¹' Ioo (f r) (f x) → M))
    (hX.morseLatourCellComp hc x z (a, b)).property ?_ ?_
  · rw [coe_morseLatourCellComp_apply] at h ⊢
    exact h
  · rw [coe_morseLatourCellComp_apply, ← hy, hy₂]
    exact hX.morseLevelPoint_flow_apply hf hdense hρB hc j₂ s₂
  intro i
  rw [coe_morseLatourCellComp_apply]
  dsimp only
  rcases (hc i z).lt_or_gt with hi | hi
  · -- Below `f z`, the record is a point of the orbit of `y`.
    rw [concatUnstableRecords_of_gt _ _ _ hi, hrec ⟨i, hi⟩, Set.domRestrict_apply, hy₂]
    exact hX.morseLevelPoint_upperLevelPoint_flow_apply hf hdense hρB hc j₂ s₂ _
  · -- Above `f z`, the record is a point of the trajectory `a`, as is the reading of `ρ` on `c j₁`.
    rw [concatUnstableRecords_of_lt _ _ _ hi]
    obtain ⟨-, tᵢ, htᵢ⟩ := hay ⟨i, hi, i.property⟩
    obtain ⟨-, t₁, ht₁⟩ := hay ⟨j₁, h₁, j₁.property.2⟩
    have hm : (a : c ⁻¹' Ioo (f z) (f x) → M) ⟨i, hi, i.property⟩ =
        hX.flow (tᵢ - t₁) ((ρ : c ⁻¹' Ioo (f r) (f x) → M) j₁) := by
      rw [coe_morseBrokenTrajectorySpaceComp_apply, concatLevelRecords_of_lt _ _ _ h₁, ← ht₁,
        ← Flow.map_add, sub_add_cancel, htᵢ]
    rw [hm]
    exact hX.morseLevelPoint_flow_apply hf hdense hρB hc j₁ _

include hf hc in
/-- **A trajectory into `r` followed by the stay at `r`.** If the first break of a point of the
Latour cell of `x` lies at a critical point `z` below a level `c j₂` and its reading on `c j₂` lies
in the stable set of `r`, a critical point of index `0`, then `z = r`, and the point is its
trajectory stopped at `r`. -/
private theorem exists_stopRecord_eq_of_lt {x z r : criticalPoints 𝓘(ℝ, E) f}
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = 0) (hdense : Ioo (f r) (f x) ⊆ closure (range c))
    {j₂ : c ⁻¹' Ioo (f r) (f x)} (h₂ : f z < c j₂) {a : hX.morseBrokenTrajectorySpace c x z}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z) (b : hX.morseLatourCell c z)
    (hS : (hX.morseLatourCellComp hc x z (a, b) : M × (c ⁻¹' Iio (f x) → M)).2
      ⟨j₂, j₂.property.2⟩ ∈ hX.flow.stableSet r) :
    ∃ ρ ∈ hX.morseBrokenTrajectorySpace c x r,
      f r ≤ f (hX.morseLatourCellComp hc x z (a, b) : M × (c ⁻¹' Iio (f x) → M)).1 ∧
      hX.stopRecord c x r ρ (f (hX.morseLatourCellComp hc x z (a, b) : M × (c ⁻¹' Iio (f x) → M)).1)
        = hX.morseLatourCellComp hc x z (a, b) := by
  rw [coe_morseLatourCellComp_apply] at hS ⊢
  dsimp only at hS ⊢
  rw [concatUnstableRecords_of_lt _ _ _ h₂] at hS
  obtain ⟨y₀, hy₀, hay⟩ :=
    hX.mem_morseTrajectoryRecords.1 (notMem_morseBrokenTrajectorySpaceBoundary.1 ha)
  obtain ⟨-, t, ht⟩ := hay ⟨j₂, h₂, j₂.property.2⟩
  obtain rfl : r = z := Subtype.ext <| by
    by_contra hne
    exact (Flow.disjoint_stableSet hne).notMem_of_mem_left (ht ▸ hS)
      ((Flow.apply_mem_stableSet_iff _ t).2 hy₀.2)
  have hu := (hX.morseLatourCell_eq_singleton_of_manifoldMorseIndex_eq_zero hf
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property) hr).subset b.property
  rw [mem_singleton_iff] at hu
  have he := coe_morseLatourCellComp_eq_stopRecord hf hc hr hdense a b
  rw [coe_morseLatourCellComp_apply] at he
  refine ⟨a, a.property, by rw [hu], ?_⟩
  rw [hu] at he ⊢
  exact he.symm

/-! ### The corner of an index-two Latour cell -/

namespace IsMorseSmale

variable (h : hX.IsMorseSmale)

include h hf in
/-- **A broken trajectory stopped below its break is broken.** Let `ind x = ind r + 2` and let the
levels `c j₂ < c j₁` separate the critical values strictly between `f r` and `f x` from `f r` and
`f x`. Stopped at a level below `c j₂`, a broken trajectory from `x` to `r` that is not unbroken is
not an unbroken half-trajectory: its point on `c j₁` runs into the critical point at which it
breaks, above `c j₂`. -/
private theorem stopRecord_notMem_morseUnstableRecords {x r : criticalPoints 𝓘(ℝ, E) f}
    (hdense : Ioo (f r) (f x) ⊆ closure (range c))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f r + 2)
    {j₁ j₂ : c ⁻¹' Ioo (f r) (f x)}
    (hgap : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∈ Ioo (f r) (f x) → f y ∈ Ioo (c j₂) (c j₁))
    {ρ : hX.morseBrokenTrajectorySpace c x r} (hρ : ρ ∈ hX.morseBrokenTrajectorySpaceBoundary c x r)
    {τ : ℝ} (hτ : τ ∈ Icc (f r) (f x)) (hτ₂ : τ < c j₂) :
    hX.stopRecord c x r ρ τ ∉ hX.morseUnstableRecords x ((c ⁻¹' Iio (f x)).domRestrict c) := by
  intro hu
  obtain ⟨hyU, hrec⟩ := hX.mem_morseUnstableRecords.1 hu
  have hρR := (mem_morseBrokenTrajectorySpace.1 ρ.property).2
  obtain ⟨q, hq, -, -, hqv, h₁, -⟩ :=
    h.exists_mem_criticalPoints_of_mem_morseBrokenTrajectoryRecords_of_notMem hf hind hρR
      (mem_morseBrokenTrajectorySpaceBoundary.1 hρ)
  have hq' := hgap q hq hqv
  -- The point of `ρ` on `c j₁` is the reading of the end on `c j₁`, and runs into `q`.
  have hj₁ := hrec ⟨j₁, j₁.property.2⟩
  rw [hX.stopRecord_snd_of_lt hf hdense hρR j₁ (hτ₂.trans (hq'.1.trans hq'.2))] at hj₁
  obtain ⟨s, hs⟩ := hX.exists_flow_upperLevelPoint_eq (c j₁) (hX.stopRecord c x r ρ τ).1
  have hyS : (hX.stopRecord c x r ρ τ).1 ∈ hX.flow.stableSet q :=
    hs ▸ (Flow.apply_mem_stableSet_iff _ _).2 (hj₁ ▸ (h₁ j₁ ⟨hq'.2, j₁.property.2⟩).2)
  -- So the end lies above `f q`, hence above `c j₂`.
  have hlt := (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet
    (ne_of_apply_ne f (hq'.2.trans j₁.property.2).ne') ⟨hyU, hyS⟩).1
  rw [hX.apply_stopRecord_fst hρR hτ] at hlt
  exact (hτ₂.trans hq'.1).not_gt hlt


include h hf hc in
/-- **A trajectory into a critical point `z` of the gap followed by a half-trajectory into `r`.**
Let `ind x = 2`, let `r` have index `0`, and let `c j₂ < f z < c j₁`. If a trajectory from `x` to
`z` followed by a half-trajectory leaving `z` ends below `c j₂` and reads a point of the stable set
of `r` on `c j₂`, it is a broken trajectory from `x` to `r` stopped at the level of its end. -/
private theorem exists_stopRecord_eq_of_gt {x z r : criticalPoints 𝓘(ℝ, E) f}
    (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 2) (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = 0)
    (hdense : Ioo (f r) (f x) ⊆ closure (range c)) {j₁ j₂ : c ⁻¹' Ioo (f r) (f x)}
    (h₁ : f z < c j₁) (h₂ : c j₂ < f z) {a : hX.morseBrokenTrajectorySpace c x z}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z) (b : hX.morseLatourCell c z)
    (hw₁ : f (hX.morseLatourCellComp hc x z (a, b) : M × (c ⁻¹' Iio (f x) → M)).1 < c j₂)
    (hwS : (hX.morseLatourCellComp hc x z (a, b) : M × (c ⁻¹' Iio (f x) → M)).2
      ⟨j₂, j₂.property.2⟩ ∈ hX.flow.stableSet r) :
    ∃ ρ ∈ hX.morseBrokenTrajectorySpace c x r,
      f r ≤ f (hX.morseLatourCellComp hc x z (a, b) : M × (c ⁻¹' Iio (f x) → M)).1 ∧
      hX.stopRecord c x r ρ (f (hX.morseLatourCellComp hc x z (a, b) : M × (c ⁻¹' Iio (f x) → M)).1)
        = hX.morseLatourCellComp hc x z (a, b) := by
  have hzx := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property
  rw [coe_morseLatourCellComp_apply] at hw₁ hwS ⊢
  dsimp only at hw₁ hwS ⊢
  rw [concatUnstableRecords_of_gt _ _ _ h₂] at hwS
  by_cases hb : b ∈ hX.morseLatourCellBoundary c z
  swap
  · obtain ⟨ρ, hρ, hle, he⟩ := hX.exists_stopRecord_eq_morseLatourCellComp hf hc hdense h₁ h₂ ha
      (notMem_morseLatourCellBoundary.1 hb) hw₁ hwS
    rw [coe_morseLatourCellComp_apply] at he
    exact ⟨ρ, hρ, hle, he⟩
  -- A broken half-trajectory leaving `z` breaks again, at a critical point of index `0` where it
  -- stops; below `c j₂`, so at `r`.
  obtain ⟨r', b', u, hb', rfl⟩ :=
    hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc hb
  have hrz := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf b'.property
  have hu := (hX.morseLatourCell_eq_singleton_of_manifoldMorseIndex_eq_zero hf
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 r'.property) (by omega)).subset u.property
  rw [mem_singleton_iff] at hu
  rw [coe_morseLatourCellComp_apply, hu] at hw₁ hwS
  dsimp only at hw₁ hwS
  rcases (hc j₂ r').lt_or_gt with h₃ | h₃
  · exact absurd hw₁ h₃.not_gt
  rw [concatUnstableRecords_of_lt _ _ _ h₃] at hwS
  obtain ⟨y₀, hy₀, hby⟩ :=
    hX.mem_morseTrajectoryRecords.1 (notMem_morseBrokenTrajectorySpaceBoundary.1 hb')
  obtain ⟨-, t, ht⟩ := hby ⟨j₂, h₃, h₂⟩
  obtain rfl : r = r' := Subtype.ext <| by
    by_contra hne
    exact (Flow.disjoint_stableSet hne).notMem_of_mem_left (ht ▸ hwS)
      ((Flow.apply_mem_stableSet_iff _ t).2 hy₀.2)
  refine ⟨_, (hX.morseBrokenTrajectorySpaceComp hc x z r (a, b')).property,
    by rw [coe_morseLatourCellComp_apply, hu], ?_⟩
  have he := coe_morseLatourCellComp_eq_stopRecord hf hc hr hdense
    (hX.morseBrokenTrajectorySpaceComp hc x z r (a, b')) u
  rw [morseLatourCellComp_assoc, coe_morseLatourCellComp_apply,
    coe_morseLatourCellComp_apply, hu] at he
  rw [coe_morseLatourCellComp_apply, hu]
  exact he.symm

include h hf hc in
/-- **Near the corner, every point of an index-two Latour cell is a broken trajectory into `r`
stopped at its end.** Let `ind x = 2`, let `r` have index `0`, and let `c j₂ < c j₁` be levels
between `f r` and `f x`. A point `w` of the Latour cell of `x` whose end lies below `c j₂`, whose
reading on `c j₁` is not that of a half-trajectory breaking above `c j₁`, and whose reading on
`c j₂` lies in the stable set of `r`, is some broken trajectory `ρ` from `x` to `r` stopped at the
level of its end. -/
private theorem exists_stopRecord_eq {x r : criticalPoints 𝓘(ℝ, E) f}
    (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 2) (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = 0)
    (hdense : Ioo (f r) (f x) ⊆ closure (range c)) {j₁ j₂ : c ⁻¹' Ioo (f r) (f x)}
    (h₂₁ : c j₂ < c j₁) {w : hX.morseLatourCell c x}
    (hw₁ : f (w : M × (c ⁻¹' Iio (f x) → M)).1 < c j₂)
    (hwR : (w : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j₁, j₁.property.2⟩ ∉
      ⋃ (z : criticalPoints 𝓘(ℝ, E) f) (_ : c j₁ < f z),
        (fun v : hX.morseLatourCell c x ↦ (v : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j₁, j₁.property.2⟩) ''
          range (hX.morseLatourCellComp hc x z))
    (hwS : (w : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j₂, j₂.property.2⟩ ∈ hX.flow.stableSet r) :
    ∃ ρ ∈ hX.morseBrokenTrajectorySpace c x r, f r ≤ f (w : M × (c ⁻¹' Iio (f x) → M)).1 ∧
      hX.stopRecord c x r ρ (f (w : M × (c ⁻¹' Iio (f x) → M)).1) = w := by
  by_cases hb : w ∈ hX.morseLatourCellBoundary c x
  swap
  · exact hX.exists_stopRecord_eq_of_mem_morseUnstableRecords hf hc hdense h₂₁
      (notMem_morseLatourCellBoundary.1 hb) hw₁ hwS
  -- Split according to the level of the first break.
  obtain ⟨z, a, b, ha, rfl⟩ := hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc hb
  rcases (hc j₁ z).lt_or_gt with h1 | h1
  · exact absurd (mem_iUnion₂.2 ⟨z, h1, mem_image_of_mem _ (mem_range_self (a, b))⟩) hwR
  rcases (hc j₂ z).lt_or_gt with h2 | h2
  · exact h.exists_stopRecord_eq_of_gt hf hc hx hr hdense h1 h2 ha b hw₁ hwS
  · exact hX.exists_stopRecord_eq_of_lt hf hc hr hdense h2 ha b hwS

include h hf hc in
/-- **Near a broken trajectory, an index-two trajectory space is a half-open arc**, the collar of
its boundary at that trajectory: an open embedding `g : [0, 1) → L(x, r)` with `g 0 = β`, whose
points of positive parameter are unbroken. -/
private theorem exists_isOpenEmbedding_arc [Countable ι]
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x r : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f r + 2)
    (β : hX.morseBrokenTrajectorySpaceBoundary c x r) :
    ∃ g : Ico (0 : ℝ) 1 → hX.morseBrokenTrajectorySpace c x r, IsOpenEmbedding g ∧
      g ⟨0, left_mem_Ico.2 zero_lt_one⟩ = β ∧
      ∀ s, g s ∈ hX.morseBrokenTrajectorySpaceBoundary c x r → (s : ℝ) = 0 := by
  obtain ⟨col, hcol⟩ := isCollared_iff.1
    (h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc (hdense x r) hind)
  have := h.discreteTopology_morseBrokenTrajectorySpaceBoundary hc hf hdense hind.le
  -- The boundary is discrete, so the slice of `β` is open.
  have hβ : IsOpenEmbedding (Prod.mk β : Ico (0 : ℝ) 1 → _) := by
    refine ⟨isEmbedding_prodMkRight β, ?_⟩
    have : range (Prod.mk β : Ico (0 : ℝ) 1 → _) = {β} ×ˢ univ := by
      ext ⟨b, s⟩
      simp [eq_comm]
    rw [this]
    exact (isOpen_discrete _).prod isOpen_univ
  refine ⟨col ∘ Prod.mk β, hcol.isOpenEmbedding.comp hβ, hcol.apply_zero β, fun s hs ↦ ?_⟩
  -- A point of the collar in the boundary has depth `0`, since the collar is injective.
  exact hcol.apply_mem_range_iff.1 ⟨⟨_, hs⟩, rfl⟩

include h hf hc in
/-- **Near the corner, a Latour cell is cut out by readings on three levels.** Let `ind x = 2`, let
`r` have index `0`, and let `β` be a broken trajectory from `x` to `r` whose points on the levels
`c j₂ < c j₁` lie in `W^u(x)` and in `W^s(r)`. Let `V` be a set of trajectories from `x` to `r`
containing every trajectory whose readings on the two levels lie in an open set `P` containing the
readings of `β`. Then the points of the Latour cell of `x` near `β` stopped at `r` are the
trajectories of `V` stopped at their ends. -/
private theorem exists_isOpen_forall_exists_stopRecord_eq [Countable ι]
    {x r : criticalPoints 𝓘(ℝ, E) f} (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 2)
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = 0) (hdense : Ioo (f r) (f x) ⊆ closure (range c))
    {j₁ j₂ : c ⁻¹' Ioo (f r) (f x)} (h₂₁ : c j₂ < c j₁) {β : hX.morseBrokenTrajectorySpace c x r}
    (hβ₁ : (β : c ⁻¹' Ioo (f r) (f x) → M) j₁ ∈ hX.flow.unstableSet x)
    (hβ₂ : (β : c ⁻¹' Ioo (f r) (f x) → M) j₂ ∈ hX.flow.stableSet r)
    {w : hX.morseLatourCell c x}
    (hw : (w : M × (c ⁻¹' Iio (f x) → M)) = hX.stopRecord c x r β (f r))
    {V : Set (hX.morseBrokenTrajectorySpace c x r)} {P : Set (M × M)} (hP : IsOpen P)
    (hβP : ((β : c ⁻¹' Ioo (f r) (f x) → M) j₁, (β : c ⁻¹' Ioo (f r) (f x) → M) j₂) ∈ P)
    (hPV : ∀ ρ : hX.morseBrokenTrajectorySpace c x r,
      ((ρ : c ⁻¹' Ioo (f r) (f x) → M) j₁, (ρ : c ⁻¹' Ioo (f r) (f x) → M) j₂) ∈ P → ρ ∈ V) :
    ∃ O : Set (hX.morseLatourCell c x), IsOpen O ∧ w ∈ O ∧ ∀ v ∈ O, ∃ ρ ∈ V,
      f (v : M × (c ⁻¹' Iio (f x) → M)).1 ∈ Ico (f r) (c j₂) ∧
        hX.stopRecord c x r ρ (f (v : M × (c ⁻¹' Iio (f x) → M)).1) = v := by
  have hβR := (mem_morseBrokenTrajectorySpace.1 β.property).2
  have hr₂ : f r < c j₂ := j₂.property.1
  -- The readings on `c j₁` of the half-trajectories breaking above `c j₁`, a closed set.
  set R : Set M := ⋃ (z : criticalPoints 𝓘(ℝ, E) f) (_ : c j₁ < f z),
    (fun v : hX.morseLatourCell c x ↦ (v : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j₁, j₁.property.2⟩) ''
      range (hX.morseLatourCellComp hc x z)
  have hRc : IsClosed R := by
    have := hf.finite_criticalPoints.to_subtype
    refine isClosed_iUnion_of_finite fun z ↦ isClosed_iUnion_of_finite fun _ ↦ ?_
    have := h.compactSpace_morseBrokenTrajectorySpace hf hc x z
    have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) z
    exact ((isCompact_range (map_continuous _)).image
      ((continuous_apply _).comp (continuous_snd.comp continuous_subtypeVal))).isClosed
  have hβRc : (β : c ⁻¹' Ioo (f r) (f x) → M) j₁ ∉ R := by
    simp only [R, mem_iUnion, mem_image, mem_range]
    rintro ⟨z, hz, v, ⟨ab, rfl⟩, hv⟩
    simp only [coe_morseLatourCellComp_apply] at hv
    rw [concatUnstableRecords_of_gt _ _ _ hz] at hv
    exact hX.snd_apply_notMem_unstableSet_of_mem_morseBrokenUnstableRecords
      (mem_morseLatourCell.1 ab.2.property)
      (value_lt_of_mem_morseBrokenTrajectorySpace ab.1.property) _ (hv ▸ hβ₁)
  refine ⟨{v | f (v : M × (c ⁻¹' Iio (f x) → M)).1 < c j₂ ∧
    ((v : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j₁, j₁.property.2⟩ ∈ Rᶜ ∧
      (v : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j₂, j₂.property.2⟩ ∈ hX.flow.stableSet r) ∧
    ((v : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j₁, j₁.property.2⟩,
      (v : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j₂, j₂.property.2⟩) ∈ P}, ?_, ?_, ?_⟩
  · have hfc : Continuous f := hX.mdifferentiable.continuous
    have hread (j : c ⁻¹' Iio (f x)) :
        Continuous fun v : hX.morseLatourCell c x ↦ (v : M × (c ⁻¹' Iio (f x) → M)).2 j :=
      (continuous_apply j).comp (continuous_snd.comp continuous_subtypeVal)
    exact (isOpen_lt (hfc.comp (continuous_fst.comp continuous_subtypeVal)) continuous_const).inter
      (((hRc.isOpen_compl.preimage (hread _)).inter
        ((hX.isOpen_stableSet_of_manifoldMorseIndex_eq_zero
          (mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property) hr).preimage (hread _))).inter
        (hP.preimage ((hread _).prodMk (hread _))))
  · rw [mem_ofPred_eq, hw, hX.stopRecord_fst_of_le hβR le_rfl,
      hX.stopRecord_snd_of_lt hf hdense hβR j₁ (hr₂.trans h₂₁),
      hX.stopRecord_snd_of_lt hf hdense hβR j₂ hr₂]
    exact ⟨hr₂, ⟨hβRc, hβ₂⟩, hβP⟩
  rintro v ⟨hv₁, ⟨hvR, hvS⟩, hvP⟩
  obtain ⟨ρ, hρ, hle, he⟩ := h.exists_stopRecord_eq hf hc hx hr hdense h₂₁ hv₁ hvR hvS
  have hρR := (mem_morseBrokenTrajectorySpace.1 hρ).2
  rw [← he, hX.stopRecord_snd_of_lt hf hdense hρR j₁ (hv₁.trans h₂₁),
    hX.stopRecord_snd_of_lt hf hdense hρR j₂ hv₁] at hvP
  exact ⟨⟨ρ, hρ⟩, hPV ⟨ρ, hρ⟩ hvP, ⟨hle, hv₁⟩, he⟩


include h hf in
/-- **Along an arc out of a broken trajectory, a stopped record is unbroken exactly off the two
faces.** Let `g` be a half-open arc of trajectories from `x` to `r` starting at a broken one, with
its other points unbroken. Stopped at a level `τ` below `c j₂`, the trajectory `g s` is an unbroken
half-trajectory exactly when `s ≠ 0` and `τ ≠ f r`. -/
private theorem stopRecord_mem_morseUnstableRecords_iff {x r : criticalPoints 𝓘(ℝ, E) f}
    (hdense : Ioo (f r) (f x) ⊆ closure (range c))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f r + 2)
    {j₁ j₂ : c ⁻¹' Ioo (f r) (f x)}
    (hgap : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∈ Ioo (f r) (f x) → f y ∈ Ioo (c j₂) (c j₁))
    {g : Ico (0 : ℝ) 1 → hX.morseBrokenTrajectorySpace c x r}
    (hg0 : g ⟨0, left_mem_Ico.2 zero_lt_one⟩ ∈ hX.morseBrokenTrajectorySpaceBoundary c x r)
    (hgB : ∀ s, g s ∈ hX.morseBrokenTrajectorySpaceBoundary c x r → (s : ℝ) = 0)
    (s : Ico (0 : ℝ) 1) {τ : ℝ} (hτ : τ ∈ Ico (f r) (c j₂)) :
    hX.stopRecord c x r (g s) τ ∈ hX.morseUnstableRecords x ((c ⁻¹' Iio (f x)).domRestrict c) ↔
      (s : ℝ) ≠ 0 ∧ τ ≠ f r := by
  have hgR := mem_morseBrokenTrajectorySpace.1 (g s).property
  have hτx : τ ∈ Icc (f r) (f x) := ⟨hτ.1, (hτ.2.trans j₂.property.2).le⟩
  refine ⟨fun hu ↦ ⟨fun hs ↦ ?_, fun hτr ↦ ?_⟩, fun hs ↦ ?_⟩
  · obtain rfl : s = ⟨0, left_mem_Ico.2 zero_lt_one⟩ := Subtype.ext hs
    exact h.stopRecord_notMem_morseUnstableRecords hf hdense hind hgap hg0 hτx hτ.2 hu
  · -- Stopped at `r`, it ends at the critical point `r`, which is not in `W^u(x)`.
    have hyU := (hX.mem_morseUnstableRecords.1 hu).1
    rw [hτr, hX.stopRecord_fst_of_le hgR.2 le_rfl] at hyU
    exact hgR.1 (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property) hyU).symm
  · exact hX.stopRecord_mem_morseUnstableRecords hf hdense
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 r.property) hgR.1
      (notMem_morseBrokenTrajectorySpaceBoundary.1 fun hb ↦ hs.1 (hgB s hb))
      ⟨lt_of_le_of_ne hτ.1 (Ne.symm hs.2), hτ.2.trans j₂.property.2⟩



include h hf hc in
/-- **The arc out of a broken trajectory, read on two levels.** Let `ind x = ind r + 2` and let `β`
be a broken trajectory from `x` to `r`. There are levels `c j₂ < c j₁` separating the critical
values strictly between `f r` and `f x` from `f r` and `f x`, on which `β` reads points of `W^u(x)`
and of `W^s(r)`; a half-open arc `g` out of `β` in `L(x, r)` whose other points are unbroken and
whose readings on the two levels form an embedding; and an open set `P` of pairs containing the
readings of `β` such that every trajectory from `x` to `r` with readings in `P` lies on the arc. -/
private theorem exists_arc_readings [Countable ι]
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x r : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f r + 2)
    (β : hX.morseBrokenTrajectorySpaceBoundary c x r) :
    ∃ j₁ j₂ : c ⁻¹' Ioo (f r) (f x), c j₂ < c j₁ ∧
      (∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∈ Ioo (f r) (f x) → f y ∈ Ioo (c j₂) (c j₁)) ∧
      ((β : hX.morseBrokenTrajectorySpace c x r) : c ⁻¹' Ioo (f r) (f x) → M) j₁ ∈
        hX.flow.unstableSet x ∧
      ((β : hX.morseBrokenTrajectorySpace c x r) : c ⁻¹' Ioo (f r) (f x) → M) j₂ ∈
        hX.flow.stableSet r ∧
      ∃ g : Ico (0 : ℝ) 1 → hX.morseBrokenTrajectorySpace c x r, IsOpenEmbedding g ∧
        g ⟨0, left_mem_Ico.2 zero_lt_one⟩ = β ∧
        (∀ s, g s ∈ hX.morseBrokenTrajectorySpaceBoundary c x r → (s : ℝ) = 0) ∧
        IsEmbedding (fun s ↦ (((g s : hX.morseBrokenTrajectorySpace c x r) :
          c ⁻¹' Ioo (f r) (f x) → M) j₁, ((g s : hX.morseBrokenTrajectorySpace c x r) :
            c ⁻¹' Ioo (f r) (f x) → M) j₂)) ∧
        ∃ P : Set (M × M), IsOpen P ∧
          (((β : hX.morseBrokenTrajectorySpace c x r) : c ⁻¹' Ioo (f r) (f x) → M) j₁,
            ((β : hX.morseBrokenTrajectorySpace c x r) : c ⁻¹' Ioo (f r) (f x) → M) j₂) ∈ P ∧
          ∀ ρ : hX.morseBrokenTrajectorySpace c x r, ((ρ : c ⁻¹' Ioo (f r) (f x) → M) j₁,
            (ρ : c ⁻¹' Ioo (f r) (f x) → M) j₂) ∈ P → ρ ∈ range g := by
  have hβR :=
    (mem_morseBrokenTrajectorySpace.1 (β : hX.morseBrokenTrajectorySpace c x r).property).2
  have hrx : f r < f x :=
    value_lt_of_mem_morseBrokenTrajectorySpace (β : hX.morseBrokenTrajectorySpace c x r).property
  obtain ⟨j₁, j₂, h₂₁, hgap⟩ :=
    hf.exists_lt_forall_mem_Ioo_of_Ioo_subset_closure_range hrx (hdense x r)
  -- Reading the two levels identifies `L(x, r)` with the compactified trajectory pairs.
  obtain ⟨Ψ, hΨ, -⟩ := h.exists_homeomorph_closure_morseTrajectoryPairs hf hc hind hgap
  obtain ⟨g, hg, hg0, hgB⟩ := h.exists_isOpenEmbedding_arc hf hc hdense hind β
  obtain ⟨q, hq, -, -, hqv, hq₁, hq₂⟩ :=
    h.exists_mem_criticalPoints_of_mem_morseBrokenTrajectoryRecords_of_notMem hf hind hβR
      (mem_morseBrokenTrajectorySpaceBoundary.1 β.property)
  have hq' := hgap q hq hqv
  obtain ⟨P, hP, hPV⟩ := isOpen_induced_iff.1 (Ψ.isOpenMap _ hg.isOpen_range)
  refine ⟨j₁, j₂, h₂₁, hgap, (hq₁ j₁ ⟨hq'.2, j₁.property.2⟩).1,
    (hq₂ j₂ ⟨j₂.property.1, hq'.1⟩).2, g, hg, hg0, hgB, ?_, P, hP, ?_, fun ρ hρ ↦ ?_⟩
  · have hGΨ : (fun s ↦ (((g s : hX.morseBrokenTrajectorySpace c x r) :
        c ⁻¹' Ioo (f r) (f x) → M) j₁, ((g s : hX.morseBrokenTrajectorySpace c x r) :
          c ⁻¹' Ioo (f r) (f x) → M) j₂)) = Subtype.val ∘ Ψ ∘ g :=
      funext fun s ↦ (hΨ (g s)).symm
    rw [hGΨ]
    exact IsEmbedding.subtypeVal.comp (Ψ.isEmbedding.comp hg.isEmbedding)
  · have hΨβ : Ψ β ∈ Ψ '' range g := ⟨β, ⟨_, hg0⟩, rfl⟩
    rwa [← hPV, mem_preimage, hΨ] at hΨβ
  · have hΨρ : Ψ ρ ∈ Subtype.val ⁻¹' P := by
      rw [mem_preimage, hΨ]
      exact hρ
    rw [hPV] at hΨρ
    obtain ⟨ρ', hρ', he⟩ := hΨρ
    rwa [← Ψ.injective he]

include h hf in
/-- **The corner chart near the corner.** Let `g` be a half-open arc of trajectories from `x` to `r`
out of a broken one, with its other points unbroken and injective readings on the levels
`c j₂ < c j₁`, and let every point of a set `O` of the Latour cell of `x` be a point of the arc
stopped at a level in `[f r, c j₂)`. Then the corner chart reads a point of the arc stopped at `τ`
as its parameter and `τ - f r`, and on `O` it is continuous and injective, with nonnegative
coordinates, the boundary of the Latour cell being where one of them vanishes. -/
private theorem cornerReading_quadrant {x r : criticalPoints 𝓘(ℝ, E) f}
    (hdense : Ioo (f r) (f x) ⊆ closure (range c))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f r + 2)
    {j₁ j₂ : c ⁻¹' Ioo (f r) (f x)} (h₂₁ : c j₂ < c j₁)
    (hgap : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∈ Ioo (f r) (f x) → f y ∈ Ioo (c j₂) (c j₁))
    {g : Ico (0 : ℝ) 1 → hX.morseBrokenTrajectorySpace c x r}
    (hG : IsEmbedding (fun s ↦ (((g s : hX.morseBrokenTrajectorySpace c x r) :
      c ⁻¹' Ioo (f r) (f x) → M) j₁, ((g s : hX.morseBrokenTrajectorySpace c x r) :
        c ⁻¹' Ioo (f r) (f x) → M) j₂)))
    (hg0 : g ⟨0, left_mem_Ico.2 zero_lt_one⟩ ∈ hX.morseBrokenTrajectorySpaceBoundary c x r)
    (hgB : ∀ s, g s ∈ hX.morseBrokenTrajectorySpaceBoundary c x r → (s : ℝ) = 0)
    {O : Set (hX.morseLatourCell c x)}
    (hO : ∀ v ∈ O, ∃ s : Ico (0 : ℝ) 1, f (v : M × (c ⁻¹' Iio (f x) → M)).1 ∈ Ico (f r) (c j₂) ∧
      hX.stopRecord c x r (g s) (f (v : M × (c ⁻¹' Iio (f x) → M)).1) = v) :
    (∀ s τ, τ ∈ Ico (f r) (c j₂) → cornerReading c j₁ j₂ (fun s ↦ (g s : c ⁻¹' Ioo (f r) (f x) → M))
      (hX.stopRecord c x r (g s) τ) = ((s : ℝ), τ - f r, 0)) ∧
    ContinuousOn (fun v : hX.morseLatourCell c x ↦
      cornerReading c j₁ j₂ (fun s ↦ (g s : c ⁻¹' Ioo (f r) (f x) → M)) v) O ∧
    InjOn (fun v : hX.morseLatourCell c x ↦
      cornerReading c j₁ j₂ (fun s ↦ (g s : c ⁻¹' Ioo (f r) (f x) → M)) v) O ∧
    (∀ v ∈ O, 0 ≤ (cornerReading c j₁ j₂ (fun s ↦ (g s : c ⁻¹' Ioo (f r) (f x) → M)) v).2.1) ∧
    ∀ v ∈ O, v ∈ hX.morseLatourCellBoundary c x ↔
      (cornerReading c j₁ j₂ (fun s ↦ (g s : c ⁻¹' Ioo (f r) (f x) → M)) v).1 = 0 ∨
        (cornerReading c j₁ j₂ (fun s ↦ (g s : c ⁻¹' Ioo (f r) (f x) → M)) v).2.1 = 0 := by
  have hgR (s : Ico (0 : ℝ) 1) := (mem_morseBrokenTrajectorySpace.1 (g s).property).2
  set G : Ico (0 : ℝ) 1 → c ⁻¹' Ioo (f r) (f x) → M := fun s ↦ (g s : c ⁻¹' Ioo (f r) (f x) → M)
  -- Stopped below `c j₂`, a point of the arc reads the arc on the two levels.
  have hrd (s : Ico (0 : ℝ) 1) {τ : ℝ} (hτ : τ < c j₂) :
      ((hX.stopRecord c x r (G s) τ).2 ⟨j₁, j₁.property.2⟩,
        (hX.stopRecord c x r (G s) τ).2 ⟨j₂, j₂.property.2⟩) = (G s j₁, G s j₂) := by
    rw [hX.stopRecord_snd_of_lt hf hdense (hgR s) j₁ (hτ.trans h₂₁),
      hX.stopRecord_snd_of_lt hf hdense (hgR s) j₂ hτ]
  have hread (s : Ico (0 : ℝ) 1) (τ : ℝ) (hτ : τ ∈ Ico (f r) (c j₂)) :
      cornerReading c j₁ j₂ G (hX.stopRecord c x r (G s) τ) = ((s : ℝ), τ - f r, 0) := by
    rw [cornerReading_eq hG.injective (hrd s hτ.2), hX.apply_stopRecord_fst (hgR s)
      ⟨hτ.1, (hτ.2.trans j₂.property.2).le⟩]
  refine ⟨hread, (continuousOn_cornerReading hX.mdifferentiable.continuous hG.isInducing
    (O := Subtype.val '' O) ?_).comp continuous_subtypeVal.continuousOn (mapsTo_image _ _),
    fun v hv v' hv' he ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨s, hτ, he⟩ := hO v hv
    rw [← he]
    exact ⟨s, (hrd s hτ.2).symm⟩
  · -- The chart recovers the parameter and the level of the end, which determine the point.
    dsimp only at he
    obtain ⟨s, hτ, hes⟩ := hO v hv
    obtain ⟨s', hτ', hes'⟩ := hO v' hv'
    rw [← hes, ← hes', hread s _ hτ, hread s' _ hτ', Prod.ext_iff, Prod.ext_iff] at he
    have hss : s = s' := Subtype.ext he.1
    refine Subtype.ext ?_
    rw [← hes, ← hes', hss, sub_left_injective he.2.1]
  · obtain ⟨s, hτ, hes⟩ := hO v hv
    rw [← hes, hread s _ hτ]
    exact sub_nonneg.2 hτ.1
  · obtain ⟨s, hτ, hes⟩ := hO v hv
    have hiff := h.stopRecord_mem_morseUnstableRecords_iff hf hdense hind hgap hg0 hgB s hτ
    have hR := hread s _ hτ
    rw [hes] at hiff hR
    rw [mem_morseLatourCellBoundary, hiff, hR]
    simp only [ne_eq, not_and_or, not_not, sub_eq_zero]

include hf in
/-- **The arc stopped at levels just above `f r` approaches the corner.** For an arc `g` of broken
trajectories from `x` to `r`, whose members of positive parameter stopped strictly between `f r` and
`τ₀` are points of the Latour cell, there is a family `Λ` of points of the Latour cell tending to
the first member stopped at `r` from the open quadrant, which near `0` is the member of parameter
`p.1` stopped at the height `p.2.1` above `f r`. -/
private theorem exists_tendsto_stopRecord {x r : M} (hdense : Ioo (f r) (f x) ⊆ closure (range c))
    {τ₀ : ℝ} (hτ₀ : f r < τ₀) {g : Ico (0 : ℝ) 1 → c ⁻¹' Ioo (f r) (f x) → M} (hg : Continuous g)
    (hgR : ∀ s, g s ∈ hX.morseBrokenTrajectoryRecords x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c))
    (hL : ∀ (s : Ico (0 : ℝ) 1) τ, 0 < (s : ℝ) → τ ∈ Ioo (f r) τ₀ → hX.stopRecord c x r (g s) τ ∈
      hX.morseLatourCell c x)
    {w : hX.morseLatourCell c x} (hw : (w : M × (c ⁻¹' Iio (f x) → M)) =
      hX.stopRecord c x r (g ⟨0, left_mem_Ico.2 zero_lt_one⟩) (f r)) :
    ∃ Λ : ℝ × (ℝ × (Fin 0 → ℝ)) → hX.morseLatourCell c x,
      Tendsto Λ (𝓝[{p | 0 < p.1 ∧ 0 < p.2.1}] 0) (𝓝 w) ∧
      ∀ᶠ p in 𝓝[{p | 0 < p.1 ∧ 0 < p.2.1}] (0 : ℝ × (ℝ × (Fin 0 → ℝ))), ∃ s : Ico (0 : ℝ) 1,
        (s : ℝ) = p.1 ∧ f r + p.2.1 ∈ Ioo (f r) τ₀ ∧
          (Λ p : M × (c ⁻¹' Iio (f x) → M)) = hX.stopRecord c x r (g s) (f r + p.2.1) := by
  classical
  -- Clamp the first coordinate into `[0, 1 / 2]`.
  set clamp : ℝ → Ico (0 : ℝ) 1 := fun t ↦ ⟨max 0 (min (1 / 2) t), le_max_left _ _,
    (max_le (by norm_num) (min_le_left _ _)).trans_lt (by norm_num)⟩
  have hclamp : Continuous clamp := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  set Λ₀ : ℝ × (ℝ × (Fin 0 → ℝ)) → M × (c ⁻¹' Iio (f x) → M) := fun p ↦
    hX.stopRecord c x r (g (clamp p.1)) (f r + p.2.1)
  have hΛ₀ : Continuous Λ₀ := (continuousOn_stopRecord hf hdense).comp_continuous
    ((hg.comp (hclamp.comp continuous_fst)).prodMk
      (continuous_const.add (continuous_fst.comp continuous_snd))) fun p ↦ ⟨hgR _, mem_univ _⟩
  have h0 : Λ₀ 0 = (w : M × (c ⁻¹' Iio (f x) → M)) := by
    simp only [Λ₀, Prod.fst_zero, Prod.snd_zero, add_zero]
    rw [hw, show clamp 0 = ⟨0, left_mem_Ico.2 zero_lt_one⟩ from Subtype.ext (by simp [clamp])]
  -- Near `0` on the open quadrant, `Λ₀` stays in the Latour cell.
  have hev : ∀ᶠ p in 𝓝[{p | 0 < p.1 ∧ 0 < p.2.1}] (0 : ℝ × (ℝ × (Fin 0 → ℝ))),
      (0 < p.1 ∧ 0 < p.2.1) ∧ f r + p.2.1 < τ₀ ∧ p.1 < 1 / 2 := by
    refine eventually_mem_nhdsWithin.and (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_)
    refine (((continuous_const.add (continuous_fst.comp continuous_snd)).tendsto 0).eventually
      (gt_mem_nhds ?_)).and ((continuous_fst.tendsto 0).eventually (gt_mem_nhds ?_))
    · simpa using hτ₀
    · norm_num
  have hmem (p : ℝ × (ℝ × (Fin 0 → ℝ))) (hp : (0 < p.1 ∧ 0 < p.2.1) ∧ f r + p.2.1 < τ₀) :
      Λ₀ p ∈ hX.morseLatourCell c x :=
    hL _ _ (lt_max_of_lt_right (lt_min (by norm_num) hp.1.1))
      ⟨by linarith [hp.1.2], hp.2⟩
  refine ⟨fun p ↦ if hp : (0 < p.1 ∧ 0 < p.2.1) ∧ f r + p.2.1 < τ₀ then ⟨Λ₀ p, hmem p hp⟩ else w,
    ?_, ?_⟩
  · refine tendsto_subtype_rng.2 ((h0 ▸ (hΛ₀.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [hev] with p hp
    rw [dite_eq_left (show (0 < p.1 ∧ 0 < p.2.1) ∧ f r + p.2.1 < τ₀ from ⟨hp.1, hp.2.1⟩)]
  · filter_upwards [hev] with p hp
    refine ⟨⟨p.1, hp.1.1.le, hp.2.2.trans (by norm_num)⟩, rfl, ⟨by linarith [hp.1.2], hp.2.1⟩, ?_⟩
    rw [dite_eq_left (show (0 < p.1 ∧ 0 < p.2.1) ∧ f r + p.2.1 < τ₀ from ⟨hp.1, hp.2.1⟩)]
    simp only [Λ₀]
    rw [show clamp p.1 = ⟨p.1, hp.1.1.le, hp.2.2.trans (by norm_num)⟩ from Subtype.ext (by
      simp only [clamp]; rw [min_eq_right hp.2.2.le, max_eq_right hp.1.1.le])]

include h hf hc in
/-- **The boundary of an index-two Latour cell is locally collared at its corners.** Let `x` be a
critical point of index `2`, `a` a trajectory from `x` to a critical point `z`, `b` a trajectory
from `z` to a critical point `r` (so `z` has index `1` and `r` index `0`), and `u` the point of the
Latour cell of `r`. The corner `a ⋆ (b ⋆ u)` of the boundary `∂Ū(x)`, the half-trajectory that
breaks at `z`, follows `b` and stops at `r`, has an open neighbourhood `U` in `∂Ū(x)` with a
collar, an open embedding `U × [0, 1) → Ū(x)` which is the inclusion at depth `0` and meets the
boundary only at depth `0`. This is the local collar of Brown's collaring theorem
(`TauCeti.IsLocallyCollared`) at the corners.

Near the corner, `Ū(x)` is a quadrant. A point is read by the depth of its trajectory along the
collar of `a ⋆ b` in the trajectory space `L(x, r)`, which vanishes on the face of `z`, and by the
height of its end above `f r`, which vanishes on the face of `r`
(`TauCeti.exists_isCollar_of_injOn_quadrant`). -/
theorem exists_isCollar_morseLatourCellComp_morseLatourCellComp_of_manifoldMorseIndex_eq_two
    [Countable ι]
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x z r : criticalPoints 𝓘(ℝ, E) f} (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 2)
    (a : hX.morseBrokenTrajectorySpace c x z) (b : hX.morseBrokenTrajectorySpace c z r)
    (u : hX.morseLatourCell c r) :
    ∃ U : Set (hX.morseLatourCellBoundary c x), IsOpen U ∧
      ⟨hX.morseLatourCellComp hc x z (a, hX.morseLatourCellComp hc z r (b, u)),
        hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x z) _⟩ ∈ U ∧
      ∃ ψ : U × Ico (0 : ℝ) 1 → hX.morseLatourCell c x,
        IsCollar (Subtype.val ∘ ((↑) : U → hX.morseLatourCellBoundary c x)) ψ ∧
          ∀ q, ψ q ∈ range (Subtype.val : hX.morseLatourCellBoundary c x → _) →
            (q.2 : ℝ) = 0 := by
  have hzx := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property
  have hrz := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf b.property
  have hr0 : manifoldMorseIndex 𝓘(ℝ, E) f r = 0 := by omega
  have hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f r + 2 := by omega
  -- The corner is the broken trajectory `β = a ⋆ b` stopped at `r`.
  set β := hX.morseBrokenTrajectorySpaceComp hc x z r (a, b)
  have hβ := hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense
    x z r (a, b)
  set w := hX.morseLatourCellComp hc x z (a, hX.morseLatourCellComp hc z r (b, u))
  have hw : (w : M × (c ⁻¹' Iio (f x) → M)) = hX.stopRecord c x r β (f r) :=
    (congrArg Subtype.val (hX.morseLatourCellComp_assoc hc x z r a b u).symm).trans
      (coe_morseLatourCellComp_eq_stopRecord hf hc hr0 (hdense x r) β u)
  obtain ⟨j₁, j₂, h₂₁, hgap, hβ₁, hβ₂, g, hg, hg0, hgB, hG, P, hP, hβP, hPg⟩ :=
    h.exists_arc_readings hf hc hdense hind ⟨β, hβ⟩
  obtain ⟨O, hO, hwO, hOg⟩ := h.exists_isOpen_forall_exists_stopRecord_eq hf hc hx hr0 (hdense x r)
    h₂₁ hβ₁ hβ₂ hw hP hβP hPg
  have hg0' : g ⟨0, left_mem_Ico.2 zero_lt_one⟩ ∈ hX.morseBrokenTrajectorySpaceBoundary c x r := by
    rw [hg0]
    exact hβ
  have hgR (s : Ico (0 : ℝ) 1) := (mem_morseBrokenTrajectorySpace.1 (g s).property).2
  obtain ⟨hread, hcont, hinj, hnonneg, hB⟩ := h.cornerReading_quadrant hf (hdense x r) hind h₂₁
    hgap hG hg0' hgB (O := O) fun v hv ↦ by
      obtain ⟨ρ, ⟨s, rfl⟩, hτ, he⟩ := hOg v hv
      exact ⟨s, hτ, he⟩
  obtain ⟨Λ, hΛ, hΛev⟩ := exists_tendsto_stopRecord hf (hdense x r) j₂.property.1
    (continuous_subtypeVal.comp hg.continuous) hgR (fun s τ hs hτ ↦ mem_morseLatourCell.2
      (hX.morseUnstableRecords_subset_morseBrokenUnstableRecords (fun i ↦ i.property)
        ((h.stopRecord_mem_morseUnstableRecords_iff hf (hdense x r) hind hgap hg0' hgB s
          ⟨hτ.1.le, hτ.2⟩).2 ⟨hs.ne', hτ.1.ne'⟩))) (hw.trans (by rw [Function.comp_apply, hg0]))
  have : CompactSpace (hX.morseLatourCell c x) :=
    h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) x
  refine exists_isCollar_of_injOn_quadrant (B := hX.morseLatourCellBoundary c x)
    (w := ⟨w, hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x z) _⟩) hO hwO hcont
    hinj (fun v hv ↦ ⟨cornerReading_fst_nonneg _, hnonneg v hv⟩) hB hΛ ?_
  filter_upwards [hΛev] with p ⟨s, hs, hτ, he⟩
  rw [he]
  refine (hread s _ ⟨hτ.1.le, hτ.2⟩).trans ?_
  rw [hs, add_sub_cancel_left]
  exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
