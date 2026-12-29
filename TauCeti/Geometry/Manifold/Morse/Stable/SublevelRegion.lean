/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Path
public import TauCeti.Topology.Connected.SublevelSaturated
public import TauCeti.Topology.ContinuousMap.CodRestrict
public import TauCeti.Topology.PathSpace.Moore.CodRestrict
public import TauCeti.Topology.PathSpace.Moore.SublevelSaturated

/-!
# Broken trajectories and continuation configurations in a sublevel region

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient, and let `W` be a subset of `M` saturated for the sublevels of `f`
(`TauCeti.IsSublevelSaturated`): a sublevel, a strict sublevel, or a union of path components of
one. Since `f` does not rise along a broken trajectory, a broken trajectory starting in `W` stays
in `W` (`TauCeti.IsAdaptedPseudoGradient.morseLevelPath_apply_mem`). So the trajectory spaces from
the critical points in `W` to those outside `W` are empty
(`TauCeti.IsAdaptedPseudoGradient.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem`), and the
trajectory spaces between critical points in `W` are evaluated into the Moore paths of the
subspace `W` (`TauCeti.IsAdaptedPseudoGradient.regionLevelPath`). In the same way, the broken
half-trajectories leaving a critical point in `W`, and those starting in `W` and ending at a
critical point in `W`, are evaluated into the Moore paths of `W`
(`TauCeti.IsAdaptedPseudoGradient.regionLatourPath`,
`TauCeti.IsAdaptedPseudoGradient.regionNegLatourPath`).

The same holds for the continuation configurations along a continuous map `φ : M → M'` between two
such manifolds which maps a saturated region `W₀` of `M` into a saturated region `W₁` of `M'`. A
configuration from a critical point `p` in `W₀` runs along the image under `φ` of a broken
half-trajectory leaving `p`, which stays in `W₀`, and then along a broken half-trajectory of `M'`
which starts in `W₁` and stays there. Its Moore path is therefore a Moore path of `W₁`
(`TauCeti.IsAdaptedPseudoGradient.regionContinuationPath`), and the continuation spaces from the
critical points in `W₀` to those outside `W₁` are empty.

For a region `W`, a map `W → Y` therefore evaluates the broken trajectories in `W` into the paths of
`Y`, even if it does not extend to `M`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.regionLevelPath`: the Moore paths in `W` of the broken
  trajectories between critical points in `W`.
* `TauCeti.IsAdaptedPseudoGradient.regionLatourPath`,
  `TauCeti.IsAdaptedPseudoGradient.regionNegLatourPath`: the Moore paths in `W` of the broken
  half-trajectories leaving a critical point in `W`, and of those ending at one.
* `TauCeti.IsAdaptedPseudoGradient.regionContinuationPath`: the Moore paths in `W₁` of the
  continuation configurations from critical points in `W₀` to critical points in `W₁`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseLevelPath_apply_mem`, `morseContinuationPath_apply_mem`: broken trajectories and
  continuation configurations starting in a saturated region stay there.
* `morseLatourPath_apply_mem`, `symm_morseLatourPath_neg_apply_mem`: so do the broken
  half-trajectories starting in a saturated region, and those of `-X` ending in one.
* `isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem`,
  `isEmpty_morseContinuationSpace_of_mem_of_notMem`: none of them ends outside the region.
* `map_subtypeVal_regionLevelPath`, `map_subtypeVal_regionContinuationPath`: included in the
  ambient manifolds, these Moore paths are those of the trajectories and configurations.
* `regionLevelPath_morseBrokenTrajectorySpaceComp`: the Moore paths of the broken trajectories
  in a region concatenate along the composition maps.
* `regionLatourPath_morseLatourCellComp`, `regionNegLatourPath_morseLatourCellComp`: so do those of
  the broken half-trajectories leaving a critical point, and of those ending at one.
* `regionContinuationPath_morseContinuationSpaceSourceComp`,
  `regionContinuationPath_morseContinuationSpaceTargetComp`: the Moore paths of the configurations
  between the regions concatenate along the composition maps.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 6.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

section Trajectory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {W : Set M} (hW : IsSublevelSaturated f W)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

/-! ### Broken trajectories starting in a saturated region -/

include hW in
/-- **A broken trajectory starting in a saturated region stays there**: `f` is at most `f p` along
the Moore path of a broken trajectory from `p`. -/
theorem morseLevelPath_apply_mem {p r : M} {κ : Type*} {c : κ → ℝ}
    (hdense : Ioo (f r) (f p) ⊆ closure (range c)) (hp : p ∈ W)
    (w : hX.morseBrokenTrajectoryRecords p r c) (t : NNReal) :
    hX.morseLevelPath hf hdense w t ∈ W :=
  MoorePath.apply_mem_of_isSublevelSaturated hW (by rwa [source_morseLevelPath])
    (fun s ↦ by
      rw [source_morseLevelPath]
      exact (hX.apply_morseLevelPath_mem_Icc hf hdense w s).2) t

include hf hdense hW in
/-- **No broken trajectory leaves a saturated region**: the trajectory space from a critical point
in `W` to a critical point outside `W` is empty. -/
theorem isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem (x y : criticalPoints 𝓘(ℝ, E) f)
    (hx : x ∈ criticalPointsIn 𝓘(ℝ, E) f W) (hy : y ∉ criticalPointsIn 𝓘(ℝ, E) f W) :
    IsEmpty (hX.morseBrokenTrajectorySpace c x y) := by
  refine ⟨fun w ↦ hy ?_⟩
  have hd := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x y)
  have h := hX.morseLevelPath_apply_mem hf hW hd hx
    (inclusion (morseBrokenTrajectorySpace_subset _ _) w)
    (hX.morseLevelPath hf hd (inclusion (morseBrokenTrajectorySpace_subset _ _) w)).length
  rwa [← MoorePath.target_def, target_morseLevelPath] at h

/-- **The Moore paths of the broken trajectories in a saturated region** `W`, as Moore paths of the
subspace `W`: the evaluation of the trajectory space from a critical point in `W`. -/
def regionLevelPath (x y : criticalPointsIn 𝓘(ℝ, E) f W) :
    C(hX.morseBrokenTrajectorySpace c x y, MoorePath W) :=
  MoorePath.codRestrictFamily
    ((hX.morseLevelPath hf
      (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x y))).comp
        (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _))) W
    fun _ ↦ hX.morseLevelPath_apply_mem hf hW _ x.property _

/-- Included in `M`, the Moore path of a broken trajectory in `W` is its Moore path in `M`. -/
@[simp]
theorem map_subtypeVal_regionLevelPath (x y : criticalPointsIn 𝓘(ℝ, E) f W)
    (w : hX.morseBrokenTrajectorySpace c x y) :
    (hX.regionLevelPath hf hdense hW x y w).map (.subtypeVal W) =
      hX.morseLevelPath hf (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x y))
        (inclusion (morseBrokenTrajectorySpace_subset _ _) w) := by
  rw [regionLevelPath, MoorePath.codRestrictFamily_apply, MoorePath.map_subtypeVal_codRestrict,
    ContinuousMap.comp_apply]
  -- `ContinuousMap.inclusion` is `Set.inclusion` as a function.
  rfl

/-- The Moore path in `W` of a broken trajectory from `x` starts at `x`. -/
@[simp]
theorem source_regionLevelPath (x y : criticalPointsIn 𝓘(ℝ, E) f W)
    (w : hX.morseBrokenTrajectorySpace c x y) :
    (hX.regionLevelPath hf hdense hW x y w).source = ⟨x, x.property⟩ := by
  refine Subtype.ext ?_
  rw [regionLevelPath, MoorePath.codRestrictFamily_apply, MoorePath.coe_source_codRestrict,
    ContinuousMap.comp_apply, source_morseLevelPath]

/-- The Moore path in `W` of a broken trajectory to `y` ends at `y`. -/
@[simp]
theorem target_regionLevelPath (x y : criticalPointsIn 𝓘(ℝ, E) f W)
    (w : hX.morseBrokenTrajectorySpace c x y) :
    (hX.regionLevelPath hf hdense hW x y w).target = ⟨y, y.property⟩ := by
  refine Subtype.ext ?_
  rw [regionLevelPath, MoorePath.codRestrictFamily_apply, MoorePath.coe_target_codRestrict,
    ContinuousMap.comp_apply, target_morseLevelPath]

/-- **The Moore paths in `W` concatenate along the composition maps** of the trajectory spaces. -/
theorem regionLevelPath_morseBrokenTrajectorySpaceComp (x z y : criticalPointsIn 𝓘(ℝ, E) f W)
    (u : hX.morseBrokenTrajectorySpace c x z) (v : hX.morseBrokenTrajectorySpace c z y) :
    hX.regionLevelPath hf hdense hW x y (hX.morseBrokenTrajectorySpaceComp hc x z y (u, v)) =
      (hX.regionLevelPath hf hdense hW x z u).trans (hX.regionLevelPath hf hdense hW z y v)
        ((hX.target_regionLevelPath hf hdense hW x z u).trans
          (hX.source_regionLevelPath hf hdense hW z y v).symm) := by
  refine MoorePath.map_subtypeVal_injective ?_
  rw [MoorePath.map_trans]
  simp only [map_subtypeVal_regionLevelPath]
  exact (congrArg (hX.morseLevelPath hf _)
    (hX.inclusion_morseBrokenTrajectorySpaceComp hc x z y (u, v))).trans <|
      hX.morseLevelPath_morseRecordsConcat hf (hdense x y) (fun i ↦ hc i z)
        (inclusion (morseBrokenTrajectorySpace_subset _ _) u,
          inclusion (morseBrokenTrajectorySpace_subset _ _) v)

/-- The Moore paths in `W` of the broken trajectories have additive lengths along the composition
maps of the trajectory spaces. -/
theorem length_regionLevelPath_morseBrokenTrajectorySpaceComp
    (x z y : criticalPointsIn 𝓘(ℝ, E) f W)
    (u : hX.morseBrokenTrajectorySpace c x z) (v : hX.morseBrokenTrajectorySpace c z y) :
    (hX.regionLevelPath hf hdense hW x y
        (hX.morseBrokenTrajectorySpaceComp hc x z y (u, v))).length =
      (hX.regionLevelPath hf hdense hW x z u).length +
        (hX.regionLevelPath hf hdense hW z y v).length := by
  rw [regionLevelPath_morseBrokenTrajectorySpaceComp, MoorePath.length_trans]

/-! ### Broken half-trajectories in a saturated region -/

section Latour

variable [Countable ι] (h : hX.IsMorseSmale)

include hW in
/-- **A broken half-trajectory starting in a saturated region stays there**: `f` is at most `f p`
along the Moore path of a point of the Latour cell of `p`. -/
theorem morseLatourPath_apply_mem {p : M}
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f p) ⊆ closure (range c)) (hp : p ∈ W)
    (v : hX.morseLatourCell c p) (t : NNReal) :
    hX.morseLatourPath h hf hc hdense v t ∈ W :=
  MoorePath.apply_mem_of_isSublevelSaturated hW (by rwa [source_morseLatourPath])
    (fun s ↦ by
      rw [source_morseLatourPath]
      exact (hX.apply_morseLatourPath_mem_Icc h hf hc hdense v s).2) t

/-- **The Moore paths of the broken half-trajectories in a saturated region** `W`, as Moore paths of
the subspace `W`: the evaluation of the Latour cell of a critical point in `W`. -/
def regionLatourPath (x : criticalPointsIn 𝓘(ℝ, E) f W) :
    C(hX.morseLatourCell c x, MoorePath W) :=
  MoorePath.codRestrictFamily (hX.morseLatourPath h hf hc (hdense x)) W
    (hX.morseLatourPath_apply_mem hf hW hc h (hdense x) x.property)

/-- Included in `M`, the Moore path of a broken half-trajectory in `W` is its Moore path in `M`. -/
@[simp]
theorem map_subtypeVal_regionLatourPath (x : criticalPointsIn 𝓘(ℝ, E) f W)
    (v : hX.morseLatourCell c x) :
    (hX.regionLatourPath hf hdense hW hc h x v).map (.subtypeVal W) =
      hX.morseLatourPath h hf hc (hdense x) v := by
  rw [regionLatourPath, MoorePath.codRestrictFamily_apply, MoorePath.map_subtypeVal_codRestrict]

/-- The Moore path in `W` of a broken half-trajectory leaving `x` starts at `x`. -/
@[simp]
theorem source_regionLatourPath (x : criticalPointsIn 𝓘(ℝ, E) f W)
    (v : hX.morseLatourCell c x) :
    (hX.regionLatourPath hf hdense hW hc h x v).source = ⟨x, x.property⟩ := by
  refine Subtype.ext ?_
  rw [regionLatourPath, MoorePath.codRestrictFamily_apply, MoorePath.coe_source_codRestrict,
    source_morseLatourPath]

/-- The Moore path in `W` of a point `(y, w)` of a Latour cell ends at `y`. -/
@[simp]
theorem coe_target_regionLatourPath (x : criticalPointsIn 𝓘(ℝ, E) f W)
    (v : hX.morseLatourCell c x) :
    ((hX.regionLatourPath hf hdense hW hc h x v).target : M) = v.val.1 := by
  rw [regionLatourPath, MoorePath.codRestrictFamily_apply, MoorePath.coe_target_codRestrict,
    target_morseLatourPath]

/-- **The Moore paths in `W` concatenate along the composition maps** of the Latour cells. -/
theorem regionLatourPath_morseLatourCellComp (x q : criticalPointsIn 𝓘(ℝ, E) f W)
    (u : hX.morseBrokenTrajectorySpace c x q) (v : hX.morseLatourCell c q) :
    hX.regionLatourPath hf hdense hW hc h x (hX.morseLatourCellComp hc x q (u, v)) =
      (hX.regionLevelPath hf hdense hW x q u).trans (hX.regionLatourPath hf hdense hW hc h q v)
        ((hX.target_regionLevelPath hf hdense hW x q u).trans
          (hX.source_regionLatourPath hf hdense hW hc h q v).symm) := by
  refine MoorePath.map_subtypeVal_injective ?_
  rw [MoorePath.map_trans]
  simp only [map_subtypeVal_regionLatourPath, map_subtypeVal_regionLevelPath]
  exact hX.morseLatourPath_morseLatourCellComp hf hc hdense u v h

include hW in
/-- **A broken half-trajectory of `-X` ending in a saturated region of `f` lies in it**: read
backwards, it is a broken half-trajectory of `X` starting in the region. -/
theorem symm_morseLatourPath_neg_apply_mem (r : criticalPoints 𝓘(ℝ, E) f)
    (w : (hX.neg hf).morseLatourCell (-c) r) (hw : w.val.1 ∈ W) (t : NNReal) :
    ((hX.neg hf).morseLatourPath (h.neg hf) hf.neg (neg_apply_ne_of_forall_criticalPoints_ne hc)
      (Ioo_neg_apply_subset_closure_range_neg hdense r) w).symm t ∈ W := by
  refine MoorePath.apply_mem_of_isSublevelSaturated hW
    (by rwa [MoorePath.source_symm, target_morseLatourPath]) (fun s ↦ ?_) _
  rw [MoorePath.source_symm, target_morseLatourPath, MoorePath.symm_apply]
  exact neg_le_neg_iff.1 ((hX.neg hf).apply_morseLatourPath_mem_Icc (h.neg hf) hf.neg
    (neg_apply_ne_of_forall_criticalPoints_ne hc)
    (Ioo_neg_apply_subset_closure_range_neg hdense r) w _).1

/-- **The Moore paths of the broken half-trajectories ending at a critical point** `r` in a
saturated region `W`, as Moore paths of the subspace `W`: the half-trajectories of `-X` leaving `r`
whose end lies in `W`, read backwards. -/
def regionNegLatourPath (r : criticalPointsIn 𝓘(ℝ, E) f W) :
    C({w : (hX.neg hf).morseLatourCell (-c) r // w.val.1 ∈ W}, MoorePath W) :=
  MoorePath.codRestrictFamily
    ⟨fun w ↦ ((hX.neg hf).morseLatourPath (h.neg hf) hf.neg
      (neg_apply_ne_of_forall_criticalPoints_ne hc)
      (Ioo_neg_apply_subset_closure_range_neg hdense r) w.val).symm,
      ((map_continuous _).comp continuous_subtypeVal).moorePath_symm⟩ W
    fun w ↦ hX.symm_morseLatourPath_neg_apply_mem hf hdense hW hc h r w.val w.property

/-- Included in `M`, the Moore path in `W` of a broken half-trajectory ending at `r` is the reversed
Moore path of the half-trajectory of `-X`. -/
@[simp]
theorem map_subtypeVal_regionNegLatourPath (r : criticalPointsIn 𝓘(ℝ, E) f W)
    (w : {w : (hX.neg hf).morseLatourCell (-c) r // w.val.1 ∈ W}) :
    (hX.regionNegLatourPath hf hdense hW hc h r w).map (.subtypeVal W) =
      ((hX.neg hf).morseLatourPath (h.neg hf) hf.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (Ioo_neg_apply_subset_closure_range_neg hdense r) w.val).symm := by
  rw [regionNegLatourPath, MoorePath.codRestrictFamily_apply,
    MoorePath.map_subtypeVal_codRestrict, ContinuousMap.coe_mk]

/-- The Moore path in `W` of a broken half-trajectory ending at `r` starts at the end of the
half-trajectory of `-X`. -/
@[simp]
theorem source_regionNegLatourPath (r : criticalPointsIn 𝓘(ℝ, E) f W)
    (w : {w : (hX.neg hf).morseLatourCell (-c) r // w.val.1 ∈ W}) :
    (hX.regionNegLatourPath hf hdense hW hc h r w).source = ⟨w.val.val.1, w.property⟩ :=
  Subtype.ext <| by
    rw [regionNegLatourPath, MoorePath.codRestrictFamily_apply, MoorePath.coe_source_codRestrict,
      ContinuousMap.coe_mk, MoorePath.source_symm, target_morseLatourPath]

/-- The Moore path in `W` of a broken half-trajectory ending at `r` ends at `r`. -/
@[simp]
theorem target_regionNegLatourPath (r : criticalPointsIn 𝓘(ℝ, E) f W)
    (w : {w : (hX.neg hf).morseLatourCell (-c) r // w.val.1 ∈ W}) :
    (hX.regionNegLatourPath hf hdense hW hc h r w).target = ⟨r, r.property⟩ :=
  Subtype.ext <| by
    rw [regionNegLatourPath, MoorePath.codRestrictFamily_apply, MoorePath.coe_target_codRestrict,
      ContinuousMap.coe_mk, MoorePath.target_symm, source_morseLatourPath]

/-- **The Moore paths of the broken half-trajectories ending at a critical point of a saturated
region concatenate** along the composition maps of the Latour cells of `-X`: a half-trajectory `w`
ending at `y`, followed by a broken trajectory `b` from `y` to `z`, runs along the Moore path of `w`
and then along that of `b`. -/
theorem regionNegLatourPath_morseLatourCellComp (y z : criticalPointsIn 𝓘(ℝ, E) f W)
    (w : {w : (hX.neg hf).morseLatourCell (-c) y // w.val.1 ∈ W})
    (b : hX.morseBrokenTrajectorySpace c y z) :
    hX.regionNegLatourPath hf hdense hW hc h z
        ⟨(hX.neg hf).morseLatourCellComp (neg_apply_ne_of_forall_criticalPoints_ne hc)
          (Set.equivOfEq criticalPoints_neg.symm z) (Set.equivOfEq criticalPoints_neg.symm y)
          (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c y z b, w.val),
          by rw [coe_morseLatourCellComp_apply]; exact w.property⟩ =
      (hX.regionNegLatourPath hf hdense hW hc h y w).trans
        (hX.regionLevelPath hf hdense hW y z b)
        (by rw [target_regionNegLatourPath, source_regionLevelPath]) := by
  refine MoorePath.map_subtypeVal_injective ?_
  rw [MoorePath.map_trans]
  simp only [map_subtypeVal_regionNegLatourPath, map_subtypeVal_regionLevelPath]
  exact hX.symm_morseLatourPath_neg_morseLatourCellComp h hf hc hdense y z w.val b

end Latour

end IsAdaptedPseudoGradient

end Trajectory

section Continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  {W₀ : Set M} {W₁ : Set M'} (hW₀ : IsSublevelSaturated f₀ W₀) (hW₁ : IsSublevelSaturated f₁ W₁)
  (hφ : MapsTo φ W₀ W₁)

variable [Countable ι] (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

/-! ### Continuation configurations starting in a saturated region -/

include hW₀ hφ h₀ hf₀ hc₀ hdense₀ in
/-- The point at which the two halves of a continuation configuration from a critical point in
`W₀` meet lies in `W₁`, when `φ` maps `W₀` into `W₁`. -/
theorem snd_val_fst_mem_of_mapsTo {p : criticalPoints 𝓘(ℝ, E) f₀} {r : M'} (hp : (p : M) ∈ W₀)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) : w.val.2.val.1 ∈ W₁ := by
  rw [← mem_morseContinuationSpace.1 w.property,
    ← hX₀.target_morseLatourPath h₀ hf₀ hc₀ (hdense₀ p) w.val.1, MoorePath.target_def]
  exact hφ (hX₀.morseLatourPath_apply_mem hf₀ hW₀ hc₀ h₀ (hdense₀ p) hp w.val.1 _)

include hW₀ hW₁ hφ in
/-- **A continuation configuration starting in a saturated region stays in the regions**: when `φ`
maps `W₀` into `W₁`, the Moore path in `M'` of a configuration along `φ` from a critical point in
`W₀` stays in `W₁`. -/
theorem morseContinuationPath_apply_mem {p : criticalPoints 𝓘(ℝ, E) f₀}
    (r : criticalPoints 𝓘(ℝ, E') f₁) (hp : (p : M) ∈ W₀)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) (t : NNReal) :
    hX₀.morseContinuationPath φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r w t ∈ W₁ := by
  -- The half-trajectory of `X₀` stays in `W₀`.
  have hleft := hX₀.morseLatourPath_apply_mem hf₀ hW₀ hc₀ h₀ (hdense₀ p) hp w.val.1
  rw [morseContinuationPath_apply, MoorePath.trans_apply]
  split_ifs
  · rw [MoorePath.map_apply]
    exact hφ (hleft t)
  · -- The reversed half-trajectory of `-X₁` starts at the image of this end.
    exact hX₁.symm_morseLatourPath_neg_apply_mem hf₁ hdense₁ hW₁ hc₁ h₁ r w.val.2
      (hX₀.snd_val_fst_mem_of_mapsTo φ hX₁ hf₁ hW₀ hφ h₀ hf₀ hc₀ hdense₀ hp w) _

include hf₀ hc₀ hc₁ hdense₀ hdense₁ hW₀ hW₁ hφ h₀ h₁ in
/-- **No continuation configuration leaves the saturated regions**: when `φ` maps `W₀` into `W₁`,
the continuation space along `φ` from a critical point in `W₀` to one outside `W₁` is empty. -/
theorem isEmpty_morseContinuationSpace_of_mem_of_notMem (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) (hp : p ∈ criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (hr : r ∉ criticalPointsIn 𝓘(ℝ, E') f₁ W₁) :
    IsEmpty (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) := by
  refine ⟨fun w ↦ hr ?_⟩
  have h := hX₀.morseContinuationPath_apply_mem φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀
    hdense₁ r hp w
    (hX₀.morseContinuationPath φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r w).length
  rwa [← MoorePath.target_def, target_morseContinuationPath] at h

/-- **The Moore paths of the continuation configurations between saturated regions**, as Moore paths
of the subspace `W₁`, for a map `φ` sending `W₀` into `W₁`. -/
def regionContinuationPath (p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) :
    C(hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r, MoorePath W₁) :=
  MoorePath.codRestrictFamily
    (hX₀.morseContinuationPath φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r) W₁
    (hX₀.morseContinuationPath_apply_mem φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ r
      p.property)

/-- Included in `M'`, the Moore path of a continuation configuration between saturated regions is
its Moore path in `M'`. -/
@[simp]
theorem map_subtypeVal_regionContinuationPath (p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.regionContinuationPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p r
        w).map (.subtypeVal W₁) =
      hX₀.morseContinuationPath φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r w := by
  rw [regionContinuationPath, MoorePath.codRestrictFamily_apply,
    MoorePath.map_subtypeVal_codRestrict]

/-- The Moore path in `W₁` of a continuation configuration from `p` starts at `φ p`. -/
@[simp]
theorem source_regionContinuationPath (p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.regionContinuationPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p r
      w).source = φ.mapsToRestrict hφ ⟨p, p.property⟩ := by
  refine Subtype.ext ?_
  rw [regionContinuationPath, MoorePath.codRestrictFamily_apply, MoorePath.coe_source_codRestrict,
    source_morseContinuationPath, ContinuousMap.coe_mapsToRestrict_apply]

/-- The Moore path in `W₁` of a continuation configuration to `r` ends at `r`. -/
@[simp]
theorem target_regionContinuationPath (p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.regionContinuationPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p r
      w).target = ⟨r, r.property⟩ := by
  refine Subtype.ext ?_
  rw [regionContinuationPath, MoorePath.codRestrictFamily_apply, MoorePath.coe_target_codRestrict,
    target_morseContinuationPath]

/-- **The Moore paths in `W₁` concatenate when a configuration breaks at the source.** -/
theorem regionContinuationPath_morseContinuationSpaceSourceComp
    (x y : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁)
    (a : hX₀.morseBrokenTrajectorySpace c₀ x y)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ y r) :
    hX₀.regionContinuationPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ x r
        (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y r (a, w)) =
      ((hX₀.regionLevelPath hf₀ hdense₀ hW₀ x y a).map (φ.mapsToRestrict hφ)).trans
        (hX₀.regionContinuationPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ y r w)
        (by rw [MoorePath.target_map, target_regionLevelPath, source_regionContinuationPath]) := by
  refine MoorePath.map_subtypeVal_injective ?_
  rw [MoorePath.map_trans]
  simp only [map_subtypeVal_regionContinuationPath, MoorePath.map_map,
    ContinuousMap.subtypeVal_comp_mapsToRestrict]
  simp only [← MoorePath.map_map, map_subtypeVal_regionLevelPath]
  exact hX₀.morseContinuationPath_morseContinuationSpaceSourceComp φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
    hdense₀ hdense₁ x y r a w

/-- **The Moore paths in `W₁` concatenate when a configuration breaks at the target.** -/
theorem regionContinuationPath_morseContinuationSpaceTargetComp
    (p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (y z : criticalPointsIn 𝓘(ℝ, E') f₁ W₁)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p y)
    (b : hX₁.morseBrokenTrajectorySpace c₁ y z) :
    hX₀.regionContinuationPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p z
        (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p y z (w, b)) =
      (hX₀.regionContinuationPath φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p y
          w).trans (hX₁.regionLevelPath hf₁ hdense₁ hW₁ y z b)
        (by rw [target_regionContinuationPath, source_regionLevelPath]) := by
  refine MoorePath.map_subtypeVal_injective ?_
  rw [MoorePath.map_trans]
  simp only [map_subtypeVal_regionContinuationPath, map_subtypeVal_regionLevelPath]
  exact hX₀.morseContinuationPath_morseContinuationSpaceTargetComp φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
    hdense₀ hdense₁ p y z w b

end IsAdaptedPseudoGradient

end Continuation

end TauCeti
