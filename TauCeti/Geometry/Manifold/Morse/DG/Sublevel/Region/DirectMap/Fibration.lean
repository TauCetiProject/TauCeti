/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.CellHomotopy
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing.HomotopyPullback
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Fibration
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Track
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Contractible

/-!
# Continuation maps between saturated regions and maps of homotopy pullbacks

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'` with Morse–Smale
adapted pseudo-gradients, `W₀` and `W₁` regions saturated for their sublevels, and `θ₀ : W₀ → Y` and
`θ : W₁ → Y` maps sending the critical points in the regions to one point `y₀`. Let `φ : M → M'`
send `W₀` into `W₁`, and let `H` be a homotopy from `θ₀` to `θ ∘ φ` on `W₀`. A continuation chain
system `T` along `φ` gives a continuation cocycle between the Barraud–Cornea cocycles of the two
regions (`TauCeti.IsAdaptedPseudoGradient.regionTrackCocycle`), and so a map between their DG Morse
complexes with coefficients in every DG local system on `(Y, y₀)`.

For the DG local system `C_*(F')` of a map `p : Z → Y`, the fibration comparison
(`TauCeti.IsAdaptedPseudoGradient.dgMorseRegionFibrationHomologyMap`) maps the DG Morse homology of
`W₀` to the homology of the homotopy pullback `W₀ ×_Y Z'`, and likewise for `W₁`. This file proves
that the continuation map corresponds to the map of homotopy pullbacks

`W₀ ×_Y Z' → W₁ ×_Y Z'`,  `(w, (z, γ)) ↦ (φ w, (z, γ ⋆ H_w))`

(`TauCeti.MooreOverMap.pullbackMap` for `TauCeti.MooreOverMap.ofHomotopy`), where `H_w` is the
track of `H` at `w`: the square

```text
HM(W₀; C_*(F'))  ⟶  HM(W₁; C_*(F'))
       ↓                   ↓
 H(W₀ ×_Y Z')    ⟶    H(W₁ ×_Y Z')
```

commutes (`homologyMap_continuationHom_dgMorseRegionFibrationHomologyMap`). The only condition on
the chains is at the critical points `x` of index `0` in `W₀`: the chain of the Latour cell of `x`
has the same augmentation as the chains of `T` leaving `x`, followed by the chains of the Latour
cells in `W₁`. It holds for chains of fundamental classes when `1` is the only unit of the
coefficients. The comparisons need not be isomorphisms.

More generally, the square commutes for every map `f` over `Y` up to Moore paths, with the map of
homotopy pullbacks of `f` at the bottom, and every continuation cocycle between the regions which is
a homotopy lift of the push-forward along `f` of the evaluated chains of the Latour cells
(`homologyMap_continuationHom_dgMorseRegionFibrationHomologyMap_of_isHomotopyLift`).

## The proof

The comparison of `W₀` pairs the coefficients with the chains of the Latour cells of `f₀`. Followed
by the map of homotopy pullbacks, it pairs them with the images of these chains in the pulled-back
path fibration of `W₁`; the continuation map followed by the comparison of `W₁` pairs them with the
combinations of the chains of the Latour cells of `f₁` with the continuation cocycle. The two
families of chains solve the same cocycle equation, and it is enough to show that they are homotopic
solutions (`exists_homotopy_pathMap_evaluatedChain_regionCellEvaluation`), by the naturality
`IsHomotopyLift.homologyMap_continuationHom_comp_coefficientPairingCochainMap` in the
namespace `TauCeti.RowFiniteContinuationCocycle`.

Both come from cell chain systems on the same cells. Let `V x` be the space of broken
half-trajectories of `f₀` leaving `x`, followed by a Moore path of `W₁` starting at the image of
their end. It contains the Latour cell of `x`, with constant paths, as a deformation retract, so it
is contractible. The Latour cell of `f₀` and the configurations made of a continuation trajectory
from `x` to `r` and of a half-trajectory of `f₁` leaving `r` map to `V x`, compatibly with breaking.
So the method of acyclic models (`TauCeti.CellChainSystem.exists_homotopy_evaluatedChain`) gives the
homotopy.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_homotopy_pathMap_evaluatedChain_regionCellEvaluation`: the homotopy between the images of
  the Latour cells of `W₀` and the combinations of the Latour cells of `W₁`.
* `homologyMap_continuationHom_comp_dgMorseRegionFibrationHom_of_isHomotopyLift`,
  `homologyMap_continuationHom_dgMorseRegionFibrationHomologyMap_of_isHomotopyLift`: the squares
  for a homotopy lift of the push-forward along a map over `Y`.
* `homologyMap_continuationHom_comp_dgMorseRegionFibrationHom`: the square on the homology of the
  complexes.
* `homologyMap_continuationHom_dgMorseRegionFibrationHomologyMap`: the square, with values in the
  homology of the homotopy pullbacks.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6, Chapter 7
  (Theorem 7.2.1) and Chapter 9.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

section Source

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {M' : Type*} [TopologicalSpace M']
  {f₀ : M → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) {c₀ : ι → ℝ} {W₀ : Set M} {W₁ : Set M'}
  (hW₀ : IsSublevelSaturated f₀ W₀) (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (φ : C(M, M')) (hφ : MapsTo φ W₀ W₁)

/-! ### Half-trajectories of the source followed by a path in the target -/

/-- The end of a broken half-trajectory leaving a critical point in `W₀`, mapped by `φ` into
`W₁`. -/
private def regionEnd (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) : C(hX₀.morseLatourCell c₀ x, W₁) where
  toFun v := φ.mapsToRestrict hφ (hX₀.regionLatourPath hf₀ hdense₀ hW₀ hc₀ h₀ x v).target
  continuous_toFun := (map_continuous _).comp (MoorePath.continuous_target.comp (map_continuous _))

/-- The mapped end of a half-trajectory `v`, as a point of `M'`. -/
private theorem coe_regionEnd_apply (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (v : hX₀.morseLatourCell c₀ x) :
    (hX₀.regionEnd hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x v : M') = φ v.val.1 := by
  rw [regionEnd, ContinuousMap.coe_mk, ContinuousMap.coe_mapsToRestrict_apply,
    coe_target_regionLatourPath]

/-- A broken trajectory put in front of a half-trajectory does not change its end. -/
private theorem regionEnd_morseLatourCellComp (x y : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (u : hX₀.morseBrokenTrajectorySpace c₀ x y) (v : hX₀.morseLatourCell c₀ y) :
    hX₀.regionEnd hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x (hX₀.morseLatourCellComp hc₀ x y (u, v)) =
      hX₀.regionEnd hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ y v :=
  Subtype.ext <| by rw [coe_regionEnd_apply, coe_regionEnd_apply, coe_morseLatourCellComp_apply]

/-- **The cell of a critical point `x` in `W₀` extended by paths in `W₁`**: a broken half-trajectory
of `X₀` leaving `x`, with a Moore path of `W₁` starting at the image of its end under `φ`. -/
private abbrev RegionPathCell (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) : Type _ :=
  MooreReplacement (hX₀.regionEnd hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x)

private theorem source_path_regionPathCell (x y : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (z : hX₀.morseBrokenTrajectorySpace c₀ x y ×
      hX₀.RegionPathCell hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ y) :
    z.2.path.source = hX₀.regionEnd hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x
      (hX₀.morseLatourCellComp hc₀ x y (z.1, z.2.point)) := by
  rw [MooreReplacement.source_path, regionEnd_morseLatourCellComp]

/-- The composition maps of the extended cells, which put a broken trajectory in front of the
half-trajectory. -/
private def regionPathCellComp (x y : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) :
    C(hX₀.morseBrokenTrajectorySpace c₀ x y × hX₀.RegionPathCell hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ y,
      hX₀.RegionPathCell hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x) where
  toFun z := .mk (hX₀.morseLatourCellComp hc₀ x y (z.1, z.2.point)) z.2.path
    (hX₀.source_path_regionPathCell hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x y z)
  continuous_toFun := MooreReplacement.continuous_mk
    ((map_continuous _).comp (continuous_fst.prodMk
      (MooreReplacement.continuous_point.comp continuous_snd)))
    (MooreReplacement.continuous_path.comp continuous_snd) _

/-- The composition maps of the extended cells are associative. -/
private theorem regionPathCellComp_assoc (x y z : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (a : hX₀.morseBrokenTrajectorySpace c₀ x y) (b : hX₀.morseBrokenTrajectorySpace c₀ y z)
    (d : hX₀.RegionPathCell hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ z) :
    hX₀.regionPathCellComp hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x z
        (hX₀.morseBrokenTrajectorySpaceComp hc₀ x y z (a, b), d) =
      hX₀.regionPathCellComp hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x y
        (a, hX₀.regionPathCellComp hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ y z (b, d)) :=
  MooreReplacement.ext (by simp [regionPathCellComp, morseLatourCellComp_assoc])
    (by simp [regionPathCellComp])

/-- Extending half-trajectories by constant paths is compatible with the composition maps. -/
private theorem incl_morseLatourCellComp (x y : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (u : hX₀.morseBrokenTrajectorySpace c₀ x y) (v : hX₀.morseLatourCell c₀ y) :
    MooreReplacement.incl (hX₀.regionEnd hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x)
        (hX₀.morseLatourCellComp hc₀ x y (u, v)) =
      hX₀.regionPathCellComp hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x y (u, MooreReplacement.incl _ v) :=
  MooreReplacement.ext (by simp [regionPathCellComp])
    (by simp [regionPathCellComp, regionEnd_morseLatourCellComp])

/-! ### Evaluation of the extended cells -/

variable {Y : Type*} [TopologicalSpace Y] {θ₀ : C(W₀, Y)} {θ : C(W₁, Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀, θ₀ ⟨x, x.property⟩ = y₀)
  (H : θ₀.Homotopy (θ.comp (φ.mapsToRestrict hφ)))

private theorem mapsToRestrict_target_regionLatourPath_point
    (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (z : hX₀.RegionPathCell hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x) :
    φ.mapsToRestrict hφ (hX₀.regionLatourPath hf₀ hdense₀ hW₀ hc₀ h₀ x z.point).target =
      z.path.source :=
  z.source_path.symm

include hθ₀ in
private theorem source_mapTrack_regionLatourPath (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (z : hX₀.RegionPathCell hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x) :
    ((hX₀.regionLatourPath hf₀ hdense₀ hW₀ hc₀ h₀ x z.point).mapTrack H z.path
      (hX₀.mapsToRestrict_target_regionLatourPath_point hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x z)).source =
        y₀ := by
  rw [MoorePath.source_mapTrack, source_regionLatourPath, hθ₀]

private theorem target_mapTrack_regionLatourPath (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (z : hX₀.RegionPathCell hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x) :
    (MoorePathFrom.toMoorePath (b := y₀)
      ⟨_, hX₀.source_mapTrack_regionLatourPath hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ hθ₀ H x z⟩).target =
        θ z.path.target := by
  rw [MoorePathFrom.toMoorePath_mk, MoorePath.target_mapTrack]

/-- **The evaluation of the extended cells into the pulled-back path fibration of `W₁`**: a
half-trajectory of `X₀` followed by a path `δ` in `W₁` goes to the end of `δ`, with the first mapped
by `θ₀`, followed by the track of `H` and by `δ` mapped by `θ`. -/
private def regionPathCellEvaluation (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) :
    C(hX₀.RegionPathCell hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x, MoorePathPullback θ y₀) where
  toFun z := ⟨(z.path.target,
    ⟨_, hX₀.source_mapTrack_regionLatourPath hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ hθ₀ H x z⟩),
    hX₀.target_mapTrack_regionLatourPath hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ hθ₀ H x z⟩
  continuous_toFun := ((MoorePath.continuous_target.comp MooreReplacement.continuous_path).prodMk
    ((Continuous.moorePath_mapTrack (l := fun _ ↦ ()) (φ := fun _ ↦ φ.mapsToRestrict hφ)
      (H := fun _ ↦ H) (H.continuous.comp continuous_snd) continuous_const
      ((map_continuous _).comp MooreReplacement.continuous_point) MooreReplacement.continuous_path
      _).subtype_mk _)).subtype_mk _

private theorem point_regionPathCellEvaluation (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (z : hX₀.RegionPathCell hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x) :
    (hX₀.regionPathCellEvaluation hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ hθ₀ H x z).point = z.path.target :=
  MoorePathPullback.point_mk _ _ _

private theorem path_regionPathCellEvaluation (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (z : hX₀.RegionPathCell hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x) :
    (hX₀.regionPathCellEvaluation hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ hθ₀ H x z).path =
      (hX₀.regionLatourPath hf₀ hdense₀ hW₀ hc₀ h₀ x z.point).mapTrack H z.path
        (hX₀.mapsToRestrict_target_regionLatourPath_point hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x z) :=
  (MoorePathPullback.path_mk _ _ _).trans (MoorePathFrom.toMoorePath_mk _ _)

/-- The evaluation of the extended cells is equivariant along their composition maps. -/
private theorem regionPathCellEvaluation_comp (x y : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (u : hX₀.morseBrokenTrajectorySpace c₀ x y)
    (z : hX₀.RegionPathCell hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ y) :
    hX₀.regionPathCellEvaluation hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ hθ₀ H x
        (hX₀.regionPathCellComp hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x y (u, z)) =
      mooreLoopEvaluation (hX₀.source_regionLevelPath hf₀ hdense₀ hW₀)
          (hX₀.target_regionLevelPath hf₀ hdense₀ hW₀) hθ₀ x y u •
        hX₀.regionPathCellEvaluation hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ hθ₀ H y z := by
  refine MoorePathPullback.ext ?_ ?_
  · rw [MoorePathPullback.smul_eq_leftAct, MoorePathPullback.point_leftAct,
      point_regionPathCellEvaluation, point_regionPathCellEvaluation, regionPathCellComp,
      ContinuousMap.coe_mk, MooreReplacement.path_mk]
  · simp only [path_regionPathCellEvaluation, regionPathCellComp, ContinuousMap.coe_mk,
      MooreReplacement.path_mk, MooreReplacement.point_mk, regionLatourPath_morseLatourCellComp,
      MoorePathPullback.smul_eq_leftAct, MoorePathPullback.path_leftAct,
      toMoorePath_mooreLoopEvaluation]
    exact MoorePath.mapTrack_trans_left H _ _ _ _ _

/-- On a half-trajectory extended by a constant path, the evaluation is that of the Latour cell of
`X₀` followed by the map of pulled-back path fibrations along `H`. -/
private theorem regionPathCellEvaluation_incl (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (v : hX₀.morseLatourCell c₀ x) :
    hX₀.regionPathCellEvaluation hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ hθ₀ H x
        (MooreReplacement.incl _ v) =
      (MooreOverMap.ofHomotopy _ H).pathMap y₀
        (hX₀.regionCellEvaluation hf₀ hdense₀ hW₀ hc₀ h₀ hθ₀ x v) := by
  refine MoorePathPullback.ext ?_ ?_
  · rw [point_regionPathCellEvaluation, MooreReplacement.path_incl, MoorePath.target_refl,
      MooreOverMap.point_pathMap, MooreOverMap.toMap_ofHomotopy, point_regionCellEvaluation,
      regionEnd, ContinuousMap.coe_mk]
  · simp only [path_regionPathCellEvaluation, MooreOverMap.path_pathMap,
      MooreOverMap.path_ofHomotopy, path_regionCellEvaluation, point_regionCellEvaluation,
      MooreReplacement.point_incl, MooreReplacement.path_incl, MoorePath.mapTrack_def,
      MoorePath.map_refl, MoorePath.trans_refl]

end Source

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  {W₀ : Set M} {W₁ : Set M'} (hW₀ : IsSublevelSaturated f₀ W₀) (hW₁ : IsSublevelSaturated f₁ W₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  (φ : C(M, M')) (hφ : MapsTo φ W₀ W₁)

/-! ### Continuation configurations followed by half-trajectories of the target -/

/-- The two halves of a continuation configuration from `W₀` followed by a half-trajectory of `X₁`
meet the requirements of an extended cell. -/
private theorem source_regionNegLatourPath_trans (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r)
    (v : hX₁.morseLatourCell c₁ r) :
    ((hX₁.regionNegLatourPath hf₁ hdense₁ hW₁ hc₁ h₁ r
      ⟨w.val.2, hX₀.snd_val_fst_mem_of_mapsTo φ hX₁ hf₁ hW₀ hφ h₀ hf₀ hc₀ hdense₀ x.property
        w⟩).trans (hX₁.regionLatourPath hf₁ hdense₁ hW₁ hc₁ h₁ r v)
          (by rw [target_regionNegLatourPath, source_regionLatourPath])).source =
      hX₀.regionEnd hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x w.val.1 :=
  -- `regionEnd` is by definition the mapped end of the half-trajectory.
  (MoorePath.source_trans _ _ _).trans
    (hX₀.mapsToRestrict_target_regionLatourPath hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hφ
      x r w).symm

/-- **A continuation configuration from `x` to `r` followed by a half-trajectory of `X₁` leaving
`r`**, as a point of the extended cell of `x`: the first half of the configuration, with its second
half and the half-trajectory as path in `W₁`. -/
private def regionPathCellJoin (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) :
    C(hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r × hX₁.morseLatourCell c₁ r,
      hX₀.RegionPathCell hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x) where
  toFun z := .mk z.1.val.1 _ (hX₀.source_regionNegLatourPath_trans hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁
    hdense₀ hdense₁ φ hφ x r z.1 z.2)
  continuous_toFun := MooreReplacement.continuous_mk
    (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst))
    (((map_continuous _).comp ((continuous_snd.comp
      (continuous_subtypeVal.comp continuous_fst)).subtype_mk _)).moorePath_trans
        ((map_continuous _).comp continuous_snd) _) _

/-- A configuration broken at the source, followed by a half-trajectory of `X₁`. -/
private theorem regionPathCellJoin_sourceComp (x y : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) (a : hX₀.morseBrokenTrajectorySpace c₀ x y)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ y r) (v : hX₁.morseLatourCell c₁ r) :
    hX₀.regionPathCellJoin hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ φ hφ x r
        (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y r (a, w), v) =
      hX₀.regionPathCellComp hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x y (a,
        hX₀.regionPathCellJoin hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ φ hφ y r
          (w, v)) :=
  MooreReplacement.ext
    (by simp only [regionPathCellJoin, regionPathCellComp, ContinuousMap.coe_mk,
      MooreReplacement.point_mk, coe_morseContinuationSpaceSourceComp_apply])
    (by simp only [regionPathCellJoin, regionPathCellComp, ContinuousMap.coe_mk,
      MooreReplacement.path_mk, coe_morseContinuationSpaceSourceComp_apply])

/-- A configuration broken at the target, followed by a half-trajectory of `X₁`. -/
private theorem regionPathCellJoin_targetComp (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (r t : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r)
    (b : hX₁.morseBrokenTrajectorySpace c₁ r t) (v : hX₁.morseLatourCell c₁ t) :
    hX₀.regionPathCellJoin hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ φ hφ x t
        (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x r t (w, b), v) =
      hX₀.regionPathCellJoin hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ φ hφ x r
        (w, hX₁.morseLatourCellComp hc₁ r t (b, v)) := by
  refine MooreReplacement.ext
    (by simp only [regionPathCellJoin, ContinuousMap.coe_mk, MooreReplacement.point_mk,
      coe_morseContinuationSpaceTargetComp_apply]) ?_
  simp only [regionPathCellJoin, ContinuousMap.coe_mk, MooreReplacement.path_mk,
    coe_morseContinuationSpaceTargetComp_apply, regionLatourPath_morseLatourCellComp,
    hX₁.regionNegLatourPath_morseLatourCellComp hf₁ hdense₁ hW₁ hc₁ h₁ r t ⟨w.val.2,
      hX₀.snd_val_fst_mem_of_mapsTo φ hX₁ hf₁ hW₀ hφ h₀ hf₀ hc₀ hdense₀ x.property w⟩ b]
  exact MoorePath.trans_assoc _ _ _ _ _

/-- **The evaluation of a configuration followed by a half-trajectory of `X₁`** is the evaluation of
the half-trajectory, with the Moore loop of the configuration in front. -/
private theorem regionPathCellEvaluation_join {Y : Type*} [TopologicalSpace Y] {θ₀ : C(W₀, Y)}
    {θ : C(W₁, Y)} {y₀ : Y} (hθ₀ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀, θ₀ ⟨x, x.property⟩ = y₀)
    (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E') f₁ W₁, θ ⟨x, x.property⟩ = y₀)
    (H : θ₀.Homotopy (θ.comp (φ.mapsToRestrict hφ))) (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r)
    (v : hX₁.morseLatourCell c₁ r) :
    hX₀.regionPathCellEvaluation hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ hθ₀ H x
        (hX₀.regionPathCellJoin hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ φ hφ x r
          (w, v)) =
      hX₀.regionTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ φ hφ H x r
          w • hX₁.regionCellEvaluation hf₁ hdense₁ hW₁ hc₁ h₁ hθ r v := by
  refine MoorePathPullback.ext ?_ ?_
  · rw [MoorePathPullback.smul_eq_leftAct, MoorePathPullback.point_leftAct,
      point_regionPathCellEvaluation, point_regionCellEvaluation, regionPathCellJoin,
      ContinuousMap.coe_mk, MooreReplacement.path_mk, MoorePath.target_trans]
  · simp only [path_regionPathCellEvaluation, regionPathCellJoin, ContinuousMap.coe_mk,
      MooreReplacement.path_mk, MooreReplacement.point_mk, MoorePathPullback.smul_eq_leftAct,
      MoorePathPullback.path_leftAct, toMoorePath_regionTrackEvaluation, path_regionCellEvaluation]
    exact MoorePath.mapTrack_trans_right H _ _ _ _ _

/-! ### The homotopy between the chains of the Latour cells -/

section Chains

variable {Y : Type*} [TopologicalSpace Y] {θ₀ : C(W₀, Y)} {θ : C(W₁, Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀, θ₀ ⟨x, x.property⟩ = y₀)
  (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E') f₁ W₁, θ ⟨x, x.property⟩ = y₀)
  (H : θ₀.Homotopy (θ.comp (φ.mapsToRestrict hφ)))
  [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)]
  {R : Type*} [CommRing R]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (Γ₀ : CellChainSystem (hX₀.morseLatourCellComp hc₀) S₀)
  (Γ₁ : CellChainSystem (hX₁.morseLatourCellComp hc₁) S₁)

/-- **The images of the Latour cells of `W₀` are homotopic to the Latour cells of `W₁` combined by
the continuation cocycle.** If the chains of the Latour cells and of the continuation spaces satisfy
the degree-zero condition at the critical points of index `0` in `W₀`, the evaluated chains of the
Latour cells of `f₀`, mapped along `H` to the pulled-back path fibration of `W₁`, and the
combinations of the evaluated chains of the Latour cells of `f₁` with the continuation cocycle are
homotopic solutions of the cocycle equation. -/
theorem exists_homotopy_pathMap_evaluatedChain_regionCellEvaluation (K : Type*)
    (haug : ∀ x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁,
          NormalizedCubicalChain.augment _ R (T.chain x r 0) *
            NormalizedCubicalChain.augment _ R (Γ₁.chain r 0)) :
    ∃ k : criticalPointsIn 𝓘(ℝ, E) f₀ W₀ → cubicalChainModule (MoorePathPullback θ y₀) K R,
      (∀ x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀,
        k x ∈ cubicalChainModuleGrading (MoorePathPullback θ y₀) K R
          (-(manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - 1)) ∧
      ∀ x, cubicalChainModuleDifferential (MoorePathPullback θ y₀) K R (k x) +
          rowFiniteSignedMap (R := R)
            (A := normalizedCubicalChainAlgebra (MooreLoopSpace Y y₀) R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R) k
            ((hX₀.regionBarraudCorneaCocycle hf₀ hdense₀ hW₀ hc₀ hθ₀ S₀).toRowFinite.m x) =
        cubicalChainModuleLinearMap R ((MooreOverMap.ofHomotopy _ H).pathMap y₀)
            ((hX₀.regionCellChainSystem hf₀ hdense₀ hW₀ hc₀ Γ₀).evaluatedChain
              (hX₀.regionCellEvaluation hf₀ hdense₀ hW₀ hc₀ h₀ hθ₀) K x) -
          Finsupp.linearCombination (normalizedCubicalChainAlgebra (MooreLoopSpace Y y₀) R)
            ((hX₁.regionCellChainSystem hf₁ hdense₁ hW₁ hc₁ Γ₁).evaluatedChain
              (hX₁.regionCellEvaluation hf₁ hdense₁ hW₁ hc₁ h₁ hθ) K)
            ((hX₀.regionTrackCocycle hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ φ hφ H
              T).toRowFinite.ν x) := by
  have (x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) :
      ContractibleSpace (hX₀.RegionPathCell hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ x) :=
    have := h₀.contractibleSpace_morseLatourCell hf₀ hc₀ (hdense₀ x)
    (MooreReplacement.homotopyEquiv _).symm.contractibleSpace
  -- Two cell chain systems on the extended cells: the Latour cells of `f₀`, extended by constant
  -- paths, and the continuation spaces followed by the Latour cells of `f₁`.
  let T' := hX₀.regionContinuationChainSystem φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁
    T
  have hq := mooreLoopEvaluation_mul (hX₀.source_regionLevelPath hf₀ hdense₀ hW₀)
    (hX₀.target_regionLevelPath hf₀ hdense₀ hW₀) hθ₀
    (hX₀.regionLevelPath_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hW₀ hc₀)
  obtain ⟨k, hk, h⟩ := CellChainSystem.exists_homotopy_evaluatedChain (K := K)
    (fun _ ↦ Int.natCast_nonneg _) (hX₀.regionPathCellComp_assoc hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ)
    ((hX₀.regionCellChainSystem hf₀ hdense₀ hW₀ hc₀ Γ₀).map _
      (hX₀.incl_morseLatourCellComp hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ))
    (T'.compCell _ (hX₁.regionCellChainSystem hf₁ hdense₁ hW₁ hc₁ Γ₁)
      (hX₀.regionPathCellJoin_sourceComp hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ φ hφ)
      (hX₀.regionPathCellJoin_targetComp hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ φ hφ))
    (fun x hx ↦ ((CellChainSystem.augment_map_chain _ _ _ x).trans <| by
      simpa only [T', regionCellChainSystem_chain, regionContinuationChainSystem_chain] using
        haug x (by exact_mod_cast hx)).trans
          (ContinuationChainSystem.augment_compCell_chain _ _ _ _ _ x).symm)
    hq (hX₀.regionPathCellEvaluation_comp hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ hθ₀ H)
  refine ⟨k, hk, fun x ↦ (h x).trans (congrArg₂ (· - ·) ?_ ?_)⟩
  · rw [CellChainSystem.evaluatedChain_map,
      CellChainSystem.cubicalChainModuleLinearMap_evaluatedChain]
    congr 1
    funext x
    exact ContinuousMap.ext (hX₀.regionPathCellEvaluation_incl hW₀ h₀ hf₀ hc₀ hdense₀ φ hφ hθ₀ H x)
  · refine (T'.evaluatedChain_compCell _ _ _ _ hq (mooreLoopEvaluation_mul _ _ hθ
        (hX₁.regionLevelPath_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hW₁ hc₁))
      (hX₀.regionTrackEvaluation_morseContinuationSpaceSourceComp hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθ φ hφ H)
      (hX₀.regionTrackEvaluation_morseContinuationSpaceTargetComp hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθ φ hφ H)
      (hX₀.regionPathCellEvaluation_join hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ φ hφ hθ₀
        hθ H) x).trans (congrArg _ (Finsupp.ext fun r ↦ ?_))
    rw [ContinuationCocycle.toRowFinite_ν, ContinuationCocycle.toRowFinite_ν, regionTrackCocycle_ν,
      ContinuationChainSystem.continuationCocycle_ν, regionContinuationChainSystem_chain]

end Chains

/-! ### The continuation map and the map of homotopy pullbacks -/

section Homology

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  {W₀ : Set M} {W₁ : Set M'} (hW₀ : IsSublevelSaturated f₀ W₀) (hW₁ : IsSublevelSaturated f₁ W₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  (φ : C(M, M')) (hφ : MapsTo φ W₀ W₁)
  {Y : Type u} [TopologicalSpace Y] {θ₀ : C(W₀, Y)} {θ : C(W₁, Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀, θ₀ ⟨x, x.property⟩ = y₀)
  (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E') f₁ W₁, θ ⟨x, x.property⟩ = y₀)
  (H : θ₀.Homotopy (θ.comp (φ.mapsToRestrict hφ)))
  [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)]
  {R : Type u} [CommRing R]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (Γ₀ : CellChainSystem (hX₀.morseLatourCellComp hc₀) S₀)
  (Γ₁ : CellChainSystem (hX₁.morseLatourCellComp hc₁) S₁)
  (haug : ∀ x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
    NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
      ∑ r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁,
        NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
  {Z : Type u} [TopologicalSpace Z] (p : C(Z, Y))

/-- **Homotopy lifts between saturated regions induce maps of homotopy pullbacks**, on the homology
of the reindexed chain complexes. Let `f` be a map over `Y` from `θ₀` to `θ` up to Moore paths, and
`ν` a continuation cocycle between the Barraud–Cornea cocycles of the regions which is a homotopy
lift of the push-forward along `f` of the evaluated chains of the Latour cells of `W₀` to those of
`W₁`. Then the continuation map of `ν` followed by the fibration comparison of `W₁`, and the
fibration comparison of `W₀` followed by the push-forward along the map of homotopy pullbacks of
`f`, induce the same map in homology. -/
theorem homologyMap_continuationHom_comp_dgMorseRegionFibrationHom_of_isHomotopyLift
    {f : MooreOverMap θ₀ θ}
    {ν : ContinuationCocycle (hX₀.regionBarraudCorneaCocycle hf₀ hdense₀ hW₀ hc₀ hθ₀ S₀)
      (hX₁.regionBarraudCorneaCocycle hf₁ hdense₁ hW₁ hc₁ hθ S₁)}
    (hν : ν.toRowFinite.IsHomotopyLift (cubicalChainModuleGrading (MoorePathPullback θ y₀) Unit R)
      (cubicalChainModuleDifferential (MoorePathPullback θ y₀) Unit R)
      (cubicalChainModuleLinearMap R (f.pathMap y₀) ∘
        (hX₀.regionCellChainSystem hf₀ hdense₀ hW₀ hc₀ Γ₀).evaluatedChain
          (hX₀.regionCellEvaluation hf₀ hdense₀ hW₀ hc₀ h₀ hθ₀) Unit)
      ((hX₁.regionCellChainSystem hf₁ hdense₁ hW₁ hc₁ Γ₁).evaluatedChain
        (hX₁.regionCellEvaluation hf₁ hdense₁ hW₁ hc₁ h₁ hθ) Unit)) (i : ℤ) :
    homologyMap (ν.continuationHom (fibrationLocalSystem R p y₀).isDGRightModule ≫
        hX₁.dgMorseRegionFibrationHom hf₁ hdense₁ hW₁ hc₁ h₁ hθ Γ₁ p) i =
      homologyMap (hX₀.dgMorseRegionFibrationHom hf₀ hdense₀ hW₀ hc₀ h₀ hθ₀ Γ₀ p ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom (f.pullbackMap p)))
          ComplexShape.embeddingDownNat) i := by
  have key := hν.homologyMap_continuationHom_comp_coefficientPairingCochainMap
    ((hX₀.regionCellChainSystem hf₀ hdense₀ hW₀ hc₀ Γ₀).evaluatedChain_mem)
    (hX₀.linearCombination_evaluatedChain_regionCellEvaluation hf₀ hdense₀ hW₀ hc₀ h₀ hθ₀ Unit Γ₀)
    ((hX₁.regionCellChainSystem hf₁ hdense₁ hW₁ hc₁ Γ₁).evaluatedChain_mem)
    (hX₁.linearCombination_evaluatedChain_regionCellEvaluation hf₁ hdense₁ hW₁ hc₁ h₁ hθ Unit Γ₁)
    p i
  rw [dgMorseRegionFibrationHom_def, dgMorseRegionFibrationHom_def]
  -- The DG Morse complexes are twisted complexes only up to unfolding `dgMorseRegionComplex`, so
  -- the squares are pasted as terms.
  exact (congrArg (homologyMap · i)
      (ContinuationCocycle.continuationHom_twistedCochainComplexIsoToRowFinite_hom_assoc
        _ _ _)).trans <|
    (homologyMap_comp _ _ _).trans <| (whisker_eq _ key).trans <|
      (homologyMap_comp _ _ _).symm.trans <| congrArg (homologyMap · i) (Category.assoc _ _ _).symm

/-- **Homotopy lifts between saturated regions induce maps of homotopy pullbacks**: under the
fibration comparisons, the map which a continuation cocycle `ν` induces from the DG Morse homology
of `W₀` in degree `-n` to that of `W₁`, with coefficients in the DG local system of `p : Z → Y`,
corresponds to the map `H_n(W₀ ×_Y Z') → H_n(W₁ ×_Y Z')` of homotopy pullbacks of a map `f` over
`Y`, if `ν` is a homotopy lift of the push-forward along `f` of the evaluated chains of the Latour
cells of `W₀` to those of `W₁`. -/
@[reassoc]
theorem homologyMap_continuationHom_dgMorseRegionFibrationHomologyMap_of_isHomotopyLift
    {f : MooreOverMap θ₀ θ}
    {ν : ContinuationCocycle (hX₀.regionBarraudCorneaCocycle hf₀ hdense₀ hW₀ hc₀ hθ₀ S₀)
      (hX₁.regionBarraudCorneaCocycle hf₁ hdense₁ hW₁ hc₁ hθ S₁)}
    (hν : ν.toRowFinite.IsHomotopyLift (cubicalChainModuleGrading (MoorePathPullback θ y₀) Unit R)
      (cubicalChainModuleDifferential (MoorePathPullback θ y₀) Unit R)
      (cubicalChainModuleLinearMap R (f.pathMap y₀) ∘
        (hX₀.regionCellChainSystem hf₀ hdense₀ hW₀ hc₀ Γ₀).evaluatedChain
          (hX₀.regionCellEvaluation hf₀ hdense₀ hW₀ hc₀ h₀ hθ₀) Unit)
      ((hX₁.regionCellChainSystem hf₁ hdense₁ hW₁ hc₁ Γ₁).evaluatedChain
        (hX₁.regionCellEvaluation hf₁ hdense₁ hW₁ hc₁ h₁ hθ) Unit)) (n : ℕ) :
    homologyMap (ν.continuationHom (fibrationLocalSystem R p y₀).isDGRightModule) (-n) ≫
        hX₁.dgMorseRegionFibrationHomologyMap hf₁ hdense₁ hW₁ hc₁ h₁ hθ Γ₁ p n =
      hX₀.dgMorseRegionFibrationHomologyMap hf₀ hdense₀ hW₀ hc₀ h₀ hθ₀ Γ₀ p n ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom (f.pullbackMap p))) n := by
  have hnat := (homologyMap_comp _ _ _).symm.trans <|
    (hX₀.homologyMap_continuationHom_comp_dgMorseRegionFibrationHom_of_isHomotopyLift hX₁ hf₁ hW₀
      hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ Γ₀ Γ₁ p hν (-n)).trans (homologyMap_comp _ _ _)
  rw [dgMorseRegionFibrationHomologyMap_def, dgMorseRegionFibrationHomologyMap_def, Category.assoc,
    ← extendHomologyIso_hom_naturality]
  -- The source of the continuation map is the DG Morse complex only up to unfolding, so the squares
  -- are pasted as terms.
  exact (Category.assoc _ _ _).symm.trans <| (eq_whisker hnat _).trans (Category.assoc _ _ _)

include haug

/-- **The continuation map between saturated regions and the map of homotopy pullbacks**, on the
homology of the reindexed chain complexes: the continuation map followed by the fibration comparison
of `W₁`, and the fibration comparison of `W₀` followed by the push-forward along the map
`(w, (z, γ)) ↦ (φ w, (z, γ ⋆ H_w))` of homotopy pullbacks, induce the same map in homology. The
hypothesis `haug` is the condition on augmentations at the critical points of index `0`. -/
theorem homologyMap_continuationHom_comp_dgMorseRegionFibrationHom (i : ℤ) :
    homologyMap ((hX₀.regionTrackCocycle hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ φ
          hφ H T).continuationHom (fibrationLocalSystem R p y₀).isDGRightModule ≫
        hX₁.dgMorseRegionFibrationHom hf₁ hdense₁ hW₁ hc₁ h₁ hθ Γ₁ p) i =
      homologyMap (hX₀.dgMorseRegionFibrationHom hf₀ hdense₀ hW₀ hc₀ h₀ hθ₀ Γ₀ p ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom
          ((MooreOverMap.ofHomotopy _ H).pullbackMap p))) ComplexShape.embeddingDownNat) i :=
  hX₀.homologyMap_continuationHom_comp_dgMorseRegionFibrationHom_of_isHomotopyLift hX₁ hf₁ hW₀ hW₁
    h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ Γ₀ Γ₁ p
    (RowFiniteContinuationCocycle.isHomotopyLift_iff.2 <|
      hX₀.exists_homotopy_pathMap_evaluatedChain_regionCellEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀
        hc₁ hdense₀ hdense₁ φ hφ hθ₀ hθ H T Γ₀ Γ₁ Unit haug) i

/-- **The continuation map between saturated regions and the map of homotopy pullbacks**: under the
fibration comparisons, the map which the continuation cocycle of `φ` and `H` induces from the DG
Morse homology of `W₀` in degree `-n` to that of `W₁`, with coefficients in the DG local system of
`p : Z → Y`, corresponds to the map `H_n(W₀ ×_Y Z') → H_n(W₁ ×_Y Z')` which appends the tracks of
`H`, the map of homotopy pullbacks of `TauCeti.MooreOverMap.ofHomotopy`. The hypothesis `haug` is
the condition on augmentations at the critical points of index `0`. -/
@[reassoc]
theorem homologyMap_continuationHom_dgMorseRegionFibrationHomologyMap (n : ℕ) :
    homologyMap ((hX₀.regionTrackCocycle hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ φ
          hφ H T).continuationHom (fibrationLocalSystem R p y₀).isDGRightModule) (-n) ≫
        hX₁.dgMorseRegionFibrationHomologyMap hf₁ hdense₁ hW₁ hc₁ h₁ hθ Γ₁ p n =
      hX₀.dgMorseRegionFibrationHomologyMap hf₀ hdense₀ hW₀ hc₀ h₀ hθ₀ Γ₀ p n ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom
          ((MooreOverMap.ofHomotopy _ H).pullbackMap p))) n :=
  hX₀.homologyMap_continuationHom_dgMorseRegionFibrationHomologyMap_of_isHomotopyLift hX₁ hf₁ hW₀
    hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ Γ₀ Γ₁ p
    (RowFiniteContinuationCocycle.isHomotopyLift_iff.2 <|
      hX₀.exists_homotopy_pathMap_evaluatedChain_regionCellEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀
        hc₁ hdense₀ hdense₁ φ hφ hθ₀ hθ H T Γ₀ Γ₁ Unit haug) n

end Homology

end IsAdaptedPseudoGradient

end TauCeti
