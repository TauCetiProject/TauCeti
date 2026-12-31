/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Cell.Evaluation
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region
public import TauCeti.Topology.PathSpace.Moore.Pullback

/-!
# The evaluation of the Latour cells of a saturated region

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient, let `W` be a region of `M` saturated for the sublevels of `f`
(`TauCeti.IsSublevelSaturated`), and let `θ : W → Y` be a map sending the critical points in `W` to
one point `y₀`. It need not extend to `M`. A broken half-trajectory leaving a critical point in `W`
stays in `W`, so it runs along a Moore path of `W`
(`TauCeti.IsAdaptedPseudoGradient.regionLatourPath`), which `θ` carries to a Moore path of `Y` from
`y₀`. Remembering the end point in `W`, this evaluates the Latour cells of the critical points in
`W`, their compactified unstable manifolds, into the pulled-back path fibration

`θ^*P_{y₀} Y = {(w, δ) | w ∈ W, δ a Moore path from y₀ to θ w}`

(`TauCeti.IsAdaptedPseudoGradient.regionCellEvaluation`). The evaluation is equivariant along the
composition maps of the Latour cells, for the action of the Moore loops at `y₀` by concatenation in
front. A cell chain system on the Latour cells of `f` restricts to the critical points in `W`
(`TauCeti.IsAdaptedPseudoGradient.regionCellChainSystem`), and the push-forwards of its chains
to `θ^*P_{y₀} Y` solve the cocycle equation of the Barraud–Cornea cocycle of the region
(`TauCeti.IsAdaptedPseudoGradient.linearCombination_evaluatedChain_regionCellEvaluation`). They are
the chain-level input of the comparison of the DG Morse complex of `W` with the chains on homotopy
pullbacks over `W`, following the proof of the fibration theorem of Barraud, Damian, Humilière and
Oancea over a closed manifold.

The end point in `W` cannot be dropped: over a closed manifold `θ` is taken to be a weak homotopy
equivalence, and the chains can be compared with those on the paths of `Y` alone, but for a region
`θ` is an arbitrary map.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `regionCellChainSystem`: the cell chain system of the region.
* `regionCellEvaluation`: the evaluation of the Latour cell of a critical point in `W` into the
  pulled-back path fibration.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `coe_point_regionCellEvaluation`: the evaluation of a point `(y, w)` of a Latour cell lies over
  `y`.
* `toMoorePathFrom_regionCellEvaluation`: when `θ` extends to `M`, the evaluation without its end
  point is the evaluation `morseCellEvaluation` of the Latour cells of `M`.
* `regionCellEvaluation_morseLatourCellComp`: the evaluation is equivariant along the composition
  maps of the Latour cells.
* `linearCombination_evaluatedChain_regionCellEvaluation`: the evaluated chains solve the cocycle
  equation of the Barraud–Cornea cocycle of the region.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, §2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {W : Set M} (hW : IsSublevelSaturated f W)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

/-! ### The cell chain system of a saturated region -/

section ChainSystem

variable {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidablePred (· ∈ W)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}

/-- **The cell chain system of a saturated region**: the restriction of a cell chain system on the
Latour cells of `f` to the critical points in `W`, which broken trajectories never leave. -/
def regionCellChainSystem (Γ : CellChainSystem (hX.morseLatourCellComp hc) S) :
    CellChainSystem (P := criticalPointsIn 𝓘(ℝ, E) f W) (U := fun x ↦ hX.morseLatourCell c x)
      (fun x y ↦ hX.morseLatourCellComp hc x y) (hX.regionChainSystem hf hdense hW hc S) :=
  Γ.restrict (criticalPointsIn 𝓘(ℝ, E) f W)
    (hX.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem hf hdense hW)

/-- The chains of the cell chain system of a saturated region are those of the given system. -/
@[simp]
theorem regionCellChainSystem_chain (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)
    (x : criticalPointsIn 𝓘(ℝ, E) f W) :
    (hX.regionCellChainSystem hf hdense hW hc Γ).chain x = Γ.chain x :=
  Γ.restrict_chain _ _ x

end ChainSystem

/-! ### The evaluation of the Latour cells -/

variable [Countable ι] (h : hX.IsMorseSmale) {Y : Type*} [TopologicalSpace Y] {θ : C(W, Y)}
  {y₀ : Y} (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀)

include hθ in
private theorem source_map_regionLatourPath (x : criticalPointsIn 𝓘(ℝ, E) f W)
    (v : hX.morseLatourCell c x) :
    ((hX.regionLatourPath hf hdense hW hc h x v).map θ).source = y₀ := by
  rw [MoorePath.source_map, source_regionLatourPath, hθ]

private theorem target_toMoorePath_map_regionLatourPath (x : criticalPointsIn 𝓘(ℝ, E) f W)
    (v : hX.morseLatourCell c x) :
    (MoorePathFrom.toMoorePath (b := y₀) ⟨(hX.regionLatourPath hf hdense hW hc h x v).map θ,
        hX.source_map_regionLatourPath hf hdense hW hc h hθ x v⟩).target =
      θ (hX.regionLatourPath hf hdense hW hc h x v).target := by
  rw [MoorePathFrom.toMoorePath_mk, MoorePath.target_map]

/-- **The evaluation of a Latour cell of a saturated region into the pulled-back path fibration.** A
point of the Latour cell of the critical point `x` in `W`, a broken half-trajectory leaving `x` and
ending at `y`, stays in `W`. It goes to the pair of its end `y`, a point of `W`, and the image under
`θ : W → Y` of the Moore path of `W` along which it runs, a Moore path from `y₀` to `θ y`. -/
def regionCellEvaluation (x : criticalPointsIn 𝓘(ℝ, E) f W) :
    C(hX.morseLatourCell c x, MoorePathPullback θ y₀) where
  toFun v := ⟨((hX.regionLatourPath hf hdense hW hc h x v).target,
    ⟨(hX.regionLatourPath hf hdense hW hc h x v).map θ,
      hX.source_map_regionLatourPath hf hdense hW hc h hθ x v⟩),
    hX.target_toMoorePath_map_regionLatourPath hf hdense hW hc h hθ x v⟩
  continuous_toFun :=
    ((MoorePath.continuous_target.comp (map_continuous _)).prodMk
      (((MoorePath.continuous_map θ).comp (map_continuous _)).subtype_mk _)).subtype_mk
        (hX.target_toMoorePath_map_regionLatourPath hf hdense hW hc h hθ x)

/-- The evaluation of a point of a Latour cell of a saturated region lies over the end of its Moore
path in `W`. -/
theorem point_regionCellEvaluation (x : criticalPointsIn 𝓘(ℝ, E) f W)
    (v : hX.morseLatourCell c x) :
    (hX.regionCellEvaluation hf hdense hW hc h hθ x v).point =
      (hX.regionLatourPath hf hdense hW hc h x v).target :=
  MoorePathPullback.point_mk _ _ _

/-- The evaluation of a point `(y, w)` of a Latour cell of a saturated region lies over `y`. -/
@[simp]
theorem coe_point_regionCellEvaluation (x : criticalPointsIn 𝓘(ℝ, E) f W)
    (v : hX.morseLatourCell c x) :
    ((hX.regionCellEvaluation hf hdense hW hc h hθ x v).point : M) = v.val.1 := by
  rw [point_regionCellEvaluation, coe_target_regionLatourPath]

/-- The path of the evaluation of a point of a Latour cell of a saturated region is the image under
`θ` of its Moore path in `W`. -/
@[simp]
theorem path_regionCellEvaluation (x : criticalPointsIn 𝓘(ℝ, E) f W)
    (v : hX.morseLatourCell c x) :
    (hX.regionCellEvaluation hf hdense hW hc h hθ x v).path =
      (hX.regionLatourPath hf hdense hW hc h x v).map θ :=
  (MoorePathPullback.path_mk _ _ _).trans (MoorePathFrom.toMoorePath_mk _ _)

/-- When `θ` is the restriction of a map `θ'` of the whole manifold sending every critical point to
`y₀`, the evaluation of the Latour cells of the region, forgetting the end point in `W`, is the
evaluation of the Latour cells of the manifold. -/
theorem toMoorePathFrom_regionCellEvaluation {θ' : C(M, Y)}
    (hθ' : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ' x = y₀) (hθθ' : ∀ m : W, θ m = θ' m)
    (x : criticalPointsIn 𝓘(ℝ, E) f W) (v : hX.morseLatourCell c x) :
    MoorePathPullback.toMoorePathFrom (hX.regionCellEvaluation hf hdense hW hc h hθ x v) =
      hX.morseCellEvaluation h hf hc hdense hθ' x v := by
  obtain rfl : θ = θ'.comp (.subtypeVal W) := ContinuousMap.ext hθθ'
  refine MoorePathFrom.ext ?_
  rw [MoorePathPullback.toMoorePathFrom_toMoorePath, path_regionCellEvaluation,
    toMoorePath_morseCellEvaluation, ← MoorePath.map_map, map_subtypeVal_regionLatourPath]

/-- **The evaluation of the Latour cells of a saturated region is equivariant along their
composition maps**: a broken trajectory put in front of a half-trajectory acts by its loop. -/
theorem regionCellEvaluation_morseLatourCellComp (x q : criticalPointsIn 𝓘(ℝ, E) f W)
    (u : hX.morseBrokenTrajectorySpace c x q) (v : hX.morseLatourCell c q) :
    hX.regionCellEvaluation hf hdense hW hc h hθ x (hX.morseLatourCellComp hc x q (u, v)) =
      mooreLoopEvaluation (hX.source_regionLevelPath hf hdense hW)
          (hX.target_regionLevelPath hf hdense hW) hθ x q u •
        hX.regionCellEvaluation hf hdense hW hc h hθ q v := by
  refine MoorePathPullback.ext (Subtype.ext ?_) ?_
  · rw [coe_point_regionCellEvaluation, coe_morseLatourCellComp_apply,
      MoorePathPullback.smul_eq_leftAct, MoorePathPullback.point_leftAct,
      coe_point_regionCellEvaluation]
  · simp only [path_regionCellEvaluation, regionLatourPath_morseLatourCellComp,
      MoorePath.map_trans, MoorePathPullback.smul_eq_leftAct, MoorePathPullback.path_leftAct,
      toMoorePath_mooreLoopEvaluation]

/-- **The evaluated chains of the Latour cells of a saturated region solve the cocycle equation of
its Barraud–Cornea cocycle**: for a cell chain system `Γ` on the Latour cells of `f`, the
push-forwards `c x` of the chains of `Γ` at the critical points in `W` to the pulled-back path
fibration satisfy `Σ_y m x y · c y = ∂ c x`, where `m` is the Barraud–Cornea cocycle of `W`. -/
theorem linearCombination_evaluatedChain_regionCellEvaluation {R : Type*} [CommRing R]
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidablePred (· ∈ W)]
    {ind : criticalPoints 𝓘(ℝ, E) f → ℤ} (K : Type*)
    {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}
    (Γ : CellChainSystem (hX.morseLatourCellComp hc) S) (x : criticalPointsIn 𝓘(ℝ, E) f W) :
    Finsupp.linearCombination (normalizedCubicalChainAlgebra (MooreLoopSpace Y y₀) R)
        ((hX.regionCellChainSystem hf hdense hW hc Γ).evaluatedChain
          (hX.regionCellEvaluation hf hdense hW hc h hθ) K)
        ((hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).toRowFinite.m x) =
      cubicalChainModuleDifferential (MoorePathPullback θ y₀) K R
        ((hX.regionCellChainSystem hf hdense hW hc Γ).evaluatedChain
          (hX.regionCellEvaluation hf hdense hW hc h hθ) K x) :=
  (hX.regionCellChainSystem hf hdense hW hc Γ).linearCombination_evaluatedChain
    (mooreLoopEvaluation_mul _ _ hθ (hX.regionLevelPath_morseBrokenTrajectorySpaceComp hf hdense
      hW hc))
    (hX.regionCellEvaluation_morseLatourCellComp hf hdense hW hc h hθ) x

end IsAdaptedPseudoGradient

end TauCeti
