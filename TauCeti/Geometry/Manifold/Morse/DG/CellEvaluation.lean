/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CellChainSystem
public import TauCeti.Geometry.Manifold.Morse.DG.BarraudCornea
public import TauCeti.Geometry.Manifold.Morse.Stable.CellPath
public import TauCeti.Topology.PathSpace.Moore.From

/-!
# The evaluation of the Latour cells into the based path space

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient `X`, and let `c` be countably many levels, dense between the critical values and
containing none of them. Through a map `θ : M → Y` sending every critical point to one point `y₀`,
the Barraud–Cornea cocycle evaluates the compactified trajectory spaces into the Moore loops at
`y₀` (`TauCeti.IsAdaptedPseudoGradient.morseLoopEvaluation`). This file evaluates the Latour cells,
the compactified unstable manifolds, into the Moore paths starting at `y₀`
(`TauCeti.IsAdaptedPseudoGradient.morseCellEvaluation`): a broken half-trajectory leaving the
critical point `x` and ending at `y` runs along a Moore path from `x` to `y`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourPath`), which `θ` carries to a Moore path from `y₀` to
`θ y`.

The Moore loops at `y₀` act on the Moore paths from `y₀` by concatenation in front
(`TauCeti.MoorePathFrom.leftAct`). The evaluation is equivariant along the composition maps of the
Latour cells (`TauCeti.IsAdaptedPseudoGradient.morseCellEvaluation_morseLatourCellComp`): the path
of a broken trajectory from `x` to `q` followed by a broken half-trajectory leaving `q` is the loop
of the trajectory acting on the path of the half-trajectory. This is the hypothesis under which the
push-forwards of a cell chain system on the Latour cells solve the cocycle equation of the
Barraud–Cornea cocycle
(`TauCeti.IsAdaptedPseudoGradient.linearCombination_evaluatedChain_morseCellEvaluation`), the
chain-level input of the comparison between the DG Morse complex with coefficients in the chains on
the fibre of a fibration and the chains on its total space, in the proof of the fibration theorem
of Barraud, Damian, Humilière and Oancea.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.morseCellEvaluation`: the evaluation of the Latour cell of a
  critical point into the Moore paths starting at `y₀`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.endpoint_morseCellEvaluation`: the evaluation of a point `(y, w)`
  of a Latour cell ends at `θ y`.
* `TauCeti.IsAdaptedPseudoGradient.morseCellEvaluation_morseLatourCellComp`: the evaluation is
  equivariant along the composition maps of the Latour cells.
* `TauCeti.IsAdaptedPseudoGradient.linearCombination_evaluatedChain_morseCellEvaluation`: the
  evaluated chains of a cell chain system on the Latour cells solve the cocycle equation of the
  Barraud–Cornea cocycle.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} {Y : Type*} [TopologicalSpace Y]
  {θ : C(M, Y)} {y₀ : Y}

/-- **The evaluation of a Latour cell into the based path space.** A point of the Latour cell of
the critical point `x`, a broken half-trajectory leaving `x`, runs along a Moore path from `x`,
parametrized by the values of `f`. Mapped by `θ`, which sends every critical point to `y₀`, it is a
Moore path starting at `y₀`. -/
noncomputable def morseCellEvaluation (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) (x : criticalPoints 𝓘(ℝ, E) f) :
    C(hX.morseLatourCell c x, MoorePathFrom Y y₀) where
  toFun v := ⟨(hX.morseLatourPath h hf hc (hdense x) v).map θ, (MoorePath.source_map θ _).trans <|
    (congrArg θ (hX.source_morseLatourPath h hf hc (hdense x) v)).trans (hθ x)⟩
  continuous_toFun := ((MoorePath.continuous_map θ).comp
    (hX.morseLatourPath h hf hc (hdense x)).continuous).subtype_mk _

variable (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)

/-- The Moore path underlying the evaluation of a point of a Latour cell is its Moore path mapped by
`θ`. -/
@[simp]
theorem toMoorePath_morseCellEvaluation (x : criticalPoints 𝓘(ℝ, E) f)
    (v : hX.morseLatourCell c x) :
    (hX.morseCellEvaluation h hf hc hdense hθ x v).toMoorePath =
      (hX.morseLatourPath h hf hc (hdense x) v).map θ :=
  MoorePathFrom.toMoorePath_mk _ _

/-- The evaluation of a point `(y, w)` of a Latour cell ends at `θ y`. -/
@[simp]
theorem endpoint_morseCellEvaluation (x : criticalPoints 𝓘(ℝ, E) f)
    (v : hX.morseLatourCell c x) :
    MoorePathFrom.endpoint Y y₀ (hX.morseCellEvaluation h hf hc hdense hθ x v) = θ v.val.1 := by
  rw [MoorePathFrom.endpoint_apply, toMoorePath_morseCellEvaluation, MoorePath.target_map,
    target_morseLatourPath]

/-- **The evaluation of the Latour cells is equivariant along their composition maps**: the
evaluation of a broken trajectory from `x` to `q` followed by a broken half-trajectory leaving `q`
is the loop of the trajectory, acting by concatenation in front of the evaluation of the
half-trajectory. This is the hypothesis `he` of
`TauCeti.CellChainSystem.linearCombination_evaluatedChain` for the Barraud–Cornea cocycle. -/
theorem morseCellEvaluation_morseLatourCellComp (x q : criticalPoints 𝓘(ℝ, E) f)
    (u : hX.morseBrokenTrajectorySpace c x q) (v : hX.morseLatourCell c q) :
    hX.morseCellEvaluation h hf hc hdense hθ x (hX.morseLatourCellComp hc x q (u, v)) =
      (hX.morseLoopEvaluation hf hdense hθ x q).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)) u •
        hX.morseCellEvaluation h hf hc hdense hθ q v := by
  refine MoorePathFrom.ext ?_
  simp only [toMoorePath_morseCellEvaluation, morseLatourPath_morseLatourCellComp,
    MoorePath.map_trans, MoorePathFrom.smul_eq_leftAct, MoorePathFrom.toMoorePath_leftAct,
    ContinuousMap.comp_apply, toMoorePath_morseLoopEvaluation]

/-- **The evaluated chains of a cell chain system on the Latour cells solve the cocycle equation
of the Barraud–Cornea cocycle**: for a twisting chain system `S` on the trajectory spaces and a cell
chain system `C` over it on the Latour cells, the push-forwards `c x` of the chains of `C` into the
Moore paths starting at `y₀` satisfy `Σ_y m x y · c y = ∂ c x`, where `m` is the Barraud–Cornea
cocycle of `S`. -/
theorem linearCombination_evaluatedChain_morseCellEvaluation {R : Type*} [CommRing R]
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] {ind : criticalPoints 𝓘(ℝ, E) f → ℤ} {K : Type*}
    {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}
    (C : CellChainSystem (hX.morseLatourCellComp hc) S) (x : criticalPoints 𝓘(ℝ, E) f) :
    Finsupp.linearCombination (normalizedCubicalChainAlgebra (MooreLoopSpace Y y₀) R)
        (C.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K)
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m x) =
      cubicalChainModuleDifferential (MoorePathFrom Y y₀) K R
        (C.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K x) := by
  rw [barraudCorneaCocycle_eq_twistingCocycle]
  exact C.linearCombination_evaluatedChain
    (hX.morseLoopEvaluation_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hθ hc)
    (hX.morseCellEvaluation_morseLatourCellComp h hf hc hdense hθ) x

end IsAdaptedPseudoGradient

end TauCeti
