/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Boundary.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice.Orientation

/-!
# The orientations of the unbroken Morse trajectories in every index difference

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and `𝔬 : TauCeti.MorseOrientation f X` orientations
of the unstable manifolds. Record the broken trajectories on the levels of a family `c : ι → ℝ`.
For distinct critical points `x` and `y`, the unbroken trajectories of the space `L(x, y)` of
broken trajectories (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`), the complement
of its boundary (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary`), are read on
a level `c i` strictly between `f y` and `f x` as the level slice
`S = W^u(x) ∩ W^s(y) ∩ {f = c i}`
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectoryLevelHomeomorph`). Barraud, Damian,
Humilière and Oancea orient the spaces of trajectories by the convention
`T W^u(x) = T S ⊕ ℝ (-X) ⊕ T W^u(y)`; with the manifold structure of a family of linear-slice charts
of `M` flattening `S` onto a space `F`, this is the orientation
`TauCeti.IsAdaptedPseudoGradient.levelSliceOrientation` of the level slice.

This file carries that orientation to the unbroken trajectories of `L(x, y)`, in every index
difference `ind x - ind y = n + 2`, where the slice has positive dimension `n + 1`
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectoryOrientation`). The orientation of the slice
is read as a homological orientation, a coherent choice of generators of the integral local
homology groups (`TauCeti.Manifold.Orientation.toHomologicalOrientation`), and pulled back along the
level-slice reading, an open embedding (`TauCeti.HomologicalOrientation.comap`). The unbroken
trajectories may carry any manifold structure modelled on `F`: local homology does not see charts.
These homological orientations of the unbroken trajectories are the input that the existence
theorem for integral representing chain systems of the trajectory spaces takes
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isRepresenting_of_boundaryOrientation`),
which also asks them to satisfy relation (5.11) of Barraud, Damian, Humilière and Oancea on the
faces of `L(x, y)`.

The orientation reverses when the orientation of exactly one of the unstable manifolds of `x` and
`y` does, and is unchanged when both or neither do
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectoryOrientation_reverse`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectoryOrientation`: the homological orientation
  of the unbroken trajectories from `x` to `y`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `localOrientationEquiv_morseBrokenTrajectoryOrientation`: at an unbroken trajectory, the
  orientation corresponds to the orientation of the level slice at its point on the level `c i`.
* `morseBrokenTrajectoryOrientation_reverse`: the effect of reversing orientations of unstable
  manifolds.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (the orientations of the
  trajectory spaces).
* A. Hatcher, *Algebraic Topology*, Section 3.3 (orientations by local homology).
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type u}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (𝔬 : MorseOrientation f X)
  {x y : criticalPoints 𝓘(ℝ, E) f} (i : c ⁻¹' Ioo (f y) (f x))
  {F : Type u} {N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  {e : ↥(hX.flow.unstableSet x ∩ hX.flow.stableSet y ∩ {z | f z = c i}) →
    OpenPartialHomeomorph M (F × N)}
  (he : ∀ z, IsSliceChart (e z) ((univ : Set F) ×ˢ ({0} : Set N))
    (hX.flow.unstableSet x ∩ hX.flow.stableSet y ∩ {z | f z = c i}))
  (hcover : ∀ z, (z : M) ∈ (e z).source)
  (hs : ∀ z, ∀ w ∈ (e z).source, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F × N) 1 (e z) w)
  (hi : ∀ z, ∀ w ∈ (e z).target, ContMDiffAt 𝓘(ℝ, F × N) 𝓘(ℝ, E) 1 (e z).symm w)
  (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hk : manifoldMorseIndex 𝓘(ℝ, E) f x =
    Module.finrank ℝ F + (1 + manifoldMorseIndex 𝓘(ℝ, E) f y))
  {n : ℕ} (hn : Module.finrank ℝ F = n + 1)
  [ChartedSpace F ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ]

/-- **The orientation of the unbroken trajectories from `x` to `y`.** Given orientations `𝔬` of
the unstable manifolds, the level slice `W^u(x) ∩ W^s(y) ∩ {f = c i}`, with the manifold structure
of a family `e` of linear-slice charts modelled on a space `F` of dimension `n + 1`, is oriented
by the convention `T W^u(x) = T S ⊕ ℝ (-X) ⊕ T W^u(y)`
(`TauCeti.IsAdaptedPseudoGradient.levelSliceOrientation`). Read as a homological orientation and
pulled back along the level-slice reading
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectoryLevelHomeomorph`), it orients the unbroken
trajectories of `L(x, y)`, for any manifold structure on them modelled on `F`. -/
noncomputable def morseBrokenTrajectoryOrientation :
    HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ F (n + 1) :=
  letI := linearSliceChartedSpace e he hcover
  haveI := isManifold_linearSliceChartedSpace e he hs hi hcover
  (((levelSliceOrientation (𝔬.coord_mfderiv_chart x) (𝔬.coord_mfderiv_chart y) e he hcover hs hi
    hMS hf (fun h ↦ (i.property.1.trans i.property.2).ne' (congrArg f h)) hk (𝔬.orientation x)
      (𝔬.orientation y)).reindex (finCongr hn)).toHomologicalOrientation hn).comap
    (hX.morseBrokenTrajectoryLevelHomeomorph i).isOpenEmbedding

/-- **The orientation at an unbroken trajectory** corresponds, under the excision isomorphism of
the level-slice reading, to the orientation of the level slice at the point of the trajectory on
the level `c i`. -/
theorem localOrientationEquiv_morseBrokenTrajectoryOrientation
    (w : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ) :
    letI := linearSliceChartedSpace e he hcover
    haveI := isManifold_linearSliceChartedSpace e he hs hi hcover
    (hX.morseBrokenTrajectoryLevelHomeomorph i).isOpenEmbedding.localOrientationEquiv w
        (n + 1) (hX.morseBrokenTrajectoryOrientation 𝔬 i he hcover hs hi hMS hf hk hn w) =
      ((levelSliceOrientation (𝔬.coord_mfderiv_chart x) (𝔬.coord_mfderiv_chart y) e he hcover hs
        hi hMS hf (fun h ↦ (i.property.1.trans i.property.2).ne' (congrArg f h)) hk
          (𝔬.orientation x) (𝔬.orientation y)).reindex (finCongr hn)).toHomologicalOrientation hn
        (hX.morseBrokenTrajectoryLevelHomeomorph i w) :=
  letI := linearSliceChartedSpace e he hcover
  haveI := isManifold_linearSliceChartedSpace e he hs hi hcover
  HomologicalOrientation.localOrientationEquiv_comap_apply _ _ _

/-! ### Reversing orientations of unstable manifolds -/

section Reverse

variable (S : Set (criticalPoints 𝓘(ℝ, E) f)) [DecidablePred (· ∈ S)]

/-- **Reversing orientations of unstable manifolds.** Reversing the orientations of the unstable
manifolds at the critical points of `S` keeps the orientation of the unbroken trajectories from `x`
to `y` when `x` and `y` both lie in `S` or both lie outside it, and reverses it otherwise. -/
theorem morseBrokenTrajectoryOrientation_reverse :
    hX.morseBrokenTrajectoryOrientation (𝔬.reverse S) i he hcover hs hi hMS hf hk hn =
      if (x ∈ S ↔ y ∈ S) then
        hX.morseBrokenTrajectoryOrientation 𝔬 i he hcover hs hi hMS hf hk hn
      else -hX.morseBrokenTrajectoryOrientation 𝔬 i he hcover hs hi hMS hf hk hn := by
  let := linearSliceChartedSpace e he hcover
  have := isManifold_linearSliceChartedSpace e he hs hi hcover
  -- The reversed data has the Morse charts `(𝔬.reverse S).chart`, which are `𝔬.chart` by definition
  -- (`MorseOrientation.reverse_chart`), and the orientations `±𝔬.orientation`.
  have h : hX.morseBrokenTrajectoryOrientation (𝔬.reverse S) i he hcover hs hi hMS hf hk hn =
      (((levelSliceOrientation (𝔬.coord_mfderiv_chart x) (𝔬.coord_mfderiv_chart y) e he hcover hs
        hi hMS hf (fun h ↦ (i.property.1.trans i.property.2).ne' (congrArg f h)) hk
        (if x ∈ S then -𝔬.orientation x else 𝔬.orientation x)
        (if y ∈ S then -𝔬.orientation y else 𝔬.orientation y)).reindex
          (finCongr hn)).toHomologicalOrientation hn).comap
        (hX.morseBrokenTrajectoryLevelHomeomorph i).isOpenEmbedding :=
    rfl
  rw [h]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
    simp [hx, hy, morseBrokenTrajectoryOrientation, levelSliceOrientation_neg_left,
      levelSliceOrientation_neg_right, HomologicalOrientation.comap_neg]

end Reverse

end IsAdaptedPseudoGradient

end TauCeti
