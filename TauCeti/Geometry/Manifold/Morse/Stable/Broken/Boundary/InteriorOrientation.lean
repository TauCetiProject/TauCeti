/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.TrajectorySpace
public import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice.Orientation
import TauCeti.Geometry.Manifold.Morse.Stable.Compactification

/-!
# Homological orientations of the unbroken trajectories in every index difference

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale
pseudo-gradient adapted to `f`, and record broken trajectories on the levels of a family `c`. For
distinct critical points `x` and `y`, the unbroken trajectories of the space `L(x, y)` of broken
trajectories (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`) form the complement
`L(x, y) ∖ ∂L(x, y)` of its boundary
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary`). Integral representing chain
systems of the trajectory spaces take homological orientations of these complements as input
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isRepresenting_of_boundaryOrientation`).
This file constructs such orientations in every index difference at least two, from orientations
of the unstable manifolds. That they satisfy relation (5.11) of Barraud, Damian, Humilière and
Oancea on the faces of the boundary, the other hypothesis of that theorem, is not proved here.

* **The unbroken trajectories are a level slice.** The complement `L(x, y) ∖ ∂L(x, y)` is the set
  of records of the unbroken trajectories from `x` to `y`
  (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceComplHomeomorph`). For a level `c i`
  strictly between `f y` and `f x`, reading off the point of a record on that level is then a
  homeomorphism from `L(x, y) ∖ ∂L(x, y)` onto the level slice `W^u(x) ∩ W^s(y) ∩ {f = c i}`
  (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceLevelHomeomorph`).
* **The orientation.** Orientations of the unstable manifolds of `x` and `y`, given in Morse
  charts in which `X` is linear, orient that level slice, with the manifold structure of a family
  of linear-slice charts, by the convention `T W^u(x) = T S ⊕ ℝ (-X) ⊕ T W^u(y)`
  (`TauCeti.IsAdaptedPseudoGradient.levelSliceOrientation`). When the slice has positive dimension
  `n + 1`, this smooth orientation is a homological orientation of the slice
  (`TauCeti.Manifold.Orientation.toHomologicalOrientation`), and its pullback along the
  homeomorphism above is a homological orientation of `L(x, y) ∖ ∂L(x, y)` in degree `n + 1`
  (`TauCeti.IsAdaptedPseudoGradient.morseTrajectoryHomologicalOrientation`), for any manifold
  structure on `L(x, y) ∖ ∂L(x, y)` with the same model as the slice charts. At each unbroken
  trajectory it is the local orientation of the oriented slice at the point of the trajectory on
  the level `c i` (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
  `localOrientationEquiv_morseTrajectoryHomologicalOrientation_apply`), and it reverses when the
  orientation of either unstable manifold does.

These are the orientations of the trajectory spaces of Barraud, Damian, Humilière and Oancea
(§5.2), read in integral local homology. In index difference one the trajectory space is discrete,
and the rigid trajectories are oriented by their signs
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.rigidTrajectoryOrientation`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseBrokenTrajectorySpaceComplHomeomorph`: the unbroken trajectories of `L(x, y)` as records of
  trajectories.
* `morseBrokenTrajectorySpaceLevelHomeomorph`: the unbroken trajectories of `L(x, y)`, read on one
  level, as a level slice.
* `morseTrajectoryHomologicalOrientation`: the homological orientation of the unbroken trajectories
  of `L(x, y)` given by orientations of the unstable manifolds of `x` and `y`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `coe_morseBrokenTrajectorySpaceComplHomeomorph_apply`,
  `coe_morseBrokenTrajectorySpaceComplHomeomorph_symm_apply`: an unbroken trajectory and its record
  are the same function of the levels.
* `coe_morseBrokenTrajectorySpaceLevelHomeomorph_apply`: the homeomorphism reads off the point on
  the level, and `coe_morseBrokenTrajectorySpaceLevelHomeomorph_symm_apply`: its inverse sends a
  point of the slice to the unbroken trajectory through it.
* `localOrientationEquiv_morseTrajectoryHomologicalOrientation_apply`: the local orientation at an
  unbroken trajectory is that of the oriented level slice at its point on the level.
* `morseTrajectoryHomologicalOrientation_neg_left`,
  `morseTrajectoryHomologicalOrientation_neg_right`: reversing the orientation of an unstable
  manifold reverses the orientation.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (the orientations of the
  trajectory spaces).
-/

public section

open Set Topology Module
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type u} {c : ι → ℝ}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {x y : criticalPoints 𝓘(ℝ, E) f}

/-! ### The unbroken trajectories as a level slice -/

variable (hX) in
/-- **The unbroken trajectories of `L(x, y)` are its records of trajectories.** For distinct
critical points `x` and `y`, the complement of the boundary of the trajectory space `L(x, y)` is
the set of records of the unbroken trajectories from `x` to `y` on the levels strictly between
`f y` and `f x`. -/
noncomputable def morseBrokenTrajectorySpaceComplHomeomorph (hxy : (x : M) ≠ y) :
    ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ ≃ₜ
      hX.morseTrajectoryRecords x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) where
  toFun w := ⟨w.val.val, notMem_morseBrokenTrajectorySpaceBoundary.1 w.property⟩
  invFun r := ⟨⟨r.val, mem_morseBrokenTrajectorySpace.2 ⟨hxy,
    hX.morseTrajectoryRecords_subset_morseBrokenTrajectoryRecords
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 y.property) hxy _ r.property⟩⟩,
    notMem_morseBrokenTrajectorySpaceBoundary.2 r.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

/-- The homeomorphism sends an unbroken trajectory to its record. -/
@[simp]
theorem coe_morseBrokenTrajectorySpaceComplHomeomorph_apply (hxy : (x : M) ≠ y)
    (w : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ) :
    (hX.morseBrokenTrajectorySpaceComplHomeomorph hxy w : c ⁻¹' Ioo (f y) (f x) → M) =
      (w : hX.morseBrokenTrajectorySpace c x y) := by
  rfl

/-- The inverse homeomorphism sends a record of an unbroken trajectory to that trajectory. -/
@[simp]
theorem coe_morseBrokenTrajectorySpaceComplHomeomorph_symm_apply (hxy : (x : M) ≠ y)
    (r : hX.morseTrajectoryRecords x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c)) :
    (((hX.morseBrokenTrajectorySpaceComplHomeomorph hxy).symm r :
      hX.morseBrokenTrajectorySpace c x y) : c ⁻¹' Ioo (f y) (f x) → M) = r := by
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- A level strictly between `f y` and `f x` separates the critical points `x` and `y`. -/
private theorem coe_ne_of_mem_Ioo (i : c ⁻¹' Ioo (f y) (f x)) : (x : M) ≠ y :=
  ne_of_apply_ne f (i.property.1.trans i.property.2).ne'

variable (hX) in
/-- **The unbroken trajectories of `L(x, y)` are a level slice.** For a level `c i` strictly
between `f y` and `f x`, reading off the point of a record on the level `c i` is a homeomorphism
from the unbroken trajectories of the trajectory space `L(x, y)`, the complement of its boundary,
onto the level slice `W^u(x) ∩ W^s(y) ∩ {f = c i}`. -/
noncomputable def morseBrokenTrajectorySpaceLevelHomeomorph (i : c ⁻¹' Ioo (f y) (f x)) :
    ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ ≃ₜ
      ↥(hX.flow.unstableSet (x : M) ∩ hX.flow.stableSet (y : M) ∩ {z | f z = c i}) :=
  (hX.morseBrokenTrajectorySpaceComplHomeomorph (coe_ne_of_mem_Ioo i)).trans
    (Classical.choose (hX.exists_homeomorph_morseTrajectoryRecords (coe_ne_of_mem_Ioo i)
      (c := (c ⁻¹' Ioo (f y) (f x)).domRestrict c) (fun j ↦ j.property) i))

/-- The homeomorphism reads off the point of an unbroken trajectory on the level `c i`. -/
@[simp]
theorem coe_morseBrokenTrajectorySpaceLevelHomeomorph_apply (i : c ⁻¹' Ioo (f y) (f x))
    (w : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ) :
    (hX.morseBrokenTrajectorySpaceLevelHomeomorph i w : M) =
      (w : hX.morseBrokenTrajectorySpace c x y).val i := by
  rw [morseBrokenTrajectorySpaceLevelHomeomorph, Homeomorph.trans_apply]
  exact (Classical.choose_spec (hX.exists_homeomorph_morseTrajectoryRecords (coe_ne_of_mem_Ioo i)
    (c := (c ⁻¹' Ioo (f y) (f x)).domRestrict c) (fun j ↦ j.property) i) _).trans
      (congrFun (coe_morseBrokenTrajectorySpaceComplHomeomorph_apply _ w) i)

/-- The inverse homeomorphism sends a point of the level slice to the unbroken trajectory through
it: its point on the level `c i` is the given point. -/
@[simp]
theorem coe_morseBrokenTrajectorySpaceLevelHomeomorph_symm_apply (i : c ⁻¹' Ioo (f y) (f x))
    (z : ↥(hX.flow.unstableSet (x : M) ∩ hX.flow.stableSet (y : M) ∩ {z | f z = c i})) :
    (((hX.morseBrokenTrajectorySpaceLevelHomeomorph i).symm z :
      hX.morseBrokenTrajectorySpace c x y) : c ⁻¹' Ioo (f y) (f x) → M) i = z := by
  rw [← coe_morseBrokenTrajectorySpaceLevelHomeomorph_apply, Homeomorph.apply_symm_apply]

/-! ### The homological orientation of the unbroken trajectories -/

section Orientation

variable {F : Type u} {N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  {φx : MorseChart E f x} {φy : MorseChart E f y}
  (hφx : ∀ z ∈ φx.toChart.source,
    φx.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φx.toChart z (X z)) =
      fun j ↦ -(φx.weight j * φx.coord (φx.toChart z) j))
  (hφy : ∀ z ∈ φy.toChart.source,
    φy.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φy.toChart z (X z)) =
      fun j ↦ -(φy.weight j * φy.coord (φy.toChart z) j))
  {i : c ⁻¹' Ioo (f y) (f x)}
  (e : ↥(hX.flow.unstableSet (x : M) ∩ hX.flow.stableSet (y : M) ∩ {z | f z = c i}) →
    OpenPartialHomeomorph M (F × N))
  (he : ∀ z, IsSliceChart (e z) ((univ : Set F) ×ˢ ({0} : Set N))
    (hX.flow.unstableSet (x : M) ∩ hX.flow.stableSet (y : M) ∩ {z | f z = c i}))
  (hcover : ∀ z, (z : M) ∈ (e z).source)
  (hs : ∀ z, ∀ w ∈ (e z).source, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F × N) 1 (e z) w)
  (hi : ∀ z, ∀ w ∈ (e z).target, ContMDiffAt 𝓘(ℝ, F × N) 𝓘(ℝ, E) 1 (e z).symm w)
  (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hk : manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ F + (1 + manifoldMorseIndex 𝓘(ℝ, E) f y))
  (ox : Orientation ℝ ({j // φx.weight j < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
  (oy : Orientation ℝ ({j // φy.weight j < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f y)))
  {n : ℕ} (hF : finrank ℝ F = n + 1)
  [ChartedSpace F ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ]

/-- **The orientation of the unbroken trajectories of `L(x, y)`.** Given orientations `ox` and `oy`
of the unstable manifolds of `x` and `y` in Morse charts in which `X` is linear, the level slice
`S = W^u(x) ∩ W^s(y) ∩ {f = c i}`, with the manifold structure of a family of linear-slice charts
`e` modelled on a space `F` of dimension `n + 1 = ind x - ind y - 1`, is oriented by the convention
`T W^u(x) = T S ⊕ ℝ (-X) ⊕ T W^u(y)` (`TauCeti.IsAdaptedPseudoGradient.levelSliceOrientation`).
This is its homological orientation
(`TauCeti.Manifold.Orientation.toHomologicalOrientation`), pulled back to the unbroken trajectories
of the trajectory space `L(x, y)` along the homeomorphism reading off their points on the level
`c i` (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceLevelHomeomorph`). -/
noncomputable def morseTrajectoryHomologicalOrientation :
    HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ F (n + 1) :=
  letI := linearSliceChartedSpace e he hcover
  haveI := isManifold_linearSliceChartedSpace e he hs hi hcover
  (((levelSliceOrientation hφx hφy e he hcover hs hi hMS hf (coe_ne_of_mem_Ioo i) hk ox
    oy).reindex (finCongr hF)).toHomologicalOrientation hF).comap
      (hX.morseBrokenTrajectorySpaceLevelHomeomorph i).isOpenEmbedding

/-- **The local orientation at an unbroken trajectory.** Carried to the level slice along the
homeomorphism reading off points on the level `c i`, the local orientation of
`TauCeti.IsAdaptedPseudoGradient.morseTrajectoryHomologicalOrientation` at an unbroken trajectory
`w` is the local orientation of the oriented level slice at the point of `w` on that level. -/
@[simp]
theorem localOrientationEquiv_morseTrajectoryHomologicalOrientation_apply
    (w : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ) :
    letI := linearSliceChartedSpace e he hcover
    haveI := isManifold_linearSliceChartedSpace e he hs hi hcover
    (hX.morseBrokenTrajectorySpaceLevelHomeomorph i).isOpenEmbedding.localOrientationEquiv w
        (n + 1)
        (morseTrajectoryHomologicalOrientation hφx hφy e he hcover hs hi hMS hf hk ox oy hF w) =
      localOrientationOfManifoldOrientation
        ((levelSliceOrientation hφx hφy e he hcover hs hi hMS hf
          (ne_of_apply_ne f (i.property.1.trans i.property.2).ne') hk ox oy).reindex
          (finCongr hF)) hF
        (hX.morseBrokenTrajectorySpaceLevelHomeomorph i w) := by
  let := linearSliceChartedSpace e he hcover
  have := isManifold_linearSliceChartedSpace e he hs hi hcover
  rw [morseTrajectoryHomologicalOrientation,
    HomologicalOrientation.localOrientationEquiv_comap_apply,
    Manifold.Orientation.toHomologicalOrientation_apply]

/-- Reversing the orientation of the unstable manifold of `x` reverses the orientation of the
unbroken trajectories of `L(x, y)`. -/
@[simp]
theorem morseTrajectoryHomologicalOrientation_neg_left :
    morseTrajectoryHomologicalOrientation hφx hφy e he hcover hs hi hMS hf hk (-ox) oy hF =
      -morseTrajectoryHomologicalOrientation hφx hφy e he hcover hs hi hMS hf hk ox oy hF := by
  let := linearSliceChartedSpace e he hcover
  have := isManifold_linearSliceChartedSpace e he hs hi hcover
  rw [morseTrajectoryHomologicalOrientation, morseTrajectoryHomologicalOrientation,
    levelSliceOrientation_neg_left, Manifold.Orientation.reindex_neg,
    Manifold.Orientation.toHomologicalOrientation_neg, HomologicalOrientation.comap_neg]

/-- Reversing the orientation of the unstable manifold of `y` reverses the orientation of the
unbroken trajectories of `L(x, y)`. -/
@[simp]
theorem morseTrajectoryHomologicalOrientation_neg_right :
    morseTrajectoryHomologicalOrientation hφx hφy e he hcover hs hi hMS hf hk ox (-oy) hF =
      -morseTrajectoryHomologicalOrientation hφx hφy e he hcover hs hi hMS hf hk ox oy hF := by
  let := linearSliceChartedSpace e he hcover
  have := isManifold_linearSliceChartedSpace e he hs hi hcover
  rw [morseTrajectoryHomologicalOrientation, morseTrajectoryHomologicalOrientation,
    levelSliceOrientation_neg_right, Manifold.Orientation.reindex_neg,
    Manifold.Orientation.toHomologicalOrientation_neg, HomologicalOrientation.comap_neg]

end Orientation

end IsAdaptedPseudoGradient

end TauCeti
