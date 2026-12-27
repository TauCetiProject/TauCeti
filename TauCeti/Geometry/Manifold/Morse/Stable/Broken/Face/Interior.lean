/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Basic

/-!
# The once-broken trajectories

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and record broken trajectories on countably many
levels `c i` that avoid the critical values and are dense between any two of them. For critical
points `x` and `y`, the trajectory space `L(x, y)`
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`) is a compact space whose unbroken
trajectories form a manifold of dimension `ind x - ind y - 1`
(`IsMorseSmale.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary`), and whose
boundary `∂L(x, y)` (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary`) is the
union of the faces, the images of the composition maps `L(x, z) × L(z, y) → L(x, y)`.

This file describes the part of the boundary made of the trajectories broken exactly once
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceFaceInterior`), the union over the
critical points `z` of the interiors of the faces: the concatenations at `z` of an unbroken
trajectory from `x` to `z` and an unbroken trajectory from `z` to `y`. In every index difference:

* it is open in the boundary
  (`IsMorseSmale.isOpen_morseBrokenTrajectorySpaceFaceInterior`), as the union of the
  open interiors of the faces
  (`IsMorseSmale.isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl`);
* it is the disjoint union over `z` of the products of the spaces of unbroken trajectories from
  `x` to `z` and from `z` to `y`
  (`IsMorseSmale.exists_homeomorph_sigma_morseBrokenTrajectorySpaceFaceInterior`),
  since the interior of each face misses every other face
  (`TauCeti.IsAdaptedPseudoGradient.disjoint_range_morseBrokenTrajectorySpaceComp_image`).

Its complement in the boundary consists of the trajectories broken at least twice, the corners of
`L(x, y)`: each is the concatenation of an unbroken trajectory and a broken one
(`exists_morseBrokenTrajectorySpaceComp_eq_of_notMem_morseBrokenTrajectorySpaceFaceInterior` in
`IsMorseSmale`).

The whole boundary, also at the corners, is a topological manifold of dimension
`ind x - ind y - 2` (`IsMorseSmale.nonempty_chartedSpace_morseBrokenTrajectorySpaceBoundary`, in
`TauCeti.Geometry.Manifold.Morse.Stable.Broken.Corner.Chart`). The once-broken trajectories are an
open subset of it, on which the dimension is the sum `(ind x - ind z - 1) + (ind z - ind y - 1)` of
the dimensions of the two factors.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `isOpen_morseBrokenTrajectorySpaceFaceInterior`: the once-broken trajectories are
  open in the boundary.
* `exists_homeomorph_sigma_morseBrokenTrajectorySpaceFaceInterior`: they form the
  disjoint union of the products of the spaces of unbroken trajectories of their two components.
* `exists_morseBrokenTrajectorySpaceComp_eq_of_notMem_morseBrokenTrajectorySpaceFaceInterior`: a
  trajectory broken more than once is the concatenation of an unbroken and a broken trajectory.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, §2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5 (Theorem 5.2.1, the
  compactified trajectory spaces are manifolds with corners whose codimension-one strata are the
  once-broken trajectories).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2 (the strata of the compactified spaces of flow lines).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))

/-! ### The once-broken trajectories as a disjoint union -/

include h hf hc hdense in
/-- Concatenation at the critical point of the summand is an open embedding of the disjoint union
over `z` of the products of the spaces of unbroken trajectories from `x` to `z` and from `z` to `y`
into the boundary of `L(x, y)`, with range the once-broken trajectories. -/
private theorem exists_isOpenEmbedding_sigma_compl_prod_compl [Countable ι]
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    ∃ F : (Σ z : criticalPoints 𝓘(ℝ, E) f, ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
        ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ) →
      hX.morseBrokenTrajectorySpaceBoundary c x y,
      IsOpenEmbedding F ∧ range F = hX.morseBrokenTrajectorySpaceFaceInterior hc x y ∧
        ∀ r, (F r : hX.morseBrokenTrajectorySpace c x y) =
          hX.morseBrokenTrajectorySpaceComp hc x r.1 y (r.2.1, r.2.2) := by
  have hopen (z : criticalPoints 𝓘(ℝ, E) f) :=
    h.isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl hc hf hdense x z y
  refine ⟨fun r ↦ ⟨hX.morseBrokenTrajectorySpaceComp hc x r.1 y (r.2.1, r.2.2),
    hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense x r.1 y
      _⟩, .of_continuous_injective_isOpenMap (continuous_sigma fun z ↦ (hopen z).continuous)
      ?_ (isOpenMap_sigma.2 fun z ↦ (hopen z).isOpenMap), ?_, fun r ↦ rfl⟩
  · -- Two concatenations of unbroken trajectories that agree break at the same point, and there
    -- concatenation is injective.
    rintro ⟨z, r⟩ ⟨z', r'⟩ hrr'
    have hval : hX.morseBrokenTrajectorySpaceComp hc x z y (r.1, r.2) =
        hX.morseBrokenTrajectorySpaceComp hc x z' y (r'.1, r'.2) := congrArg Subtype.val hrr'
    obtain rfl : z = z' := by
      by_contra hzz'
      exact disjoint_left.1 (hX.disjoint_range_morseBrokenTrajectorySpaceComp_image hc hdense
        (Ne.symm hzz')) ⟨_, hval.symm⟩ ⟨(r.1, r.2), ⟨r.1.property, r.2.property⟩, rfl⟩
    obtain rfl : r = r' := (hopen z).injective (Subtype.ext hval)
    rfl
  · ext w
    rw [mem_morseBrokenTrajectorySpaceFaceInterior]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, r⟩, rfl⟩
      exact ⟨z, r.1, r.2, r.1.property, r.2.property, rfl⟩
    · rintro ⟨z, a, b, ha, hb, hab⟩
      exact ⟨⟨z, ⟨a, ha⟩, ⟨b, hb⟩⟩, Subtype.ext hab⟩

include h hf hc hdense in
/-- **The once-broken trajectories are open in the boundary.** The concatenations at some critical
point `z` of two unbroken trajectories form an open subset of the boundary of `L(x, y)`: they are
the union of the interiors of the faces, each of which is open. -/
theorem isOpen_morseBrokenTrajectorySpaceFaceInterior [Countable ι]
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    IsOpen (hX.morseBrokenTrajectorySpaceFaceInterior hc x y) := by
  obtain ⟨F, hF, hrange, -⟩ := h.exists_isOpenEmbedding_sigma_compl_prod_compl hf hc hdense x y
  exact hrange ▸ hF.isOpen_range

include h hf hc hdense in
/-- **The once-broken trajectories form a disjoint union of products.** The concatenations at
some critical point `z` of two unbroken trajectories, a subspace of the boundary of `L(x, y)`, are
homeomorphic to the disjoint union over `z` of the products of the spaces of unbroken trajectories
from `x` to `z` and from `z` to `y`, through concatenation at `z`. -/
theorem exists_homeomorph_sigma_morseBrokenTrajectorySpaceFaceInterior
    [Countable ι] (x y : criticalPoints 𝓘(ℝ, E) f) :
    ∃ Φ : (Σ z : criticalPoints 𝓘(ℝ, E) f, ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
        ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ) ≃ₜ
      hX.morseBrokenTrajectorySpaceFaceInterior hc x y,
      ∀ r, (((Φ r : hX.morseBrokenTrajectorySpaceBoundary c x y) :
          hX.morseBrokenTrajectorySpace c x y)) =
        hX.morseBrokenTrajectorySpaceComp hc x r.1 y (r.2.1, r.2.2) := by
  obtain ⟨F, hF, hrange, hFr⟩ := h.exists_isOpenEmbedding_sigma_compl_prod_compl hf hc hdense x y
  exact ⟨hF.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange), hFr⟩

/-! ### The corners -/

include h hf in
/-- **A trajectory broken more than once breaks first at `z` and again after `z`.** A boundary point
of `L(x, y)` that is not the concatenation of two unbroken trajectories is the concatenation `a ⋆ u`
at a critical point `z` of an unbroken trajectory `a` from `x` to `z` and a broken one `u` from `z`
to `y`, so that `ind y + 1 < ind z < ind x`. -/
theorem exists_morseBrokenTrajectorySpaceComp_eq_of_notMem_morseBrokenTrajectorySpaceFaceInterior
    {x y : criticalPoints 𝓘(ℝ, E) f} {w : hX.morseBrokenTrajectorySpaceBoundary c x y}
    (hw : w ∉ hX.morseBrokenTrajectorySpaceFaceInterior hc x y) :
    ∃ (z : criticalPoints 𝓘(ℝ, E) f) (a : hX.morseBrokenTrajectorySpace c x z)
      (u : hX.morseBrokenTrajectorySpace c z y),
      manifoldMorseIndex 𝓘(ℝ, E) f z < manifoldMorseIndex 𝓘(ℝ, E) f x ∧
      manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f z ∧
      a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z ∧
      u ∈ hX.morseBrokenTrajectorySpaceBoundary c z y ∧
      hX.morseBrokenTrajectorySpaceComp hc x z y (a, u) = w := by
  obtain ⟨z, a, u, ha, hau⟩ :=
    hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc
      w.property
  -- The second factor is broken, since `w` is not broken exactly once.
  have hu : u ∈ hX.morseBrokenTrajectorySpaceBoundary c z y := by
    by_contra hu
    rw [mem_morseBrokenTrajectorySpaceFaceInterior] at hw
    exact hw ⟨z, a, u, ha, hu, hau⟩
  -- A nonempty boundary needs an index drop of at least two.
  have hzy : manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f z := by
    by_contra hle
    rw [h.morseBrokenTrajectorySpaceBoundary_eq_empty_of_le_add_one hf (by omega)] at hu
    exact hu
  exact ⟨z, a, u, h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property, hzy, ha,
    hu, hau⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
