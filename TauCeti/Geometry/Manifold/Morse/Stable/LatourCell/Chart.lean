/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Collar

/-!
# The once-broken half-trajectories of a Latour cell

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and record broken half-trajectories on countably many
levels `c i` that avoid the critical values and are dense between any two of them. The Latour cell
`Ū(x)` of a critical point `x` (`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`), the
compactified unstable manifold, has the boundary `∂Ū(x)` of the half-trajectories that break
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBoundary`), the union of the faces, the images of
the composition maps `κ : L(x, z) × Ū(z) → Ū(x)`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellComp`). The whole boundary is a topological
manifold of dimension `ind x - 1`
(`IsMorseSmale.nonempty_chartedSpace_morseLatourCellBoundary`, in
`TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Corner`). This file describes its open part made
of the half-trajectories broken exactly once, and the half-trajectories broken more than once.

**The once-broken half-trajectories.** In every index, the part of the boundary made of the
half-trajectories broken exactly once
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellFaceInterior`) is open in the boundary
(`IsMorseSmale.isOpen_morseLatourCellFaceInterior`), and it is the disjoint
union over the critical points `z` of the products of the unbroken trajectories from `x` to `z`
with the unbroken half-trajectories leaving `z`
(`IsMorseSmale.exists_homeomorph_sigma_morseLatourCellFaceInterior`), since the interior of a face
misses every other face.

**The half-trajectories broken more than once.** A boundary point that is not broken exactly once
is the concatenation `a ⋆ b` at a critical point `z` of an unbroken trajectory `a` from `x` to `z`
and a broken half-trajectory `b` leaving `z`, so that `0 < ind z < ind x`
(`IsMorseSmale.exists_morseLatourCellComp_eq_of_notMem_morseLatourCellFaceInterior`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `isOpen_morseLatourCellFaceInterior`: the once-broken half-trajectories are open in the boundary.
* `exists_homeomorph_sigma_morseLatourCellFaceInterior`: they form the disjoint union of the
  products of the spaces of their unbroken components.
* `exists_morseLatourCellComp_eq_of_notMem_morseLatourCellFaceInterior`: a half-trajectory broken
  more than once is an unbroken trajectory followed by a broken half-trajectory.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7 (the Latour cells
  are manifolds with corners, and their fundamental chains).
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS **80** (1994), §2 (compactified unstable manifolds).
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A.
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))

/-! ### The once-broken half-trajectories as a disjoint union -/

include h hf hc hdense in
/-- Concatenation at the critical point of the summand is an open embedding of the disjoint union
over `z` of the products of the unbroken trajectories from `x` to `z` and the unbroken
half-trajectories leaving `z` into the boundary of `Ū(x)`, with range the once-broken
half-trajectories. -/
private theorem exists_isOpenEmbedding_sigma_compl_prod_compl [Countable ι]
    (x : criticalPoints 𝓘(ℝ, E) f) :
    ∃ F : (Σ z : criticalPoints 𝓘(ℝ, E) f, ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
        ↥(hX.morseLatourCellBoundary c z)ᶜ) → hX.morseLatourCellBoundary c x,
      IsOpenEmbedding F ∧ range F = hX.morseLatourCellFaceInterior hc x ∧
        ∀ r, (F r : hX.morseLatourCell c x) = hX.morseLatourCellComp hc x r.1 (r.2.1, r.2.2) := by
  have hopen (z : criticalPoints 𝓘(ℝ, E) f) :=
    h.isOpenEmbedding_morseLatourCellComp_compl_prod_compl hc hf hdense x z
  refine ⟨fun r ↦ ⟨hX.morseLatourCellComp hc x r.1 (r.2.1, r.2.2),
    hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x r.1) _⟩,
    .of_continuous_injective_isOpenMap (continuous_sigma fun z ↦ (hopen z).continuous)
      ?_ (isOpenMap_sigma.2 fun z ↦ (hopen z).isOpenMap), ?_, fun r ↦ rfl⟩
  · -- Two concatenations of unbroken pieces that agree break at the same point, and there
    -- concatenation is injective.
    rintro ⟨z, r⟩ ⟨z', r'⟩ hrr'
    have hval : hX.morseLatourCellComp hc x z (r.1, r.2) =
        hX.morseLatourCellComp hc x z' (r'.1, r'.2) := congrArg Subtype.val hrr'
    obtain rfl : z = z' := by
      by_contra hzz'
      exact disjoint_left.1 (hX.disjoint_range_morseLatourCellComp_image hc hdense
        (Ne.symm hzz')) ⟨_, hval.symm⟩ ⟨(r.1, r.2), ⟨r.1.property, r.2.property⟩, rfl⟩
    obtain rfl : r = r' := (hopen z).injective (Subtype.ext hval)
    rfl
  · ext w
    rw [mem_morseLatourCellFaceInterior]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, r⟩, rfl⟩
      exact ⟨z, r.1, r.2, r.1.property, r.2.property, rfl⟩
    · rintro ⟨z, a, b, ha, hb, hab⟩
      exact ⟨⟨z, ⟨a, ha⟩, ⟨b, hb⟩⟩, Subtype.ext hab⟩

include h hf hc hdense in
/-- **The once-broken half-trajectories are open in the boundary.** The concatenations at some
critical point `z` of an unbroken trajectory and an unbroken half-trajectory form an open subset of
the boundary of the Latour cell `Ū(x)`: they are the union of the interiors of the faces, each of
which is open. -/
theorem isOpen_morseLatourCellFaceInterior [Countable ι] (x : criticalPoints 𝓘(ℝ, E) f) :
    IsOpen (hX.morseLatourCellFaceInterior hc x) := by
  obtain ⟨F, hF, hrange, -⟩ := h.exists_isOpenEmbedding_sigma_compl_prod_compl hf hc hdense x
  exact hrange ▸ hF.isOpen_range

include h hf hc hdense in
/-- **The once-broken half-trajectories form a disjoint union of products.** The concatenations at
some critical point `z` of an unbroken trajectory and an unbroken half-trajectory, a subspace of
the boundary of the Latour cell `Ū(x)`, are homeomorphic to the disjoint union over `z` of the
products of the unbroken trajectories from `x` to `z` and the unbroken half-trajectories leaving
`z`, through concatenation at `z`. -/
theorem exists_homeomorph_sigma_morseLatourCellFaceInterior [Countable ι]
    (x : criticalPoints 𝓘(ℝ, E) f) :
    ∃ Φ : (Σ z : criticalPoints 𝓘(ℝ, E) f, ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
        ↥(hX.morseLatourCellBoundary c z)ᶜ) ≃ₜ hX.morseLatourCellFaceInterior hc x,
      ∀ r, (((Φ r : hX.morseLatourCellBoundary c x) : hX.morseLatourCell c x)) =
        hX.morseLatourCellComp hc x r.1 (r.2.1, r.2.2) := by
  obtain ⟨F, hF, hrange, hFr⟩ := h.exists_isOpenEmbedding_sigma_compl_prod_compl hf hc hdense x
  exact ⟨hF.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange), hFr⟩

/-! ### The half-trajectories broken more than once -/

include h hf hc in
/-- **A half-trajectory broken more than once breaks first at `z` and again after `z`.** A boundary
point of the Latour cell `Ū(x)` that is not the concatenation of an unbroken trajectory and an
unbroken half-trajectory is the concatenation `a ⋆ b` at a critical point `z` of an unbroken
trajectory `a` from `x` to `z` and a broken half-trajectory `b` leaving `z`, so that
`0 < ind z < ind x`. -/
theorem exists_morseLatourCellComp_eq_of_notMem_morseLatourCellFaceInterior
    {x : criticalPoints 𝓘(ℝ, E) f} {w : hX.morseLatourCellBoundary c x}
    (hw : w ∉ hX.morseLatourCellFaceInterior hc x) :
    ∃ (z : criticalPoints 𝓘(ℝ, E) f) (a : hX.morseBrokenTrajectorySpace c x z)
      (b : hX.morseLatourCell c z),
      manifoldMorseIndex 𝓘(ℝ, E) f z < manifoldMorseIndex 𝓘(ℝ, E) f x ∧
      0 < manifoldMorseIndex 𝓘(ℝ, E) f z ∧
      a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z ∧ b ∈ hX.morseLatourCellBoundary c z ∧
      hX.morseLatourCellComp hc x z (a, b) = w := by
  obtain ⟨z, a, b, ha, hab⟩ :=
    hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc w.property
  -- The half-trajectory is broken, since `w` is not broken exactly once.
  have hb : b ∈ hX.morseLatourCellBoundary c z := by
    by_contra hb
    rw [mem_morseLatourCellFaceInterior] at hw
    exact hw ⟨z, a, b, ha, hb, hab⟩
  -- A nonempty boundary needs a positive index.
  have hz : 0 < manifoldMorseIndex 𝓘(ℝ, E) f z := by
    by_contra hz
    rw [h.morseLatourCellBoundary_eq_empty_of_manifoldMorseIndex_eq_zero hc hf (by omega)] at hb
    exact hb
  exact ⟨z, a, b, h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property, hz, ha,
    hb, hab⟩

end Charts

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
