/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Collar
import TauCeti.Geometry.Manifold.Instances.EuclideanProd
import TauCeti.Geometry.Manifold.Instances.Sigma
import TauCeti.Geometry.Manifold.ModelTransport.Finrank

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
of the half-trajectories broken exactly once, and the half-trajectories broken more than once in
index two.

**The once-broken half-trajectories.** In every index, the part of the boundary made of the
half-trajectories broken exactly once
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellFaceInterior`) is open in the boundary
(`IsMorseSmale.isOpen_morseLatourCellFaceInterior`), and it is the disjoint
union over the critical points `z` of the products of the unbroken trajectories from `x` to `z`
with the unbroken half-trajectories leaving `z`
(`IsMorseSmale.exists_homeomorph_sigma_morseLatourCellFaceInterior`), since the interior of a face
misses every other face. These form manifolds of dimensions `ind x - ind z - 1` and `ind z`, so the
once-broken half-trajectories form a manifold of dimension `ind x - 1`
(`IsMorseSmale.nonempty_chartedSpace_morseLatourCellFaceInterior`).

**The corners in index two.** Let `ind x = 2`. A half-trajectory of `∂Ū(x)` broken more than once
is `w = a ⋆ (r ⋆ t)`, for a rigid trajectory `a` from `x` to a critical point `z₁` of index `1`,
a rigid trajectory `r` from `z₁` to a critical point `z₂` of index `0`, and the constant
half-trajectory `t` at `z₂`
(`IsMorseSmale.exists_morseLatourCellComp_eq_of_manifoldMorseIndex_eq_two`). So `w` lies on two
faces, and on no other
(`IsMorseSmale.eq_or_eq_of_morseLatourCellComp_eq`): on the face `L(x, z₁) × Ū(z₁)` of `z₁`, as
the pair of the rigid `a` and the boundary point `r ⋆ t` of the index-one cell `Ū(z₁)`, and on the
face `L(x, z₂) × Ū(z₂)` of `z₂`, as the pair of the boundary point `a ⋆ r` of the one-dimensional
`L(x, z₂)` and the point `t` of the cell `Ū(z₂) = {t}`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `isOpen_morseLatourCellFaceInterior`: the once-broken half-trajectories are open in the boundary.
* `exists_homeomorph_sigma_morseLatourCellFaceInterior`: they form the disjoint union of the
  products of the spaces of their unbroken components.
* `nonempty_chartedSpace_morseLatourCellFaceInterior`: they form a manifold of dimension
  `ind x - 1`.
* `exists_morseLatourCellComp_eq_of_notMem_morseLatourCellFaceInterior`: a half-trajectory broken
  more than once is an unbroken trajectory followed by a broken half-trajectory.
* `exists_morseLatourCellComp_eq_of_manifoldMorseIndex_eq_two`: in index two, such a corner is
  `a ⋆ (r ⋆ t)` for rigid trajectories `a`, `r` and a constant half-trajectory `t`.
* `eq_or_eq_of_morseLatourCellComp_eq`: a corner lies only on the faces of its two breaks.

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

/-! ### Charts on the once-broken half-trajectories -/

include h hf hc hdense in
/-- The product of the unbroken trajectories from `x` to `z` and the unbroken half-trajectories
leaving `z` is a manifold of dimension `ind x - 1`. When it is empty every dimension serves. -/
private theorem nonempty_chartedSpace_compl_prod_compl [Countable ι]
    {x z : criticalPoints 𝓘(ℝ, E) f} {d : ℕ}
    (hd : 0 < manifoldMorseIndex 𝓘(ℝ, E) f x → d + 1 = manifoldMorseIndex 𝓘(ℝ, E) f x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      (↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ × ↥(hX.morseLatourCellBoundary c z)ᶜ)) := by
  rcases isEmpty_or_nonempty (↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
      ↥(hX.morseLatourCellBoundary c z)ᶜ) with hP | ⟨a, -⟩
  · exact ⟨ChartedSpace.empty _ _⟩
  -- The first factor is nonempty, so the index drops from `x` to `z`.
  have hxz := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.val.property
  have hd' := hd (by omega)
  set d₁ := manifoldMorseIndex 𝓘(ℝ, E) f x - manifoldMorseIndex 𝓘(ℝ, E) f z - 1
  set d₂ := manifoldMorseIndex 𝓘(ℝ, E) f z
  obtain ⟨C₁⟩ := h.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf hc hdense
    (x := x) (y := z) (d := d₁) fun _ ↦ by omega
  obtain ⟨C₂⟩ := hX.nonempty_chartedSpace_compl_morseLatourCellBoundary (c := c) hf z
  -- The product is charted on `ℝ^(d₁ + d₂)`, which is a copy of `ℝ^d`.
  let := C₁
  let := C₂
  let := prodEuclideanChartedSpace (𝕜 := ℝ) (n := d₁) (m := d₂)
    (M := ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ)
    (N := ↥(hX.morseLatourCellBoundary c z)ᶜ)
  exact ⟨ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d₁ + d₂))) _
    (by simp only [finrank_euclideanSpace_fin]; omega)⟩

include h hf hc hdense in
/-- **The once-broken half-trajectories form a manifold of dimension `ind x - 1`.** For countably
many levels, dense between the critical values and none of which is a critical value, the
concatenations at some critical point `z` of an unbroken trajectory and an unbroken
half-trajectory, a subspace of the boundary of the Latour cell `Ū(x)`, form a topological manifold
modelled on `ℝᵈ`, `d + 1 = ind x`. It is the disjoint union over `z` of products of manifolds of
dimensions `ind x - ind z - 1` and `ind z`. When `ind x = 0` it is empty, and every `d` serves. -/
theorem nonempty_chartedSpace_morseLatourCellFaceInterior [Countable ι]
    {x : criticalPoints 𝓘(ℝ, E) f} {d : ℕ}
    (hd : 0 < manifoldMorseIndex 𝓘(ℝ, E) f x → d + 1 = manifoldMorseIndex 𝓘(ℝ, E) f x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) (hX.morseLatourCellFaceInterior hc x)) := by
  obtain ⟨Φ, -⟩ := h.exists_homeomorph_sigma_morseLatourCellFaceInterior hf hc hdense x
  -- Chart each summand on `ℝ^d`; these instances give the disjoint union its charts
  -- (`ChartedSpace.sigma`), which `Φ` transports to the once-broken half-trajectories.
  let : ∀ z : criticalPoints 𝓘(ℝ, E) f, ChartedSpace (EuclideanSpace ℝ (Fin d))
      (↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ × ↥(hX.morseLatourCellBoundary c z)ᶜ) :=
    fun _ ↦ (h.nonempty_chartedSpace_compl_prod_compl hf hc hdense hd).some
  exact ⟨Φ.chartedSpace⟩

/-! ### The corners in index two -/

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

include h hf hc in
/-- **In index two, a half-trajectory broken more than once breaks twice.** For `ind x = 2` it is
`a ⋆ (r ⋆ t)` for rigid trajectories `a` from `x` to a critical point `z₁` of index `1` and `r`
from `z₁` to a critical point `z₂` of index `0`, and a half-trajectory `t` leaving `z₂`, which is
constant since `Ū(z₂)` is a point. -/
theorem exists_morseLatourCellComp_eq_of_manifoldMorseIndex_eq_two
    {x : criticalPoints 𝓘(ℝ, E) f} (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 2)
    {w : hX.morseLatourCellBoundary c x} (hw : w ∉ hX.morseLatourCellFaceInterior hc x) :
    ∃ (z₁ z₂ : criticalPoints 𝓘(ℝ, E) f) (a : hX.morseBrokenTrajectorySpace c x z₁)
      (r : hX.morseBrokenTrajectorySpace c z₁ z₂) (t : hX.morseLatourCell c z₂),
      manifoldMorseIndex 𝓘(ℝ, E) f z₁ = 1 ∧ manifoldMorseIndex 𝓘(ℝ, E) f z₂ = 0 ∧
      a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z₁ ∧
      r ∉ hX.morseBrokenTrajectorySpaceBoundary c z₁ z₂ ∧
      hX.morseLatourCellComp hc x z₁ (a, hX.morseLatourCellComp hc z₁ z₂ (r, t)) = w := by
  obtain ⟨z₁, a, b, hxz₁, hz₁, ha, hb, hab⟩ :=
    h.exists_morseLatourCellComp_eq_of_notMem_morseLatourCellFaceInterior hf hc hw
  obtain ⟨z₂, r, t, hr, rfl⟩ :=
    hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc hb
  have hz₁z₂ := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf r.property
  exact ⟨z₁, z₂, a, r, t, by omega, by omega, ha, hr, hab⟩

include h hf hc hdense in
/-- **A corner lies only on the faces of its two breaks.** A corner `a ⋆ (r ⋆ t)` of the boundary of
a Latour cell, with `a` and `r` unbroken and `ind z₁ = 1`, lies on the faces of `z₁` and `z₂`
only. -/
theorem eq_or_eq_of_morseLatourCellComp_eq {x z₁ z₂ z : criticalPoints 𝓘(ℝ, E) f}
    (hz₁ : manifoldMorseIndex 𝓘(ℝ, E) f z₁ = 1)
    {a : hX.morseBrokenTrajectorySpace c x z₁} {r : hX.morseBrokenTrajectorySpace c z₁ z₂}
    {t : hX.morseLatourCell c z₂}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z₁)
    (hr : r ∉ hX.morseBrokenTrajectorySpaceBoundary c z₁ z₂)
    {p : hX.morseBrokenTrajectorySpace c x z × hX.morseLatourCell c z}
    (hp : hX.morseLatourCellComp hc x z p =
      hX.morseLatourCellComp hc x z₁ (a, hX.morseLatourCellComp hc z₁ z₂ (r, t))) :
    z = z₁ ∨ z = z₂ := by
  obtain ⟨a', u'⟩ := p
  by_cases ha' : a' ∈ hX.morseBrokenTrajectorySpaceBoundary c x z
  · -- If `a'` is broken, it breaks first at `z₁`, and the rest `r' ⋆ u'` of `p` breaks first at
    -- `z`; this is the break `z₂` of `r ⋆ t`.
    right
    obtain ⟨z', a'', r', ha'', rfl⟩ :=
      hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc ha'
    rw [hX.morseLatourCellComp_assoc hc] at hp
    obtain rfl := (hX.eq_of_morseLatourCellComp_eq hc hdense ha'' ha hp).symm
    have hru := (Prod.mk.inj ((hX.injective_morseLatourCellComp hc _ _) hp)).2
    -- The trajectory `r'` from `z₁` to `z` is rigid, so unbroken.
    have hz₁z := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf r'.property
    have hr' : r' ∉ hX.morseBrokenTrajectorySpaceBoundary c z₁ z := by
      rw [h.morseBrokenTrajectorySpaceBoundary_eq_empty_of_le_add_one hf (by omega)]
      exact notMem_empty _
    exact hX.eq_of_morseLatourCellComp_eq hc hdense hr' hr hru
  · exact Or.inl (hX.eq_of_morseLatourCellComp_eq hc hdense ha' ha hp)

end Charts

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
