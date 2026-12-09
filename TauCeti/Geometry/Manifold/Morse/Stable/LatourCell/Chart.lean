/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Collar
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import TauCeti.Geometry.Manifold.Boundary.Collar.Arc
import TauCeti.Geometry.Manifold.Instances.EuclideanProd
import TauCeti.Geometry.Manifold.Instances.Sigma
import TauCeti.Geometry.Manifold.ModelTransport.Finrank
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Collar
import TauCeti.Topology.OpenPartialHomeomorph.TwoArcs

/-!
# Charts on the boundaries of the Latour cells

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and record broken half-trajectories on countably many
levels `c i` that avoid the critical values and are dense between any two of them. The Latour cell
`Ū(x)` of a critical point `x` (`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`), the
compactified unstable manifold, has the boundary `∂Ū(x)` of the half-trajectories that break
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBoundary`), the union of the faces, the images of
the composition maps `κ : L(x, z) × Ū(z) → Ū(x)`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellComp`). Representing cell chain systems of the
Latour cells (`IsMorseSmale.exists_cellChainSystem_isRepresenting_of_subsingleton_units`) ask for
`∂Ū(x)` to be a topological manifold of dimension `ind x - 1` and to be collared in `Ū(x)`. This
file supplies the charts in index at most two, as
`TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Interior` and
`TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Corner` do for the trajectory spaces in index
difference at most three.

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
`L(x, z₂)` and the point `t` of the cell `Ū(z₂) = {t}`. The collar of the boundary of the index-one
Latour cell `Ū(z₁)`
(`IsMorseSmale.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one`) and the collar of
the boundary of the index-two trajectory space `L(x, z₂)`
(`IsMorseSmale.isCollared_morseBrokenTrajectorySpaceBoundary`) give an arc in each face, starting
at `w` (`TauCeti.exists_arc_of_isCollared`). Away from `w` the two arcs are broken exactly once, at
`z₁` and at `z₂`, so they meet only at `w`, and together they contain a neighbourhood of `w` in the
boundary. Running along one arc backwards and then along the other is a chart at `w`
(`TauCeti.exists_openPartialHomeomorph_real_mem_source_of_arcs`).

So for `ind x ≤ 2` the boundary `∂Ū(x)` is a topological manifold of dimension `ind x - 1`
(`IsMorseSmale.nonempty_chartedSpace_morseLatourCellBoundary`): empty in index `0`, a finite set of
points in index `1`, and a one-dimensional manifold in index `2`, also at its corners. For a Morse
function all of whose critical points have index at most two, as on a surface, the representing
twisting and cell chain systems therefore exist as soon as the boundaries of the Latour cells are
collared (`IsMorseSmale.exists_isRepresenting_and_exists_cellChainSystem_isRepresenting_of_le_two`).
From index two on the boundary has corners, and those collars are not treated here.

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
* `nonempty_chartedSpace_morseLatourCellBoundary`: in index at most two, the boundary of a Latour
  cell is a topological manifold of dimension `ind x - 1`.
* `exists_isRepresenting_and_exists_cellChainSystem_isRepresenting_of_le_two`: representing
  twisting and cell chain systems from the collars alone, when every index is at most two.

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

/-! ### The arcs at a corner -/

include h hf hc hdense in
/-- **The arc of a corner in the face of its first break.** Let `ind z = 1`, `a` a rigid
trajectory from `x` to `z` and `b` a boundary point of the index-one Latour cell `Ū(z)`. Moving the
second factor of `a ⋆ b` into `Ū(z)` along the collar of its boundary is an arc `α` in `∂Ū(x)`,
injective on `[0, 1/2]`, made of half-trajectories broken exactly once at positive depth, with open
image of `(0, 1/2)`, and containing all the points `a ⋆ b'` with `b'` in some neighbourhood of
`b`. -/
private theorem exists_arc_left [Countable ι] {x z : criticalPoints 𝓘(ℝ, E) f}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + 1)
    (hz : manifoldMorseIndex 𝓘(ℝ, E) f z = 1)
    {a : hX.morseBrokenTrajectorySpace c x z}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z) {b : hX.morseLatourCell c z}
    (hb : b ∈ hX.morseLatourCellBoundary c z) :
    ∃ α : ℝ → hX.morseLatourCellBoundary c x, Continuous α ∧
      (α 0 : hX.morseLatourCell c x) = hX.morseLatourCellComp hc x z (a, b) ∧
      InjOn α (Icc 0 (1 / 2)) ∧
      (∀ s ∈ Ioc (0 : ℝ) (1 / 2), (α s : hX.morseLatourCell c x) ∈
        hX.morseLatourCellComp hc x z ''
          ((hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×ˢ (hX.morseLatourCellBoundary c z)ᶜ)) ∧
      IsOpen (α '' Ioo 0 (1 / 2)) ∧
      ∃ O : Set (hX.morseLatourCell c z), IsOpen O ∧ b ∈ O ∧
        ∀ p : hX.morseLatourCellBoundary c x,
          (p : hX.morseLatourCell c x) ∈ hX.morseLatourCellComp hc x z '' ({a} ×ˢ O) →
            p ∈ α '' Ico 0 (1 / 2) := by
  have := (h.finite_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one hf hc hz).to_subtype
  have := h.finite_morseBrokenTrajectorySpace_of_eq_add_one hf (c := c) hxz
  -- Concatenation after the isolated `a` is open on the unbroken half-trajectories.
  obtain ⟨α, hαc, hα0, hαi, hα₁, hαo, O, hO, hbO, hαO⟩ := exists_arc_of_isCollared
    (h.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one hf hc hz (hdense z)) hb
    (Φ := fun v ↦ ⟨hX.morseLatourCellComp hc x z (a, v),
      hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x z) _⟩)
    (((map_continuous _).comp (continuous_const.prodMk continuous_id)).subtype_mk _)
    (fun v v' hv ↦ (Prod.mk.inj ((hX.injective_morseLatourCellComp hc _ _)
      (congrArg Subtype.val hv))).2) fun U hU ↦ by
      convert (h.isOpenEmbedding_morseLatourCellComp_compl_prod_compl hc hf hdense
        x z).isOpenMap _ ((isOpen_discrete {(⟨a, ha⟩ : ↥(hX.morseBrokenTrajectorySpaceBoundary
          c x z)ᶜ)}).prod hU) using 1
      rw [singleton_prod, image_image]
      exact image_congr fun _ _ ↦ Subtype.ext (by simp only [domRestrict_apply])
  refine ⟨α, hαc, congrArg Subtype.val hα0, hαi, fun s hs ↦ ?_, hαo, O, hO, hbO, ?_⟩
  · obtain ⟨v, hv, hvs⟩ := hα₁ s hs
    exact ⟨(a, v), ⟨ha, hv⟩, congrArg Subtype.val hvs⟩
  · rintro p ⟨⟨a', v⟩, ⟨rfl, hv⟩, hp⟩
    exact hαO ⟨v, hv, Subtype.ext hp⟩

include h hf hc hdense in
/-- **The arc of a corner in the face of its last break.** Let `ind x = ind z + 2` and
`ind z = 0`, `v` a boundary point of the one-dimensional trajectory space `L(x, z)` and `t` the
point of `Ū(z)`. Moving the first factor of `v ⋆ t` into `L(x, z)` along the collar of its boundary
is an arc `β` in `∂Ū(x)`, injective on `[0, 1/2]`, made of half-trajectories broken exactly once at
positive depth, with open image of `(0, 1/2)`, and containing all the points `v' ⋆ t` with `v'` in
some neighbourhood of `v`. -/
private theorem exists_arc_right [Countable ι] {x z : criticalPoints 𝓘(ℝ, E) f}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + 2)
    (hz : manifoldMorseIndex 𝓘(ℝ, E) f z = 0)
    {v : hX.morseBrokenTrajectorySpace c x z}
    (hv : v ∈ hX.morseBrokenTrajectorySpaceBoundary c x z) (t : hX.morseLatourCell c z) :
    ∃ β : ℝ → hX.morseLatourCellBoundary c x, Continuous β ∧
      (β 0 : hX.morseLatourCell c x) = hX.morseLatourCellComp hc x z (v, t) ∧
      InjOn β (Icc 0 (1 / 2)) ∧
      (∀ s ∈ Ioc (0 : ℝ) (1 / 2), (β s : hX.morseLatourCell c x) ∈
        hX.morseLatourCellComp hc x z ''
          ((hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×ˢ (hX.morseLatourCellBoundary c z)ᶜ)) ∧
      IsOpen (β '' Ioo 0 (1 / 2)) ∧
      ∃ O : Set (hX.morseBrokenTrajectorySpace c x z), IsOpen O ∧ v ∈ O ∧
        ∀ p : hX.morseLatourCellBoundary c x,
          (p : hX.morseLatourCell c x) ∈ hX.morseLatourCellComp hc x z '' (O ×ˢ {t}) →
            p ∈ β '' Ico 0 (1 / 2) := by
  have := h.discreteTopology_morseBrokenTrajectorySpaceBoundary hc hf hdense hxz.le
  -- The cell `Ū(z)` of the index-zero point `z` is a point, outside its empty boundary.
  have ht : t ∉ hX.morseLatourCellBoundary c z := by
    rw [h.morseLatourCellBoundary_eq_empty_of_manifoldMorseIndex_eq_zero hc hf hz]
    exact notMem_empty _
  have : Subsingleton (hX.morseLatourCell c z) := (subsingleton_coe _).2 <| by
    rw [hX.morseLatourCell_eq_singleton_of_manifoldMorseIndex_eq_zero hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property) hz]
    exact subsingleton_singleton
  -- Concatenation before the isolated `t` is open on the unbroken trajectories.
  obtain ⟨β, hβc, hβ0, hβi, hβ₁, hβo, O, hO, hvO, hβO⟩ := exists_arc_of_isCollared
    (h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc (hdense x z) hxz) hv
    (Φ := fun u ↦ ⟨hX.morseLatourCellComp hc x z (u, t),
      hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x z) _⟩)
    (((map_continuous _).comp (continuous_id.prodMk continuous_const)).subtype_mk _)
    (fun u u' hu ↦ (Prod.mk.inj ((hX.injective_morseLatourCellComp hc _ _)
      (congrArg Subtype.val hu))).1) fun U hU ↦ by
      convert (h.isOpenEmbedding_morseLatourCellComp_compl_prod_compl hc hf hdense
        x z).isOpenMap _ (hU.prod (isOpen_discrete {(⟨t, ht⟩ :
          ↥(hX.morseLatourCellBoundary c z)ᶜ)})) using 1
      rw [prod_singleton, image_image]
      exact image_congr fun _ _ ↦ Subtype.ext (by simp only [domRestrict_apply])
  refine ⟨β, hβc, congrArg Subtype.val hβ0, hβi, fun s hs ↦ ?_, hβo, O, hO, hvO, ?_⟩
  · obtain ⟨u, hu, hus⟩ := hβ₁ s hs
    exact ⟨(u, t), ⟨hu, ht⟩, congrArg Subtype.val hus⟩
  · rintro p ⟨⟨u, t'⟩, ⟨hu, rfl⟩, hp⟩
    exact hβO ⟨u, hu, Subtype.ext hp⟩

include h hf hc hdense in
/-- **Near a corner the boundary lies in the two faces through it.** For a corner
`w = a ⋆ (r ⋆ t)` of the boundary of a Latour cell, with `ind z₁ = 1` and `ind z₂ = 0`, and
neighbourhoods `O₁` of `r ⋆ t` in `Ū(z₁)` and `O₂` of `a ⋆ r` in `L(x, z₂)`, the boundary points
`a ⋆ b'` with `b' ∈ O₁` and `v' ⋆ t` with `v' ∈ O₂` form a neighbourhood of `w` in `∂Ū(x)`: the
other faces and the parts of these two faces away from `(a, r ⋆ t)` and `(a ⋆ r, t)` form a closed
set missing `w`. -/
private theorem mem_nhds_of_corner [Countable ι] {x z₁ z₂ : criticalPoints 𝓘(ℝ, E) f}
    (hxz₁ : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z₁ + 1)
    (hz₁ : manifoldMorseIndex 𝓘(ℝ, E) f z₁ = 1) (hz₂ : manifoldMorseIndex 𝓘(ℝ, E) f z₂ = 0)
    {a : hX.morseBrokenTrajectorySpace c x z₁} {r : hX.morseBrokenTrajectorySpace c z₁ z₂}
    {t : hX.morseLatourCell c z₂}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z₁)
    (hr : r ∉ hX.morseBrokenTrajectorySpaceBoundary c z₁ z₂)
    {O₁ : Set (hX.morseLatourCell c z₁)} (hO₁ : IsOpen O₁)
    (hu : hX.morseLatourCellComp hc z₁ z₂ (r, t) ∈ O₁)
    {O₂ : Set (hX.morseBrokenTrajectorySpace c x z₂)} (hO₂ : IsOpen O₂)
    (hv : hX.morseBrokenTrajectorySpaceComp hc x z₁ z₂ (a, r) ∈ O₂)
    {w : hX.morseLatourCellBoundary c x}
    (hw : hX.morseLatourCellComp hc x z₁ (a, hX.morseLatourCellComp hc z₁ z₂ (r, t)) = w) :
    {p : hX.morseLatourCellBoundary c x | (p : hX.morseLatourCell c x) ∈
      hX.morseLatourCellComp hc x z₁ '' ({a} ×ˢ O₁) ∪
        hX.morseLatourCellComp hc x z₂ '' (O₂ ×ˢ {t})} ∈ 𝓝 w := by
  have := hf.finite_criticalPoints.to_subtype
  have hreg := mfderiv_ne_zero_of_apply_eq hc
  have := h.compactSpace_morseLatourCell hf hreg z₁
  have := h.compactSpace_morseLatourCell hf hreg z₂
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc x z₁
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc x z₂
  have := h.finite_morseBrokenTrajectorySpace_of_eq_add_one hf (c := c) hxz₁
  have : Subsingleton (hX.morseLatourCell c z₂) := (subsingleton_coe _).2 <| by
    rw [hX.morseLatourCell_eq_singleton_of_manifoldMorseIndex_eq_zero hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 z₂.property) hz₂]
    exact subsingleton_singleton
  -- The closed set of the boundary points away from the corner.
  set K : Set (hX.morseLatourCell c x) :=
    (⋃ z ∈ ({z₁, z₂}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f)), range (hX.morseLatourCellComp hc x z)) ∪
    hX.morseLatourCellComp hc x z₁ '' ({a} ×ˢ O₁)ᶜ ∪
    hX.morseLatourCellComp hc x z₂ '' (O₂ ×ˢ {t})ᶜ
  have hK : IsClosed K :=
    (((Set.toFinite _).isClosed_biUnion fun z _ ↦
      h.isClosed_range_morseLatourCellComp hc hf x z).union
      (((isOpen_discrete {a}).prod hO₁).isClosed_compl.isCompact.image
        (map_continuous _)).isClosed).union
      ((hO₂.prod (isOpen_discrete {t})).isClosed_compl.isCompact.image
        (map_continuous _)).isClosed
  -- The corner lies on the faces of `z₁` and `z₂` only, and there at `(a, r ⋆ t)` and `(a ⋆ r, t)`.
  have hwK : (w : hX.morseLatourCell c x) ∉ K := by
    rintro ((hK₀ | ⟨q, hq, hqw⟩) | ⟨q, hq, hqw⟩)
    · obtain ⟨z, hz, q, hq⟩ := mem_iUnion₂.1 hK₀
      rw [← hw] at hq
      rcases eq_or_eq_of_morseLatourCellComp_eq h hf hc hdense hz₁ ha hr hq
        with rfl | rfl <;> simp at hz
    · rw [← hw] at hqw
      obtain rfl := hX.injective_morseLatourCellComp hc _ _ hqw
      exact hq ⟨rfl, hu⟩
    · rw [← hw, ← hX.morseLatourCellComp_assoc hc] at hqw
      obtain rfl := hX.injective_morseLatourCellComp hc _ _ hqw
      exact hq ⟨hv, rfl⟩
  refine Filter.mem_of_superset ((hK.isOpen_compl.preimage continuous_subtypeVal).mem_nhds hwK) ?_
  -- Off `K`, a boundary point lies on the face of `z₁` in `{a} × O₁` or on that of `z₂` in
  -- `O₂ × {t}`.
  intro p hp
  obtain ⟨z, q, hq⟩ :=
    mem_iUnion.1 ((hX.morseLatourCellBoundary_eq_iUnion_range hc x (hdense x)).subset p.property)
  by_cases hz : z ∈ ({z₁, z₂} : Set (criticalPoints 𝓘(ℝ, E) f))
  · rcases hz with hz | hz
    · subst z
      by_contra hqO
      exact hp (Or.inl (Or.inr ⟨q, fun hq' ↦ hqO (Or.inl ⟨q, hq', hq⟩), hq⟩))
    · rw [mem_singleton_iff] at hz
      subst z
      by_contra hqO
      exact hp (Or.inr ⟨q, fun hq' ↦ hqO (Or.inr ⟨q, hq', hq⟩), hq⟩)
  · refine absurd (Or.inl (Or.inl ?_)) hp
    exact mem_iUnion₂.2 ⟨z, hz, q, hq⟩

/-! ### The chart at a corner -/

include h hf hc hdense in
/-- **The boundary is a one-dimensional manifold at a corner.** In index two, a boundary point of
the Latour cell `Ū(x)` broken more than once lies in the source of an open partial homeomorphism
from `∂Ū(x)` to `ℝ`: the arcs of the two faces through it form a chart. -/
private theorem exists_openPartialHomeomorph_real_mem_source [Countable ι]
    {x : criticalPoints 𝓘(ℝ, E) f} (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 2)
    {w : hX.morseLatourCellBoundary c x} (hw : w ∉ hX.morseLatourCellFaceInterior hc x) :
    ∃ e : OpenPartialHomeomorph (hX.morseLatourCellBoundary c x) ℝ, w ∈ e.source := by
  obtain ⟨z₁, z₂, a, r, t, hz₁, hz₂, ha, hr, hw'⟩ :=
    h.exists_morseLatourCellComp_eq_of_manifoldMorseIndex_eq_two hf hc hx hw
  have hz₁₂ : z₁ ≠ z₂ := fun he ↦ by rw [he] at hz₁; omega
  obtain ⟨α, hαc, hα0, hαi, hα₁, hαo, O₁, hO₁, hu, hαO⟩ := exists_arc_left h hf hc hdense
    (by omega) hz₁ ha (hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense z₁ z₂) (r, t))
  obtain ⟨β, hβc, hβ0, hβi, hβ₁, hβo, O₂, hO₂, hv, hβO⟩ := exists_arc_right h hf hc hdense
    (by omega) hz₂ (hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc
      hdense x z₁ z₂ (a, r)) t
  have hα0' : α 0 = w := Subtype.ext (hα0.trans hw')
  have hβ0' : β 0 = w := Subtype.ext <| hβ0.trans <| by
    rw [hX.morseLatourCellComp_assoc hc, hw']
  -- Away from the corner the arcs are broken exactly once, at `z₁` and at `z₂`, so they do not
  -- meet.
  have hαβ : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), ∀ s' ∈ Ioc (0 : ℝ) (1 / 2), α s ≠ β s' :=
    fun s hs s' hs' hss' ↦ disjoint_left.1
      (hX.disjoint_range_morseLatourCellComp_image hc hdense hz₁₂.symm)
      (image_subset_range _ _ (hβ₁ s' hs')) (congrArg Subtype.val hss' ▸ hα₁ s hs)
  -- Together they contain a neighbourhood of the corner.
  have hn : α '' Ico 0 (1 / 2) ∪ β '' Ico 0 (1 / 2) ∈ 𝓝 (α 0) :=
    hα0' ▸ Filter.mem_of_superset (mem_nhds_of_corner h hf hc hdense (by omega) hz₁ hz₂ ha hr hO₁
      hu hO₂ hv hw') fun p hp ↦ hp.elim (fun hp ↦ Or.inl (hαO p hp)) fun hp ↦ Or.inr (hβO p hp)
  obtain ⟨e, he⟩ := exists_openPartialHomeomorph_real_mem_source_of_arcs hαc hβc
    (hβ0'.trans hα0'.symm) hαi hβi hαβ hαo hβo hn
  exact ⟨e, hα0' ▸ he⟩

/-! ### The boundary is a manifold -/

include h hf hc hdense in
/-- **In index at most two, the boundary of a Latour cell is a manifold of dimension `ind x - 1`.**
For countably many levels, dense between the critical values and none of which is a critical
value, if `ind x ≤ 2` then the boundary `∂Ū(x)` of the Latour cell of `x` is a topological manifold
modelled on `ℝᵈ`, `d + 1 = ind x`. In index one it is a finite set of points; in index two it is a
one-dimensional manifold, also at the half-trajectories broken twice, where two faces meet. When
`ind x = 0` it is empty, and every `d` serves. -/
theorem nonempty_chartedSpace_morseLatourCellBoundary [Countable ι]
    {x : criticalPoints 𝓘(ℝ, E) f} {d : ℕ} (hx : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ 2)
    (hd : 0 < manifoldMorseIndex 𝓘(ℝ, E) f x → d + 1 = manifoldMorseIndex 𝓘(ℝ, E) f x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) (hX.morseLatourCellBoundary c x)) := by
  rcases (by omega : manifoldMorseIndex 𝓘(ℝ, E) f x = 0 ∨
    manifoldMorseIndex 𝓘(ℝ, E) f x = 1 ∨ manifoldMorseIndex 𝓘(ℝ, E) f x = 2) with h₀ | h₁ | h₂
  · -- In index zero the boundary is empty.
    have := h.isEmpty_morseLatourCellBoundary_of_manifoldMorseIndex_eq_zero hc hf h₀
    exact ⟨ChartedSpace.empty _ _⟩
  · -- In index one the boundary is finite, hence discrete.
    obtain rfl : d = 0 := by omega
    have := (h.finite_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one hf hc h₁).to_subtype
    exact ⟨ChartedSpace.ofDiscreteTopology⟩
  -- In index two, chart the once-broken half-trajectories by the charts of their open subspace,
  -- and the corners by the arcs of the two faces through them.
  obtain rfl : d = 1 := by omega
  obtain ⟨C⟩ := h.nonempty_chartedSpace_morseLatourCellFaceInterior hf hc hdense (x := x) (d := 1)
    fun _ ↦ by omega
  have hU := (h.isOpen_morseLatourCellFaceInterior hf hc hdense x).isOpenEmbedding_subtypeVal
  let e₁ : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm.toHomeomorph
  have hchart (p : hX.morseLatourCellBoundary c x) :
      ∃ e : OpenPartialHomeomorph (hX.morseLatourCellBoundary c x) (EuclideanSpace ℝ (Fin 1)),
        p ∈ e.source := by
    by_cases hp : p ∈ hX.morseLatourCellFaceInterior hc x
    · exact ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) (⟨p, hp⟩ :
        hX.morseLatourCellFaceInterior hc x)).lift_openEmbedding hU,
        ⟨⟨p, hp⟩, mem_chart_source _ _, rfl⟩⟩
    · obtain ⟨e, he⟩ := h.exists_openPartialHomeomorph_real_mem_source hf hc hdense h₂ hp
      exact ⟨e.trans e₁.toOpenPartialHomeomorph, by simpa using he⟩
  choose e he using hchart
  exact ⟨{
    atlas := range e
    chartAt := e
    mem_chart_source := he
    chart_mem_atlas := mem_range_self }⟩

end Charts

/-! ### Representing chain systems in index at most two -/

section Representing

-- The representing chain systems are stated for spaces and levels in the lowest universe.
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))

include h hf hc hdense in
/-- **Representing twisting and cell chain systems from the collars, in index at most two.** Suppose
that every critical point has Morse index at most two, as for every Morse function on a surface,
and let `k` be a commutative ring whose only unit is `1`, such as `ZMod 2`. If the boundary `∂Ū(x)`
of the Latour cell of every critical point `x` of positive Morse index is collared, then some
twisting chain system on the trajectory spaces represents their fundamental classes relative to the
boundaries, and some cell chain system over it represents the fundamental classes of the Latour
cells relative to their boundaries: the boundaries are manifolds of dimension `ind x - 1`
(`IsMorseSmale.nonempty_chartedSpace_morseLatourCellBoundary`). -/
theorem exists_isRepresenting_and_exists_cellChainSystem_isRepresenting_of_le_two [Countable ι]
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] (k : Type) [CommRing k] [Subsingleton kˣ]
    (hind : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x ≤ 2)
    (hcol : ∀ x : criticalPoints 𝓘(ℝ, E) f, 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      IsCollared (Subtype.val : ↥(hX.morseLatourCellBoundary c x) → hX.morseLatourCell c x)) :
    ∃ μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      (∀ x y : criticalPoints 𝓘(ℝ, E) f,
        manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
          IsFundamentalClassRel (μ x y)) ∧
      ∃ S : TwistingChainSystem
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
          (hX.morseBrokenTrajectorySpaceComp hc) k,
        TwistingChainSystem.IsRepresenting
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (ι := hX.morseBrokenTrajectorySpaceComp hc)
          (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ ∧
        ∃ ν : ∀ x : criticalPoints 𝓘(ℝ, E) f,
            ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
              (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology
              (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
          (∀ x, IsFundamentalClassRel (ν x)) ∧
          ∃ Γ : CellChainSystem
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellComp hc) S,
            CellChainSystem.IsRepresenting
              (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
              (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν :=
  h.exists_isRepresenting_and_exists_cellChainSystem_isRepresenting hf hc hdense k
    (fun x y ↦ by have := hind x; omega)
    (fun x hx ↦ h.nonempty_chartedSpace_morseLatourCellBoundary hf hc hdense (hind x)
      fun _ ↦ by omega)
    hcol

end Representing

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
