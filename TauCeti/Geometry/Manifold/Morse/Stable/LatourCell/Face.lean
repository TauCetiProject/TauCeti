/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Set.Prod
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Basic
public import TauCeti.Topology.Maps.IsEmbedding
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Geometry.Manifold.ModelTransport.Finrank
import TauCeti.Geometry.Manifold.Morse.Stable.Tangent
import TauCeti.Topology.Order.OrderClosed

/-!
# The faces of the Latour cells

Let `f` be a smooth function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient `X`, and record broken half-trajectories on the levels of a family `c` that avoids
the critical values of `f`. The Latour cell `Ū(x)` of a critical point `x`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`) has the boundary `∂Ū(x)` of the broken
half-trajectories that are not unbroken, and concatenation at a critical point `z` gives the
composition maps `κ : L(x, z) × Ū(z) → Ū(x)`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellComp`). This file shows that the boundary is
assembled from faces, the images of these maps, in the way that representing cell chain systems
require (`TauCeti.CellChainSystem.exists_isRepresenting_of_subsingleton_units`), as
`TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Basic` does for the trajectory spaces.

* Every point of `∂Ū(x)` is the concatenation, at its first break `z`, of an unbroken trajectory
  from `x` to `z` and a broken half-trajectory leaving `z`
  (`TauCeti.IsAdaptedPseudoGradient.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary`,
  in `TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Basic`). When the levels are dense
  between the critical values, this first break is unique
  (`TauCeti.IsAdaptedPseudoGradient.eq_of_morseLatourCellComp_eq`).
* The composition maps are embeddings
  (`TauCeti.IsAdaptedPseudoGradient.isEmbedding_morseLatourCellComp`): restricting a record to the
  levels above and below `f z` recovers its two factors.
* The *interior* of the face at `z`, made of the concatenations of an unbroken trajectory and an
  unbroken half-trajectory, meets no face of another critical point
  (`TauCeti.IsAdaptedPseudoGradient.disjoint_range_morseLatourCellComp_image`), and it is exactly
  the part of the boundary outside these other faces
  (`TauCeti.IsAdaptedPseudoGradient.image_morseLatourCellComp_compl_prod_compl`).
* The complement of the boundary, the unbroken half-trajectories, is a copy of the unstable
  manifold of `x`
  (`TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_compl_morseLatourCellBoundary`), so for a
  Morse function it is a manifold of dimension `ind x`
  (`TauCeti.IsAdaptedPseudoGradient.nonempty_chartedSpace_compl_morseLatourCellBoundary`).

Under the Morse–Smale condition and on countably many levels:

* the Latour cells are compact, as closures of the unbroken half-trajectories
  (`IsMorseSmale.closure_morseUnstableRecords`), so the faces are closed
  (`IsMorseSmale.isClosed_range_morseLatourCellComp`), and so is the boundary
  (`IsMorseSmale.isClosed_morseLatourCellBoundary`);
* a cell of index `0` has empty boundary, since the Morse index drops at every break
  (`IsMorseSmale.morseLatourCellBoundary_eq_empty_of_manifoldMorseIndex_eq_zero`);
* concatenation at `z` is an open embedding of the product of the unbroken trajectories and the
  unbroken half-trajectories into the boundary
  (`IsMorseSmale.isOpenEmbedding_morseLatourCellComp_compl_prod_compl`);
* the set of once-broken half-trajectories
  (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellFaceInterior`), the union of the interiors of
  the faces, is open in the boundary (`IsMorseSmale.isOpen_morseLatourCellFaceInterior`), and it is
  the disjoint union over the critical points `z` of the products of the unbroken trajectories from
  `x` to `z` with the unbroken half-trajectories leaving `z`
  (`IsMorseSmale.exists_homeomorph_sigma_morseLatourCellFaceInterior`), since the interior of a face
  misses every other face;
* a boundary point that is not broken exactly once is the concatenation at a critical point `z` of
  an unbroken trajectory from `x` to `z` and a broken half-trajectory leaving `z`, so that
  `0 < ind z < ind x`
  (`IsMorseSmale.exists_morseLatourCellComp_eq_of_notMem_morseLatourCellFaceInterior`);
* the once-broken half-trajectories are dense in the boundary
  (`IsMorseSmale.dense_morseLatourCellFaceInterior`), since a broken half-trajectory is a limit of
  unbroken ones (`IsMorseSmale.dense_compl_morseLatourCellBoundary`).

With the unbroken trajectories and the unbroken half-trajectories as the interiors `O x y` and
`W x`, the facts above are the hypotheses `hj`, `hκj`, `hU` and `hUκ` of
`TauCeti.CellChainSystem.exists_isRepresenting_of_subsingleton_units` for the Latour cells, and
`hUB` follows from the injectivity of the composition maps. The charts of the interiors are
proved here as well. The local generators, the fundamental classes of the cells, and the assembly
of the cell chain systems are in `TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing`.
The collars of the boundaries `∂Ū(x)` and their charts of dimension `ind x - 1`
(`IsMorseSmale.isCollared_morseLatourCellBoundary`,
`IsMorseSmale.nonempty_chartedSpace_morseLatourCellBoundary`) are in
`TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Corner`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `eq_of_morseLatourCellComp_eq`: the first break is unique.
* `isEmbedding_morseLatourCellComp`, `injective_morseLatourCellComp`: the composition maps are
  embeddings.
* `disjoint_range_morseLatourCellComp_image`: the face of `z'` misses the interior of the face of
  `z ≠ z'`.
* `image_morseLatourCellComp_compl_prod_compl`: the interior of a face.
* `morseLatourCellFaceInterior`, `mem_morseLatourCellFaceInterior`: the once-broken
  half-trajectories, the union of the interiors of the faces.
* `exists_homeomorph_compl_morseLatourCellBoundary`: the unbroken half-trajectories form a copy of
  the unstable manifold.
* `eq_of_fst_eq_of_notMem_morseLatourCellBoundary`: so they are determined by their end points.
* `nonempty_chartedSpace_compl_morseLatourCellBoundary`: so they form a manifold of dimension
  `ind x`.
* `contractibleSpace_compl_morseLatourCellBoundary`: and a contractible space.
* `IsMorseSmale.isClosed_range_morseLatourCellComp`,
  `IsMorseSmale.isClosed_morseLatourCellBoundary`: the faces and the boundary are closed.
* `IsMorseSmale.morseLatourCellBoundary_eq_empty_of_manifoldMorseIndex_eq_zero`,
  `IsMorseSmale.isEmpty_morseLatourCellBoundary_of_manifoldMorseIndex_eq_zero`: a cell of index `0`
  has empty boundary.
* `IsMorseSmale.isOpenEmbedding_morseLatourCellComp_compl_prod_compl`: the interiors of the faces
  are open in the boundary.
* `IsMorseSmale.dense_compl_morseLatourCellBoundary`: the unbroken half-trajectories are dense in
  the cell.
* `IsMorseSmale.dense_morseLatourCellFaceInterior`: the interiors of the faces are dense in the
  boundary.
* `IsMorseSmale.isOpen_morseLatourCellFaceInterior`: the once-broken half-trajectories are open in
  the boundary.
* `IsMorseSmale.exists_homeomorph_sigma_morseLatourCellFaceInterior`: they form the disjoint union
  of the products of the spaces of their unbroken components.
* `IsMorseSmale.exists_morseLatourCellComp_eq_of_notMem_morseLatourCellFaceInterior`: a
  half-trajectory broken more than once is an unbroken trajectory followed by a broken
  half-trajectory.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, Section 2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7 (the Latour cells
  and the fibration theorem).
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS **80** (1994), §2 (compactified unstable manifolds).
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

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

/-! ### The composition maps are embeddings -/

/-- **The composition maps of the Latour cells are embeddings.** A concatenation at `z` is the
trajectory on the levels above `f z` and the half-trajectory, with the same end, on the levels
below, so restricting a record to these levels recovers the two factors. -/
theorem isEmbedding_morseLatourCellComp (x z : criticalPoints 𝓘(ℝ, E) f) :
    IsEmbedding (hX.morseLatourCellComp hc x z) := by
  rcases isEmpty_or_nonempty (hX.morseBrokenTrajectorySpace c x z × hX.morseLatourCell c z) with
    h | ⟨a, -⟩
  · exact .of_subsingleton _
  have hzx := value_lt_of_mem_morseBrokenTrajectorySpace a.property
  -- Restriction to the levels above and below `f z`, keeping the end.
  let G (yw : M × (c ⁻¹' Iio (f x) → M)) :
      (c ⁻¹' Ioo (f z) (f x) → M) × (M × (c ⁻¹' Iio (f z) → M)) :=
    (fun i ↦ yw.2 (⟨i, i.property.2⟩ : c ⁻¹' Iio (f x)),
      (yw.1, fun i ↦ yw.2 (⟨i, i.property.trans hzx⟩ : c ⁻¹' Iio (f x))))
  have hG : Continuous G :=
    (continuous_pi fun _ ↦ (continuous_apply _).comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_pi fun _ ↦ (continuous_apply _).comp continuous_snd))
  have hGcomp : (G ∘ Subtype.val) ∘ hX.morseLatourCellComp hc x z =
      Prod.map Subtype.val Subtype.val := by
    funext p
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ (funext fun i ↦ ?_))
    · simp only [Function.comp_apply, coe_morseLatourCellComp_apply, G]
      exact concatUnstableRecords_of_lt _ _ _ (i := (⟨i, i.property.2⟩ : c ⁻¹' Iio (f x)))
        i.property.1
    · simp only [Function.comp_apply, coe_morseLatourCellComp_apply, G, Prod.map_snd]
    · simp only [Function.comp_apply, coe_morseLatourCellComp_apply, G]
      exact concatUnstableRecords_of_gt _ _ _ (i := (⟨i, i.property.trans hzx⟩ : c ⁻¹' Iio (f x)))
        i.property
  exact .of_comp (map_continuous _) (hG.comp continuous_subtypeVal)
    (hGcomp ▸ IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)

/-- **The composition maps of the Latour cells are injective.** So the composition map carries the
boundary `∂L(x, z) × Ū(z) ∪ L(x, z) × ∂Ū(z)` of the product off the image of its interior. -/
theorem injective_morseLatourCellComp (x z : criticalPoints 𝓘(ℝ, E) f) :
    Function.Injective (hX.morseLatourCellComp hc x z) :=
  (hX.isEmbedding_morseLatourCellComp hc x z).injective

/-- **The once-broken half-trajectories** of `∂Ū(x)`, the union over the critical points `z` of the
interiors of the faces: the points of the boundary that are the concatenation at some `z` of an
unbroken trajectory from `x` to `z` and an unbroken half-trajectory leaving `z`. -/
def morseLatourCellFaceInterior (x : criticalPoints 𝓘(ℝ, E) f) :
    Set (hX.morseLatourCellBoundary c x) :=
  {w | ∃ z, (w : hX.morseLatourCell c x) ∈ hX.morseLatourCellComp hc x z ''
    ((hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×ˢ (hX.morseLatourCellBoundary c z)ᶜ)}

/-- A point of `∂Ū(x)` is broken exactly once when it is the concatenation at some `z` of an
unbroken trajectory and an unbroken half-trajectory. -/
theorem mem_morseLatourCellFaceInterior {x : criticalPoints 𝓘(ℝ, E) f}
    {w : hX.morseLatourCellBoundary c x} :
    w ∈ hX.morseLatourCellFaceInterior hc x ↔
      ∃ (z : criticalPoints 𝓘(ℝ, E) f) (a : hX.morseBrokenTrajectorySpace c x z)
        (b : hX.morseLatourCell c z), a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z ∧
        b ∉ hX.morseLatourCellBoundary c z ∧ hX.morseLatourCellComp hc x z (a, b) = w := by
  refine ⟨fun ⟨z, p, ⟨ha, hb⟩, hp⟩ ↦ ⟨z, p.1, p.2, ha, hb, hp⟩, ?_⟩
  rintro ⟨z, a, b, ha, hb, hp⟩
  exact ⟨z, (a, b), ⟨ha, hb⟩, hp⟩

/-- **The unbroken half-trajectories form a copy of the unstable manifold.** Reading off the end
identifies the complement of the boundary of the Latour cell of `x` with `W^u(x)`. -/
theorem exists_homeomorph_compl_morseLatourCellBoundary (x : M) :
    ∃ Φ : ↥(hX.morseLatourCellBoundary c x)ᶜ ≃ₜ hX.flow.unstableSet x,
      ∀ w, (Φ w : M) = ((w : hX.morseLatourCell c x) : M × (c ⁻¹' Iio (f x) → M)).1 := by
  obtain ⟨Φ, hΦ⟩ := hX.exists_homeomorph_morseUnstableRecords (p := x)
    (c := (c ⁻¹' Iio (f x)).domRestrict c) fun i ↦ i.property
  have hsub := hX.morseUnstableRecords_subset_morseBrokenUnstableRecords (p := x)
    (c := (c ⁻¹' Iio (f x)).domRestrict c) fun i ↦ i.property
  refine ⟨
    { toFun w := Φ ⟨w.val.val, notMem_morseLatourCellBoundary.1 w.property⟩
      invFun y := ⟨⟨(Φ.symm y).val, mem_morseLatourCell.2 (hsub (Φ.symm y).property)⟩,
        notMem_morseLatourCellBoundary.2 (Φ.symm y).property⟩
      left_inv w := Subtype.ext <| Subtype.ext <| by dsimp only; rw [Homeomorph.symm_apply_apply]
      right_inv y := Φ.apply_symm_apply y
      continuous_toFun := Φ.continuous.comp
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
      continuous_invFun :=
        ((continuous_subtypeVal.comp Φ.symm.continuous).subtype_mk _).subtype_mk _ },
    fun w ↦ hΦ _⟩

/-- **An unbroken half-trajectory is determined by its end point.** Two unbroken
half-trajectories leaving `x` with the same end point are equal. -/
theorem eq_of_fst_eq_of_notMem_morseLatourCellBoundary {w w' : hX.morseLatourCell c x}
    (hw : w ∉ hX.morseLatourCellBoundary c x) (hw' : w' ∉ hX.morseLatourCellBoundary c x)
    (h : (w : M × (c ⁻¹' Iio (f x) → M)).1 = (w' : M × (c ⁻¹' Iio (f x) → M)).1) : w = w' := by
  obtain ⟨Θ, hΘ⟩ := hX.exists_homeomorph_compl_morseLatourCellBoundary (c := c) x
  exact congrArg Subtype.val (Θ.injective (a₁ := ⟨w, hw⟩) (a₂ := ⟨w', hw'⟩)
    (Subtype.ext (by rw [hΘ, hΘ, h])))

/-- **The unbroken half-trajectories form a manifold of dimension `ind x`.** The complement of the
boundary of the Latour cell of a critical point `x` of a Morse function is a copy of the unstable
manifold of `x` (`TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_compl_morseLatourCellBoundary`),
which is a manifold of dimension the Morse index of `x`
(`TauCeti.IsAdaptedPseudoGradient.exists_unstableSet_isManifold`). -/
theorem nonempty_chartedSpace_compl_morseLatourCellBoundary (hf : IsMorse 𝓘(ℝ, E) f)
    (x : criticalPoints 𝓘(ℝ, E) f) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
      ↥(hX.morseLatourCellBoundary c x)ᶜ) := by
  obtain ⟨L, hL, C, -⟩ :=
    hX.exists_unstableSet_isManifold hf (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
  obtain ⟨Φ, -⟩ := hX.exists_homeomorph_compl_morseLatourCellBoundary (c := c) (x : M)
  -- Change the model of the unstable manifold from `L` to `ℝⁿ`, and carry its charts to the
  -- unbroken half-trajectories.
  let := C
  have hdL : Module.finrank ℝ L =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))) := by
    rw [finrank_euclideanSpace_fin, hL]
  let := ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := L)
    (E' := EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
    (hX.flow.unstableSet (x : M)) hdL
  exact ⟨Φ.symm.chartedSpace⟩

/-- **The unbroken half-trajectories leaving a critical point form a contractible space.** -/
theorem contractibleSpace_compl_morseLatourCellBoundary (hf : IsMorse 𝓘(ℝ, E) f)
    (x : criticalPoints 𝓘(ℝ, E) f) :
    ContractibleSpace ↥(hX.morseLatourCellBoundary c x)ᶜ := by
  obtain ⟨Φ, -⟩ := hX.exists_homeomorph_compl_morseLatourCellBoundary (c := c) (x : M)
  obtain ⟨L, -, j, hj, hrange, -⟩ := hX.exists_isSmoothEmbedding_unstableSet hf
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
  exact ((Φ.trans (Homeomorph.setCongr hrange.symm)).trans
    hj.isEmbedding.toHomeomorph.symm).contractibleSpace

/-! ### The faces of the boundary -/

section Faces

variable (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))

include hdense in
/-- **A face misses the concatenations at a lower critical point that start unbroken.** For
critical points `z' ≠ z` with `f z ≤ f z'`, and levels dense between the critical values, no
concatenation at `z'` is a concatenation at `z` whose first factor is an unbroken trajectory: on a
level between `f z'` and `f x` the first would lie on a broken trajectory ending at `z'` and the
second on an unbroken one ending at `z`. -/
theorem disjoint_range_morseLatourCellComp_image_compl_prod_univ
    {x z' z : criticalPoints 𝓘(ℝ, E) f} (hz : z' ≠ z) (hle : f z ≤ f z') :
    Disjoint (range (hX.morseLatourCellComp hc x z'))
      (hX.morseLatourCellComp hc x z ''
        ((hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×ˢ univ)) := by
  refine disjoint_left.2 ?_
  rintro w ⟨⟨a, b⟩, rfl⟩ ⟨⟨a₀, b₀⟩, ⟨ha₀, -⟩, hw⟩
  rw [mem_compl_iff, mem_morseBrokenTrajectorySpaceBoundary, not_not] at ha₀
  have hxz' := value_lt_of_mem_morseBrokenTrajectorySpace a.property
  have ha := (mem_morseBrokenTrajectorySpace.1 a.property).2
  -- A level between `f z'` and `f x` meets `a` and the unbroken `a₀` at the same point.
  obtain ⟨i, hi⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range hxz' (hdense x z')
  have h₀ := congrFun (congrArg (fun w : hX.morseLatourCell c x ↦
    (w : M × (c ⁻¹' Iio (f x) → M)).2) hw) ⟨i, hi.2⟩
  simp only [coe_morseLatourCellComp_apply] at h₀
  rw [concatUnstableRecords_of_lt _ _ _ (i := ⟨i, hi.2⟩) (hle.trans_lt hi.1),
    concatUnstableRecords_of_lt _ _ _ (i := ⟨i, hi.2⟩) hi.1] at h₀
  exact hX.apply_ne_of_mem_morseBrokenTrajectoryRecords_of_mem_morseTrajectoryRecords_of_le ha
    ha₀ hle (Subtype.coe_injective.ne hz) _ _ h₀.symm

include hdense in
/-- **Distinct open faces are disjoint.** For critical points `z' ≠ z`, and levels dense between
the critical values, no concatenation at `z'` is a concatenation at `z` of an unbroken trajectory
and an unbroken half-trajectory: the face of `z'` misses the interior of the face of `z`. -/
theorem disjoint_range_morseLatourCellComp_image {x z' z : criticalPoints 𝓘(ℝ, E) f}
    (hz : z' ≠ z) :
    Disjoint (range (hX.morseLatourCellComp hc x z'))
      (hX.morseLatourCellComp hc x z ''
        ((hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×ˢ (hX.morseLatourCellBoundary c z)ᶜ)) := by
  rcases le_or_gt (f z) (f z') with hle | hlt
  · -- If `f z ≤ f z'`, the first factor of the concatenation at `z` is unbroken.
    exact (hX.disjoint_range_morseLatourCellComp_image_compl_prod_univ hc hdense hz
      hle).mono_right (image_mono (prod_mono subset_rfl (subset_univ _)))
  refine disjoint_left.2 ?_
  rintro w ⟨⟨a, b⟩, rfl⟩ ⟨⟨a₀, b₀⟩, ⟨-, hb₀⟩, hw⟩
  rw [mem_compl_iff, notMem_morseLatourCellBoundary] at hb₀
  have hxz := value_lt_of_mem_morseBrokenTrajectorySpace a₀.property
  have ha := (mem_morseBrokenTrajectorySpace.1 a.property).2
  have h₀ := congrArg (fun w : hX.morseLatourCell c x ↦ (w : M × (c ⁻¹' Iio (f x) → M))) hw
  simp only [coe_morseLatourCellComp_apply, Prod.mk.injEq] at h₀
  -- The two concatenations have the same end, which lies at or below `f z'`.
  have hy : f (b₀ : M × (c ⁻¹' Iio (f z) → M)).1 ≤ f z' := by
    rw [h₀.1]
    exact apply_fst_morseLatourCell_le b
  -- If `f z' < f z`, a level between `f z'` and `f z` meets `a` and the unbroken half-trajectory
  -- `b₀` at the same point.
  obtain ⟨i, hi⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range hlt (hdense z z')
  have h₁ := congrFun h₀.2 ⟨i, hi.2.trans hxz⟩
  rw [concatUnstableRecords_of_gt _ _ _ (i := ⟨i, hi.2.trans hxz⟩) hi.2,
    concatUnstableRecords_of_lt _ _ _ (i := ⟨i, hi.2.trans hxz⟩) hi.1] at h₁
  exact hX.apply_ne_of_mem_morseBrokenTrajectoryRecords_of_mem_morseUnstableRecords ha hb₀ hy hlt
    _ _ h₁.symm

include hdense in
/-- **The first break of a broken half-trajectory is unique.** For levels dense between the
critical values, if the concatenation at `z` of an unbroken trajectory `a` and a broken
half-trajectory `b` is the concatenation at `z'` of an unbroken trajectory `a'` and a broken
half-trajectory `b'`, then `z = z'`. -/
theorem eq_of_morseLatourCellComp_eq {x z z' : criticalPoints 𝓘(ℝ, E) f}
    {a : hX.morseBrokenTrajectorySpace c x z} {b : hX.morseLatourCell c z}
    {a' : hX.morseBrokenTrajectorySpace c x z'} {b' : hX.morseLatourCell c z'}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z)
    (ha' : a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z')
    (h : hX.morseLatourCellComp hc x z (a, b) = hX.morseLatourCellComp hc x z' (a', b')) :
    z = z' := by
  by_contra hzz'
  -- The concatenation at the critical point of smaller value starts with an unbroken trajectory,
  -- so it misses the face of the other.
  rcases le_or_gt (f z) (f z') with hle | hlt
  · exact disjoint_left.1 (hX.disjoint_range_morseLatourCellComp_image_compl_prod_univ hc hdense
      (Ne.symm hzz') hle) ⟨(a', b'), rfl⟩ ⟨(a, b), ⟨ha, mem_univ _⟩, h⟩
  · exact disjoint_left.1 (hX.disjoint_range_morseLatourCellComp_image_compl_prod_univ hc hdense
      hzz' hlt.le) ⟨(a, b), rfl⟩ ⟨(a', b'), ⟨ha', mem_univ _⟩, h.symm⟩

include hdense in
/-- **The interior of a face.** The concatenations at `z` of an unbroken trajectory and an unbroken
half-trajectory, the half-trajectories broken exactly once at `z`, are the points of the boundary
that lie on no face of another critical point. -/
theorem image_morseLatourCellComp_compl_prod_compl (x z : criticalPoints 𝓘(ℝ, E) f) :
    hX.morseLatourCellComp hc x z ''
        ((hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×ˢ (hX.morseLatourCellBoundary c z)ᶜ) =
      hX.morseLatourCellBoundary c x \
        ⋃ (z' : criticalPoints 𝓘(ℝ, E) f) (_ : z' ≠ z), range (hX.morseLatourCellComp hc x z') := by
  ext w
  simp only [mem_sdiff, mem_iUnion, not_exists]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x z) p,
      fun z' hz' hw ↦ disjoint_left.1 (hX.disjoint_range_morseLatourCellComp_image hc hdense hz')
        hw ⟨p, hp, rfl⟩⟩
  rintro ⟨hw, hw'⟩
  rw [hX.morseLatourCellBoundary_eq_iUnion_range hc x (hdense x)] at hw
  obtain ⟨z₀, ⟨a, b⟩, rfl⟩ := mem_iUnion.1 hw
  obtain rfl : z₀ = z := by_contra fun h ↦ hw' z₀ h ⟨_, rfl⟩
  refine ⟨(a, b), ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩, rfl⟩
  · -- A break of the trajectory at `z''` is a break of the concatenation at `z''`.
    obtain ⟨z'', a₁, a₂, -, rfl⟩ :=
      hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc ha
    exact hw' z''
      (fun h ↦ (mem_morseBrokenTrajectorySpace.1 a₂.property).1 (congrArg Subtype.val h))
      ⟨(a₁, hX.morseLatourCellComp hc z'' z₀ (a₂, b)),
        (hX.morseLatourCellComp_assoc hc x z'' z₀ a₁ a₂ b).symm⟩
  · -- A break of the half-trajectory at `z''` is a break of the concatenation at `z''`.
    obtain ⟨z'', b₁, b₂, -, rfl⟩ :=
      hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc hb
    exact hw' z''
      (fun h ↦ (mem_morseBrokenTrajectorySpace.1 b₁.property).1 (congrArg Subtype.val h.symm))
      ⟨(hX.morseBrokenTrajectorySpaceComp hc x z₀ z'' (a, b₁), b₂),
        hX.morseLatourCellComp_assoc hc x z₀ z'' a b₁ b₂⟩

end Faces

/-! ### Topology of the faces under the Morse–Smale condition -/

namespace IsMorseSmale

variable {hX} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)

include h hf in
/-- **The faces are closed**, as compact images of compact spaces. -/
theorem isClosed_range_morseLatourCellComp [Countable ι] (x z : criticalPoints 𝓘(ℝ, E) f) :
    IsClosed (range (hX.morseLatourCellComp hc x z)) := by
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc x z
  have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) z
  exact (isCompact_range (map_continuous _)).isClosed

include h hf hc in
/-- **A Latour cell of index zero has empty boundary.** Every broken half-trajectory leaving `x`
first breaks at a critical point of smaller Morse index, and there is none below index `0`. -/
theorem morseLatourCellBoundary_eq_empty_of_manifoldMorseIndex_eq_zero
    {x : criticalPoints 𝓘(ℝ, E) f} (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 0) :
    hX.morseLatourCellBoundary c x = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw ↦ ?_
  obtain ⟨z, a, -, -, -⟩ := hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc hw
  have := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property
  omega

include h hf hc in
/-- **A Latour cell of index zero has empty boundary**, as a type: the `IsEmpty` form of
`morseLatourCellBoundary_eq_empty_of_manifoldMorseIndex_eq_zero`. -/
theorem isEmpty_morseLatourCellBoundary_of_manifoldMorseIndex_eq_zero
    {x : criticalPoints 𝓘(ℝ, E) f} (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 0) :
    IsEmpty (hX.morseLatourCellBoundary c x) := by
  rw [h.morseLatourCellBoundary_eq_empty_of_manifoldMorseIndex_eq_zero hc hf hx]
  infer_instance

include h hf hc in
/-- **The boundary of a Latour cell is closed**, for countably many levels, none of which is a
critical value, dense between `f x` and every lower critical value. It is the union of the faces,
finitely many since a Morse function on a compact manifold has finitely many critical points. -/
theorem isClosed_morseLatourCellBoundary [Countable ι] {x : criticalPoints 𝓘(ℝ, E) f}
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c)) :
    IsClosed (hX.morseLatourCellBoundary c x) := by
  have := hf.finite_criticalPoints.to_subtype
  rw [hX.morseLatourCellBoundary_eq_iUnion_range hc x hdense]
  exact isClosed_iUnion_of_finite fun z ↦ h.isClosed_range_morseLatourCellComp hc hf x z

include h hf hc in
/-- **Concatenation is an open embedding of the product of the unbroken trajectories and the
unbroken half-trajectories into the boundary.** Its image, the interior of the face at `z`, is the
part of the boundary outside the finitely many closed faces of the other critical points
(`TauCeti.IsAdaptedPseudoGradient.image_morseLatourCellComp_compl_prod_compl`). -/
theorem isOpenEmbedding_morseLatourCellComp_compl_prod_compl [Countable ι]
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (x z : criticalPoints 𝓘(ℝ, E) f) :
    IsOpenEmbedding fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
        ↥(hX.morseLatourCellBoundary c z)ᶜ ↦
      (⟨hX.morseLatourCellComp hc x z (r.1, r.2),
        hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x z) _⟩ :
          hX.morseLatourCellBoundary c x) := by
  have := hf.finite_criticalPoints.to_subtype
  -- The range is the part of the boundary outside the closed faces of the other critical points.
  exact IsEmbedding.isOpenEmbedding_codRestrict_of_range_eq_sdiff
    ((hX.isEmbedding_morseLatourCellComp hc x z).comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)) _
      (isClosed_iUnion_of_finite fun z' ↦ isClosed_iUnion_of_finite fun (_ : z' ≠ z) ↦
        h.isClosed_range_morseLatourCellComp hc hf x z')
      ((range_restrict_prod _ _ _).trans
        (hX.image_morseLatourCellComp_compl_prod_compl hc hdense x z))

include h hf hc in
/-- **The unbroken half-trajectories are dense in a Latour cell**: every broken half-trajectory is
a limit of unbroken ones, by gluing
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseBrokenUnstableRecords_subset_closure`). -/
theorem dense_compl_morseLatourCellBoundary (x : criticalPoints 𝓘(ℝ, E) f) :
    Dense (hX.morseLatourCellBoundary c x)ᶜ := by
  intro b
  rw [closure_subtype]
  refine closure_mono (fun v hv ↦ ?_) (h.morseBrokenUnstableRecords_subset_closure hf
    (c := (c ⁻¹' Iio (f x)).domRestrict c)
    (mfderiv_ne_zero_of_apply_eq fun i ↦ hc i.val)
    (fun i ↦ i.property) (mem_morseLatourCell.1 b.property))
  refine ⟨⟨v, mem_morseLatourCell.2
    (hX.morseUnstableRecords_subset_morseBrokenUnstableRecords (fun i ↦ i.property) hv)⟩,
    notMem_morseLatourCellBoundary.2 hv, rfl⟩

include h hf hc in
/-- **The interiors of the faces are dense in the boundary**, for levels, none of which is a
critical value, dense between `f x` and every lower critical value. A broken half-trajectory is the
concatenation of an unbroken trajectory and a broken half-trajectory at its first break, and the
broken factor is a limit of unbroken half-trajectories
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dense_compl_morseLatourCellBoundary`). -/
theorem dense_morseLatourCellFaceInterior {x : criticalPoints 𝓘(ℝ, E) f}
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c)) :
    Dense (hX.morseLatourCellFaceInterior hc x) := by
  refine Subtype.dense_iff.2 fun w hw ↦ ?_
  obtain ⟨z, a, b, ha, rfl⟩ := hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc hw
  refine map_mem_closure (f := fun b' ↦ hX.morseLatourCellComp hc x z (a, b'))
    ((map_continuous _).comp (Continuous.prodMk_right a))
    (h.dense_compl_morseLatourCellBoundary hc hf z b) fun b' hb' ↦ ?_
  exact ⟨⟨_, hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense z) _⟩,
    ⟨z, (a, b'), ⟨ha, hb'⟩, rfl⟩, rfl⟩

/-! ### The once-broken half-trajectories as a disjoint union -/

include h hf hc in
/-- Concatenation at the critical point of the summand is an open embedding of the disjoint union
over `z` of the products of the unbroken trajectories from `x` to `z` and the unbroken
half-trajectories leaving `z` into the boundary of `Ū(x)`, with range the once-broken
half-trajectories. -/
private theorem exists_isOpenEmbedding_sigma_compl_prod_compl [Countable ι]
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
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

include h hf hc in
/-- **The once-broken half-trajectories are open in the boundary.** The concatenations at some
critical point `z` of an unbroken trajectory and an unbroken half-trajectory form an open subset of
the boundary of the Latour cell `Ū(x)`: they are the union of the interiors of the faces, each of
which is open. -/
theorem isOpen_morseLatourCellFaceInterior [Countable ι]
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (x : criticalPoints 𝓘(ℝ, E) f) :
    IsOpen (hX.morseLatourCellFaceInterior hc x) := by
  obtain ⟨F, hF, hrange, -⟩ := h.exists_isOpenEmbedding_sigma_compl_prod_compl hc hf hdense x
  exact hrange ▸ hF.isOpen_range

include h hf hc in
/-- **The once-broken half-trajectories form a disjoint union of products.** The concatenations at
some critical point `z` of an unbroken trajectory and an unbroken half-trajectory, a subspace of
the boundary of the Latour cell `Ū(x)`, are homeomorphic to the disjoint union over `z` of the
products of the unbroken trajectories from `x` to `z` and the unbroken half-trajectories leaving
`z`, through concatenation at `z`. -/
theorem exists_homeomorph_sigma_morseLatourCellFaceInterior [Countable ι]
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (x : criticalPoints 𝓘(ℝ, E) f) :
    ∃ Φ : (Σ z : criticalPoints 𝓘(ℝ, E) f, ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
        ↥(hX.morseLatourCellBoundary c z)ᶜ) ≃ₜ hX.morseLatourCellFaceInterior hc x,
      ∀ r, (((Φ r : hX.morseLatourCellBoundary c x) : hX.morseLatourCell c x)) =
        hX.morseLatourCellComp hc x r.1 (r.2.1, r.2.2) := by
  obtain ⟨F, hF, hrange, hFr⟩ := h.exists_isOpenEmbedding_sigma_compl_prod_compl hc hf hdense x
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

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
