/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Topology.Algebra.Affine
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Polyhedron.Face
import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl
import TauCeti.Geometry.Convex.Polytope.FaceLattice
import TauCeti.Topology.Algebra.Module.SecondCountable

/-!
# Tessellations and their faces

A *tessellation* of a real topological vector space `E` is a locally finite set of compact convex
cells with nonempty interiors which cover `E` and have pairwise disjoint interiors
(`TauCeti.IsTessellation`). Cells and faces are elements of
`TopologicalSpace.NonemptyCompacts E`, so a tessellation and its sets of faces are sets of
nonempty compact sets.

For any family `T` of nonempty compact sets, `Set.zeroCell T` chooses a member whose interior
contains the origin. If no such member exists, it returns the singleton `{0}`.

The `k`-faces of a nonempty compact set `K` are its nonempty exposed subsets `F` with
`finrank ℝ (vectorSpan ℝ F) = k` (`TauCeti.faces`); when `E` is finite-dimensional, `k` is the
dimension of the affine hull of `F`. In infinite dimension `finrank` is `0` on an
infinite-dimensional span, so such faces are counted among the `0`-faces. The `k`-faces of a
tessellation are those of its cells (`TauCeti.tessFaces`). A tessellation is *face-to-face* when
any two cells meet, if at all, in an exposed subset of each (`TauCeti.IsFaceToFace`), and *normal*
when moreover every `k`-face lies in exactly `d - k + 1` cells, where `d = finrank ℝ E`
(`TauCeti.IsNormal`). This is meant for finite-dimensional `E`, which is automatic for a
tessellation of a Hausdorff real topological vector space, such as a normed space: a cell is a
compact set with nonempty interior, so `E` is locally compact (Riesz). The number of
`k`-faces incident with a face `F`, those contained in `F` or containing it, is
`TauCeti.incidence`.

## Main results

* `TauCeti.IsTessellation.zeroCell_eq` identifies the zero cell of a tessellation with any cell
  whose interior contains the origin.
* `TauCeti.IsTessellation.exists_finset_eq_convexHull`: every cell of a tessellation is the
  convex hull of finitely many points (Schneider–Weil, Lemma 10.1.1). It follows from
  `TauCeti.IsTessellation.isConvexPolyhedron` (a cell is a convex polyhedron) together with
  boundedness of the cell.
* `TauCeti.IsTessellation.exists_separating_of_ne`: two distinct cells lie on the two sides of a
  closed hyperplane, the interior of the first strictly.
* `TauCeti.faces_finrank` and `TauCeti.IsTessellation.tessFaces_finrank`: in a space of
  dimension `d`, a nonempty compact set with nonempty interior is its own unique `d`-face, so the
  `d`-faces of a tessellation are its cells.
* `TauCeti.IsTessellation.faces_nonempty` and `TauCeti.IsTessellation.tessFaces_nonempty_iff`:
  in a space of dimension `d`, every cell of a tessellation has a `k`-face for every `k ≤ d`, so a
  tessellation has `k`-faces exactly for `k ≤ d`.
* `TauCeti.IsTessellation.countable` and `TauCeti.IsTessellation.countable_tessFaces`: a
  tessellation of a Hausdorff real topological vector space has countably many cells, and so,
  each cell being a polyhedron with finitely many faces, countably many `k`-faces.
* `TauCeti.IsTessellation.finite_setOf_tessFaces_inter_nonempty`: only finitely many `k`-faces of a
  tessellation meet a given compact set.
* `TauCeti.IsFaceToFace.eq_of_subset` and `TauCeti.IsFaceToFace.incidence_self`: in a face-to-face
  tessellation two `k`-faces one of which contains the other are equal, so a `k`-face is
  incident with exactly one `k`-face, itself.

Translates of cells are `TopologicalSpace.NonemptyCompacts.shift`.

## References

* R. Schneider, W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Definition 10.1.1
  and Lemma 10.1.1, p. 446, and the face-to-face and normal mosaics, pp. 447–448.
* S. N. Chiu, D. Stoyan, W. S. Kendall, J. Mecke, *Stochastic Geometry and its Applications*,
  3rd ed., Wiley, 2013, §9.1, p. 343.
-/

public section

noncomputable section

open Set TopologicalSpace Module

namespace TauCeti

section Definitions

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A **tessellation** of `E`: a locally finite set of compact convex cells with nonempty
interiors which cover `E` and have pairwise disjoint interiors. -/
structure IsTessellation (T : Set (NonemptyCompacts E)) : Prop where
  /-- Every point has a neighbourhood meeting only finitely many cells. -/
  locallyFinite : LocallyFinite fun K : T ↦ ((K : NonemptyCompacts E) : Set E)
  /-- The cells are convex. -/
  convex : ∀ K ∈ T, Convex ℝ (K : Set E)
  /-- The cells have nonempty interiors. -/
  interior_nonempty : ∀ K ∈ T, (interior (K : Set E)).Nonempty
  /-- The cells cover the space. -/
  biUnion_eq_univ : ⋃ K ∈ T, (K : Set E) = univ
  /-- Distinct cells have disjoint interiors. -/
  pairwise_disjoint_interior :
    T.Pairwise fun K L ↦ Disjoint (interior (K : Set E)) (interior (L : Set E))

/-- The **`k`-faces** of a nonempty compact set `K`: its nonempty exposed subsets `F` with
`finrank ℝ (vectorSpan ℝ F) = k`. When that span is finite-dimensional (for instance when `E` is),
`k` is the dimension of the affine hull of `F`; in infinite dimension `finrank` is `0` on an
infinite-dimensional span, so exposed subsets with infinite-dimensional affine hull are
`0`-faces. -/
def faces (k : ℕ) (K : NonemptyCompacts E) : Set (NonemptyCompacts E) :=
  {F | IsExposed ℝ (K : Set E) F ∧ finrank ℝ (vectorSpan ℝ (F : Set E)) = k}

/-- A nonempty compact set `F` is a `k`-face of `K` exactly when it is an exposed subset of `K` with
`finrank ℝ (vectorSpan ℝ F) = k`. -/
@[simp]
theorem mem_faces {k : ℕ} {K F : NonemptyCompacts E} :
    F ∈ faces k K ↔ IsExposed ℝ (K : Set E) F ∧ finrank ℝ (vectorSpan ℝ (F : Set E)) = k :=
  Iff.rfl

/-- The **`k`-faces of a set of cells** `T`: the `k`-faces of its cells. -/
def tessFaces (k : ℕ) (T : Set (NonemptyCompacts E)) : Set (NonemptyCompacts E) :=
  ⋃ K ∈ T, faces k K

/-- A `k`-face of a set of cells is a `k`-face of one of its cells. -/
@[simp]
theorem mem_tessFaces {k : ℕ} {T : Set (NonemptyCompacts E)} {F : NonemptyCompacts E} :
    F ∈ tessFaces k T ↔ ∃ K ∈ T, F ∈ faces k K := by
  simp only [tessFaces, mem_iUnion₂, exists_prop]

/-- A set of cells is **face-to-face** when any two of its cells meet, if at all, in an exposed
subset of each. The intersection is then a face of both cells, since the condition applies to
the two cells in either order; the empty intersection is always exposed. -/
def IsFaceToFace (T : Set (NonemptyCompacts E)) : Prop :=
  ∀ K ∈ T, ∀ L ∈ T, IsExposed ℝ (K : Set E) ((K : Set E) ∩ L)

/-- A set of cells is face-to-face exactly when any two of its cells meet in an exposed subset of
the first. -/
theorem isFaceToFace_iff {T : Set (NonemptyCompacts E)} :
    IsFaceToFace T ↔ ∀ K ∈ T, ∀ L ∈ T, IsExposed ℝ (K : Set E) ((K : Set E) ∩ L) :=
  Iff.rfl

/-- Two cells of a face-to-face set of cells meet in an exposed subset of the first. -/
theorem IsFaceToFace.isExposed_inter {T : Set (NonemptyCompacts E)} (hT : IsFaceToFace T)
    {K L : NonemptyCompacts E} (hK : K ∈ T) (hL : L ∈ T) :
    IsExposed ℝ (K : Set E) ((K : Set E) ∩ L) :=
  hT K hK L hL

/-- The **incidence number** of a face `F` with the `k`-faces of `T`: the number of `k`-faces of
`T` which are contained in `F` or contain it. -/
def incidence (T : Set (NonemptyCompacts E)) (k : ℕ) (F : NonemptyCompacts E) : ℕ∞ :=
  {G ∈ tessFaces k T | (G : Set E) ⊆ F ∨ (F : Set E) ⊆ G}.encard

/-- The defining formula of `TauCeti.incidence`. -/
theorem incidence_def (T : Set (NonemptyCompacts E)) (k : ℕ) (F : NonemptyCompacts E) :
    incidence T k F = {G ∈ tessFaces k T | (G : Set E) ⊆ F ∨ (F : Set E) ⊆ G}.encard :=
  (rfl)

/-- A set of cells is **normal** when it is face-to-face and every `k`-face lies in exactly
`d - k + 1` cells, where `d = finrank ℝ E`. The condition is meant for finite-dimensional `E`
(`finrank ℝ E` is `0` otherwise); for a tessellation of a Hausdorff real topological vector
space, such as a normed space, this is automatic, since a cell is a compact set with nonempty
interior and so `E` is locally compact (Riesz). -/
structure IsNormal (T : Set (NonemptyCompacts E)) : Prop where
  /-- A normal set of cells is face-to-face. -/
  isFaceToFace : IsFaceToFace T
  /-- Every `k`-face lies in exactly `finrank ℝ E - k + 1` cells. -/
  encard_setOf_subset : ∀ k, ∀ F ∈ tessFaces k T,
    {K ∈ T | (F : Set E) ⊆ K}.encard = (finrank ℝ E - k + 1 : ℕ)

end Definitions

section FiniteDimensional

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [FiniteDimensional ℝ E]

/-- A nonempty compact set has no `k`-faces for `k` larger than the dimension of the space. -/
theorem faces_eq_empty_of_finrank_lt {k : ℕ} (hk : finrank ℝ E < k) (K : NonemptyCompacts E) :
    faces k K = ∅ := by
  refine eq_empty_of_forall_notMem fun F hF ↦ ?_
  have := Submodule.finrank_le (vectorSpan ℝ (F : Set E))
  rw [(mem_faces.1 hF).2] at this
  omega

/-- A set of cells has no `k`-faces for `k` larger than the dimension of the space. -/
theorem tessFaces_eq_empty_of_finrank_lt {k : ℕ} (hk : finrank ℝ E < k)
    (T : Set (NonemptyCompacts E)) : tessFaces k T = ∅ := by
  simp [tessFaces, faces_eq_empty_of_finrank_lt hk]

/-- In a face-to-face set of cells, two `k`-faces one of which contains the other are equal. -/
theorem IsFaceToFace.eq_of_subset {T : Set (NonemptyCompacts E)} (hT : IsFaceToFace T) {k : ℕ}
    {F G : NonemptyCompacts E} (hF : F ∈ tessFaces k T) (hG : G ∈ tessFaces k T)
    (hGF : (G : Set E) ⊆ F) : G = F := by
  obtain ⟨K, hK, hFK⟩ := mem_tessFaces.1 hF
  obtain ⟨hFK, hFk⟩ := mem_faces.1 hFK
  obtain ⟨L, hL, hGL⟩ := mem_tessFaces.1 hG
  obtain ⟨hGL, hGk⟩ := mem_faces.1 hGL
  -- The part of `F` in the common face `K ∩ L` is an exposed subset of `F` containing `G`, so it
  -- has the dimension of `F` and is all of `F`; hence `F ⊆ L` and `G` is exposed in `F`.
  have hsub : (G : Set E) ⊆ (K : Set E) ∩ L ∩ F :=
    fun z hz ↦ ⟨⟨hFK.subset (hGF hz), hGL.subset hz⟩, hGF hz⟩
  have hdim : finrank ℝ (vectorSpan ℝ ((K : Set E) ∩ L ∩ F)) =
      finrank ℝ (vectorSpan ℝ (F : Set E)) :=
    le_antisymm (Submodule.finrank_mono (vectorSpan_mono ℝ inter_subset_right))
      (hFk ▸ hGk ▸ Submodule.finrank_mono (vectorSpan_mono ℝ hsub))
  have hFL : (F : Set E) ⊆ L := by
    rw [← ((hT.isExposed_inter hK hL).inter_of_subset hFK.subset).eq_of_finrank_vectorSpan_eq
      (G.nonempty.mono hsub) hdim]
    exact fun z hz ↦ hz.1.2
  exact NonemptyCompacts.ext ((hGL.mono hFL hGF).eq_of_finrank_vectorSpan_eq G.nonempty
    (hGk.trans hFk.symm))

/-- In a face-to-face set of cells, a `k`-face is incident with exactly one `k`-face, itself. -/
theorem IsFaceToFace.incidence_self {T : Set (NonemptyCompacts E)} (hT : IsFaceToFace T)
    {k : ℕ} {F : NonemptyCompacts E} (hF : F ∈ tessFaces k T) : incidence T k F = 1 := by
  have : {G ∈ tessFaces k T | (G : Set E) ⊆ F ∨ (F : Set E) ⊆ G} = {F} := by
    ext G
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hG, h | h⟩
      · exact hT.eq_of_subset hF hG h
      · exact (hT.eq_of_subset hG hF h).symm
    · rintro rfl
      exact ⟨hF, Or.inl subset_rfl⟩
  rw [incidence_def, this, encard_singleton]

end FiniteDimensional

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E]

/-- A nonempty compact set with nonempty interior in a space of dimension `d` is its own unique
`d`-face. -/
theorem faces_finrank {K : NonemptyCompacts E} (hK : (interior (K : Set E)).Nonempty) :
    faces (finrank ℝ E) K = {K} := by
  -- `K` is a compact neighbourhood of an interior point, so `E` is finite-dimensional (Riesz).
  obtain ⟨x, hx⟩ := hK
  have := K.isCompact.locallyCompactSpace_of_mem_nhds_of_addGroup (mem_interior_iff_mem_nhds.1 hx)
  have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
  -- The differences `z - x` with `z` in the interior of `K` form a neighbourhood of `0` inside
  -- `vectorSpan ℝ K`, which is therefore everything.
  have htop : vectorSpan ℝ (K : Set E) = ⊤ := by
    refine Submodule.eq_top_of_nonempty_interior' _ ⟨0, mem_interior_iff_mem_nhds.2 ?_⟩
    have h := (isOpenMap_sub_right x).image_mem_nhds (isOpen_interior.mem_nhds hx)
    rw [sub_self] at h
    refine Filter.mem_of_superset h ?_
    rintro _ ⟨z, hz, rfl⟩
    exact vsub_mem_vectorSpan ℝ (interior_subset hz) (interior_subset hx)
  have hspan : finrank ℝ (vectorSpan ℝ (K : Set E)) = finrank ℝ E := by
    rw [htop, finrank_top]
  ext F
  simp only [mem_faces, mem_singleton_iff]
  constructor
  · rintro ⟨hF, hdim⟩
    exact NonemptyCompacts.ext (hF.eq_of_finrank_vectorSpan_eq F.nonempty (hdim.trans hspan.symm))
  · rintro rfl
    exact ⟨IsExposed.refl _, hspan⟩

end TopologicalVectorSpace

namespace IsTessellation

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {T : Set (NonemptyCompacts E)} {K L : NonemptyCompacts E}

/-- Every point lies in some cell of a tessellation. -/
theorem exists_mem (hT : IsTessellation T) (x : E) : ∃ K ∈ T, x ∈ (K : Set E) := by
  have hx : x ∈ ⋃ K ∈ T, (K : Set E) := hT.biUnion_eq_univ ▸ mem_univ x
  simpa only [mem_iUnion₂, exists_prop] using hx

/-- Only finitely many cells of a tessellation meet a given compact set. -/
theorem finite_setOf_inter_nonempty (hT : IsTessellation T) {C : Set E} (hC : IsCompact C) :
    {K ∈ T | ((K : Set E) ∩ C).Nonempty}.Finite := by
  refine ((hT.locallyFinite.finite_nonempty_inter_compact hC).image Subtype.val).subset ?_
  rintro K ⟨hK, hKC⟩
  exact ⟨⟨K, hK⟩, hKC, rfl⟩

variable [IsTopologicalAddGroup E]

/-- A space admitting a tessellation is locally compact because a cell is a compact neighbourhood
of any point in its interior. -/
theorem locallyCompactSpace (hT : IsTessellation T) : LocallyCompactSpace E := by
  obtain ⟨K, hK, _⟩ := hT.exists_mem 0
  obtain ⟨x, hx⟩ := hT.interior_nonempty K hK
  exact K.isCompact.locallyCompactSpace_of_mem_nhds_of_addGroup (mem_interior_iff_mem_nhds.1 hx)

variable [ContinuousSMul ℝ E]

/-- A tessellation of a real topological vector space has countably many cells. -/
theorem countable (hT : IsTessellation T) : T.Countable := by
  have := hT.locallyCompactSpace
  have : SecondCountableTopology E := .of_locallyCompact_module ℝ E
  exact countable_coe_iff.1 <| countable_univ_iff.1 <|
    hT.locallyFinite.countable_univ fun K ↦ (K : NonemptyCompacts E).nonempty

/-- A cell of a tessellation lies in the closure of its interior. -/
theorem subset_closure_interior (hT : IsTessellation T) (hK : K ∈ T) :
    (K : Set E) ⊆ closure (interior (K : Set E)) := by
  rw [(hT.convex K hK).closure_interior_eq_closure_of_nonempty_interior
    (hT.interior_nonempty K hK)]
  exact subset_closure

/-- The interior of a cell of a tessellation does not meet any other cell. -/
theorem disjoint_interior_of_ne (hT : IsTessellation T) (hK : K ∈ T) (hL : L ∈ T)
    (hKL : K ≠ L) : Disjoint (interior (K : Set E)) (L : Set E) :=
  ((hT.pairwise_disjoint_interior hK hL hKL).closure_right isOpen_interior).mono_right
    (hT.subset_closure_interior hL)

/-- A cell of a tessellation contained in another cell is equal to it. -/
theorem eq_of_subset (hT : IsTessellation T) (hK : K ∈ T) (hL : L ∈ T)
    (hKL : (K : Set E) ⊆ L) : K = L := by
  by_contra hne
  obtain ⟨x, hx⟩ := hT.interior_nonempty K hK
  exact disjoint_left.1 (hT.disjoint_interior_of_ne hK hL hne) hx (hKL (interior_subset hx))

/-- The cells of a tessellation containing a given cell `K` are `K` alone. -/
theorem setOf_subset_eq_singleton (hT : IsTessellation T) (hK : K ∈ T) :
    {L ∈ T | (K : Set E) ⊆ L} = {K} := by
  ext L
  simp only [mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun h ↦ (hT.eq_of_subset hK h.1 h.2).symm, ?_⟩
  rintro rfl
  exact ⟨hK, subset_rfl⟩

/-- Two distinct cells `K` and `L` of a tessellation lie on the two sides of a closed hyperplane
`{f = u}`: `f ≤ u` on `K`, `u ≤ f` on `L`, and `f < u` on the interior of `K`. -/
theorem exists_separating_of_ne (hT : IsTessellation T) (hK : K ∈ T) (hL : L ∈ T)
    (hKL : K ≠ L) :
    ∃ (f : StrongDual ℝ E) (u : ℝ), (∀ x ∈ interior (K : Set E), f x < u) ∧
      (∀ x ∈ (K : Set E), f x ≤ u) ∧ ∀ x ∈ (L : Set E), u ≤ f x := by
  obtain ⟨f, u, hfK, hfL⟩ := geometric_hahn_banach_open (hT.convex K hK).interior
    isOpen_interior (hT.convex L hL) (hT.disjoint_interior_of_ne hK hL hKL)
  refine ⟨f, u, hfK, fun x hx ↦ ?_, hfL⟩
  exact closure_minimal (fun z hz ↦ (hfK z hz).le) (isClosed_le f.continuous continuous_const)
    (hT.subset_closure_interior hK hx)

variable [T2Space E]

/-- A segment from a point `y` of a cell `K` to a point `x` outside `K` leaves `K` into another
cell `L`: there are parameters `t₀ < t₁` in `[0, 1]` such that the point at `t₀` lies in `K ∩ L`
and the point at `t₁` lies in `L`. -/
private theorem exists_lineMap_mem_of_notMem (hT : IsTessellation T) (hK : K ∈ T) {x y : E}
    (hy : y ∈ (K : Set E)) (hx : x ∉ (K : Set E)) :
    ∃ L ∈ T, L ≠ K ∧ ∃ t₀ t₁ : ℝ, 0 ≤ t₀ ∧ t₀ < t₁ ∧ t₁ ≤ 1 ∧
      AffineMap.lineMap y x t₀ ∈ (K : Set E) ∧ AffineMap.lineMap y x t₀ ∈ (L : Set E) ∧
      AffineMap.lineMap y x t₁ ∈ (L : Set E) := by
  set p : ℝ → E := ⇑(AffineMap.lineMap (k := ℝ) y x)
  have hp : Continuous p := AffineMap.lineMap_continuous
  -- `t₀` is the last parameter at which the segment lies in `K`.
  set I := Icc (0 : ℝ) 1 ∩ p ⁻¹' K
  have hIc : IsCompact I := isCompact_Icc.inter_right (K.isCompact.isClosed.preimage hp)
  have hI0 : (0 : ℝ) ∈ I := ⟨left_mem_Icc.2 zero_le_one, by simpa [p] using hy⟩
  set t₀ := sSup I
  have ht₀ : t₀ ∈ I := hIc.sSup_mem ⟨0, hI0⟩
  have hnotK : ∀ t ∈ Ioc t₀ 1, p t ∉ (K : Set E) := fun t ht hpt ↦
    not_le.2 ht.1 (le_csSup hIc.bddAbove ⟨⟨ht₀.1.1.trans ht.1.le, ht.2⟩, hpt⟩)
  have ht₀1 : t₀ < 1 := lt_of_le_of_ne ht₀.1.2 fun h ↦ hx (by simpa [p, h] using ht₀.2)
  -- The parameters after `t₀` are covered by the finitely many cells meeting the segment, so
  -- `t₀` lies in the closure of the parameters after it sent into one of them, `L`.
  set M := {L ∈ T | ((L : Set E) ∩ p '' Icc 0 1).Nonempty}
  have hM : M.Finite := hT.finite_setOf_inter_nonempty (isCompact_Icc.image hp)
  have hcover : Ioc t₀ 1 ⊆ ⋃ L ∈ M, Ioc t₀ 1 ∩ p ⁻¹' L := by
    intro t ht
    obtain ⟨L, hL, hpt⟩ := hT.exists_mem (p t)
    exact mem_biUnion ⟨hL, p t, hpt, t, ⟨ht₀.1.1.trans ht.1.le, ht.2⟩, rfl⟩ ⟨ht, hpt⟩
  have hcl : t₀ ∈ closure (⋃ L ∈ M, Ioc t₀ 1 ∩ p ⁻¹' L) :=
    closure_mono hcover (by rw [closure_Ioc ht₀1.ne]; exact left_mem_Icc.2 ht₀1.le)
  rw [hM.closure_biUnion] at hcl
  obtain ⟨L, hLM, hL⟩ := mem_iUnion₂.1 hcl
  obtain ⟨t₁, ht₁, hpt₁⟩ : (Ioc t₀ 1 ∩ p ⁻¹' L).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hL
  have hpt₀ : p t₀ ∈ (L : Set E) :=
    closure_minimal inter_subset_right (L.isCompact.isClosed.preimage hp) hL
  refine ⟨L, hLM.1, ?_, t₀, t₁, ht₀.1.1, ht₁.1, ht₁.2, ht₀.2, hpt₀, hpt₁⟩
  rintro rfl
  exact hnotK t₁ ht₁ hpt₁

/-- Every cell of a tessellation is a convex polyhedron. -/
theorem isConvexPolyhedron (hT : IsTessellation T) (hK : K ∈ T) :
    IsConvexPolyhedron (K : Set E) := by
  set N := {L ∈ T | L ≠ K ∧ ((L : Set E) ∩ K).Nonempty}
  have : Finite N := ((hT.finite_setOf_inter_nonempty K.isCompact).subset
    fun L (hL : L ∈ N) ↦ ⟨hL.1, hL.2.2⟩).to_subtype
  have hsep (L : N) : ∃ (f : StrongDual ℝ E) (u : ℝ), (∀ x ∈ interior (K : Set E), f x < u) ∧
      (∀ x ∈ (K : Set E), f x ≤ u) ∧ ∀ x ∈ ((L : NonemptyCompacts E) : Set E), u ≤ f x :=
    hT.exists_separating_of_ne hK L.property.1 L.property.2.1.symm
  choose f u hlt hle hge using hsep
  -- `K` is cut out by the half-spaces separating it from the finitely many cells it meets.
  have hKeq : (K : Set E) = {x | ∀ L : N, f L x ≤ u L} := by
    refine Subset.antisymm (fun x hx L ↦ hle L x hx) fun x hx ↦ ?_
    by_contra hxK
    -- A segment from an interior point `y` to `x` leaves `K` into a neighbour `L`; along it the
    -- functional separating `K` from `L` is affine, below `u` at `y` and at `x`, equal to `u` at
    -- the exit point and at least `u` just after it, which is impossible.
    obtain ⟨y, hy⟩ := hT.interior_nonempty K hK
    obtain ⟨L, hL, hLK, t₀, t₁, h0, h01, h1, hK0, hL0, hL1⟩ :=
      hT.exists_lineMap_mem_of_notMem hK (interior_subset hy) hxK
    set L' : N := ⟨L, hL, hLK, _, hL0, hK0⟩
    have hφ (t : ℝ) : f L' (AffineMap.lineMap y x t) = f L' y + t * (f L' x - f L' y) := by
      rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hy' := hlt L' y hy
    have hx' := hx L'
    have ht₀le := hle L' _ hK0
    have ht₀ge := hge L' _ hL0
    have ht₁ge := hge L' _ hL1
    rw [hφ] at ht₀le ht₀ge ht₁ge
    have hpos : 0 < f L' x - f L' y := by
      by_contra hneg
      nlinarith
    nlinarith [mul_pos (sub_pos.2 h01) hpos, mul_nonneg (sub_nonneg.2 h1) hpos.le]
  rw [hKeq]
  have := isConvexPolyhedron_setOf_forall fun L : N ↦
    (f L).toContinuousAffineMap - ContinuousAffineMap.const ℝ E (u L)
  simpa [sub_nonpos] using this

/-- In a space of dimension `d`, the `d`-faces of a tessellation are its cells. -/
theorem tessFaces_finrank (hT : IsTessellation T) : tessFaces (finrank ℝ E) T = T := by
  ext F
  rw [mem_tessFaces]
  constructor
  · rintro ⟨K, hK, hF⟩
    rw [faces_finrank (hT.interior_nonempty K hK), mem_singleton_iff] at hF
    exact hF ▸ hK
  · intro hF
    exact ⟨F, hF, by rw [faces_finrank (hT.interior_nonempty F hF)]; rfl⟩

/-- A Hausdorff real topological vector space admitting a tessellation is finite-dimensional. -/
theorem finiteDimensional (hT : IsTessellation T) : FiniteDimensional ℝ E := by
  have := hT.locallyCompactSpace
  exact .of_locallyCompactSpace ℝ

/-- A tessellation of a Hausdorff real topological vector space has countably many `k`-faces:
it has countably many cells, each a polyhedron with finitely many faces. -/
theorem countable_tessFaces (hT : IsTessellation T) (k : ℕ) : (tessFaces k T).Countable :=
  hT.countable.biUnion fun _ hK ↦ (((hT.isConvexPolyhedron hK).finite_setOf_isExposed.preimage
    fun _ _ _ _ h ↦ NonemptyCompacts.ext h).countable).mono fun _ hF ↦ (mem_faces.1 hF).1

/-- Only finitely many `k`-faces of a tessellation of a Hausdorff real topological vector space
meet a given compact set. -/
theorem finite_setOf_tessFaces_inter_nonempty (hT : IsTessellation T) (k : ℕ) {C : Set E}
    (hC : IsCompact C) : {F ∈ tessFaces k T | ((F : Set E) ∩ C).Nonempty}.Finite := by
  refine ((hT.finite_setOf_inter_nonempty hC).biUnion fun K hK ↦
    (hT.isConvexPolyhedron hK.1).finite_setOf_isExposed.preimage
      fun _ _ _ _ h ↦ NonemptyCompacts.ext h).subset ?_
  rintro F ⟨hF, hFC⟩
  obtain ⟨K, hK, hFK⟩ := mem_tessFaces.1 hF
  have hFK := (mem_faces.1 hFK).1
  exact mem_biUnion ⟨hK, hFC.mono (inter_subset_inter_left _ hFK.subset)⟩ hFK

end TopologicalVectorSpace

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Set (NonemptyCompacts E)} {K L : NonemptyCompacts E}

/-- **Cells are polytopes.** Every cell of a tessellation is the convex hull
of finitely many points. -/
theorem exists_finset_eq_convexHull (hT : IsTessellation T) (hK : K ∈ T) :
    ∃ s : Finset E, convexHull ℝ (s : Set E) = K := by
  have := hT.finiteDimensional
  obtain ⟨s, hs⟩ := isConvexPolyhedron_and_isBounded_iff_convexHull.1
    ⟨hT.isConvexPolyhedron hK, K.isCompact.isBounded⟩
  exact ⟨s, hs.symm⟩

/-- In a space of dimension `d`, every cell of a tessellation has a `k`-face for every `k ≤ d`. -/
theorem faces_nonempty (hT : IsTessellation T) (hK : K ∈ T) {k : ℕ} (hk : k ≤ finrank ℝ E) :
    (faces k K).Nonempty := by
  have := hT.finiteDimensional
  obtain ⟨s, hs⟩ := hT.exists_finset_eq_convexHull hK
  have hP : IsConvexPolytope (K : Set E) := hs ▸ s.finite_toSet.isConvexPolytope_convexHull
  -- The cell is its own `d`-face, so its affine hull is the whole space.
  have hdim : finrank ℝ (vectorSpan ℝ (K : Set E)) = finrank ℝ E :=
    (mem_faces.1 ((faces_finrank (hT.interior_nonempty K hK)).symm ▸ mem_singleton K)).2
  obtain ⟨F, hF, hFne, hFk⟩ :=
    hP.exists_isExposed_finrank_vectorSpan_eq K.nonempty (hdim.symm ▸ hk)
  exact ⟨⟨⟨F, hF.isCompact K.isCompact⟩, hFne⟩, hF, hFk⟩

/-- A tessellation of a space of dimension `d` has `k`-faces exactly for `k ≤ d`. -/
theorem tessFaces_nonempty_iff (hT : IsTessellation T) {k : ℕ} :
    (tessFaces k T).Nonempty ↔ k ≤ finrank ℝ E := by
  have := hT.finiteDimensional
  refine ⟨fun h ↦ not_lt.1 fun hk ↦ ?_, fun hk ↦ ?_⟩
  · simp [tessFaces_eq_empty_of_finrank_lt hk] at h
  · obtain ⟨K, hK, -⟩ := hT.exists_mem 0
    obtain ⟨F, hF⟩ := hT.faces_nonempty hK hk
    exact ⟨F, mem_tessFaces.2 ⟨K, hK, hF⟩⟩

end Normed

end IsTessellation

section ZeroCell

variable {E : Type*} [Zero E] [TopologicalSpace E]

open Classical in
/-- The **zero cell** of a set of cells `T`: a cell having the origin in its interior, and the
singleton `{0}` if there is none. For a tessellation there is at most one such cell
(`TauCeti.IsTessellation.zeroCell_eq`). -/
def _root_.Set.zeroCell (T : Set (NonemptyCompacts E)) : NonemptyCompacts E :=
  if h : ∃ K ∈ T, (0 : E) ∈ interior (K : Set E) then h.choose else {0}

open Classical in
/-- The defining choice of the zero cell, including the fallback when no cell qualifies. -/
theorem _root_.Set.zeroCell_def (T : Set (NonemptyCompacts E)) :
    zeroCell T = if h : ∃ K ∈ T, (0 : E) ∈ interior (K : Set E) then h.choose else {0} :=
  (rfl)

/-- If some cell of `T` has the origin in its interior, the zero cell is a cell of `T`. -/
theorem zeroCell_mem {T : Set (NonemptyCompacts E)}
    (h : ∃ K ∈ T, (0 : E) ∈ interior (K : Set E)) : zeroCell T ∈ T := by
  rw [zeroCell_def, dite_eq_left h]
  exact h.choose_spec.1

/-- If some cell of `T` has the origin in its interior, the zero cell does. -/
theorem zero_mem_interior_zeroCell {T : Set (NonemptyCompacts E)}
    (h : ∃ K ∈ T, (0 : E) ∈ interior (K : Set E)) :
    (0 : E) ∈ interior (zeroCell T : Set E) := by
  rw [zeroCell_def, dite_eq_left h]
  exact h.choose_spec.2

/-- If no cell of `T` has the origin in its interior, the zero cell is `{0}` by convention. -/
theorem zeroCell_eq_singleton {T : Set (NonemptyCompacts E)}
    (h : ¬∃ K ∈ T, (0 : E) ∈ interior (K : Set E)) : zeroCell T = {0} := by
  rw [zeroCell_def, dite_eq_right h]

end ZeroCell

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] in
/-- If a cell of a tessellation contains the origin in its interior, it equals the zero cell. -/
theorem IsTessellation.zeroCell_eq {T : Set (NonemptyCompacts E)} (hT : IsTessellation T)
    {K : NonemptyCompacts E} (hK : K ∈ T) (h0 : (0 : E) ∈ interior (K : Set E)) :
    zeroCell T = K := by
  have h : ∃ K ∈ T, (0 : E) ∈ interior (K : Set E) := ⟨K, hK, h0⟩
  by_contra hne
  exact disjoint_left.1 (hT.pairwise_disjoint_interior (zeroCell_mem h) hK hne)
    (zero_mem_interior_zeroCell h) h0

end TauCeti
