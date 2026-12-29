/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Convex.Extreme

/-!
# Extending a subdivision of a subcomplex

For a locally finite complex in a finite-dimensional real normed space, a locally finite
subdivision of a subcomplex extends to a locally finite subdivision of the whole complex,
without changing the prescribed triangulation on the subcomplex.
This is the relative subdivision theorem used to make triangulations agree on overlaps.

The restriction of a subdivision to any original simplex triangulates that simplex.
More generally, a subdivision induces a subdivision of every original subcomplex by retaining
its whole closed simplices (`IsSubdivision.restrictConvexHull`). This restriction is available over
an arbitrary ordered field, without topological or finite-dimensional assumptions. It rests on the
fact that a simplex of a complex which is covered by other simplices lies in one of them. So a
subcomplex contains every simplex that lies in its underlying space
(`mem_faces_of_convexHull_subset_space`).

Consequently the prescribed triangulation meets each remaining simplex in a subcomplex
of its boundary, and the cell-extension theorem applies to the remaining simplices.

Reference: Rourke--Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter 2,
relative subdivisions of simplicial complexes. The construction uses the cell-coning
extension in `TauCeti.Analysis.Convex.SimplicialComplex.Subdivision`.
-/

public section

open Set

namespace Geometry.SimplicialComplex

section LinearOrderedField

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] {K L A : SimplicialComplex 𝕜 E} {s : Finset E}

/-- A subdivision of a subcomplex restricts to its intersection with every simplex of the
containing complex. -/
theorem IsSubdivision.space_restrict_of_le (h : L.IsSubdivision A) (hAK : A ≤ K)
    (hs : s ∈ K.faces) :
    (L.restrict (convexHull 𝕜 (s : Set E))).space = L.space ∩ convexHull 𝕜 (s : Set E) := by
  classical
  refine (space_restrict_subset (convex_convexHull 𝕜 _)).antisymm ?_
  rintro x ⟨hxL, hxs⟩
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxL
  obtain ⟨u, hu, htu⟩ := h.exists_convexHull_subset ht
  have hext := (K.indep (hAK hu)).isExtreme_convexHull_inter (s : Set E)
  have hxus := K.inter_subset_convexHull (hAK hu) hs ⟨htu hxt, hxs⟩
  have hx' := hext.convexHull_inter_subset htu ⟨hxt, hxus⟩
  have hsub : (t : Set E) ∩ convexHull 𝕜 ((u : Set E) ∩ s) ⊆
      ↑(t.filter fun v => v ∈ convexHull 𝕜 (s : Set E)) := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨hv.1, convexHull_mono inter_subset_right hv.2⟩
  have hxfilter := convexHull_mono hsub hx'
  have hne := convexHull_nonempty_iff.mp (Set.nonempty_of_mem hxfilter)
  exact mem_space_iff.mpr ⟨_, mem_restrict_faces.mpr
    ⟨L.down_closed ht (Finset.filter_subset _ _) hne,
      fun v hv => (Finset.mem_filter.mp hv).2⟩, hxfilter⟩

/-- The restriction of a subdivision to an original simplex triangulates that simplex. -/
theorem IsSubdivision.space_restrict (h : L.IsSubdivision K) (hs : s ∈ K.faces) :
    (L.restrict (convexHull 𝕜 (s : Set E))).space = convexHull 𝕜 (s : Set E) := by
  rw [h.space_restrict_of_le le_rfl hs, h.space_eq,
    inter_eq_right.mpr (convexHull_subset_space hs)]

/-- Every vertex of a complex remains a vertex of each subdivision. -/
theorem IsSubdivision.vertices_subset (h : L.IsSubdivision K) : K.vertices ⊆ L.vertices := by
  classical
  intro x hx
  have hspace := h.space_restrict (mem_vertices.mp hx)
  simp only [Finset.coe_singleton, convexHull_singleton] at hspace
  have hxL : x ∈ (L.restrict {x}).space := hspace.symm ▸ mem_singleton x
  exact mem_space_restrict_singleton.mp hxL

/-- A simplex that lies in a simplex of a complex and is covered by some simplices of the complex
lies in one of them. -/
theorem exists_mem_convexHull_subset_of_subset_biUnion {S : Set (Finset E)} (hS : S ⊆ K.faces)
    {t : Finset E} (ht : t ∈ K.faces) (hs : s.Nonempty)
    (hst : convexHull 𝕜 (s : Set E) ⊆ convexHull 𝕜 (t : Set E))
    (h : convexHull 𝕜 (s : Set E) ⊆ ⋃ u ∈ S, convexHull 𝕜 (u : Set E)) :
    ∃ u ∈ S, convexHull 𝕜 (s : Set E) ⊆ convexHull 𝕜 (u : Set E) := by
  -- The barycenter of `s` lies in some `u`. The face of `t` in which `u` meets `t` contains it, and
  -- hence contains `s`.
  have hx : s.centerMass (fun _ ↦ (1 : 𝕜)) id ∈ convexHull 𝕜 (s : Set E) :=
    s.centerMass_id_mem_convexHull (fun _ _ ↦ zero_le_one) (Finset.sum_pos (fun _ _ ↦ one_pos) hs)
  obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp (h hx)
  have hext := (K.indep ht).isExtreme_convexHull_inter (u : Set E)
  have hxtu := K.inter_subset_convexHull ht (hS hu) ⟨hst hx, hxu⟩
  refine ⟨u, hu, convexHull_min ?_ (convex_convexHull 𝕜 _)⟩
  exact (hext.subset_of_centerMass_mem (fun _ _ ↦ one_pos) hst hxtu).trans
    (convexHull_mono inter_subset_right)

/-- A simplex of a complex that is covered by some simplices of the complex is a face of one of
them. -/
theorem exists_mem_subset_of_convexHull_subset_biUnion {S : Set (Finset E)} (hS : S ⊆ K.faces)
    (hs : s ∈ K.faces) (h : convexHull 𝕜 (s : Set E) ⊆ ⋃ u ∈ S, convexHull 𝕜 (u : Set E)) :
    ∃ u ∈ S, s ⊆ u := by
  obtain ⟨u, hu, hsu⟩ := exists_mem_convexHull_subset_of_subset_biUnion hS hs
    (K.nonempty_of_mem_faces hs) subset_rfl h
  exact ⟨u, hu, (K.face_subset_face_iff hs (hS hu)).mp hsu⟩

/-- A simplex of a complex that lies in the underlying space of a subcomplex is a face of the
subcomplex. -/
theorem mem_faces_of_convexHull_subset_space (h : A ≤ K) (hs : s ∈ K.faces)
    (hsA : convexHull 𝕜 (s : Set E) ⊆ A.space) : s ∈ A.faces := by
  obtain ⟨u, hu, hsu⟩ := exists_mem_subset_of_convexHull_subset_biUnion h hs hsA
  exact A.down_closed hu hsu (K.nonempty_of_mem_faces hs)

/-- A subdivision induces a subdivision of every original subcomplex, by retaining the
closed simplices contained in its underlying space. This holds over an ordered field,
without a topology or a finite-dimensionality assumption. -/
theorem IsSubdivision.restrictConvexHull (h : L.IsSubdivision K) (hAK : A ≤ K) :
    (L.restrictConvexHull A.space).IsSubdivision A := by
  classical
  have hspace : (L.restrictConvexHull A.space).space = A.space := by
    refine (space_restrictConvexHull_subset.trans inter_subset_right).antisymm ?_
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    have hxL : x ∈ (L.restrict (convexHull 𝕜 (s : Set E))).space :=
      (h.space_restrict (hAK hs)).symm ▸ hxs
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxL
    obtain ⟨htL, hts⟩ := mem_restrict_faces.mp ht
    refine mem_space_iff.mpr ⟨t, mem_restrictConvexHull_faces.mpr ⟨htL, ?_⟩, hxt⟩
    exact (convexHull_min hts (convex_convexHull 𝕜 _)).trans (convexHull_subset_space hs)
  refine ⟨hspace, ?_⟩
  intro s hs
  obtain ⟨hsL, hsA⟩ := mem_restrictConvexHull_faces.mp hs
  obtain ⟨t, ht, hst⟩ := h.exists_convexHull_subset hsL
  exact exists_mem_convexHull_subset_of_subset_biUnion hAK ht (L.nonempty_of_mem_faces hsL) hst hsA

end LinearOrderedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L A : SimplicialComplex ℝ E}

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The intrinsic frontier of a simplex of `K` outside the subcomplex `A` is covered by the
subcomplex together with the other simplices of `K` outside `A` that it contains. -/
private lemma intrinsicFrontier_subset_space_union (s : {s : K.faces // s.val ∉ A.faces}) :
    intrinsicFrontier ℝ (convexHull ℝ (s.val.val : Set E)) ⊆
      A.space ∪ ⋃ (t : {s : K.faces // s.val ∉ A.faces})
        (_ : t ≠ s ∧ convexHull ℝ (t.val.val : Set E) ⊆ convexHull ℝ (s.val.val : Set E)),
        convexHull ℝ (t.val.val : Set E) := by
  intro x hx
  obtain ⟨t, ht, h⟩ := mem_iUnion₂.1 (intrinsicFrontier_convexHull_subset_iUnion s.val.property hx)
  obtain ⟨⟨hne, hsub⟩, hxt⟩ := mem_iUnion.1 h
  by_cases htA : t ∈ A.faces
  · exact .inl (convexHull_subset_space htA hxt)
  · exact .inr (mem_iUnion₂.mpr ⟨⟨⟨t, ht⟩, htA⟩,
      ⟨fun h => hne (congrArg (fun j : {s : K.faces // s.val ∉ A.faces} => j.val.val) h), hsub⟩,
          hxt⟩)

/-- In a finite-dimensional real normed space, a locally finite subdivision of a subcomplex
of a locally finite complex extends to a locally finite subdivision of the whole complex.
Its restriction to the original subcomplex is exactly the prescribed subdivision, so no new
simplex with all vertices there is introduced. -/
theorem IsSubdivision.exists_extension (h : L.IsSubdivision A) (hAK : A ≤ K)
    (hK : LocallyFinite fun s : K.faces => convexHull ℝ (s : Set E))
    (hL : LocallyFinite fun s : L.faces => convexHull ℝ (s : Set E)) :
    ∃ M : SimplicialComplex ℝ E, M.IsSubdivision K ∧ M.restrict A.space = L ∧
      LocallyFinite fun s : M.faces => convexHull ℝ (s : Set E) := by
  classical
  -- Attach exactly the original simplices which are outside the prescribed subcomplex.
  let J := {s : K.faces // s.val ∉ A.faces}
  let P : J → Set E := fun s => convexHull ℝ (s.val.val : Set E)
  have hPc (s : J) : IsCompact (P s) := s.val.val.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hPv (s : J) : Convex ℝ (P s) := convex_convexHull ℝ _
  have hPne (s : J) : (P s).Nonempty :=
    convexHull_nonempty_iff.mpr (K.nonempty_of_mem_faces s.val.property)
  choose p hp using fun s ↦ (hPne s).intrinsicInterior (hPv s)
  have hP : LocallyFinite P := hK.comp_injective Subtype.val_injective
  have hri : Pairwise fun s t : J => Disjoint (intrinsicInterior ℝ (P s))
      (intrinsicInterior ℝ (P t)) :=
    K.pairwise_disjoint_intrinsicInterior.comp_of_injective Subtype.val_injective
  have hfr (s : J) : intrinsicFrontier ℝ (P s) ⊆
      L.space ∪ ⋃ (t : J) (_ : t ≠ s ∧ P t ⊆ P s), P t := by
    rw [h.space_eq]
    exact intrinsicFrontier_subset_space_union s
  have hLi (s : J) : Disjoint (intrinsicInterior ℝ (P s)) L.space := by
    rw [h.space_eq]
    exact disjoint_intrinsicInterior_space_of_not_mem hAK s.val.property s.property
  -- Each attachment meets the prescribed subdivision in finitely many boundary simplices.
  obtain ⟨M, hML, hMs, hMP, hMf⟩ := exists_subdivision_extending L P hPc hPv p hp hP hri hfr
    (fun s x ⟨hxP, hxL⟩ => (h.space_restrict_of_le hAK s.val.property).symm ▸ ⟨hxL, hxP⟩)
    hLi (fun s => finite_faces_restrict hL (hPc s))
  have hMf' : ∀ s ∈ M.faces, s ∈ L.faces ∨ ∃ i, (s : Set E) ⊆ P i := by
    intro s hs
    exact (hMf s hs).imp id fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩
  -- The prescribed part and the remaining original simplices cover the whole complex.
  have hspace : M.space = K.space := by
    rw [hMs, h.space_eq]
    refine Subset.antisymm ?_ ?_
    · rintro x (hxA | hxP)
      · exact space_mono hAK hxA
      · obtain ⟨s, hxs⟩ := mem_iUnion.mp hxP
        exact convexHull_subset_space s.val.property hxs
    · intro x hxK
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxK
      by_cases hsA : s ∈ A.faces
      · exact .inl (convexHull_subset_space hsA hxs)
      · exact .inr (mem_iUnion.mpr ⟨⟨⟨s, hs⟩, hsA⟩, hxs⟩)
  refine ⟨M, ⟨hspace, ?_⟩, h.space_eq ▸ hML,
    locallyFinite_convexHull_of_finite_restrict hPv hP hL (fun s => (hMP s).2) hMf'⟩
  intro s hs
  rcases hMf' s hs with hsL | ⟨t, hst⟩
  · obtain ⟨t, ht, hst⟩ := h.exists_convexHull_subset hsL
    exact ⟨t, hAK ht, hst⟩
  · exact ⟨t.val.val, t.val.property, convexHull_min hst (hPv t)⟩

/-- A finite subdivision of a subcomplex of a finite complex extends to a finite subdivision
of the whole complex, retaining the prescribed triangulation exactly. -/
theorem IsSubdivision.exists_finite_extension (h : L.IsSubdivision A) (hAK : A ≤ K)
    (hK : K.faces.Finite) (hL : L.faces.Finite) :
    ∃ M : SimplicialComplex ℝ E, M.IsSubdivision K ∧ M.restrict A.space = L ∧ M.faces.Finite := by
  let := hK.fintype
  let := hL.fintype
  obtain ⟨M, hMK, hMA, hM⟩ := h.exists_extension hAK
    (locallyFinite_of_finite _) (locallyFinite_of_finite _)
  have hc : IsCompact K.space := isCompact_space_of_finite hK
  have hfin := finite_faces_of_isCompact_space hM (hMK.space_eq.symm ▸ hc)
  exact ⟨M, hMK, hMA, hfin⟩

end Geometry.SimplicialComplex
