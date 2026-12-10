/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Subdivision.Incidence

/-!
# Subdivision invariance of signed polyhedral boundaries

The signed facet sum is invariant under oriented subdivision. On a common finite complex,
internal facets occur in pairs with opposite signs, while external facets subdivide
the original signed facets. A further refinement puts arbitrary subdivisions on one complex.

Adapted from the complex refinement, internal and external facet, and subdivision proofs in
`Mei/Geometry/Convex/PolyhedralCochain/` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Set Module

noncomputable section

open TauCeti (FinitePolyhedralComplex OrientedCell PolyhedralCochain)

namespace TauCeti.OrientedCell

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {k : ℕ}
  {σ τ : OrientedCell h k} {υ ω : OrientedCell h (k + 1)}
  {C : FinitePolyhedralComplex h}

/-- A refined boundary facet contained in a coarse boundary facet inherits
exactly its signed conormal orientation, and is one of its subdivision pieces. -/
theorem mem_subdivisionPieces_of_mem_boundaryFacets
    {σ τ : OrientedCell h k} {υ ω : OrientedCell h (k + 1)}
    {C : FinitePolyhedralComplex h}
    (hτ : τ ∈ σ.subdivisionPieces C) (hυ : υ ∈ τ.boundaryFacets)
    (hω : ω ∈ σ.boundaryFacets) (hsub : υ.carrier ⊆ ω.carrier) :
    υ ∈ ω.subdivisionPieces C := by
  obtain ⟨hτC, hτσ, hτo⟩ := (σ.mem_subdivisionPieces C τ).mp hτ
  obtain ⟨F, hF, hFn, hFd, rfl⟩ := (τ.mem_boundaryFacets υ).mp hυ
  obtain ⟨G, hG, hGn, hGd, rfl⟩ := (σ.mem_boundaryFacets ω).mp hω
  simp only [boundaryFacet_carrier] at hsub
  apply (mem_subdivisionPieces _ C _).mpr
  refine ⟨?_, by simpa only [boundaryFacet_carrier] using hsub, ?_⟩
  · rw [boundaryFacet_carrier]
    exact C.face_closed τ.carrier hτC F ⟨hFn, hF⟩
  · exact σ.boundaryFacet_orientation_eq_of_subset τ hτσ hτo
      hG hGn hGd hF hFn hFd hsub

/-- A cell of codimension one inside a coarser cell either has relative interior inside
the coarse relative interior, or lies in a unique coarse facet. -/
theorem intrinsicInterior_subset_or_existsUnique_boundaryFacet (σ : OrientedCell h k)
    (τ : OrientedCell h (k + 1)) (hτσ : τ.carrier ⊆ σ.carrier) :
    intrinsicInterior ℝ τ.carrier ⊆ intrinsicInterior ℝ σ.carrier ∨
      ∃! υ : OrientedCell h (k + 1), υ ∈ σ.boundaryFacets ∧ τ.carrier ⊆ υ.carrier := by
  have := h.finiteDimensional
  by_cases hinter : intrinsicInterior ℝ τ.carrier ⊆ intrinsicInterior ℝ σ.carrier
  · exact Or.inl hinter
  right
  obtain ⟨x, hxτ, hxσ⟩ := Set.not_subset.mp hinter
  have hxfront : x ∈ intrinsicFrontier ℝ σ.carrier := by
    rw [← intrinsicClosure_sdiff_intrinsicInterior]
    exact ⟨subset_intrinsicClosure (hτσ (intrinsicInterior_subset hxτ)), hxσ⟩
  rw [σ.intrinsicFrontier_eq_biUnion_boundaryFacets] at hxfront
  obtain ⟨υ, hυ, hxυ⟩ := Set.mem_iUnion₂.mp hxfront
  obtain ⟨F, hF, hFn, hFd, hυeq⟩ := (σ.mem_boundaryFacets υ).mp hυ
  have hυcarrier : υ.carrier = F := by rw [hυeq, boundaryFacet_carrier]
  have hτF : τ.carrier ⊆ F := by
    have hwhole := (hF.inter_of_subset hτσ).eq_of_mem_intrinsicInterior
      ⟨hυcarrier ▸ hxυ, intrinsicInterior_subset hxτ⟩ hxτ
    exact fun y hy => (hwhole.symm ▸ hy).1
  refine ⟨υ, ⟨hυ, hυcarrier ▸ hτF⟩, ?_⟩
  rintro ω ⟨hω, hτω⟩
  obtain ⟨G, hG, hGn, hGd, hωeq⟩ := (σ.mem_boundaryFacets ω).mp hω
  have hωcarrier : ω.carrier = G := by rw [hωeq, boundaryFacet_carrier]
  rw [hωcarrier] at hτω
  have hsub : τ.carrier ⊆ F ∩ G := fun y hy => ⟨hτF hy, hτω hy⟩
  have hlow := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
  have hupp := Submodule.finrank_mono (vectorSpan_mono ℝ (inter_subset_left : F ∩ G ⊆ F))
  have hτdim := τ.finrank_vectorSpan_add
  have hσdim := σ.finrank_vectorSpan_add
  have he : F ∩ G = F :=
    ((hF.inter hG).mono hF.subset inter_subset_left).eq_of_finrank_vectorSpan_eq
      (τ.nonempty.mono fun y hy => ⟨hτF hy, hτω hy⟩) (by omega)
  have hFG : F = G := hF.eq_of_subset_of_finrank_add_one hFn hFd hG
    (he ▸ inter_subset_right) (by intro hGP; rw [hGP] at hGd; omega)
  have hcarrier : ω.carrier = υ.carrier :=
    hωcarrier.trans (hFG.symm.trans hυcarrier.symm)
  have heq : σ.boundaryFacetsEquiv ⟨ω, hω⟩ = σ.boundaryFacetsEquiv ⟨υ, hυ⟩ :=
    Subtype.ext (by simpa only [coe_boundaryFacetsEquiv_apply] using hcarrier)
  exact congrArg Subtype.val (σ.boundaryFacetsEquiv.injective heq)

/-- Every external piece of a signed boundary facet occurs in exactly one refined
parent boundary, with its inherited orientation. -/
theorem existsUnique_boundaryFacet_of_mem_subdivisionPieces (σ : OrientedCell h k)
    {C : FinitePolyhedralComplex h}
    (hQ : IsOrientedSubdivision σ (σ.subdivisionPieces C))
    {ω τ : OrientedCell h (k + 1)} (hω : ω ∈ σ.boundaryFacets)
    (hτ : τ ∈ ω.subdivisionPieces C) :
    ∃! υ : OrientedCell h k, υ ∈ σ.subdivisionPieces C ∧ τ ∈ υ.boundaryFacets := by
  have := h.finiteDimensional
  obtain ⟨F, hF, hne, hdim, rfl⟩ := (σ.mem_boundaryFacets ω).mp hω
  obtain ⟨hτC, hτF, ho⟩ :=
    ((σ.boundaryFacet hF hne hdim).mem_subdivisionPieces C τ).mp hτ
  rw [boundaryFacet_carrier] at hτF
  obtain ⟨x, hx⟩ := τ.nonempty.intrinsicInterior τ.rational.convex
  obtain ⟨υ, hυ, hxP⟩ := Set.mem_iUnion₂.mp
    (hQ.biUnion_carrier ▸ hF.subset (hτF (intrinsicInterior_subset hx)))
  obtain ⟨hP, hsub, hυo⟩ := (σ.mem_subdivisionPieces C υ).mp hυ
  have hτP : τ.carrier ⊆ υ.carrier := C.subset_of_mem_intrinsicInterior hτC hP hx hxP
  have he : IsExposed ℝ υ.carrier τ.carrier :=
    (C.isPolyhedralFace_of_subset hτC hP hτP).isExposed
  have hdf : finrank ℝ (vectorSpan ℝ τ.carrier) + 1 =
      finrank ℝ (vectorSpan ℝ υ.carrier) := by
    have := τ.finrank_vectorSpan_add
    have := υ.finrank_vectorSpan_add
    omega
  have hτeq : τ = υ.boundaryFacet he τ.nonempty hdf := by
    apply OrientedCell.ext (by simp)
    exact ho.trans (σ.boundaryFacet_orientation_eq_of_subset υ hsub hυo
      hF hne hdim he τ.nonempty hdf hτF).symm
  have hτmem : τ ∈ υ.boundaryFacets := by
    rw [hτeq]
    exact υ.boundaryFacet_mem_boundaryFacets he τ.nonempty hdf
  refine ⟨υ, ⟨hυ, hτmem⟩, ?_⟩
  intro ξ hξ
  obtain ⟨hξC, _, hξo⟩ := (σ.mem_subdivisionPieces C ξ).mp hξ.1
  exact C.eq_of_common_boundaryFacet hξC hP
    ((hQ.affineSpan_eq hξ.1).trans (hQ.affineSpan_eq hυ).symm)
    (hξo.trans hυo.symm) hξ.2 hτmem

/-- A complex subdividing a cell also subdivides each signed boundary facet,
with its inherited orientation. -/
theorem isOrientedSubdivision_boundaryFacet_subdivisionPieces (σ : OrientedCell h k)
    {C : FinitePolyhedralComplex h}
    (hQ : IsOrientedSubdivision σ (σ.subdivisionPieces C))
    {τ : OrientedCell h (k + 1)} (hτ : τ ∈ σ.boundaryFacets) :
    IsOrientedSubdivision τ (τ.subdivisionPieces C) := by
  obtain ⟨F, hF, hne, hd, rfl⟩ := (σ.mem_boundaryFacets τ).mp hτ
  apply isOrientedSubdivision_subdivisionPieces_of_cover
  intro x hx
  rw [boundaryFacet_carrier] at hx
  obtain ⟨υ, hυ, hxυ⟩ := Set.mem_iUnion₂.mp (hQ.biUnion_carrier ▸ hF.subset hx)
  obtain ⟨hυC, hυσ, _⟩ := (σ.mem_subdivisionPieces C υ).mp hυ
  exact ⟨F ∩ υ.carrier, C.face_closed υ.carrier hυC _
      ⟨⟨x, hx, hxυ⟩, hF.inter_of_subset hυσ⟩,
    by simpa only [boundaryFacet_carrier] using (inter_subset_left : F ∩ υ.carrier ⊆ F),
    hx, hxυ⟩

/-- Each external signed facet of a refined parent is a subdivision piece of
exactly one signed coarse facet. This identifies its orientation as well as
its support. -/
theorem existsUnique_mem_subdivisionPieces_of_external_boundaryFacet
    (hτ : τ ∈ σ.subdivisionPieces C) (hυ : υ ∈ τ.boundaryFacets)
    (hfront : υ.carrier ⊆ intrinsicFrontier ℝ σ.carrier) :
    ∃! ω : OrientedCell h (k + 1), ω ∈ σ.boundaryFacets ∧
      υ ∈ ω.subdivisionPieces C := by
  have := h.finiteDimensional
  have hsub : υ.carrier ⊆ σ.carrier := by
    obtain ⟨F, hF, _, _, rfl⟩ := (τ.mem_boundaryFacets υ).mp hυ
    rw [boundaryFacet_carrier]
    exact hF.subset.trans ((σ.mem_subdivisionPieces C τ).mp hτ).2.1
  have hnot : ¬intrinsicInterior ℝ υ.carrier ⊆ intrinsicInterior ℝ σ.carrier := by
    intro hinto
    obtain ⟨x, hx⟩ := υ.nonempty.intrinsicInterior υ.rational.convex
    have hxb := hfront (intrinsicInterior_subset hx)
    rw [← intrinsicClosure_sdiff_intrinsicInterior] at hxb
    exact hxb.2 (hinto hx)
  obtain ⟨ω, ⟨hω, hυω⟩, huniq⟩ :=
    (σ.intrinsicInterior_subset_or_existsUnique_boundaryFacet υ hsub).resolve_left hnot
  refine ⟨ω, ⟨hω, mem_subdivisionPieces_of_mem_boundaryFacets hτ hυ hω hυω⟩, ?_⟩
  rintro ξ ⟨hξ, hυξ⟩
  exact huniq ξ ⟨hξ, ((ξ.mem_subdivisionPieces C υ).mp hυξ).2.1⟩

end TauCeti.OrientedCell

namespace TauCeti.OrientedCell.IsOrientedSubdivision

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {k : ℕ}
  {σ : OrientedCell h k} {Q : Finset (OrientedCell h k)} {C : FinitePolyhedralComplex h}
  {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

open Classical in
/-- All internal facet occurrences cancel from the total signed boundary of a
complex subdivision. The sum retains parent indices, so coincident supports
are counted with their actual incidence multiplicities. -/
private theorem sum_internal_boundaryFacets_eq_zero
    (hQ : IsOrientedSubdivision σ Q)
    (hQC : ∀ η ∈ Q, η.carrier ∈ C.cells) (c : E) :
    (∑ τ ∈ Q, ∑ υ ∈ τ.boundaryFacets with
      ¬υ.carrier ⊆ intrinsicFrontier ℝ σ.carrier,
      PolyhedralCochain.mk (R := R) υ c) = 0 := by
  classical
  let S := Q.sigma fun τ => τ.boundaryFacets.filter fun υ =>
    ¬υ.carrier ⊆ intrinsicFrontier ℝ σ.carrier
  have hS (x : Σ _ : OrientedCell h k, OrientedCell h (k + 1)) :
      x ∈ S ↔ x.1 ∈ Q ∧ x.2 ∈ x.1.boundaryFacets ∧
        ¬x.2.carrier ⊆ intrinsicFrontier ℝ σ.carrier := by
    simp only [S, Finset.mem_sigma, Finset.mem_filter]
  rw [Finset.sum_sigma' Q]
  have hex (x) (hx : x ∈ S) :=
    (hQ.carrier_subset_intrinsicFrontier_or_existsUnique_reverse_mem_boundaryFacets
      hQC ((hS x).mp hx).1 ((hS x).mp hx).2.1).resolve_left ((hS x).mp hx).2.2
  let partner (x) (hx : x ∈ S) : Σ _ : OrientedCell h k, OrientedCell h (k + 1) :=
    ⟨(hex x hx).choose, x.2.reverse⟩
  have hp (x) (hx : x ∈ S) : partner x hx ∈ S :=
    (hS _).mpr ⟨(hex x hx).choose_spec.1.1, (hex x hx).choose_spec.1.2.2,
      by simpa only [partner, reverse_carrier] using ((hS x).mp hx).2.2⟩
  refine Finset.sum_involution partner (fun _ _ => by simp [partner])
    (fun x hx _ he => x.2.reverse_ne_self (congrArg Sigma.snd he)) hp ?_
  intro x hx
  apply Sigma.ext
  · exact ((hex (partner x hx) (hp x hx)).choose_spec.2 x.1
      ⟨((hS x).mp hx).1, (hex x hx).choose_spec.1.2.1.symm,
        by simpa only [partner, OrientedCell.reverse_reverse] using ((hS x).mp hx).2.1⟩).symm
  · exact heq_of_eq x.2.reverse_reverse

open Classical in
/-- The total boundary of all subdivision pieces contains only occurrences on
the coarse relative boundary: every internal occurrence cancels with its
unique oppositely oriented neighbor. -/
private theorem sum_cellCoboundary_eq_sum_external_boundaryFacets
    (hQ : IsOrientedSubdivision σ Q)
    (hQC : ∀ η ∈ Q, η.carrier ∈ C.cells) (c : E) :
    (∑ τ ∈ Q, τ.cellCoboundary (R := R) c) =
      ∑ τ ∈ Q, ∑ υ ∈ τ.boundaryFacets with
        υ.carrier ⊆ intrinsicFrontier ℝ σ.carrier, PolyhedralCochain.mk υ c := by
  classical
  have hsplit (τ : OrientedCell h k) : τ.cellCoboundary (R := R) c =
      (∑ υ ∈ τ.boundaryFacets with υ.carrier ⊆ intrinsicFrontier ℝ σ.carrier,
        PolyhedralCochain.mk υ c) +
      ∑ υ ∈ τ.boundaryFacets with ¬υ.carrier ⊆ intrinsicFrontier ℝ σ.carrier,
        PolyhedralCochain.mk υ c := by
    rw [cellCoboundary_apply]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, hQ.sum_internal_boundaryFacets_eq_zero hQC c, add_zero]

end TauCeti.OrientedCell.IsOrientedSubdivision

namespace TauCeti.OrientedCell

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {k : ℕ}
  {σ : OrientedCell h k} {C : FinitePolyhedralComplex h}
  {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- Refine the entire signed boundary sum into external pieces in a complex
subdivision. Every summand is a signed facet of a refined parent, by
`existsUnique_boundaryFacet_of_mem_subdivisionPieces`. -/
private theorem cellCoboundary_eq_sum_subdivisionPieces (σ : OrientedCell h k)
    {C : FinitePolyhedralComplex h}
    (hQ : IsOrientedSubdivision σ (σ.subdivisionPieces C)) (c : E) :
    σ.cellCoboundary (R := R) c =
      ∑ τ ∈ σ.boundaryFacets, ∑ υ ∈ τ.subdivisionPieces C, PolyhedralCochain.mk υ c := by
  classical
  rw [cellCoboundary_apply]
  exact Finset.sum_congr rfl fun τ hτ => PolyhedralCochain.mk_eq_sum_of_isOrientedSubdivision
    (σ.isOrientedSubdivision_boundaryFacet_subdivisionPieces hQ hτ) c

open Classical in
private theorem sum_external_boundaryFacets_eq_sum_subdivisionPieces
    (hQ : IsOrientedSubdivision σ (σ.subdivisionPieces C)) (c : E) :
    (∑ τ ∈ σ.subdivisionPieces C, ∑ υ ∈ τ.boundaryFacets with
      υ.carrier ⊆ intrinsicFrontier ℝ σ.carrier, PolyhedralCochain.mk (R := R) υ c) =
      ∑ ω ∈ σ.boundaryFacets, ∑ υ ∈ ω.subdivisionPieces C,
        PolyhedralCochain.mk υ c := by
  classical
  let S := (σ.subdivisionPieces C).sigma fun τ => τ.boundaryFacets.filter fun υ =>
    υ.carrier ⊆ intrinsicFrontier ℝ σ.carrier
  let T := σ.boundaryFacets.sigma fun ω => ω.subdivisionPieces C
  have hS (x : Σ _ : OrientedCell h k, OrientedCell h (k + 1)) :
      x ∈ S ↔ x.1 ∈ σ.subdivisionPieces C ∧ x.2 ∈ x.1.boundaryFacets ∧
        x.2.carrier ⊆ intrinsicFrontier ℝ σ.carrier := by
    simp only [S, Finset.mem_sigma, Finset.mem_filter]
  have hT (y : Σ _ : OrientedCell h (k + 1), OrientedCell h (k + 1)) :
      y ∈ T ↔ y.1 ∈ σ.boundaryFacets ∧ y.2 ∈ y.1.subdivisionPieces C := by
    simp only [T, Finset.mem_sigma]
  have hex (x) (hx : x ∈ S) :=
    existsUnique_mem_subdivisionPieces_of_external_boundaryFacet
      ((hS x).mp hx).1 ((hS x).mp hx).2.1 ((hS x).mp hx).2.2
  let f (x) (hx : x ∈ S) : Σ _ : OrientedCell h (k + 1), OrientedCell h (k + 1) :=
    ⟨(hex x hx).choose, x.2⟩
  have hf (x) (hx : x ∈ S) : f x hx ∈ T :=
    (hT _).mpr (hex x hx).choose_spec.1
  -- Match external occurrences by the signed refined facet. Its parent is
  -- unique among equally oriented cells in the common affine span.
  have hinj (x) (hx : x ∈ S) (y) (hy : y ∈ S) (he : f x hx = f y hy) : x = y := by
    have hxy : x.2 = y.2 := congrArg Sigma.snd he
    obtain ⟨hxQ, hxF, _⟩ := (hS x).mp hx
    obtain ⟨hyQ, hyF, _⟩ := (hS y).mp hy
    have hp := C.eq_of_common_boundaryFacet
      ((σ.mem_subdivisionPieces C x.1).mp hxQ).1
      ((σ.mem_subdivisionPieces C y.1).mp hyQ).1
      ((hQ.affineSpan_eq hxQ).trans (hQ.affineSpan_eq hyQ).symm)
      ((hQ.orientation_eq _ hxQ).trans (hQ.orientation_eq _ hyQ).symm)
      hxF (hxy ▸ hyF)
    exact Sigma.ext hp (heq_of_eq hxy)
  have hsurj (y) (hy : y ∈ T) : ∃ x hx, f x hx = y := by
    obtain ⟨hyF, hyQ⟩ := (hT y).mp hy
    obtain ⟨τ, ⟨hτ, hyτ⟩, _⟩ :=
      σ.existsUnique_boundaryFacet_of_mem_subdivisionPieces hQ hyF hyQ
    have hfront : y.2.carrier ⊆ intrinsicFrontier ℝ σ.carrier := by
      rw [σ.intrinsicFrontier_eq_biUnion_boundaryFacets]
      exact (((y.1.mem_subdivisionPieces C y.2).mp hyQ).2.1).trans
        (Set.subset_biUnion_of_mem (u := fun ω : OrientedCell h (k + 1) => ω.carrier) hyF)
    let x : Σ _ : OrientedCell h k, OrientedCell h (k + 1) := ⟨τ, y.2⟩
    have hx : x ∈ S := (hS x).mpr ⟨hτ, hyτ, hfront⟩
    refine ⟨x, hx, Sigma.ext ?_ (HEq.refl _)⟩
    exact ((hex x hx).choose_spec.2 y.1 ⟨hyF, hyQ⟩).symm
  rw [Finset.sum_sigma' (σ.subdivisionPieces C), Finset.sum_sigma' σ.boundaryFacets]
  exact Finset.sum_bij f hf hinj hsurj (fun _ _ => rfl)

/-- A finite complex subdividing a cell preserves its entire signed boundary:
the boundary of the original cell is the sum of the boundaries of its
same-codimension oriented pieces. -/
theorem cellCoboundary_eq_sum_cellCoboundary_subdivisionPieces
    (σ : OrientedCell h k) (hQ : IsOrientedSubdivision σ (σ.subdivisionPieces C)) (c : E) :
    σ.cellCoboundary (R := R) c =
      ∑ τ ∈ σ.subdivisionPieces C, τ.cellCoboundary c := by
  classical
  rw [hQ.sum_cellCoboundary_eq_sum_external_boundaryFacets
    (fun τ hτ => ((σ.mem_subdivisionPieces C τ).mp hτ).1)]
  exact (σ.cellCoboundary_eq_sum_subdivisionPieces hQ c).trans
    (sum_external_boundaryFacets_eq_sum_subdivisionPieces hQ c).symm

/-- The signed facet sum respects every oriented subdivision, including when
pieces meet along proper parts of their facets. -/
theorem cellCoboundary_eq_sum_of_isOrientedSubdivision {σ : OrientedCell h k}
    {Q : Finset (OrientedCell h k)} (hQ : IsOrientedSubdivision σ Q) (c : E) :
    σ.cellCoboundary (R := R) c = ∑ τ ∈ Q, τ.cellCoboundary c := by
  classical
  obtain ⟨C, hC⟩ := exists_common_subdivision (fun a : Option Q =>
    a.elim σ (fun τ => τ.val))
  have hpieces := hQ.subdivisionPieces_eq_biUnion C
    (fun τ hτ => hC (some ⟨τ, hτ⟩))
  calc
    σ.cellCoboundary c = ∑ υ ∈ σ.subdivisionPieces C, υ.cellCoboundary c :=
      σ.cellCoboundary_eq_sum_cellCoboundary_subdivisionPieces (hC none) c
    _ = ∑ τ ∈ Q, ∑ υ ∈ τ.subdivisionPieces C, υ.cellCoboundary c := by
      rw [hpieces, Finset.sum_biUnion (hQ.pairwiseDisjoint_subdivisionPieces C)]
    _ = ∑ τ ∈ Q, τ.cellCoboundary c := Finset.sum_congr rfl fun τ hτ =>
      (τ.cellCoboundary_eq_sum_cellCoboundary_subdivisionPieces (hC (some ⟨τ, hτ⟩)) c).symm

end TauCeti.OrientedCell
