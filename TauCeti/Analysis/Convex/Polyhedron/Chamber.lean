/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.VertexBasis
public import TauCeti.LinearAlgebra.Basis.NonnegRepr.Incidence

/-!
# Vertices of two translated dual chambers

Intersect the closed dual chamber of `a` with the translate by `δ` of the closed dual
chamber of `b`. A meeting point of faces whose normal spaces together span the primal
space is a vertex. At a simple vertex the active indices on each side give the unique
such pair of faces, and their normal spaces are complementary.

For a finite system of chambers, `Module.Basis.splittingFaces` lists the pairs of
geometric faces in this construction, counting each pair just once regardless of
how many chambers present either face. The reindexing in
`Module.Basis.sum_splittingFaces` is the geometric step in determinant splitting.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemma 17.6 and (17.14), pp. 100–101.
-/

public noncomputable section

open Set Submodule TauCeti

namespace Module.Basis

variable {𝕜 E ι κ : Type*}

section Pair

variable [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

variable (a : Basis ι 𝕜 E) (b : Basis κ 𝕜 E) {s : Set ι} {t : Set κ} {δ x : Dual 𝕜 E}

local notation "𝒜" => activeSet (Dual.eval 𝕜 E ∘ Sum.elim a b) (Sum.elim 0 (δ ∘ b))
local notation "𝒱" => extremePoints 𝕜
  (polyhedron (Dual.eval 𝕜 E ∘ Sum.elim a b) (Sum.elim 0 (δ ∘ b)))

variable [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Meeting faces with spanning normals determine a vertex of the chamber intersection. -/
theorem mem_extremePoints_of_mem_dualFace (ha : x ∈ a.dualFace s)
    (hb : x - δ ∈ b.dualFace t) (h : span 𝕜 (a '' s) ⊔ span 𝕜 (b '' t) = ⊤) :
    x ∈ 𝒱 := by
  rw [mem_dualFace_iff] at ha hb
  refine mem_extremePoints_iff_left.mpr ⟨mem_polyhedron.mpr ?_, fun y hy z hz hx ↦ ?_⟩
  · rintro (i | j)
    · exact ha.2 i
    · exact sub_nonneg.mp (hb.2 j)
  rw [← span_union] at h
  apply LinearMap.ext_on h
  rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
  · have hi' : Sum.inl i ∈ 𝒜 x := mem_activeSet.mpr (ha.1 i hi)
    exact (mem_activeSet.mp (mem_activeSet_of_mem_openSegment hy hz hx hi').1).trans
      (ha.1 i hi).symm
  · have hj' : Sum.inr j ∈ 𝒜 x := mem_activeSet.mpr (sub_eq_zero.mp (hb.1 j hj))
    exact (mem_activeSet.mp (mem_activeSet_of_mem_openSegment hy hz hx hj').1).trans
      (sub_eq_zero.mp (hb.1 j hj)).symm

/-- The active indices at a simple vertex split into two sets of coordinates with
complementary spans, defining faces containing the vertex and its translate. -/
theorem isCompl_span_of_dualVertex [Finite ι]
    (y : 𝒱) (h : LinearIndepOn 𝕜 (Sum.elim a b) (𝒜 y)) :
    let l := Sum.inl ⁻¹' 𝒜 y
    let r := Sum.inr ⁻¹' 𝒜 y
    y.val ∈ a.dualFace l ∧ y.val - δ ∈ b.dualFace r ∧
      IsCompl (span 𝕜 (a '' l)) (span 𝕜 (b '' r)) := by
  have := Finite.of_equiv ι (a.indexEquiv b)
  intro l r
  have hy := mem_polyhedron.mp y.property.1
  rw [mem_dualFace_iff, mem_dualFace_iff]
  refine ⟨⟨fun _ hi ↦ mem_activeSet.mp (mem_preimage.mp hi), fun i ↦ hy (.inl i)⟩,
    ⟨fun _ hj ↦ sub_eq_zero.mpr (mem_activeSet.mp (mem_preimage.mp hj)),
      fun j ↦ sub_nonneg.mpr (hy (.inr j))⟩, ?_⟩
  let B := (dualVertexBasis y h).reindex (Equiv.subtypeSum (p := fun i ↦ i ∈ 𝒜 y))
  have hc := B.linearIndependent.isCompl_span_image B.span_eq isCompl_range_inl_range_inr
  have hl : B ∘ Sum.inl = a ∘ (Subtype.val : l → ι) := by
    ext i
    rw [Function.comp_apply, reindex_apply, dualVertexBasis_apply]
    rfl
  have hr : B ∘ Sum.inr = b ∘ (Subtype.val : r → κ) := by
    ext j
    rw [Function.comp_apply, reindex_apply, dualVertexBasis_apply]
    rfl
  rw [← range_comp, ← range_comp, hl, hr] at hc
  rwa [range_comp, range_comp, Subtype.range_val, Subtype.range_val] at hc

end Pair

section System

variable [CommRing 𝕜] [LE 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  {P : Type*} {J : P → Type*} [Fintype P] [∀ p, Fintype (J p)]
  [∀ p, DecidableEq (J p)] (b : ∀ p, Basis (J p) 𝕜 E) (δ : Dual 𝕜 E)

open scoped Classical in
/-- Pairs of faces with complementary normal spaces meeting after the second face
is translated by `δ`. The faces are stored in their original positions. -/
def splittingFaces : Finset (Set (Dual 𝕜 E) × Set (Dual 𝕜 E)) :=
  let S := Finset.univ.image (fun u : Σ p, Finset (J p) ↦ (b u.1).dualFace ↑(u.2ᶜ))
  (S ×ˢ S).filter fun z ↦ IsCompl (span 𝕜 z.1).dualCoannihilator (span 𝕜 z.2).dualCoannihilator ∧
    ∃ x ∈ z.1, x - δ ∈ z.2

/-- Membership in the splitting sum requires presentations of both faces, complementary
normal spaces and a point of the translated intersection. -/
@[simp] theorem mem_splittingFaces {z : Set (Dual 𝕜 E) × Set (Dual 𝕜 E)} :
    z ∈ splittingFaces b δ ↔ Nonempty (DualFaceFiber b z.1) ∧ Nonempty (DualFaceFiber b z.2) ∧
      IsCompl (span 𝕜 z.1).dualCoannihilator (span 𝕜 z.2).dualCoannihilator ∧
        ∃ x ∈ z.1, x - δ ∈ z.2 := by
  classical
  simp [splittingFaces, DualFaceFiber, nonempty_subtype, and_assoc]

private abbrev Presentations :=
  Σ z : ↥(splittingFaces b δ), DualFaceFiber b z.val.1 × DualFaceFiber b z.val.2

end System

section Spans

variable [CommRing 𝕜] [Preorder 𝕜] [ZeroLEOneClass 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  {P : Type*} {J : P → Type*} [Fintype P] [∀ p, Fintype (J p)]
  [∀ p, DecidableEq (J p)] (b : ∀ p, Basis (J p) 𝕜 E) (δ : Dual 𝕜 E)

private theorem span_sup_of_splittingFaces (z : ↥(splittingFaces b δ))
    (u : DualFaceFiber b z.val.1) (v : DualFaceFiber b z.val.2) :
    span 𝕜 (b u.val.1 '' ↑(u.val.2ᶜ)) ⊔ span 𝕜 (b v.val.1 '' ↑(v.val.2ᶜ)) = ⊤ := by
  have h := ((mem_splittingFaces b δ).mp z.property).2.2.1.sup_eq_top
  rwa [← u.property, ← v.property, dualCoannihilator_span_dualFace,
    dualCoannihilator_span_dualFace] at h

end Spans

section Reindex

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] {P : Type*} {J : P → Type*}
  [Fintype P] [∀ p, Fintype (J p)] [∀ p, DecidableEq (J p)]
  (b : ∀ p, Basis (J p) 𝕜 E) (δ : Dual 𝕜 E)

private abbrev Vertices (p q : P) := extremePoints 𝕜
  (polyhedron (Dual.eval 𝕜 E ∘ Sum.elim (b p) (b q)) (Sum.elim 0 (δ ∘ b q)))

private def vertexOfPresentation (u : Presentations b δ) :
    Σ pq : P × P, ↥(Vertices b δ pq.1 pq.2) :=
  let hx := ((mem_splittingFaces b δ).mp u.1.property).2.2.2
  ⟨(u.2.1.val.1, u.2.2.val.1), hx.choose, mem_extremePoints_of_mem_dualFace _ _
    (u.2.1.property.symm ▸ hx.choose_spec.1) (u.2.2.property.symm ▸ hx.choose_spec.2)
    (span_sup_of_splittingFaces b δ u.1 u.2.1 u.2.2)⟩

private theorem activeSet_vertexOfPresentation (u : Presentations b δ) :
    let a := b u.2.1.val.1
    let c := b u.2.2.val.1
    let A := activeSet (Dual.eval 𝕜 E ∘ Sum.elim a c) (Sum.elim 0 (δ ∘ c))
      (vertexOfPresentation b δ u).2
    LinearIndepOn 𝕜 (Sum.elim a c) A → A =
      Sum.inl '' ↑(u.2.1.val.2ᶜ) ∪ Sum.inr '' ↑(u.2.2.val.2ᶜ) := by
  intro a c A hi
  have hx := ((mem_splittingFaces b δ).mp u.1.property).2.2.2.choose_spec
  have hl : (vertexOfPresentation b δ u).2.val ∈ a.dualFace ↑(u.2.1.val.2ᶜ) :=
    u.2.1.property.symm ▸ hx.1
  have hr : (vertexOfPresentation b δ u).2.val - δ ∈ c.dualFace ↑(u.2.2.val.2ᶜ) :=
    u.2.2.property.symm ▸ hx.2
  rw [mem_dualFace_iff] at hl hr
  let S : Set (J u.2.1.val.1 ⊕ J u.2.2.val.1) :=
    Sum.inl '' ↑(u.2.1.val.2ᶜ) ∪ Sum.inr '' ↑(u.2.2.val.2ᶜ)
  have hsub : S ⊆ A := by
    rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact mem_activeSet.mpr (hl.1 i hi)
    · exact mem_activeSet.mpr (sub_eq_zero.mp (hr.1 j hj))
  -- Every extra active normal would be in the span of the others.
  refine Subset.antisymm (fun k hk ↦ ?_) hsub
  by_contra hn
  apply hi.notMem_span hk
  have hs : span 𝕜 (Sum.elim a c '' S) = ⊤ := by
    simpa [S, image_union, image_image, span_union, a, c] using
      span_sup_of_splittingFaces b δ _ u.2.1 u.2.2
  exact span_mono (image_mono (subset_sdiff_singleton hsub hn)) (hs.symm ▸ mem_top)

variable (h : ∀ p q, ∀ x : extremePoints 𝕜 (polyhedron
  (Dual.eval 𝕜 E ∘ Sum.elim (b p) (b q)) (Sum.elim 0 (δ ∘ b q))),
  LinearIndepOn 𝕜 (Sum.elim (b p) (b q))
    (activeSet (Dual.eval 𝕜 E ∘ Sum.elim (b p) (b q)) (Sum.elim 0 (δ ∘ b q)) x))

include h

private theorem vertexOfPresentation_bijective :
    Function.Bijective (vertexOfPresentation b δ) := by
  classical
  -- Recover the geometric pair first. Each chamber presents a given face at most once.
  let faces (w : Σ pq : P × P, ↥(Vertices b δ pq.1 pq.2)) :=
    let a := b w.1.1
    let c := b w.1.2
    let A := activeSet (Dual.eval 𝕜 E ∘ Sum.elim a c) (Sum.elim 0 (δ ∘ c)) w.2
    (a.dualFace (Sum.inl ⁻¹' A), c.dualFace (Sum.inr ⁻¹' A))
  have hface (u : Presentations b δ) : faces (vertexOfPresentation b δ u) = u.1.val := by
    have ha := activeSet_vertexOfPresentation b δ u (h _ _ (vertexOfPresentation b δ u).2)
    dsimp only [faces, vertexOfPresentation] at ha ⊢
    rw [ha]
    simp only [preimage_union, preimage_image_eq _ Sum.inl_injective,
      preimage_image_eq _ Sum.inr_injective, preimage_inl_image_inr, preimage_inr_image_inl,
      union_empty, empty_union]
    exact Prod.ext u.2.1.property u.2.2.property
  constructor
  · rintro ⟨z, u, v⟩ ⟨z', u', v'⟩ he
    have hz : z = z' := Subtype.ext ((hface _).symm.trans ((congrArg faces he).trans (hface _)))
    subst z'
    have hp := congrArg Sigma.fst he
    have hu : u = u' := dualFaceFiber_fst_injective b _ (congrArg Prod.fst hp)
    have hv : v = v' := dualFaceFiber_fst_injective b _ (congrArg Prod.snd hp)
    rw [hu, hv]
  rintro ⟨⟨p, q⟩, x⟩
  let A := activeSet (Dual.eval 𝕜 E ∘ Sum.elim (b p) (b q)) (Sum.elim 0 (δ ∘ b q)) x
  let l := Sum.inl ⁻¹' A
  let r := Sum.inr ⁻¹' A
  obtain ⟨hl, hr, hc⟩ := (b p).isCompl_span_of_dualVertex (b q) x (h p q x)
  -- The fibre tags record the free coordinates, complementary to the active indices.
  let u : DualFaceFiber b ((b p).dualFace l) := ⟨⟨p, l.toFinsetᶜ⟩, by simp⟩
  let v : DualFaceFiber b ((b q).dualFace r) := ⟨⟨q, r.toFinsetᶜ⟩, by simp⟩
  let z : ↥(splittingFaces b δ) := ⟨((b p).dualFace l, (b q).dualFace r),
    (mem_splittingFaces b δ).mpr ⟨⟨u⟩, ⟨v⟩, by simpa only [dualCoannihilator_span_dualFace]
      using hc, x, hl, hr⟩⟩
  refine ⟨⟨z, u, v⟩, Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))⟩
  apply injOn_activeSet_extremePoints_polyhedron
    (vertexOfPresentation b δ ⟨z, u, v⟩).2.property x.property
  refine (activeSet_vertexOfPresentation b δ ⟨z, u, v⟩
    (h p q (vertexOfPresentation b δ ⟨z, u, v⟩).2)).trans ?_
  simp only [u, v, compl_compl, coe_toFinset]
  exact image_preimage_inl_union_image_preimage_inr A

open scoped Classical in
/-- Reindex a sum over vertices of chamber intersections by pairs of meeting faces
and the chambers presenting them. Simplicity ensures that each choice of the two
presentations contributes exactly once. -/
theorem sum_splittingFaces {M : Type*} [AddCommMonoid M]
    [∀ p q, Fintype ↥(extremePoints 𝕜 (polyhedron
      (Dual.eval 𝕜 E ∘ Sum.elim (b p) (b q)) (Sum.elim 0 (δ ∘ b q))))]
    (f : ∀ p q, ↥(extremePoints 𝕜 (polyhedron
      (Dual.eval 𝕜 E ∘ Sum.elim (b p) (b q)) (Sum.elim 0 (δ ∘ b q)))) → M)
    (g : ∀ z : Set (Dual 𝕜 E) × Set (Dual 𝕜 E), DualFaceFiber b z.1 → DualFaceFiber b z.2 → M)
    (he : ∀ D H (u : DualFaceFiber b D) (v : DualFaceFiber b H),
      IsCompl (span 𝕜 D).dualCoannihilator (span 𝕜 H).dualCoannihilator →
      ∀ x, x.val ∈ D → x.val - δ ∈ H → g (D, H) u v = f u.val.1 v.val.1 x) :
    ∑ z ∈ splittingFaces b δ, ∑ u, ∑ v, g z u v = ∑ p, ∑ q, ∑ x, f p q x := by
  have hs := Fintype.sum_bijective (vertexOfPresentation b δ)
    (vertexOfPresentation_bijective b δ h)
    (fun u ↦ g u.1.val u.2.1 u.2.2) (fun w ↦ f w.1.1 w.1.2 w.2)
    (fun u ↦ by
      obtain ⟨hc, hx⟩ := ((mem_splittingFaces b δ).mp u.1.property).2.2
      exact he _ _ u.2.1 u.2.2 hc _ hx.choose_spec.1 hx.choose_spec.2)
  rw [Finset.sum_subtype _ (fun _ ↦ Iff.rfl)]
  simpa only [Fintype.sum_sigma, Fintype.sum_prod_type] using hs

end Reindex

end Module.Basis
