/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Chamber
public import TauCeti.LinearAlgebra.Dual.Annihilator
import TauCeti.LinearAlgebra.Projection

/-!
# A section for complementary pairs of chamber normals

Work over a linearly ordered field and suppose each basis vector has coordinates of one
sign in every basis, as for simple coroots. Then all chambers containing a point agree
on its smallest face by `Module.Basis.dualFaceAt_eq`.
For complementary face normals `W` and `Z`, project the translation `δ` onto the
annihilator of `W` along the annihilator of `Z`. The section takes `Module.Basis.dualFaceAt`
at the projected point `x` and its translate `x - δ`. Each set is the smallest face
when the point lies in a chamber and the whole dual space otherwise.

If both points lie in chambers and the translated chamber intersections are simple,
these faces have precisely the prescribed normals by
`Module.Basis.isCompl_span_of_dualVertex`. For a covering system
`Module.Basis.splittingSection` thus inverts
the map from meeting pairs of faces to complementary pairs of normal spaces. This is
the section used to index determinant splitting by the spaces attached to Levis.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemma 17.6 and (17.14), pp. 100–101.
-/

public noncomputable section

open Set Submodule TauCeti

namespace Module.Basis

variable {𝕜 E P : Type*} {J : P → Type*}

section Normals

variable [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] [Fintype P]
  [∀ p, Fintype (J p)] (b : ∀ p, Basis (J p) 𝕜 E)

open scoped Classical in
/-- Ordered complementary pairs of normal spaces. This index set is independent of
the translation used to split the product. -/
def splittingNormals : Finset (Submodule 𝕜 E × Submodule 𝕜 E) :=
  (dualFaceNormals b ×ˢ dualFaceNormals b).filter fun w ↦ IsCompl w.1 w.2

@[simp] theorem mem_splittingNormals {w : Submodule 𝕜 E × Submodule 𝕜 E} :
    w ∈ splittingNormals b ↔ w.1 ∈ dualFaceNormals b ∧ w.2 ∈ dualFaceNormals b ∧
      IsCompl w.1 w.2 := by
  classical
  rw [splittingNormals, Finset.mem_filter, Finset.mem_product, and_assoc]

end Normals

local notation "N" D:max => Submodule.dualCoannihilator (span 𝕜 D)

section Presentations

variable [CommRing 𝕜] [Preorder 𝕜] [ZeroLEOneClass 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [Fintype P] [∀ p, Fintype (J p)] [∀ p, DecidableEq (J p)]
  (b : ∀ p, Basis (J p) 𝕜 E) (δ : Dual 𝕜 E)

/-- Take the normal spaces of the two faces contributing to determinant splitting. -/
def splittingNormalsOfFaces (z : ↥(splittingFaces b δ)) : ↥(splittingNormals b) :=
  ⟨(N z.val.1, N z.val.2), by
    obtain ⟨hl, hr, hc, -⟩ := (mem_splittingFaces b δ).mp z.property
    exact (mem_splittingNormals b).mpr ⟨normal_mem_dualFaceNormals b hl,
      normal_mem_dualFaceNormals b hr, hc⟩⟩

@[simp] theorem coe_splittingNormalsOfFaces (z : ↥(splittingFaces b δ)) :
    (splittingNormalsOfFaces b δ z).val = (N z.val.1, N z.val.2) := (rfl)

end Presentations

section Projection

variable [CommRing 𝕜] [LE 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype P] [∀ p, Fintype (J p)]
  (b : ∀ p, Basis (J p) 𝕜 E) (δ : Dual 𝕜 E)

/-- Project `δ` onto the first annihilator along the second and take `dualFaceAt` at
the projection and at its translate by `-δ`. Under the hypotheses of `dualFaceAt_eq`,
including `PosMulStrictMono` and sign coherence, each point lying in a chamber gives
its smallest face there. A point outside all chambers gives the whole dual space. -/
def splittingSection (w : ↥(splittingNormals b)) : Set (Dual 𝕜 E) × Set (Dual 𝕜 E) :=
  let hc := Submodule.isCompl_dualAnnihilator _ _ ((mem_splittingNormals b).mp w.property).2.2
  let x := w.val.1.dualAnnihilator.projection w.val.2.dualAnnihilator hc δ
  (dualFaceAt b x, dualFaceAt b (x - δ))

/-- Compute the selected pair by projection along the second annihilator. -/
theorem splittingSection_def (w : ↥(splittingNormals b)) :
    splittingSection b δ w =
      let hc := Submodule.isCompl_dualAnnihilator _ _ ((mem_splittingNormals b).mp w.property).2.2
      let x := w.val.1.dualAnnihilator.projection w.val.2.dualAnnihilator hc δ
      (dualFaceAt b x, dualFaceAt b (x - δ)) := (rfl)

end Projection

section Inversion

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [Fintype P] [∀ p, Fintype (J p)]
  (b : ∀ p, Basis (J p) 𝕜 E) (δ : Dual 𝕜 E)

variable (hs : ∀ p q j, (∀ i, 0 ≤ (b p).repr (b q j) i) ∨ ∀ i, (b p).repr (b q j) i ≤ 0)

variable (h : ∀ p q, ∀ x : extremePoints 𝕜 (polyhedron
  (Dual.eval 𝕜 E ∘ Sum.elim (b p) (b q)) (Sum.elim 0 (δ ∘ b q))),
  LinearIndepOn 𝕜 (Sum.elim (b p) (b q))
    (activeSet (Dual.eval 𝕜 E ∘ Sum.elim (b p) (b q)) (Sum.elim 0 (δ ∘ b q)) x))

include hs h in
private theorem normals_eq_span_of_mem_dualAnnihilator (w : ↥(splittingNormals b))
    {p q : P} {x : Dual 𝕜 E} (hp : ∀ i, 0 ≤ x (b p i)) (hq : ∀ i, 0 ≤ (x - δ) (b q i))
    (hl : x ∈ w.val.1.dualAnnihilator) (hr : x - δ ∈ w.val.2.dualAnnihilator) :
    w.val.1 = span 𝕜 (b p '' {i | x (b p i) = 0}) ∧
    w.val.2 = span 𝕜 (b q '' {i | (x - δ) (b q i) = 0}) := by
  obtain ⟨hW, hZ, hc⟩ := (mem_splittingNormals b).mp w.property
  have h₁ := le_span_of_mem_dualFaceNormals b (fun r j _ ↦ hs p r j) hp hW hl
  have h₂ := le_span_of_mem_dualFaceNormals b (fun r j _ ↦ hs q r j) hq hZ hr
  -- Both active spans contain their prescribed summands. Simplicity rules out any excess.
  have hx := (b p).mem_extremePoints_of_mem_dualFace (b q) (δ := δ) (x := x)
    ((b p).mem_dualFace_iff.mpr ⟨fun _ hi ↦ hi, hp⟩)
    ((b q).mem_dualFace_iff.mpr ⟨fun _ hi ↦ hi, hq⟩)
    (top_unique (hc.sup_eq_top ▸ sup_le_sup h₁ h₂))
  have ha := ((b p).isCompl_span_of_dualVertex (b q) ⟨x, hx⟩ (h p q _)).2.2
  have he' : Sum.inl ⁻¹' activeSet (Dual.eval 𝕜 E ∘ Sum.elim (b p) (b q))
      (Sum.elim 0 (δ ∘ b q)) x = {i | x (b p i) = 0} := by
    ext i
    simp [mem_activeSet]
  have he : Sum.inr ⁻¹' activeSet (Dual.eval 𝕜 E ∘ Sum.elim (b p) (b q))
      (Sum.elim 0 (δ ∘ b q)) x = {i | (x - δ) (b q i) = 0} := by
    ext i
    simp [mem_activeSet, sub_eq_zero]
  rw [he', he] at ha
  exact ⟨(le_iff_eq_of_codisjoint_of_disjoint hc.codisjoint
    (ha.disjoint.symm.mono_left h₂)).mp h₁,
    (le_iff_eq_of_codisjoint_of_disjoint hc.symm.codisjoint (ha.disjoint.mono_left h₁)).mp h₂⟩

variable [∀ p, DecidableEq (J p)]

include hs h in
/-- At simple vertices the section recovers the original pair of meeting faces.
In particular, two different such pairs cannot contribute for the same normal spaces. -/
theorem splittingSection_splittingNormalsOfFaces (z : ↥(splittingFaces b δ)) :
    splittingSection b δ (splittingNormalsOfFaces b δ z) = z.val := by
  obtain ⟨⟨u⟩, ⟨v⟩, hc, x, hl, hr⟩ := (mem_splittingFaces b δ).mp z.property
  have h₁ : x ∈ (N z.val.1).dualAnnihilator :=
    le_dualCoannihilator_dualAnnihilator _ (subset_span hl)
  have h₂ : x - δ ∈ (N z.val.2).dualAnnihilator :=
    le_dualCoannihilator_dualAnnihilator _ (subset_span hr)
  have hp := ((b u.val.1).mem_dualFace_iff.mp (u.property.symm ▸ hl)).2
  have hq := ((b v.val.1).mem_dualFace_iff.mp (v.property.symm ▸ hr)).2
  have he := normals_eq_span_of_mem_dualAnnihilator b δ hs h
    (splittingNormalsOfFaces b δ z) hp hq h₁ h₂
  have hproj := projection_apply_eq_of_mem_of_sub_mem (Subspace.isCompl_dualAnnihilator hc)
    h₁ (sub_mem_comm_iff.mp h₂)
  simp only [splittingSection_def, coe_splittingNormalsOfFaces, hproj]
  refine Prod.ext ?_ ?_
  · rw [← u.property]
    exact dualFaceAt_eq_of_normal_eq b (fun q _ ↦ hs _ q) hp (u.property.symm ▸ he.1)
  · rw [← v.property]
    exact dualFaceAt_eq_of_normal_eq b (fun q _ ↦ hs _ q) hq (v.property.symm ▸ he.2)

include hs h in
/-- The normal spaces distinguish meeting pairs of faces even for incomplete systems. -/
theorem injective_splittingNormalsOfFaces :
    Function.Injective (splittingNormalsOfFaces b δ) := by
  intro z z' he
  apply Subtype.ext
  rw [← splittingSection_splittingNormalsOfFaces b δ hs h z, he,
    splittingSection_splittingNormalsOfFaces b δ hs h z']

include hs h in
/-- Whenever both selected sets have face presentations, they meet after translation
and have the prescribed normal spaces. -/
theorem splittingNormalsOfFaces_splittingSection (w : ↥(splittingNormals b))
    (hl' : Nonempty (DualFaceFiber b (splittingSection b δ w).1))
    (hr' : Nonempty (DualFaceFiber b (splittingSection b δ w).2)) :
    ∃ hz : splittingSection b δ w ∈ splittingFaces b δ,
      splittingNormalsOfFaces b δ ⟨_, hz⟩ = w := by
  obtain ⟨u⟩ := hl'
  obtain ⟨v⟩ := hr'
  have hc := ((mem_splittingNormals b).mp w.property).2.2
  let x := w.val.1.dualAnnihilator.projection w.val.2.dualAnnihilator
    (Subspace.isCompl_dualAnnihilator hc) δ
  have hl : x ∈ (splittingSection b δ w).1 := mem_dualFaceAt_self b x
  have hr : x - δ ∈ (splittingSection b δ w).2 := mem_dualFaceAt_self b (x - δ)
  have hp := ((b u.val.1).mem_dualFace_iff.mp (u.property.symm ▸ hl)).2
  have hq := ((b v.val.1).mem_dualFace_iff.mp (v.property.symm ▸ hr)).2
  have hy : x - δ ∈ w.val.2.dualAnnihilator :=
    sub_mem_comm_iff.mp (sub_projection_mem (Subspace.isCompl_dualAnnihilator hc) δ)
  have hn := normals_eq_span_of_mem_dualAnnihilator b δ hs h w hp hq
    (projection_apply_mem _ δ) hy
  have h₁ : N (splittingSection b δ w).1 = w.val.1 := by
    rw [hn.1, ← dualCoannihilator_span_dualFace, ← dualFaceAt_eq b hp (fun q _ ↦ hs _ q)]
    rfl
  have h₂ : N (splittingSection b δ w).2 = w.val.2 := by
    rw [hn.2, ← dualCoannihilator_span_dualFace, ← dualFaceAt_eq b hq (fun p _ ↦ hs _ p)]
    rfl
  refine ⟨(mem_splittingFaces b δ).mpr ⟨⟨u⟩, ⟨v⟩, by rwa [h₁, h₂], x, hl, hr⟩, Subtype.ext ?_⟩
  exact Prod.ext h₁ h₂

include hs h in
/-- For chambers covering the dual space, taking normals bijects the geometric
splitting pairs with all complementary pairs of face normals. -/
theorem bijective_splittingNormalsOfFaces (hcover : ∀ x : Dual 𝕜 E, ∃ p, ∀ i, 0 ≤ x (b p i)) :
    Function.Bijective (splittingNormalsOfFaces b δ) := by
  classical
  refine ⟨injective_splittingNormalsOfFaces b δ hs h, fun w ↦ ?_⟩
  have hface (x : Dual 𝕜 E) : Nonempty (DualFaceFiber b (dualFaceAt b x)) := by
    obtain ⟨p, hp⟩ := hcover x
    rw [dualFaceAt_eq b hp (fun q _ ↦ hs _ q)]
    exact ⟨⟨⟨p, (Set.toFinset {i | x (b p i) = 0})ᶜ⟩, by simp⟩⟩
  obtain ⟨hz, he⟩ := splittingNormalsOfFaces_splittingSection b δ hs h w (hface _) (hface _)
  exact ⟨⟨_, hz⟩, he⟩

end Inversion

end Module.Basis
