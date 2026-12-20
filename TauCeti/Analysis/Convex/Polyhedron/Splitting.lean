/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Chamber

/-!
# A section for complementary pairs of chamber normals

Suppose each basis vector has coordinates of one sign in every basis, as for simple
coroots. Then the smallest face through a point agrees in all chambers containing it.
For complementary face normals `W` and `Z`, project the translation `δ` onto the
annihilator of `W` along the annihilator of `Z`. The projected point `x` and its
translate `x - δ` select two such faces.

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

variable {𝕜 E ι P : Type*} {J : P → Type*}

section Face

variable [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] (b : ∀ p, Basis (J p) 𝕜 E)

/-- The intersection of the smallest closed faces through `x` in the chambers containing
it. For a point outside all chambers the intersection is the whole dual space. -/
def dualFaceAt [LE 𝕜] (x : Dual 𝕜 E) : Set (Dual 𝕜 E) :=
  ⋂ p, ⋂ (_ : ∀ i, 0 ≤ x (b p i)), (b p).dualFace {i | x (b p i) = 0}

/-- A functional belongs to the selected face if and only if it belongs to the
face cut out by the zero coordinates of `x` in every chamber containing `x`. -/
theorem mem_dualFaceAt_iff [LE 𝕜] {x y : Dual 𝕜 E} :
    y ∈ dualFaceAt b x ↔ ∀ p, (∀ i, 0 ≤ x (b p i)) →
      y ∈ (b p).dualFace {i | x (b p i) = 0} := mem_iInter₂

@[simp] theorem mem_dualFaceAt_self [LE 𝕜] (x : Dual 𝕜 E) : x ∈ dualFaceAt b x :=
  (mem_dualFaceAt_iff b).mpr fun p hp ↦ (b p).mem_dualFace_iff.mpr ⟨fun _ hi ↦ hi, hp⟩

variable [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜]

private theorem apply_of_mem_dualFace_of_repr_nonneg (a : Basis ι 𝕜 E)
    {x y : Dual 𝕜 E} {v : E} (hx : ∀ i, 0 ≤ x (a i))
    (hy : y ∈ a.dualFace {i | x (a i) = 0}) (hv : ∀ i, 0 ≤ a.repr v i) :
    0 ≤ x v ∧ 0 ≤ y v ∧ (x v = 0 → y v = 0) := by
  rw [mem_dualFace_iff] at hy
  have he (z : Dual 𝕜 E) : z v = ∑ i ∈ (a.repr v).support, a.repr v i * z (a i) := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, smul_eq_mul]
      using congrArg z (a.linearCombination_repr v).symm
  have hn (i) (_ : i ∈ (a.repr v).support) := mul_nonneg (hv i) (hx i)
  rw [he x, he y]
  refine ⟨Finset.sum_nonneg hn, Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (hy.2 i), ?_⟩
  intro h
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp h i hi
  have hxi : x (a i) = 0 := by
    by_contra hne
    exact (mul_pos ((hv i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm)
      ((hx i).lt_of_ne (Ne.symm hne))).ne' hz
  rw [hy.1 i hxi, mul_zero]

end Face

section Sign

variable [Ring 𝕜] [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  (b : ∀ p, Basis (J p) 𝕜 E)

private theorem apply_of_mem_dualFace_of_repr_sign (a : Basis ι 𝕜 E)
    {x y : Dual 𝕜 E} {v : E} (hx : ∀ i, 0 ≤ x (a i))
    (hy : y ∈ a.dualFace {i | x (a i) = 0})
    (hv : (∀ i, 0 ≤ a.repr v i) ∨ ∀ i, a.repr v i ≤ 0) :
    (0 ≤ x v → 0 ≤ y v) ∧ (x v = 0 → y v = 0) := by
  rcases hv with hv | hv
  · obtain ⟨-, hn, hz⟩ := apply_of_mem_dualFace_of_repr_nonneg a hx hy hv
    exact ⟨fun _ ↦ hn, hz⟩
  obtain ⟨hn, -, hz⟩ := apply_of_mem_dualFace_of_repr_nonneg a hx hy
    (v := -v) (by simpa using hv)
  simp only [map_neg, neg_eq_zero, neg_nonneg] at hn hz
  exact ⟨fun h ↦ (hz (hn.antisymm h)).ge, hz⟩

/-- When the vectors of every basis have coordinates of one sign in the basis at `p`,
the face through `x` can be read off in that chamber alone. -/
theorem dualFaceAt_eq {p : P} {x : Dual 𝕜 E} (hx : ∀ i, 0 ≤ x (b p i))
    (hs : ∀ q j, (∀ i, 0 ≤ (b p).repr (b q j) i) ∨ ∀ i, (b p).repr (b q j) i ≤ 0) :
    dualFaceAt b x = (b p).dualFace {i | x (b p i) = 0} := by
  refine Subset.antisymm (iInter₂_subset p hx) fun y hy ↦
    (mem_dualFaceAt_iff b).mpr fun q hq ↦ ?_
  have h j := apply_of_mem_dualFace_of_repr_sign (b p) hx hy (hs q j)
  exact (b q).mem_dualFace_iff.mpr ⟨fun j hj ↦ (h j).2 hj, fun j ↦ (h j).1 (hq j)⟩

end Sign

section Normals

variable [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] [Fintype P]
  [∀ p, Fintype (J p)] (b : ∀ p, Basis (J p) 𝕜 E)

open scoped Classical in
/-- The distinct normal spaces of closed chamber faces, computed in the primal space. -/
def dualFaceNormals : Finset (Submodule 𝕜 E) :=
  Finset.univ.image fun u : Σ p, Finset (J p) ↦ span 𝕜 (b u.1 '' ↑u.2)

@[simp] theorem mem_dualFaceNormals {W : Submodule 𝕜 E} :
    W ∈ dualFaceNormals b ↔ ∃ p, ∃ s : Set (J p), span 𝕜 (b p '' s) = W := by
  classical
  rw [dualFaceNormals, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, s⟩, -, he⟩
    exact ⟨p, s, he⟩
  · rintro ⟨p, s, rfl⟩
    exact ⟨⟨p, s.toFinset⟩, Finset.mem_univ _, by simp⟩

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

section Active

variable [CommRing 𝕜] [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  (b : ∀ p, Basis (J p) 𝕜 E)

private theorem dualFaceAt_eq_of_normal_eq {p : P} {s : Set (J p)} {x : Dual 𝕜 E}
    (hs : ∀ q j, (∀ i, 0 ≤ (b p).repr (b q j) i) ∨ ∀ i, (b p).repr (b q j) i ≤ 0)
    (hx : ∀ i, 0 ≤ x (b p i))
    (he : (span 𝕜 ((b p).dualFace s)).dualCoannihilator = span 𝕜 (b p '' {i | x (b p i) = 0})) :
    dualFaceAt b x = (b p).dualFace s := by
  rw [dualFaceAt_eq b hx hs, dualFace_inj]
  rw [dualCoannihilator_span_dualFace] at he
  ext i
  rw [← (b p).self_mem_span_image, ← he, self_mem_span_image]

variable [Fintype P] [∀ p, Fintype (J p)]

private theorem le_span_of_mem_dualFaceNormals {p : P} {x : Dual 𝕜 E} {W : Submodule 𝕜 E}
    (hs : ∀ q j, (∀ i, 0 ≤ (b p).repr (b q j) i) ∨ ∀ i, (b p).repr (b q j) i ≤ 0)
    (hx : ∀ i, 0 ≤ x (b p i)) (hW : W ∈ dualFaceNormals b) (hw : x ∈ W.dualAnnihilator) :
    W ≤ span 𝕜 (b p '' {i | x (b p i) = 0}) := by
  obtain ⟨q, s, rfl⟩ := (mem_dualFaceNormals b).mp hW
  rw [← (b p).dualCoannihilator_span_dualFace]
  apply span_le.mpr
  rintro _ ⟨j, hj, rfl⟩
  rw [coe_dualCoannihilator_span]
  exact fun y hy ↦ (apply_of_mem_dualFace_of_repr_sign (b p) hx hy (hs q j)).2
    ((mem_dualAnnihilator x).mp hw _ ((b q).self_mem_span_image.mpr hj))

end Active

local notation "N" D:max => Submodule.dualCoannihilator (span 𝕜 D)

section Fiber

variable [CommSemiring 𝕜] [Preorder 𝕜] [ZeroLEOneClass 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [Fintype P] [∀ p, Fintype (J p)] [∀ p, DecidableEq (J p)]
  (b : ∀ p, Basis (J p) 𝕜 E)

private theorem normal_mem_dualFaceNormals {D : Set (Dual 𝕜 E)}
    (hD : Nonempty (DualFaceFiber b D)) : N D ∈ dualFaceNormals b := by
  obtain ⟨u⟩ := hD
  rw [← u.property, dualCoannihilator_span_dualFace]
  exact (mem_dualFaceNormals b).mpr ⟨_, _, rfl⟩

end Fiber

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

variable [Field 𝕜] [LE 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype P] [∀ p, Fintype (J p)]
  (b : ∀ p, Basis (J p) 𝕜 E) (δ : Dual 𝕜 E)

/-- Select the faces at the intersection of the annihilator of the first normal
space with the translate of the annihilator of the second. -/
def splittingSection (w : ↥(splittingNormals b)) : Set (Dual 𝕜 E) × Set (Dual 𝕜 E) :=
  let hc := Subspace.isCompl_dualAnnihilator ((mem_splittingNormals b).mp w.property).2.2
  let x := w.val.1.dualAnnihilator.projection w.val.2.dualAnnihilator hc δ
  (dualFaceAt b x, dualFaceAt b (x - δ))

/-- Compute the selected pair by projection along the second annihilator. -/
theorem splittingSection_def (w : ↥(splittingNormals b)) :
    splittingSection b δ w =
      let hc := Subspace.isCompl_dualAnnihilator ((mem_splittingNormals b).mp w.property).2.2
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
  have h₁ := le_span_of_mem_dualFaceNormals b (hs _) hp hW hl
  have h₂ := le_span_of_mem_dualFaceNormals b (hs _) hq hZ hr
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
  have hproj := projection_apply_of_mem_right (Subspace.isCompl_dualAnnihilator hc) h₂
  rw [map_sub, projection_apply_of_mem_left _ h₁, sub_eq_zero] at hproj
  simp only [splittingSection_def, coe_splittingNormalsOfFaces, ← hproj]
  refine Prod.ext ?_ ?_
  · rw [← u.property]
    exact dualFaceAt_eq_of_normal_eq b (hs _) hp (u.property.symm ▸ he.1)
  · rw [← v.property]
    exact dualFaceAt_eq_of_normal_eq b (hs _) hq (v.property.symm ▸ he.2)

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
    neg_sub δ x ▸ w.val.2.dualAnnihilator.neg_mem
      (sub_projection_mem (Subspace.isCompl_dualAnnihilator hc) δ)
  have hn := normals_eq_span_of_mem_dualAnnihilator b δ hs h w hp hq
    (projection_apply_mem _ δ) hy
  have h₁ : N (splittingSection b δ w).1 = w.val.1 := by
    rw [hn.1, ← dualCoannihilator_span_dualFace, ← dualFaceAt_eq b hp (hs _)]
    rfl
  have h₂ : N (splittingSection b δ w).2 = w.val.2 := by
    rw [hn.2, ← dualCoannihilator_span_dualFace, ← dualFaceAt_eq b hq (hs _)]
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
    rw [dualFaceAt_eq b hp (hs _)]
    exact ⟨⟨⟨p, (Set.toFinset {i | x (b p i) = 0})ᶜ⟩, by simp⟩⟩
  obtain ⟨hz, he⟩ := splittingNormalsOfFaces_splittingSection b δ hs h w (hface _) (hface _)
  exact ⟨⟨_, hz⟩, he⟩

end Inversion

end Module.Basis
