/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Biproduct
import TauCeti.CategoryTheory.Triangulated.Retract

/-!
# The octahedral axiom through a dense triangulated functor

Let `F : C ⥤ D` be a full triangulated functor from a triangulated category `C` to a
pretriangulated category `D` such that every object of `D` is a retract of an object of the
essential image of `F`. Then `D` satisfies the octahedral axiom
(`CategoryTheory.IsTriangulated.of_retractClosure_essImage_eq_top`). Applied to the embedding of
a triangulated category in its idempotent completion, this is the octahedral axiom of Balmer and
Schlichting.

The proof follows Balmer and Schlichting. Let `X₁ ⟶ X₂ ⟶ X₃` be composable morphisms of `D`, with
distinguished triangles on the two morphisms and on their composition. Choose complements `Pᵢ`
with `Xᵢ ⊞ Pᵢ` in the essential image of `F`. Adding the summands one vertex at a time turns the
composable pair into `X₁ ⊞ P₁ ⟶ X₂ ⊞ P₂ ⟶ X₃ ⊞ P₃`, whose morphisms are those of the pair on the
first summands and zero on the second. As `F` is full, this pair is isomorphic to the image under
`F` of a composable pair of `C`, so it admits an octahedron for any choice of distinguished
triangles. The three triangles on the enlarged pair are taken to be the direct sums of the given
triangles with split triangles on the summands.

It remains to remove one summand from an octahedron. The octahedral axiom provides the two new
morphisms `m₁` and `m₃` of the octahedron of the enlarged pair, and the corresponding morphisms
for the given pair are their components on the old summands. The commutativity conditions
restrict to these components, and the triangle they form is a retract of the triangle of the
enlarged octahedron, hence distinguished. When the summand is added to the first vertex, the
projection on the middle vertex of this retraction must be corrected by the component of `m₁`
that mixes the summands, and when it is added to the third vertex, the inclusion must be corrected
by that of `m₃`; together these corrections are the automorphism `σ` of Balmer and Schlichting.

## Main results

* `CategoryTheory.IsTriangulated.of_retractClosure_essImage_eq_top`: a pretriangulated category
  receiving a full triangulated functor from a triangulated category, whose essential image is
  dense in the sense that every object is a retract of an object of it, is triangulated.

## References

* P. Balmer and M. Schlichting, *Idempotent completion of triangulated categories*, J. Algebra
  236 (2001), proof of Theorem 1.12, (TR4) (1.15).
-/

public section

namespace CategoryTheory

open Category Limits Pretriangulated Triangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Pretriangulated

variable {X Y Z : C} {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧}

/-- Adding a summand `P` to the first vertex of a distinguished triangle: the triangle
`X ⊞ P ⟶ Y ⟶ Z ⊞ P⟦1⟧ ⟶ (X ⊞ P)⟦1⟧` is distinguished, being isomorphic to the direct sum with the
split triangle `P ⟶ 0 ⟶ P⟦1⟧ ⟶ P⟦1⟧`. -/
private theorem distinguished_summand₁ (h : Triangle.mk u v w ∈ distTriang C) (P : C) :
    Triangle.mk (biprod.fst ≫ u : X ⊞ P ⟶ Y) (v ≫ biprod.inl : Y ⟶ Z ⊞ P⟦(1 : ℤ)⟧)
      (biprod.desc (w ≫ biprod.inl⟦(1 : ℤ)⟧') (biprod.inr⟦(1 : ℤ)⟧')) ∈ distTriang C :=
  isomorphic_distinguished _ (Triangle.biprod_distinguished h (contractible_distinguished₂ P)) _
    (Triangle.isoMk _ _ (Iso.refl _) (isoBiprodZero (isZero_zero C)) (Iso.refl _)
      (by dsimp; ext <;> simp) (by simp) (by simp))

/-- Adding a summand `Q` to the second vertex of a distinguished triangle: the triangle
`X ⟶ Y ⊞ Q ⟶ Z ⊞ Q ⟶ X⟦1⟧` is distinguished, being isomorphic to the direct sum with the split
triangle `0 ⟶ Q ⟶ Q ⟶ 0`. -/
private theorem distinguished_summand₂ (h : Triangle.mk u v w ∈ distTriang C) (Q : C) :
    Triangle.mk (u ≫ biprod.inl : X ⟶ Y ⊞ Q) (biprod.map v (𝟙 Q)) (biprod.fst ≫ w) ∈
      distTriang C :=
  isomorphic_distinguished _ (Triangle.biprod_distinguished h (contractible_distinguished₁ Q)) _
    (Triangle.isoMk _ _ (isoBiprodZero (isZero_zero C)) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by dsimp; ext <;> simp))

/-- The first component of the third morphism of `distinguished_summand₁`. -/
@[reassoc (attr := simp)]
private theorem desc_comp_shift_fst {P : C} (a : Z ⟶ X⟦(1 : ℤ)⟧) :
    biprod.desc (a ≫ biprod.inl⟦(1 : ℤ)⟧') (biprod.inr⟦(1 : ℤ)⟧' : P⟦(1 : ℤ)⟧ ⟶ _) ≫
      (biprod.fst : X ⊞ P ⟶ X)⟦(1 : ℤ)⟧' = biprod.fst ≫ a := by
  ext <;> simp [← Functor.map_comp]

/-- The second component of the third morphism of `distinguished_summand₁`. -/
@[reassoc (attr := simp)]
private theorem desc_comp_shift_snd {P : C} (a : Z ⟶ X⟦(1 : ℤ)⟧) :
    biprod.desc (a ≫ biprod.inl⟦(1 : ℤ)⟧') (biprod.inr⟦(1 : ℤ)⟧' : P⟦(1 : ℤ)⟧ ⟶ _) ≫
      (biprod.snd : X ⊞ P ⟶ P)⟦(1 : ℤ)⟧' = biprod.snd := by
  ext <;> simp [← Functor.map_comp]

end Pretriangulated

namespace Triangulated.Octahedron

variable {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C}
  {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃} {comm : u₁₂ ≫ u₂₃ = u₁₃}
  {v₁₂ : X₂ ⟶ Z₁₂} {w₁₂ : Z₁₂ ⟶ X₁⟦(1 : ℤ)⟧} {h₁₂ : Triangle.mk u₁₂ v₁₂ w₁₂ ∈ distTriang C}
  {v₂₃ : X₃ ⟶ Z₂₃} {w₂₃ : Z₂₃ ⟶ X₂⟦(1 : ℤ)⟧} {h₂₃ : Triangle.mk u₂₃ v₂₃ w₂₃ ∈ distTriang C}
  {v₁₃ : X₃ ⟶ Z₁₃} {w₁₃ : Z₁₃ ⟶ X₁⟦(1 : ℤ)⟧} {h₁₃ : Triangle.mk u₁₃ v₁₃ w₁₃ ∈ distTriang C}

/-- Removing a summand `P` from the first vertex: an octahedron for `X₁ ⊞ P ⟶ X₂ ⟶ X₃` gives one
for `X₁ ⟶ X₂ ⟶ X₃`. -/
private theorem nonempty_of_summand₁ (P : C)
    (H : Nonempty (Octahedron (by rw [assoc, comm])
      (distinguished_summand₁ h₁₂ P) h₂₃ (distinguished_summand₁ h₁₃ P))) :
    Nonempty (Octahedron comm h₁₂ h₂₃ h₁₃) := by
  obtain ⟨O⟩ := H
  -- `O.m₁` is the identity on the summand `P⟦1⟧`, and `O.m₁ ≫ O.m₃ = 0`.
  have hm₁ : O.m₁ ≫ biprod.snd = biprod.snd := by
    simpa using O.comm₂ =≫ (biprod.snd : X₁ ⊞ P ⟶ P)⟦(1 : ℤ)⟧'
  have hm₁' : O.m₁ ≫ biprod.fst ≫ w₁₃ = biprod.fst ≫ w₁₂ := by
    simpa using O.comm₂ =≫ (biprod.fst : X₁ ⊞ P ⟶ X₁)⟦(1 : ℤ)⟧'
  have hm : biprod.inr ≫ O.m₃ = -(biprod.inr ≫ O.m₁ ≫ biprod.fst ≫ biprod.inl ≫ O.m₃) := by
    have h₀ : O.m₁ ≫ O.m₃ = 0 := comp_distTriang_mor_zero₁₂ _ O.mem
    have h : biprod.inr ≫ O.m₁ ≫ O.m₃ = 0 := by rw [h₀, comp_zero]
    rw [← id_comp O.m₃, ← biprod.total] at h
    refine eq_neg_of_add_eq_zero_right ?_
    simpa only [Preadditive.add_comp, Preadditive.comp_add, assoc, reassoc_of% hm₁,
      biprod.inr_snd_assoc] using h
  -- The middle component of the retraction corrects the projection by the mixed component.
  let r₂ : Z₁₃ ⊞ P⟦(1 : ℤ)⟧ ⟶ Z₁₃ := biprod.fst - biprod.snd ≫ biprod.inr ≫ O.m₁ ≫ biprod.fst
  refine ⟨⟨biprod.inl ≫ O.m₁ ≫ biprod.fst, biprod.inl ≫ O.m₃, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa using O.comm₁ =≫ biprod.fst
  · simpa using biprod.inl ≫= hm₁'
  · simpa using O.comm₃
  · simpa [← Functor.map_comp] using biprod.inl ≫= O.comm₄
  · refine distinguished_of_retract ?_ O.mem
    refine ⟨Triangle.homMk _ _ biprod.inl biprod.inl (𝟙 _) ?_ ?_ ?_,
      Triangle.homMk _ _ biprod.fst r₂ (𝟙 _) ?_ ?_ ?_, ?_⟩
    · dsimp
      ext <;> simp [hm₁]
    · simp
    · simp [← Functor.map_comp]
    · dsimp
      ext <;> simp [r₂, reassoc_of% hm₁]
    · dsimp
      ext
      · simp [r₂]
      · simp [r₂, hm]
    · simp [← Functor.map_comp]
    · ext <;> simp [r₂]

/-- Removing a summand `Q` from the second vertex: an octahedron for `X₁ ⟶ X₂ ⊞ Q ⟶ X₃` gives
one for `X₁ ⟶ X₂ ⟶ X₃`. -/
private theorem nonempty_of_summand₂ (Q : C)
    (H : Nonempty (Octahedron (by simp [comm])
      (distinguished_summand₂ h₁₂ Q) (distinguished_summand₁ h₂₃ Q) h₁₃)) :
    Nonempty (Octahedron comm h₁₂ h₂₃ h₁₃) := by
  obtain ⟨O⟩ := H
  -- `O.m₁` vanishes on the summand `Q`, and `O.m₃` has no component on `Q⟦1⟧`.
  have hm₁ : biprod.inr ≫ O.m₁ = 0 := by simpa using biprod.inr ≫= O.comm₁
  have hm₃ : O.m₃ ≫ biprod.snd = 0 := by
    simpa [← Functor.map_comp] using (O.comm₄ =≫ (biprod.snd : X₂ ⊞ Q ⟶ Q)⟦(1 : ℤ)⟧').symm
  refine ⟨⟨biprod.inl ≫ O.m₁, O.m₃ ≫ biprod.fst, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa using biprod.inl ≫= O.comm₁
  · simpa using biprod.inl ≫= O.comm₂
  · simpa using O.comm₃ =≫ biprod.fst
  · simpa [← Functor.map_comp] using O.comm₄ =≫ (biprod.fst : X₂ ⊞ Q ⟶ X₂)⟦(1 : ℤ)⟧'
  · refine distinguished_of_retract ?_ O.mem
    refine ⟨Triangle.homMk _ _ biprod.inl (𝟙 _) biprod.inl ?_ ?_ ?_,
      Triangle.homMk _ _ biprod.fst (𝟙 _) biprod.fst ?_ ?_ ?_, ?_⟩
    · simp
    · dsimp
      ext <;> simp [hm₃]
    · simp [← Functor.map_comp]
    · dsimp
      ext <;> simp [hm₁]
    · simp
    · -- Fuse the two shifted morphisms, so that `simp` commutes `biprod.fst` past `biprod.map`
      -- before splitting the shift again for `desc_comp_shift_fst`; `simp [← Functor.map_comp]`
      -- alone would leave `biprod.fst⟦1⟧'` fused, out of reach of that lemma.
      simp only [Triangle.mk_mor₃, assoc, ← Functor.map_comp]
      simp
    · ext <;> simp

/-- Removing a summand `R` from the third vertex: an octahedron for `X₁ ⟶ X₂ ⟶ X₃ ⊞ R` gives
one for `X₁ ⟶ X₂ ⟶ X₃`. -/
private theorem nonempty_of_summand₃ (R : C)
    (H : Nonempty (Octahedron (by rw [← comm, assoc])
      h₁₂ (distinguished_summand₂ h₂₃ R) (distinguished_summand₂ h₁₃ R))) :
    Nonempty (Octahedron comm h₁₂ h₂₃ h₁₃) := by
  obtain ⟨O⟩ := H
  -- `O.m₃` is the identity on the summand `R`, and `O.m₁ ≫ O.m₃ = 0`.
  have hm₃ : biprod.inr ≫ O.m₃ = biprod.inr := by simpa using biprod.inr ≫= O.comm₃
  have hm : O.m₁ ≫ biprod.snd = -(O.m₁ ≫ biprod.fst ≫ biprod.inl ≫ O.m₃ ≫ biprod.snd) := by
    have h₀ : O.m₁ ≫ O.m₃ = 0 := comp_distTriang_mor_zero₁₂ _ O.mem
    have h : O.m₁ ≫ O.m₃ ≫ biprod.snd = 0 := by rw [reassoc_of% h₀, zero_comp]
    rw [← id_comp O.m₃, ← biprod.total] at h
    refine eq_neg_of_add_eq_zero_right ?_
    simpa only [Preadditive.add_comp, Preadditive.comp_add, assoc, reassoc_of% hm₃,
      biprod.inr_snd, comp_id] using h
  -- The middle component of the section corrects the inclusion by the mixed component.
  let s₂ : Z₁₃ ⟶ Z₁₃ ⊞ R := biprod.inl - (biprod.inl ≫ O.m₃ ≫ biprod.snd) ≫ biprod.inr
  refine ⟨⟨O.m₁ ≫ biprod.fst, biprod.inl ≫ O.m₃ ≫ biprod.fst, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa using O.comm₁ =≫ biprod.fst
  · simpa using O.comm₂
  · simpa using biprod.inl ≫= O.comm₃ =≫ biprod.fst
  · simpa using biprod.inl ≫= O.comm₄
  · refine distinguished_of_retract ?_ O.mem
    refine ⟨Triangle.homMk _ _ (𝟙 _) s₂ biprod.inl ?_ ?_ ?_,
      Triangle.homMk _ _ (𝟙 _) biprod.fst biprod.fst ?_ ?_ ?_, ?_⟩
    · dsimp
      ext
      · simp [s₂]
      · simp [s₂, hm]
    · dsimp
      ext <;> simp [s₂, reassoc_of% hm₃]
    · simp
    · simp
    · dsimp
      ext <;> simp [reassoc_of% hm₃]
    · simp
    · ext <;> simp [s₂]

end Triangulated.Octahedron

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **The octahedral axiom through a dense functor** (Balmer–Schlichting): if `F : C ⥤ D` is a
full triangulated functor from a triangulated category to a pretriangulated category and every
object of `D` is a retract of an object of the essential image of `F`, then `D` is triangulated. -/
theorem IsTriangulated.of_retractClosure_essImage_eq_top [IsTriangulated C] (F : C ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated] [F.Full] (hF : F.essImage.retractClosure = ⊤) :
    IsTriangulated D where
  octahedron_axiom {X₁ X₂ X₃ _ _ _ u₁₂ u₂₃ _} _ {_ _} _ {_ _} _ {_ _} _ := by
    obtain ⟨P₁, A₁, ⟨e₁⟩⟩ := F.essImage.exists_prop_biprod_of_retractClosure_eq_top hF X₁
    obtain ⟨P₂, A₂, ⟨e₂⟩⟩ := F.essImage.exists_prop_biprod_of_retractClosure_eq_top hF X₂
    obtain ⟨P₃, A₃, ⟨e₃⟩⟩ := F.essImage.exists_prop_biprod_of_retractClosure_eq_top hF X₃
    -- Add the summands `P₁`, `P₂` and `P₃`.
    refine Octahedron.nonempty_of_summand₁ P₁ (Octahedron.nonempty_of_summand₂ P₂
      (Octahedron.nonempty_of_summand₃ P₃ ?_))
    -- The enlarged pair is isomorphic to the image of a composable pair of `C`, as `F` is full.
    let a₁₂ := F.preimage (e₁.hom ≫ (biprod.fst ≫ u₁₂) ≫ biprod.inl ≫ e₂.inv)
    let a₂₃ := F.preimage (e₂.hom ≫ (biprod.fst ≫ u₂₃) ≫ biprod.inl ≫ e₃.inv)
    obtain ⟨_, _, _, h₁₂⟩ := distinguished_cocone_triangle a₁₂
    obtain ⟨_, _, _, h₂₃⟩ := distinguished_cocone_triangle a₂₃
    obtain ⟨_, _, _, h₁₃⟩ := distinguished_cocone_triangle (a₁₂ ≫ a₂₃)
    exact ⟨Octahedron.ofIso (e₁ := e₁.symm) (e₂ := e₂.symm) (e₃ := e₃.symm)
      (comm₁₂ := by simp [a₁₂]) (comm₂₃ := by simp [a₂₃])
      (H := (someOctahedron rfl h₁₂ h₂₃ h₁₃).map F) ..⟩

end CategoryTheory
