/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Comma
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Triangle
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Homotopy

/-!
# Left adjoints of inclusions of full subcategories

Let `A` be a full subcategory of a quasicategory `C`. If every comma quasicategory `A ×_C C_{c/}`,
for `c` a vertex of `C`, has an initial vertex, then the inclusion `ι : A ⟶ C` has a left adjoint.
The left adjoint is a right Kan extension of the identity of `A` along `ι`.

## Main results

* `SSet.IsInitialVertex.isLimit_pointwiseCone_comp`: a pointwise limit cone over a comma
  quasicategory with an initial vertex remains a limit cone after applying a map to a quasicategory.
* `SSet.QCat.exists_adjunction_fullEnhancedSubcategory_ι`: under the hypothesis above on all comma
  quasicategories, `ι` has a left adjoint `L` with `ι ≫ L = 𝟙 A`.

## References

* J. Lurie, *Higher Topos Theory*, Definition 5.2.2.1 and Proposition 5.2.7.8.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

/-- **Right Kan extensions with initial comma vertices are absolute.** Let `A`, `B`, `C` and `D` be
quasicategories, and let the comma quasicategory `A ×_B B_{b/}` of `i : A ⟶ B` have an initial
vertex. If the pointwise cone at `b` of a map `G : B ⟶ C` is a limit cone, so is the pointwise cone
at `b` of `G ≫ H`, for every map `H : C ⟶ D`. -/
theorem IsInitialVertex.isLimit_pointwiseCone_comp {A B C D : SSet.{u}} [Quasicategory A]
    [Quasicategory B] [Quasicategory C] [Quasicategory D] {i : A ⟶ B} {b : B _⦋0⦌}
    {z : (comma i b) _⦋0⦌} (hz : (comma i b).IsInitialVertex z) {F : A ⟶ C} {G : B ⟶ C}
    {h : i ≫ G = F} (hG : slice.IsLimit _ (comma.pointwiseCone i b G h)) (H : C ⟶ D) {F' : A ⟶ D}
    (h' : i ≫ G ≫ H = F') : slice.IsLimit _ (comma.pointwiseCone i b (G ≫ H) h') := by
  obtain rfl : F ≫ H = F' := by rw [← h', ← h, Category.assoc]
  rw [← comma.pointwiseCone_comp i b G h H]
  refine (hz.isLimit_iff_isEquivalence_edge _).2 ?_
  exact (Edge.isEquivalence_iff_of_edge_eq (slice.edge_map_app (𝟙 _) H _ _ _)).2
    (((hz.isLimit_iff_isEquivalence_edge _).1 hG).map H)

namespace QCat

open SSet.Homotopy

/-- Composing with the class of a constant homotopy `J` does not change the class of `H`. The
endpoint `g` is only propositionally equal to `f`, so the statement compares underlying maps. -/
private lemma homotopyClass₂_comp_eq_of_h_eq {X Y : QCat.{u}} {f g : X ⟶ Y} (hg : g = f)
    (H : Homotopy f.hom g.hom) (J : Homotopy g.hom f.hom) (hJ : J.h = fst _ _ ≫ f.hom)
    (K : Homotopy f.hom f.hom) (hK : H.h = K.h) :
    homotopyClass₂ H ≫ homotopyClass₂ J = homotopyClass₂ K := by
  subst hg
  obtain rfl : H = K := RelativeMorphism.Homotopy.ext hK
  rw [homotopyClass₂_eq_id J hJ, Category.comp_id]

/-- **Left adjoints of inclusions of full subcategories.** Let `P` be a predicate on the vertices of
a quasicategory `C` and `ι : A ⟶ C` the inclusion of the full subcategory on it. If for every vertex
`c` of `C` the comma quasicategory `A ×_C C_{c/}` has an initial vertex, then `ι` has a left adjoint
`L`, and `L` can be chosen with `ι ≫ L = 𝟙 A`. -/
theorem exists_adjunction_fullEnhancedSubcategory_ι {C : QCat.{u}} {P : C.obj _⦋0⦌ → Prop}
    (h : ∀ c, ∃ z, (comma (C.obj.fullEnhancedSubcategory P).ι c).IsInitialVertex z) :
    ∃ (L : C ⟶ ⟨(C.obj.fullEnhancedSubcategory P : SSet), inferInstance⟩)
      (_ : Bicategory.Adjunction L (ObjectProperty.homMk (C.obj.fullEnhancedSubcategory P).ι)),
      (C.obj.fullEnhancedSubcategory P).ι ≫ L.hom = 𝟙 _ := by
  let S := C.obj.fullEnhancedSubcategory P
  obtain ⟨L, hL, hlim⟩ := exists_forall_isLimit_pointwiseCone_fullEnhancedSubcategory_ι
    (F := 𝟙 (S : SSet)) fun c _ ↦ (h c).choose_spec.exists_isLimit _
  -- The right Kan extension `L` of the identity is absolute.
  have hlim' (c) : slice.IsLimit _ (comma.pointwiseCone S.ι c (L ≫ S.ι) rfl) :=
    (h c).choose_spec.isLimit_pointwiseCone_comp (hlim c) S.ι rfl
  have hlimL (c) : slice.IsLimit _ (comma.pointwiseCone S.ι c L rfl) := by
    have aux {F} (hF : S.ι ≫ L = F) (hl : slice.IsLimit _ (comma.pointwiseCone S.ι c L hF)) :
        slice.IsLimit _ (comma.pointwiseCone S.ι c L rfl) := by subst hF; exact hl
    exact aux hL (hlim c)
  have hLι : S.ι ≫ L ≫ S.ι = S.ι :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S.ι) hL).trans (Category.id_comp _))
  -- The unit extends the constant homotopy of `ι`, and the counit is constant.
  obtain ⟨η, hη⟩ := exists_homotopy_whiskerRight_ι_eq (G := 𝟙 C.obj) hlim'
    (.mk' (fst _ _ ≫ S.ι) (by simp) (by rw [hLι]; simp))
  have hη : S.ι ▷ Δ[1] ≫ η.h = fst _ _ ≫ S.ι := hη
  let A : QCat.{u} := ⟨(S : SSet), inferInstance⟩
  let ι' : A ⟶ C := ObjectProperty.homMk S.ι
  let L' : C ⟶ A := ObjectProperty.homMk L
  have hL' : ι' ≫ L' = 𝟙 A := by ext1; exact hL
  have hι' : ι' ≫ L' ≫ ι' = ι' := by ext1; exact hLι
  let ε : Homotopy (S.ι ≫ L) (𝟙 (S : SSet)) :=
    .mk' (fst _ _) (by simpa using hL.symm) (by simp)
  -- The left triangle: `η ≫ L` and the constant homotopy of `L` agree on `A`.
  let K : Homotopy L L := .mk' (η.h ≫ L) (by rw [reassoc_of% η.h₀])
    (by rw [reassoc_of% η.h₁, hL, Category.comp_id])
  have hK : homotopyClass₂ (f := L') (g := L') K = 𝟙 L' := by
    rw [← homotopyClass₂_id, homotopyClass₂_eq_iff]
    refine homMk_ihomEdgeEquiv_symm_eq_of_whiskerRight_ι_eq hlimL hlimL ?_
    rw [ihomEdgeEquiv_id_h]
    -- `K` is a local definition: `change` unfolds its underlying map, which no lemma rewrites.
    change S.ι ▷ Δ[1] ≫ η.h ≫ L = S.ι ▷ Δ[1] ≫ fst _ _ ≫ L
    rw [reassoc_of% hη, whiskerRight_fst_assoc]
  let K' : Homotopy S.ι S.ι := .mk' (fst _ _ ≫ S.ι) (by simp) (by simp)
  refine ⟨L', .ofHomotopies (F := L') (G := ι') η ε ?_ ?_, hL⟩
  · exact (homotopyClass₂_comp_eq_of_h_eq (f := L') (g := L' ≫ ι' ≫ L') (by rw [hL']; rfl) _ _
      ((precomp_h ε L).trans (whiskerRight_fst _ _)) K (postcomp_h η L)).trans hK
  · exact (homotopyClass₂_comp_eq_of_h_eq (f := ι') (g := ι' ≫ L' ≫ ι') hι' _ _
      (postcomp_h ε S.ι) K' ((precomp_h η S.ι).trans hη)).trans
        (homotopyClass₂_eq_id (f := ι') K' rfl)

end QCat

end SSet
