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
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Homotopy
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.IdVertex

/-!
# Left adjoints of inclusions of full subcategories

Let `A` be a full subcategory of a quasicategory `C`. If the comma quasicategory `A ×_C C_{c/}` has
an initial vertex for every vertex `c` of `C` outside `A`, then the inclusion `ι : A ⟶ C` has a left
adjoint. The left adjoint is a right Kan extension of the identity of `A` along `ι`. For a vertex
`c` of `A`, the identity of `c` is an initial vertex of `A ×_C C_{c/}`.

## Main results

* `SSet.QCat.exists_adjunction_fullEnhancedSubcategory_ι`: under the hypothesis above on the comma
  quasicategories, `ι` has a left adjoint `L` with `ι ≫ L = 𝟙 A`.

## References

* J. Lurie, *Higher Topos Theory*, Definition 5.2.2.1 and Proposition 5.2.7.8.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

namespace QCat

open SSet.Homotopy

/-- A retraction `L` of the inclusion `ι` of a full subcategory is left adjoint to `ι` if the
pointwise cones of `L` and of `L ≫ ι` are limit cones. -/
private theorem nonempty_adjunction_of_isLimit_pointwiseCone {C : QCat.{u}}
    {P : C.obj _⦋0⦌ → Prop}
    (L : (C.obj : SSet) ⟶ (C.obj.fullEnhancedSubcategory P : SSet))
    (hL : (C.obj.fullEnhancedSubcategory P).ι ≫ L = 𝟙 _)
    (hlimL : ∀ c, slice.IsLimit _
      (comma.pointwiseCone (C.obj.fullEnhancedSubcategory P).ι c L rfl))
    (hlim' : ∀ c, slice.IsLimit _ (comma.pointwiseCone (C.obj.fullEnhancedSubcategory P).ι c
      (L ≫ (C.obj.fullEnhancedSubcategory P).ι) rfl)) :
    Nonempty (Bicategory.Adjunction
      (ObjectProperty.homMk L : C ⟶ ⟨(C.obj.fullEnhancedSubcategory P : SSet), inferInstance⟩)
      (ObjectProperty.homMk (C.obj.fullEnhancedSubcategory P).ι)) := by
  let S := C.obj.fullEnhancedSubcategory P
  have hLι : S.ι ≫ L ≫ S.ι = S.ι :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S.ι) hL).trans (Category.id_comp _))
  -- The unit extends the constant homotopy of `ι`, and the counit is constant.
  obtain ⟨η, hη⟩ := exists_homotopy_whiskerRight_ι_eq (G := 𝟙 C.obj) hlim'
    (.mk' (fst _ _ ≫ S.ι) (by simp; rfl) (by rw [hLι]; simp))
  rw [Homotopy.mk'_h] at hη
  let A : QCat.{u} := ⟨(S : SSet), inferInstance⟩
  let ι' : A ⟶ C := ObjectProperty.homMk S.ι
  let L' : C ⟶ A := ObjectProperty.homMk L
  have hLL' : L' ≫ ι' ≫ L' = L' := by
    ext1; exact (congrArg (L ≫ ·) hL).trans (Category.comp_id L)
  have hι' : ι' ≫ L' ≫ ι' = ι' := by ext1; exact hLι
  let ε : Homotopy (S.ι ≫ L) (𝟙 (S : SSet)) :=
    .mk' (fst _ _) (by simpa using hL.symm) (by simp)
  -- The left triangle: `η ≫ L` and the constant homotopy of `L` agree on `A`.
  let K : Homotopy L L := .mk' (η.h ≫ L) (by rw [reassoc_of% η.h₀])
    (by rw [reassoc_of% η.h₁, hL, Category.comp_id])
  have hK : homotopyClass₂ (f := L') (g := L') K = 𝟙 L' := by
    rw [← homotopyClass₂_id, homotopyClass₂_eq_iff]
    refine homMk_ihomEdgeEquiv_symm_eq_of_whiskerRight_ι_eq hlimL ?_
    rw [ihomEdgeEquiv_id_h]
    simp only [K, Homotopy.mk'_h]
    rw [reassoc_of% hη, whiskerRight_fst_assoc]
    rfl
  let K' : Homotopy S.ι S.ι := .mk' (fst _ _ ≫ S.ι) (by simp) (by simp)
  -- In both triangles the endpoints of the whiskered homotopies are composites such as `𝟙 ≫ L` and
  -- `(L ≫ S.ι) ≫ L`. They are the stated endpoints because composition of simplicial maps is
  -- definitionally unital and associative, and `L'.hom` and `ι'.hom` unfold to `L` and `S.ι`.
  refine ⟨.ofHomotopies (F := L') (G := ι') η ε ?_ ?_⟩
  · exact (homotopyClass₂_comp_eq_of_h_eq (f := L') (g := L' ≫ ι' ≫ L')
      hLL' _ _ ((precomp_h ε L).trans (whiskerRight_fst _ _)) K
      (postcomp_h η L)).trans hK
  · exact (homotopyClass₂_comp_eq_of_h_eq (f := ι') (g := ι' ≫ L' ≫ ι') hι' _ _
      (postcomp_h ε S.ι) K' ((precomp_h η S.ι).trans hη)).trans
        (homotopyClass₂_eq_id (f := ι') K' rfl)

/-- **Left adjoints of inclusions of full subcategories.** Let `P` be a predicate on the vertices of
a quasicategory `C` and `ι : A ⟶ C` the inclusion of the full subcategory on it. If the comma
quasicategory `A ×_C C_{c/}` has an initial vertex for every vertex `c` of `C` which does not
satisfy `P`, then `ι` has a left adjoint `L`, and `L` can be chosen with `ι ≫ L = 𝟙 A`. -/
theorem exists_adjunction_fullEnhancedSubcategory_ι {C : QCat.{u}} {P : C.obj _⦋0⦌ → Prop}
    (h : ∀ c, ¬ P c → ∃ z, (comma (C.obj.fullEnhancedSubcategory P).ι c).IsInitialVertex z) :
    ∃ (L : C ⟶ ⟨(C.obj.fullEnhancedSubcategory P : SSet), inferInstance⟩)
      (_ : Bicategory.Adjunction L (ObjectProperty.homMk (C.obj.fullEnhancedSubcategory P).ι)),
      (C.obj.fullEnhancedSubcategory P).ι ≫ L.hom = 𝟙 _ := by
  let S := C.obj.fullEnhancedSubcategory P
  replace h (c) : ∃ z, (comma S.ι c).IsInitialVertex z := by
    by_cases hc : P c
    · -- For a vertex `c` of the full subcategory, the identity of `c` is an initial vertex.
      exact ⟨_, comma.isInitialVertex_idVertex S.ι
        ⟨c, (mem_fullEnhancedSubcategory_obj_zero_iff P c).2 hc⟩
        (comma.hasLiftingProperty_boundary_toCoslice_fullEnhancedSubcategory_ι P _)⟩
    · exact h c hc
  obtain ⟨L, hL, hlim⟩ := exists_forall_isLimit_pointwiseCone_fullEnhancedSubcategory_ι
    (F := 𝟙 (S : SSet)) fun c _ ↦ (h c).choose_spec.exists_isLimit _
  -- The right Kan extension `L` of the identity is absolute.
  have hlim' (c) : slice.IsLimit _ (comma.pointwiseCone S.ι c (L ≫ S.ι) rfl) :=
    (h c).choose_spec.isLimit_pointwiseCone_comp (hlim c) S.ι rfl
  have hlimL (c) : slice.IsLimit _ (comma.pointwiseCone S.ι c L rfl) := by
    have aux {F} (hF : S.ι ≫ L = F) (hl : slice.IsLimit _ (comma.pointwiseCone S.ι c L hF)) :
        slice.IsLimit _ (comma.pointwiseCone S.ι c L rfl) := by subst hF; exact hl
    exact aux hL (hlim c)
  obtain ⟨adj⟩ := nonempty_adjunction_of_isLimit_pointwiseCone L hL hlimL hlim'
  exact ⟨_, adj, hL⟩

end QCat

end SSet
