/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Contractions inside a full subcategory

Homotopies between maps into a full simplicial subset lift uniquely
from the ambient simplicial set. In a weakly contractible Kan complex,
this contracts any nonempty full subcategory to any chosen vertex.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory

namespace SSet.fullEnhancedSubcategory

variable {X K : SSet.{u}} {P : X _⦋0⦌ → Prop}

theorem existsUnique_homotopy {f g : K ⟶ (X.fullEnhancedSubcategory P : SSet)}
    (H : Homotopy (f ≫ (X.fullEnhancedSubcategory P).ι)
      (g ≫ (X.fullEnhancedSubcategory P).ι)) :
    ∃! T : Homotopy f g, T.h ≫ (X.fullEnhancedSubcategory P).ι = H.h := by
  let A := X.fullEnhancedSubcategory P
  have h : Subcomplex.range H.h ≤ A := by
    rw [range_cylinder_le_fullEnhancedSubcategory_iff, H.h₀, H.h₁]
    exact ⟨(Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le,
      (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le⟩
  let t := Subcomplex.lift H.h h
  have ht : t ≫ A.ι = H.h := Subcomplex.lift_ι _ _
  let T := Homotopy.mk' (f := f) (g := g) t
    (by rw [← cancel_mono A.ι, Category.assoc, ht, H.h₀])
    (by rw [← cancel_mono A.ι, Category.assoc, ht, H.h₁])
  have hT : T.h ≫ A.ι = H.h := by rw [show T = _ from rfl, Homotopy.mk'_h, ht]
  refine ⟨T, hT, fun U hU ↦ ?_⟩
  have hu : U.h = T.h := (cancel_mono A.ι).1 (hU.trans hT.symm)
  suffices ∀ S R : Homotopy f g, S.h = R.h → S = R from this _ _ hu
  rintro ⟨s, _, _, _⟩ ⟨r, _, _, _⟩ hsr
  change s = r at hsr
  subst r
  rfl

variable [KanComplex X] [IsWeaklyContractible X]

/-- Contract a nonempty full subcategory to any one of its vertices. -/
theorem nonempty_contraction (z : (X.fullEnhancedSubcategory P : SSet) _⦋0⦌) :
    Nonempty (Homotopy (const z) (𝟙 (X.fullEnhancedSubcategory P : SSet))) := by
  let A := X.fullEnhancedSubcategory P
  obtain ⟨w, ⟨H⟩⟩ := IsWeaklyContractible.exists_homotopy_const (𝟙 X)
  obtain ⟨H₀⟩ := (H.precomp (const z ≫ A.ι : (A : SSet) ⟶ X)).nonempty_symm
  rw [Category.comp_id, comp_const] at H₀
  have H₁ := H.precomp (𝟙 (A : SSet) ≫ A.ι)
  rw [Category.comp_id, comp_const] at H₁
  obtain ⟨T⟩ := H₀.nonempty_trans H₁
  exact ⟨(existsUnique_homotopy T).exists.choose⟩

theorem isWeaklyContractible (z : (X.fullEnhancedSubcategory P : SSet) _⦋0⦌) :
    IsWeaklyContractible (X.fullEnhancedSubcategory P : SSet) :=
  IsWeaklyContractible.of_homotopy (nonempty_contraction z).some

end SSet.fullEnhancedSubcategory
