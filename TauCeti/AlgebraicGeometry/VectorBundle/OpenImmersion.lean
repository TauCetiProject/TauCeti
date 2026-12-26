/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.CategoryTheory.Adjunction.Restrict

/-!
# Extending vector bundles along an open immersion

Restriction of vector bundles along an open immersion `j : Y ⟶ X` is an equivalence, with inverse
`j_*`, as soon as `E ⟶ j_* (E|_Y)` is an isomorphism for every vector bundle `E` on `X` and `j_*`
takes vector bundles on `Y` to vector bundles on `X`
(`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.restrictEquiv`). The first condition says that
sections of vector bundles extend uniquely from `Y` to `X`; it holds when the complement of `Y` has
depth at least two. The second is a genuine condition on `X` and `Y`. For the punctured spectrum of
`A_inf` both are verified in `TauCeti.AlgebraicGeometry.PuncturedSpectrum.WittVector`.
-/

public section

open CategoryTheory
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

noncomputable section

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
  (hunit : ∀ E : FiniteLocallyFreeSheaf X, IsIso ((restrictAdjunction j).unit.app E.obj))
  (hpush : ∀ E : FiniteLocallyFreeSheaf Y, isFiniteLocallyFree X ((pushforward j).obj E.obj))

/-- Let `j : Y ⟶ X` be an open immersion such that the unit `E ⟶ j_* (E|_Y)` is invertible for every
vector bundle `E` on `X`, and such that `j_*` takes vector bundles on `Y` to vector bundles on `X`.
Then restriction along `j` is an equivalence from vector bundles on `X` to vector bundles on `Y`,
with inverse `j_*`. -/
@[expose]
def restrictEquiv : FiniteLocallyFreeSheaf X ≌ FiniteLocallyFreeSheaf Y :=
  let P := isFiniteLocallyFree X
  let Q := isFiniteLocallyFree Y
  let adj := (restrictAdjunction j).fullSubcategory (P := P) (Q := Q)
    (fun E ↦ isFiniteLocallyFree_restrict j E.property) hpush
  have hunit' (E : P.FullSubcategory) : IsIso (adj.unit.app E) := by
    have : IsIso (P.ι.map (adj.unit.app E)) := by
      rw [ObjectProperty.ι_map, Adjunction.fullSubcategory_unit_app_hom]
      exact hunit E
    exact isIso_of_reflects_iso _ P.ι
  have hcounit (E : Q.FullSubcategory) : IsIso (adj.counit.app E) := by
    have : IsIso (Q.ι.map (adj.counit.app E)) := by
      rw [ObjectProperty.ι_map, Adjunction.fullSubcategory_counit_app_hom]
      infer_instance
    exact isIso_of_reflects_iso _ Q.ι
  adj.toEquivalence

/-- On objects, the functor of `restrictEquiv` is restriction along `j`. -/
@[simp]
theorem restrictEquiv_functor_obj_obj (E : FiniteLocallyFreeSheaf X) :
    ((restrictEquiv j hunit hpush).functor.obj E).obj = E.obj.restrict j :=
  (rfl)

/-- On morphisms, the functor of `restrictEquiv` is restriction along `j`. -/
@[simp]
theorem restrictEquiv_functor_map_hom {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) :
    ((restrictEquiv j hunit hpush).functor.map φ).hom = (restrictFunctor j).map φ.hom :=
  (rfl)

/-- On objects, the inverse of `restrictEquiv` is pushforward along `j`. -/
@[simp]
theorem restrictEquiv_inverse_obj_obj (E : FiniteLocallyFreeSheaf Y) :
    ((restrictEquiv j hunit hpush).inverse.obj E).obj = (pushforward j).obj E.obj :=
  (rfl)

/-- On morphisms, the inverse of `restrictEquiv` is pushforward along `j`. -/
@[simp]
theorem restrictEquiv_inverse_map_hom {E F : FiniteLocallyFreeSheaf Y} (φ : E ⟶ F) :
    ((restrictEquiv j hunit hpush).inverse.map φ).hom = (pushforward j).map φ.hom :=
  (rfl)

/-- The unit of `restrictEquiv` is the unit of `restrictAdjunction j`. -/
@[simp]
theorem restrictEquiv_unitIso_hom_app_hom (E : FiniteLocallyFreeSheaf X) :
    ((restrictEquiv j hunit hpush).unitIso.hom.app E).hom =
      (restrictAdjunction j).unit.app E.obj := by
  simp only [restrictEquiv, Adjunction.toEquivalence_unitIso_hom_app]
  exact Adjunction.fullSubcategory_unit_app_hom _ _ _ E

/-- The counit of `restrictEquiv` is the counit of `restrictAdjunction j`. -/
@[simp]
theorem restrictEquiv_counitIso_hom_app_hom (E : FiniteLocallyFreeSheaf Y) :
    ((restrictEquiv j hunit hpush).counitIso.hom.app E).hom =
      (restrictAdjunction j).counit.app E.obj := by
  simp only [restrictEquiv, Adjunction.toEquivalence_counitIso_hom_app]
  exact Adjunction.fullSubcategory_counit_app_hom _ _ _ E

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
