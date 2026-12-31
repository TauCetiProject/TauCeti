/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Hypercohomology

/-!
# The Leray edge map through the derived comparison

Under the identifications of the abutment, the edge map `Sheaf.H.lerayEdge`, defined as pullback
to `Hⁿ(D, f⁻¹ f_* F)` followed by the counit `f⁻¹ f_* F ⟶ F`, is the map induced on
hypercohomology by the comparison `f_* F[0] ⟶ Rf_* F[0]` of the sheaf `f_* F` with the total
derived direct image (`CategoryTheory.Sheaf.H.lerayEdge_eq_unit_comp`), which is how Stacks,
Lemma 21.14.5 (0732), describes the edge map of the Leray spectral sequence. Applied to `f⁻¹ G`
after the unit `G ⟶ f_* f⁻¹ G`, it describes the pullback of cohomology `Sheaf.H.pullback` as the
composite `Hⁿ(C, G) ⟶ Hⁿ(C, f_* f⁻¹ G) ⟶ Hⁿ(C, Rf_* f⁻¹ G) = Hⁿ(D, f⁻¹ G)`
(`CategoryTheory.Sheaf.H.pullback_eq_unit_comp`), whose last identification is that of Stacks,
Remark 21.14.4 (08J6). The edge map
is identified with the edge morphism of the Leray spectral sequence in
`TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge.SpectralSequence`.

## References

* [Stacks Project, Lemma 21.14.5 (Tag 0732)](https://stacks.math.columbia.edu/tag/0732).
* [Stacks Project, Remark 21.14.4 (Tag 08J6)](https://stacks.math.columbia.edu/tag/08J6).
-/

public section

open CategoryTheory Functor DerivedCategory

namespace CategoryTheory.Sheaf.H

open TauCeti.CategoryTheory Abelian

universe v w

variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]
  [HasDerivedCategory.{w} (Sheaf K AddCommGrpCat.{v})]
  [TauCeti.HasKInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})] [HasExt.{w} (Sheaf K AddCommGrpCat.{v})]
  {pb : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf K AddCommGrpCat.{v}} [pb.Additive]
  [Limits.PreservesFiniteLimits pb] [Limits.PreservesFiniteColimits pb]
  {pf : Sheaf K AddCommGrpCat.{v} ⥤ Sheaf J AddCommGrpCat.{v}} [pf.Additive] (adj : pb ⊣ pf)
  (c : (constantSheaf K AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)) ≅
    pb.obj ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))))

/-- The edge map `Hⁿ(C, f_* F) ⟶ Hⁿ(D, F)` of the Leray spectral sequence is the map induced on
hypercohomology by the comparison `f_* F[0] ⟶ Rf_* F[0]`, followed by the identification
`Hⁿ(C, Rf_* F[0]) ≅ Hⁿ(D, F)` of the abutment, which transposes along the derived adjunction
`f⁻¹ ⊣ Rf_*`. -/
theorem lerayEdge_eq_unit_comp (F : Sheaf K AddCommGrpCat.{v}) (n : ℕ) (x : H (pf.obj F) n) :
    lerayEdge adj c.hom F n x =
      (singleFunctorCompHypercohomologyShiftIso (J := K) n).hom.app F
        ((pf.rightDerivedFunctorCompHypercohomologyShiftIso adj c n).hom.app
          ((singleFunctor _ 0).obj F)
          (((hypercohomology (J := J)).shift (n : ℤ)).map
            ((pf.rightDerivedFunctorSingleUnit 0).app F)
            ((singleFunctorCompHypercohomologyShiftIso (J := J) n).inv.app (pf.obj F) x))) := by
  -- Postcomposition in hypercohomology, read through the shift identifications.
  have key : ∀ {A B : DerivedCategory (Sheaf J AddCommGrpCat.{v})} (g : A ⟶ B)
      (y : (singleFunctor _ 0).obj ((constantSheaf J AddCommGrpCat.{v}).obj
        (AddCommGrpCat.of (ULift ℤ))) ⟶ A⟦(n : ℤ)⟧),
      ((hypercohomology (J := J)).isoShift (n : ℤ)).inv.app B
        (((hypercohomology (J := J)).shift (n : ℤ)).map g
          (((hypercohomology (J := J)).isoShift (n : ℤ)).hom.app A y)) = y ≫ g⟦(n : ℤ)⟧' := by
    intro A B g y
    have h := ConcreteCategory.congr_hom
      ((hypercohomology (J := J)).isoShift_inv_naturality (n : ℤ) g)
      (((hypercohomology (J := J)).isoShift (n : ℤ)).hom.app A y)
    simp only [ConcreteCategory.comp_apply] at h
    -- Naturality uses `ConcreteCategory.hom` coercions of bundled additive maps;
    -- `erw` exposes those coercions to cancel the shift isomorphism.
    erw [Iso.hom_inv_id_app_apply] at h
    exact h
  rw [singleFunctorCompHypercohomologyShiftIso_inv_app_apply,
    rightDerivedFunctorCompHypercohomologyShiftIso_hom_app_apply,
    singleFunctorCompHypercohomologyShiftIso_hom_app_apply]
  -- `erw` reduces the composite AddCommGrpCat hom coercions introduced by the two
  -- comparison formulas, exposing the shift isomorphisms as functions.
  erw [key, Iso.hom_inv_id_app_apply]
  simp only [AddEquiv.eq_symm_apply, Ext.homAddEquiv_apply, lerayEdge_apply, pullback_apply,
    H.map_apply, Ext.comp_hom, Ext.mk₀_hom, Ext.mapExactFunctor_hom,
    Adjunction.homEquiv_counit, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.map]
  -- The derived counit commutes with the shift and transposes `f_* F[0] ⟶ Rf_* F[0]` to the
  -- counit `f⁻¹ f_* F ⟶ F` placed in degree zero.
  have hε := adj.mapDerivedCategoryAdjunction.commShiftIso_inv_app_counit_app ℤ (n : ℤ)
    ((singleFunctor _ 0).obj F)
  rw [Functor.commShiftIso_comp_inv_app, Category.assoc,
    ← cancel_epi ((pb.mapDerivedCategory.commShiftIso (n : ℤ)).hom.app _),
    Iso.hom_inv_id_app_assoc] at hε
  have hu := (pb.mapDerivedCategory.commShiftIso (n : ℤ)).hom.naturality
    ((pf.rightDerivedFunctorSingleUnit 0).app F)
  have hc := adj.mapDerivedCategory_map_rightDerivedFunctorSingleUnit_app_comp_counit_app 0 F
  simp only [Functor.comp_map] at hu
  simp only [Category.assoc]
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hε, reassoc_of% hu,
    ← (shiftFunctor _ (n : ℤ)).map_comp (pb.mapDerivedCategory.map _), hc, Functor.map_comp]

/-- The pullback `Hⁿ(C, G) ⟶ Hⁿ(D, f⁻¹ G)` of cohomology is the map induced by the unit
`G ⟶ f_* f⁻¹ G`, followed by the map induced on hypercohomology by the comparison
`f_* f⁻¹ G[0] ⟶ Rf_* f⁻¹ G[0]` and the identification `Hⁿ(C, Rf_* f⁻¹ G[0]) ≅ Hⁿ(D, f⁻¹ G)`. -/
theorem pullback_eq_unit_comp (G : Sheaf J AddCommGrpCat.{v}) (n : ℕ) (x : H G n) :
    pullback pb c.hom G n x =
      (singleFunctorCompHypercohomologyShiftIso (J := K) n).hom.app (pb.obj G)
        ((pf.rightDerivedFunctorCompHypercohomologyShiftIso adj c n).hom.app
          ((singleFunctor _ 0).obj (pb.obj G))
          (((hypercohomology (J := J)).shift (n : ℤ)).map
            ((pf.rightDerivedFunctorSingleUnit 0).app (pb.obj G))
            ((singleFunctorCompHypercohomologyShiftIso (J := J) n).inv.app (pf.obj (pb.obj G))
              (H.map (adj.unit.app G) n x)))) := by
  rw [← lerayEdge_eq_unit_comp, lerayEdge_apply, pullback_naturality, ← H.map_comp_apply]
  simp

end CategoryTheory.Sheaf.H
