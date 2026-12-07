/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge.Derived
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.SpectralSequence

/-!
# The Leray edge map is the edge morphism of the Leray spectral sequence

Let `pb : Sheaf J Ab ⥤ Sheaf K Ab` be an exact functor between categories of abelian sheaves on
sites `(C, J)` and `(D, K)` with right adjoint `pf`, and `c : ℤ_K ≅ pb ℤ_J` an isomorphism of
constant sheaves; for a morphism of sites, `pb = f⁻¹` and `pf = f_*`. For an abelian sheaf `F`
on `(D, K)`, the Leray spectral sequence `E₂^{p,q} = Hᵖ(C, Rᵠ f_* F) ⇒ H^{p+q}(D, F)`
(`CategoryTheory.Functor.leraySpectralSequence`) is first quadrant, so in total degree `n` the
bottom row has the edge morphism

`Hⁿ(C, f_* F) ⟶ Hⁿ(C, R⁰ f_* F) ≅ E₂^{n,0} ↠ E_∞^{n,0} ↪ Hⁿ(D, F)`,

where the first map is induced by Mathlib's canonical map `f_* F ⟶ R⁰ f_* F`
(`CategoryTheory.Functor.toRightDerivedZero`, an isomorphism as `f_*` is left exact), the
second is `CategoryTheory.Functor.leraySpectralSequenceSecondPageXIso`, the epimorphism is
`CategoryTheory.Abelian.SpectralObject.spectralSequencePageXToEInfty` and the monomorphism is
`CategoryTheory.Abelian.SpectralObject.EInftyToAbutment`, followed by the identification
`CategoryTheory.Functor.leraySpectralObjectCohomologyAbutmentIso` of the abutment. This file
proves that this edge morphism is the edge map `CategoryTheory.Sheaf.H.lerayEdge`, pullback to
`Hⁿ(D, f⁻¹ f_* F)` followed by the counit `f⁻¹ f_* F ⟶ F`
(`CategoryTheory.Sheaf.H.ofHom_lerayEdge`), as in Stacks, Lemma 21.14.5 (0732).

The proof combines the description of `lerayEdge` through the comparison `f_* F[0] ⟶ Rf_* F[0]`
(`CategoryTheory.Sheaf.H.lerayEdge_eq_unit_comp`) with the computation of the bottom edge
morphism of the spectral sequence of any right derived functor, in
`TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.SpectralSequence`.

## References

* [Stacks Project, Lemma 21.14.5 (Tag 0732)](https://stacks.math.columbia.edu/tag/0732).
-/

public section

open CategoryTheory Functor DerivedCategory Abelian.SpectralObject

namespace CategoryTheory.Sheaf.H

open TauCeti.CategoryTheory

universe v w

variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]
  [HasDerivedCategory.{w} (Sheaf K AddCommGrpCat.{v})]
  [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]
  [TauCeti.HasKInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})] [HasExt.{w} (Sheaf K AddCommGrpCat.{v})]
  {pb : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf K AddCommGrpCat.{v}} [pb.Additive]
  [Limits.PreservesFiniteLimits pb] [Limits.PreservesFiniteColimits pb]
  {pf : Sheaf K AddCommGrpCat.{v} ⥤ Sheaf J AddCommGrpCat.{v}} [pf.Additive] (adj : pb ⊣ pf)
  (c : (constantSheaf K AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)) ≅
    pb.obj ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))))

attribute [local instance] isGE_rightDerivedFunctor_obj_singleFunctor_obj

/-- **The Leray edge map is the edge morphism of the Leray spectral sequence.** In total degree
`n`, the edge map `Hⁿ(C, f_* F) ⟶ Hⁿ(D, F)` (`Sheaf.H.lerayEdge`) is the map
`Hⁿ(C, f_* F) ⟶ Hⁿ(C, R⁰ f_* F) ≅ E₂^{n,0}` followed by the edge morphism
`E₂^{n,0} ↠ E_∞^{n,0} ↪ Hⁿ(D, F)` of the Leray spectral sequence from its bottom row. -/
theorem ofHom_lerayEdge (F : Sheaf K AddCommGrpCat.{v}) (n : ℕ) :
    AddCommGrpCat.ofHom (lerayEdge adj c.hom F n) =
      (Sheaf.functorH J n).map (pf.toRightDerivedZero.app F) ≫
        (pf.leraySpectralSequenceSecondPageXIso F n 0).inv ≫
        (pf.leraySpectralObject F).spectralSequencePageXToEInfty 2 le_rfl
          ((n : ℤ), ((0 : ℕ) : ℤ)) n rfl
          (TStructure.t.isZero_mapHomologicalFunctor_spectralObject_H_obj _ _ (a := 0) _ _
            (by simp)) ≫
        (pf.leraySpectralObject F).EInftyToAbutment ((0 : ℕ) : ℤ) n
          (isZero_abutmentFiltration _
            (TStructure.t.isZero_mapHomologicalFunctor_spectralObject_H_obj _ _ (a := 0) _ _
              le_rfl)) ≫
        (pf.leraySpectralObjectCohomologyAbutmentIso adj c F n).hom := by
  have h₁ : pf.leraySpectralSequenceSecondPageXIso F n 0 =
      pf.rightDerivedSpectralSequenceSecondPageXIso F n 0
        (singleFunctorCompHypercohomologyShiftIso n) :=
    Iso.ext (by rw [leraySpectralSequenceSecondPageXIso_hom,
      rightDerivedSpectralSequenceSecondPageXIso_hom])
  have h₂ : pf.leraySpectralObjectCohomologyAbutmentIso adj c F n =
      pf.rightDerivedSpectralObjectAbutmentIso F n
        (isoWhiskerLeft (singleFunctor _ 0)
            (pf.rightDerivedFunctorCompHypercohomologyShiftIso adj c n) ≪≫
          singleFunctorCompHypercohomologyShiftIso (J := K) n) :=
    Iso.ext (by
      rw [leraySpectralObjectCohomologyAbutmentIso_hom,
        rightDerivedSpectralObjectAbutmentIso_hom]
      -- Evaluate the composite and left-whiskered natural isomorphisms at `F`.
      simp only [Iso.trans_hom, NatTrans.comp_app, isoWhiskerLeft_hom, whiskerLeft_app,
        Functor.comp_obj])
  rw [h₁, h₂, map_toRightDerivedZero_app_comp_rightDerivedSpectralSequenceSecondPageXIso_inv_comp]
  ext x : 2
  exact lerayEdge_eq_unit_comp adj c F n x

end CategoryTheory.Sheaf.H
