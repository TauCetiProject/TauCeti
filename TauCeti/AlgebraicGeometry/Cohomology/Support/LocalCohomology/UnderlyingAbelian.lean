/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Support.LocalCohomology

/-!
# The local-to-geometric comparison with abelian coefficients

The comparison with cohomology with supports of the underlying abelian sheaf is computed on
the native colimit terms `Ext^q(A ⧸ Iⁿ, M)`: associate a sheaf to the extension and precompose
with the supported section `1` of `(A ⧸ Iⁿ)~`. This is the form needed for geometric pullback,
which is defined on the underlying abelian sheaves.

The computation combines `localCohomologyIsoSupportedModuleH_hom_app_ιApp` with the comparison
that forgets the coefficient modules of a sheaf.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

noncomputable section

variable {A : CommRingCat.{u}} (I : Ideal A) (Z : Closeds (Spec A))

/-- The morphism from the relative free abelian sheaf of the pair `(Spec A, Spec A ∖ Z)`
to the underlying abelian sheaf of `(A ⧸ Iⁿ)~` given by the supported section `1`. -/
def supportedFreeAbelianSheafToTildeQuotientPow
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (n : ℕ) :
    TauCeti.CategoryTheory.relativeFreeYonedaSheaf _ (Z.complInclusion ⊤) ⟶
      (tildeSheafFunctor A ⋙
        sheafCompose _ (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})).obj
          (ModuleCat.of A (A ⧸ I ^ n)) :=
  TauCeti.CategoryTheory.relativeFreeYonedaSheafToForget _ A (Z.complInclusion ⊤) ≫
    (sheafCompose _ (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})).map
      (supportedFreeModuleSheafToTildeQuotientPow I Z hZ n)

/-- The abelian supported generator is obtained by forgetting the coefficient modules of the
module-valued supported generator. -/
lemma supportedFreeAbelianSheafToTildeQuotientPow_def
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (n : ℕ) :
    supportedFreeAbelianSheafToTildeQuotientPow I Z hZ n =
      TauCeti.CategoryTheory.relativeFreeYonedaSheafToForget _ A (Z.complInclusion ⊤) ≫
        (sheafCompose _ (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})).map
          (supportedFreeModuleSheafToTildeQuotientPow I Z hZ n) :=
  (rfl)

/-- The abelian supported generator represents the associated global section `1` of
`(A ⧸ Iⁿ)~`. -/
@[simp↓]
lemma coe_relativeHomEquiv_supportedFreeAbelianSheafToTildeQuotientPow
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (n : ℕ) :
    ((TauCeti.CategoryTheory.freeYonedaSheafSections _).relativeHomEquiv (Z.complInclusion ⊤) _
        (supportedFreeAbelianSheafToTildeQuotientPow I Z hZ n)).val =
      tilde.toOpen (ModuleCat.of A (A ⧸ I ^ n)) ⊤ 1 := by
  rw [supportedFreeAbelianSheafToTildeQuotientPow_def]
  exact (TauCeti.CategoryTheory.coe_relativeHomEquiv_relativeFreeYonedaSheafToForget_comp _ A
    (Z.complInclusion ⊤) _ (supportedFreeModuleSheafToTildeQuotientPow I Z hZ n)).trans
      ((Closeds.coe_supportedFreeModuleSheafHomEquiv_apply A Z ⊤ _ _).symm.trans
        (coe_supportedFreeModuleSheafHomEquiv_supportedFreeModuleSheafToTildeQuotientPow
          I Z hZ n))

variable [IsNoetherianRing A]

/-- The inverse comparison first realizes local cohomology as supported cohomology with
module coefficients and then forgets the module structure of the sheaf. -/
lemma cohomologyWithSupportTildeAddEquiv_symm_apply
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (M : ModuleCat.{u} A) (q : ℕ)
    (x : (localCohomology I q).obj M) :
    (cohomologyWithSupportTildeAddEquiv I Z hZ M q).symm x =
      Sheaf.supportedModuleHForgetAddEquiv ((tildeSheafFunctor A).obj M) Z ⊤ q
        ((localCohomologyIsoSupportedModuleH I Z hZ q).hom.app M x) := by
  apply (cohomologyWithSupportTildeAddEquiv I Z hZ M q).injective
  rw [AddEquiv.apply_symm_apply]
  symm
  exact (cohomologyWithSupportTildeAddEquiv_apply I Z hZ M q _).trans
    ((congrArg (fun y ↦ (localCohomologyIsoSupportedModuleH I Z hZ q).inv.app M y)
      ((Sheaf.supportedModuleHForgetAddEquiv ((tildeSheafFunctor A).obj M) Z ⊤ q).symm_apply_apply
        _)).trans (((localCohomologyIsoSupportedModuleH I Z hZ q).app M).hom_inv_id_apply x))

/-- On the terms of the native colimit of Ext groups, the comparison with cohomology of the
underlying abelian sheaf sends an extension to its associated sheaf extension, precomposed with
the supported section `1` of `(A ⧸ Iⁿ)~`. -/
theorem cohomologyWithSupportTildeAddEquiv_symm_ιApp
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (q n : ℕ) (M : ModuleCat.{u} A)
    (e : Abelian.Ext (ModuleCat.of A (A ⧸ I ^ n)) M q) :
    (cohomologyWithSupportTildeAddEquiv I Z hZ M q).symm
        (localCohomology.ιApp I q (op (op n)) M e) =
      (Abelian.Ext.mk₀ (supportedFreeAbelianSheafToTildeQuotientPow I Z hZ n)).comp
        (e.mapExactFunctor (tildeSheafFunctor A ⋙
          sheafCompose _ (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}))) (zero_add q) := by
  -- The inverse equivalence first compares with module-valued supported cohomology and then
  -- forgets scalars; both comparisons are evaluated on the same Ext class.
  rw [supportedFreeAbelianSheafToTildeQuotientPow_def,
    cohomologyWithSupportTildeAddEquiv_symm_apply]
  erw [localCohomologyIsoSupportedModuleH_hom_app_ιApp I Z hZ q n M e]
  refine (Sheaf.supportedModuleHForgetAddEquiv_apply _ Z ⊤ _).trans ?_
  refine (TauCeti.CategoryTheory.relativeExtToForget_apply _ A (Z.complInclusion ⊤) _ _).trans ?_
  -- The source of the Ext class is the supported free module sheaf, written by its relative
  -- cokernel in `relativeExtToForget`; `erw` identifies these two presentations.
  erw [Abelian.Ext.mapExactFunctor_comp]
  erw [Abelian.Ext.mapExactFunctor_mk₀]
  refine (Abelian.Ext.mk₀_comp_mk₀_assoc _ _ _).trans ?_
  exact congrArg (fun x ↦ (Abelian.Ext.mk₀
      (TauCeti.CategoryTheory.relativeFreeYonedaSheafToForget _ A (Z.complInclusion ⊤) ≫
        (sheafCompose _ (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})).map
          (supportedFreeModuleSheafToTildeQuotientPow I Z hZ n))).comp x (zero_add q))
    (Abelian.Ext.comp_mapExactFunctor e (tildeSheafFunctor A)
      (sheafCompose _ (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}))).symm
end

end TauCeti.AlgebraicGeometry
