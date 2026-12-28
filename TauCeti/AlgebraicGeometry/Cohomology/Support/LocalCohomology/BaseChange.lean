/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LocalCohomology.BaseChange
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Support.LocalCohomology.UnderlyingAbelian
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pullback.ToSheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback.Relative

/-!
# The local-to-geometric comparison and extension of scalars

The comparison between local cohomology and cohomology with supports sends an Ext class of
`A ⧸ Iⁿ` to its associated sheaf extension, precomposed with the supported section `1` of
`(A ⧸ Iⁿ)~`. Under a ring map `A → B`, that supported section pulls back to the supported
section `1` of `(B ⧸ (IB)ⁿ)~`.

This compatibility identifies the maps on the generators used to compare flat base change of
local cohomology with geometric pullback. The generator identification uses
`tildeSheafPullbackComparison` and `localCohomology.extendScalarsQuotientPowIso`, with neither
flatness nor Noetherian hypotheses. The Ext formula is
`cohomologyWithSupportTildeAddEquiv_symm_ιApp` in the underlying abelian comparison module.

## References

* Stacks Project, Lemma 51.2.1 (0A6T) and Lemma 47.10.3 (0957).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Abelian
open TauCeti.CategoryTheory
open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

noncomputable section

variable {A B : CommRingCat.{u}} [Algebra A B]
  (I : Ideal A) (Z : Closeds (Spec A))
  (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I)

/-- Under affine pullback and the tensor identification of the quotient, the supported
generator of `(A ⧸ Iⁿ)~` becomes the supported generator of `(B ⧸ (IB)ⁿ)~`. -/
lemma supportedFreeAbelianSheafToTildeQuotientPow_pullback (n : ℕ) :
    relativeFreeYonedaSheafToPullback
        ((Opens.map (Spec.map (CommRingCat.ofHom (algebraMap A B))).base).sheafPullback
          AddCommGrpCat.{u} (Opens.grothendieckTopology (Spec A))
          (Opens.grothendieckTopology (Spec B)))
        ((Opens.map
          (Spec.map (CommRingCat.ofHom (algebraMap A B))).base).freeYonedaSheafToSheafPullback _ _)
        (Z.complInclusion ⊤)
        ((Z.preimage (Spec.map (CommRingCat.ofHom (algebraMap A B))).continuous).complInclusion ⊤)
        (homOfLE (Z.map_inf_compl (Spec.map (CommRingCat.ofHom (algebraMap A B))).base ⊤).ge)
        (𝟙 _) (Subsingleton.elim _ _) ≫
      ((Opens.map (Spec.map (CommRingCat.ofHom (algebraMap A B))).base).sheafPullback
        AddCommGrpCat.{u} (Opens.grothendieckTopology (Spec A))
        (Opens.grothendieckTopology (Spec B))).map
          (supportedFreeAbelianSheafToTildeQuotientPow I Z hZ n) ≫
      (tildeSheafPullbackComparison (CommRingCat.ofHom (algebraMap A B))).app
        (ModuleCat.of A (A ⧸ I ^ n)) ≫
      (tilde.functor B ⋙ Scheme.Modules.toSheaf (Spec B)).map
        (localCohomology.extendScalarsQuotientPowIso (S := B) I n).hom =
      supportedFreeAbelianSheafToTildeQuotientPow (I.map (algebraMap A B))
        (Z.preimage (Spec.map (CommRingCat.ofHom (algebraMap A B))).continuous)
        (Z.coe_preimage_specMap_eq_zeroLocus_map I hZ (CommRingCat.ofHom (algebraMap A B))) n := by
  let φ : A ⟶ B := CommRingCat.ofHom (algebraMap A B)
  let Z' := Z.preimage (Spec.map φ).continuous
  let hZ' := Z.coe_preimage_specMap_eq_zeroLocus_map I hZ φ
  apply ((freeYonedaSheafSections (Opens.grothendieckTopology (Spec B))).relativeHomEquiv
    (Z'.complInclusion ⊤) _).injective
  apply Subtype.ext
  rw [← Category.assoc, FreeSheafSections.relativeHomEquiv_naturality_right]
  rw [Functor.coe_relativeHomEquiv_relativeFreeYonedaSheafToPullback_comp_map
    (Opens.map (Spec.map φ).base) _ (Z.complInclusion ⊤) (Z'.complInclusion ⊤)
    (homOfLE (Z.map_inf_compl (Spec.map φ).base ⊤).ge) (𝟙 _) (Subsingleton.elim _ _)
    (supportedFreeAbelianSheafToTildeQuotientPow I Z hZ n)]
  -- The helper views the identity as `⊤ ⟶ (Opens.map (Spec.map φ).base).obj ⊤`.
  -- `erw` identifies its endpoints using the definitional equality stated by `Opens.map_top`.
  erw [op_id, _root_.CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  -- Evaluation of the continuous pushforward at `⊤` is evaluation of the inverse image
  -- at the preimage of `⊤`; `erw` normalizes this adjunction-unit carrier.
  erw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [coe_relativeHomEquiv_supportedFreeAbelianSheafToTildeQuotientPow I Z hZ n]
  refine (congrArg
    (((tilde.functor B ⋙ Scheme.Modules.toSheaf (Spec B)).map
      (localCohomology.extendScalarsQuotientPowIso (S := B) I n).hom).hom.app (op ⊤))
    (tildeSheafPullbackComparison_unit_toOpen φ (ModuleCat.of A (A ⧸ I ^ n)) 1)).trans ?_
  rw [coe_relativeHomEquiv_supportedFreeAbelianSheafToTildeQuotientPow
    (I.map (algebraMap A B)) Z' hZ' n]
  exact (ConcreteCategory.congr_hom (tilde.toOpen_map_app
    (localCohomology.extendScalarsQuotientPowIso (S := B) I n).hom ⊤) _).trans
      (congrArg (tilde.toOpen (ModuleCat.of B (B ⧸ I.map (algebraMap A B) ^ n)) ⊤)
        ((localCohomology.extendScalarsQuotientPowIso_hom_tmul (S := B) I n 1 1).trans
          (by simp)))

end

end TauCeti.AlgebraicGeometry
