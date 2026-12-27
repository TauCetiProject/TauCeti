/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LocalCohomology.BaseChange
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

/-- The inverse image of a closed subset `Z = V(I)` under an affine scheme map is the
zero locus of the image ideal. -/
lemma _root_.TopologicalSpace.Closeds.coe_preimage_specMap_eq_zeroLocus_map
    {A B : CommRingCat.{u}} (Z : Closeds (Spec A)) (I : Ideal A)
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (φ : A ⟶ B) :
    (Z.preimage (Spec.map φ).continuous : Set (Spec B)) =
      PrimeSpectrum.zeroLocus (I.map φ.hom) := by
  -- On prime spectra the underlying map is contraction of prime ideals.
  exact (congrArg (fun s : Set (Spec A) ↦ PrimeSpectrum.comap φ.hom ⁻¹' s) hZ).trans
    (by rw [PrimeSpectrum.preimage_comap_zeroLocus, Ideal.map, PrimeSpectrum.zeroLocus_span])

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

noncomputable section

variable {A B : CommRingCat.{u}} [Algebra A B]
  (I : Ideal A) (Z : Closeds (Spec A))
  (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I)

/-- Under affine pullback and the tensor identification of the quotient, the supported
generator of `(A ⧸ Iⁿ)~` becomes the supported generator of `(B ⧸ (IB)ⁿ)~`. -/
lemma supportedFreeAbelianSheafToTildeQuotientPow_pullback (n : ℕ) :
    let φ : A ⟶ B := CommRingCat.ofHom (algebraMap A B)
    let g := Spec.map φ
    let pb := (Opens.map g.base).sheafPullback AddCommGrpCat.{u}
      (Opens.grothendieckTopology (Spec A)) (Opens.grothendieckTopology (Spec B))
    let cA := supportedFreeAbelianSheafToTildeQuotientPow I Z hZ n
    let Z' := Z.preimage g.continuous
    let hZ' := Z.coe_preimage_specMap_eq_zeroLocus_map I hZ φ
    let cB := supportedFreeAbelianSheafToTildeQuotientPow (I.map (algebraMap A B)) Z' hZ' n
    relativeFreeYonedaSheafToPullback pb ((Opens.map g.base).freeYonedaSheafToSheafPullback _ _)
        (Z.complInclusion ⊤) (Z'.complInclusion ⊤)
        (homOfLE (Z.map_inf_compl g.base ⊤).ge) (𝟙 _) (Subsingleton.elim _ _) ≫
      pb.map cA ≫ (tildeSheafPullbackComparison φ).app (ModuleCat.of A (A ⧸ I ^ n)) ≫
      (tilde.functor B ⋙ Scheme.Modules.toSheaf (Spec B)).map
        (localCohomology.extendScalarsQuotientPowIso (S := B) I n).hom = cB := by
  intro φ g pb cA Z' hZ' cB
  apply ((freeYonedaSheafSections (Opens.grothendieckTopology (Spec B))).relativeHomEquiv
    (Z'.complInclusion ⊤) _).injective
  apply Subtype.ext
  simp only [← Category.assoc]
  rw [FreeSheafSections.relativeHomEquiv_naturality_right,
    FreeSheafSections.relativeHomEquiv_naturality_right]
  rw [← FreeSheafSections.relativeHomEquiv_naturality_right]
  -- The generator uses `tildeSheafFunctor A ⋙ sheafCompose _ (forget₂ _ _)`, while the
  -- comparison uses `tilde.functor A ⋙ Scheme.Modules.toSheaf (Spec A)`; `erw` unfolds
  -- these coefficient functors and the local inverse-image functor `pb`.
  erw [Functor.coe_relativeHomEquiv_relativeFreeYonedaSheafToPullback_comp_map,
    op_id, _root_.CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  rw [coe_relativeHomEquiv_supportedFreeAbelianSheafToTildeQuotientPow I Z hZ n]
  -- Composing the comparison with the quotient map again identifies sections from
  -- `tildeSheafFunctor A ⋙ sheafCompose _ (forget₂ _ _)` with those from
  -- `tilde.functor A ⋙ Scheme.Modules.toSheaf (Spec A)` in the adjunction unit.
  erw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    tildeSheafPullbackComparison_unit_toOpen]
  -- Over `B`, `erw` identifies the target presentation `tilde.functor B ⋙
  -- Scheme.Modules.toSheaf (Spec B)` with the generator's `tildeSheafFunctor B ⋙
  -- sheafCompose _ (forget₂ _ _)`, and scalar restriction along `φ.hom` with `algebraMap A B`.
  erw [coe_relativeHomEquiv_supportedFreeAbelianSheafToTildeQuotientPow
    (I.map (algebraMap A B)) Z' hZ' n]
  exact (ConcreteCategory.congr_hom (tilde.toOpen_map_app
    (localCohomology.extendScalarsQuotientPowIso (S := B) I n).hom ⊤) _).trans
      (congrArg (tilde.toOpen (ModuleCat.of B (B ⧸ I.map (algebraMap A B) ^ n)) ⊤)
        ((localCohomology.extendScalarsQuotientPowIso_hom_tmul (S := B) I n 1 1).trans
          (by simp)))

end

end TauCeti.AlgebraicGeometry
