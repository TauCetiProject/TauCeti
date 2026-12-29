/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Map.NatTrans
public import TauCeti.Algebra.Homology.LocalCohomology.BaseChange
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Support.LocalCohomology.UnderlyingAbelian
public import TauCeti.AlgebraicGeometry.Cohomology.Support.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pullback.ToSheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback.Relative

/-!
# The local-to-geometric comparison and extension of scalars

The comparison between local cohomology and cohomology with supports sends an Ext class of
`A ⧸ Iⁿ` to its associated sheaf extension, precomposed with the supported section `1` of
`(A ⧸ Iⁿ)~`. Under a ring map `A → B`, that supported section pulls back to the supported
section `1` of `(B ⧸ (IB)ⁿ)~`.

The generator identification uses `tildeSheafPullbackComparison` and
`localCohomology.extendScalarsQuotientPowIso`, with neither flatness nor Noetherian hypotheses.
The Ext formula is `cohomologyWithSupportTildeAddEquiv_symm_ιApp` in the underlying abelian
comparison module.

For a flat homomorphism `A → B` of Noetherian rings, these two computations, with naturality of
Ext in the exact functor, show that flat base change of local cohomology
(`localCohomology.baseChangeIso`, `B ⊗[A] H^q_I(M) ≅ H^q_{IB}(B ⊗[A] M)`) is geometric pullback
of cohomology with supports along `Spec B ⟶ Spec A`, followed by `g^*(M~) ≅ (B ⊗[A] M)~`
(`cohomologyWithSupportTildeAddEquiv_cohomologyWithSupportPullback`).

## Main declarations

* `supportedFreeAbelianSheafToTildeQuotientPow_pullback`: the pullback of the supported
  generator of `(A ⧸ Iⁿ)~` is the supported generator of `(B ⧸ (IB)ⁿ)~`.
* `cohomologyWithSupportTildeAddEquiv_cohomologyWithSupportPullback`: the local-to-geometric
  comparison carries geometric pullback to flat base change of local cohomology.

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

section FlatBaseChange

open scoped TensorProduct

variable [Module.Flat A B] (M : ModuleCat.{u} A)

/-- The pullback of the Ext class of `Q_{V(I)} ⟶ (A ⧸ Iⁿ)~` followed by `e~`, followed by the
comparison `g⁻¹(M~) ⟶ ((B ⊗[A] M))~`, is the Ext class of `Q_{V(IB)} ⟶ (B ⧸ (IB)ⁿ)~` followed
by `(B ⊗[A] e)~`. The inclusions of opens are written with `⊤` rather than `g⁻¹ ⊤`, so that both
sides are well typed without unfolding `Opens.map`. -/
private lemma pullback_supportedGeneratorExt (q n : ℕ)
    (e : Ext (ModuleCat.of A (A ⧸ I ^ n)) M q) :
    ((Ext.mk₀ (relativeFreeYonedaSheafToPullback
        ((Opens.map (Spec.map (CommRingCat.ofHom (algebraMap A B))).base).sheafPullback
          AddCommGrpCat.{u} (Opens.grothendieckTopology (Spec A))
          (Opens.grothendieckTopology (Spec B)))
        ((Opens.map
          (Spec.map (CommRingCat.ofHom (algebraMap A B))).base).freeYonedaSheafToSheafPullback _ _)
        (Z.complInclusion ⊤)
        ((Z.preimage (Spec.map (CommRingCat.ofHom (algebraMap A B))).continuous).complInclusion ⊤)
        (homOfLE (le_trans
          (b := (Opens.map (Spec.map (CommRingCat.ofHom (algebraMap A B))).base).obj ⊤ ⊓
            (Z.preimage (Spec.map (CommRingCat.ofHom (algebraMap A B))).continuous).compl)
          (inf_le_inf_right _ (Opens.map_top _).ge)
          (Z.map_inf_compl (Spec.map (CommRingCat.ofHom (algebraMap A B))).base ⊤).ge))
        (homOfLE (Opens.map_top _).ge) (Subsingleton.elim _ _))).comp
      (((Ext.mk₀ (supportedFreeAbelianSheafToTildeQuotientPow I Z hZ n)).comp
        (e.mapExactFunctor (tilde.functor A ⋙ Scheme.Modules.toSheaf (Spec A)))
          (zero_add q)).mapExactFunctor
        ((Opens.map (Spec.map (CommRingCat.ofHom (algebraMap A B))).base).sheafPullback
          AddCommGrpCat.{u} (Opens.grothendieckTopology (Spec A))
          (Opens.grothendieckTopology (Spec B)))) (zero_add q)).comp
      (Ext.mk₀ ((tildeSheafPullbackComparison (CommRingCat.ofHom (algebraMap A B))).app M ≫
        (tilde.functor B ⋙ Scheme.Modules.toSheaf (Spec B)).map
          (ModuleCat.extendScalarsAlgebraMapIso M).hom)) (add_zero q) =
      (Ext.mk₀ (supportedFreeAbelianSheafToTildeQuotientPow (I.map (algebraMap A B))
        (Z.preimage (Spec.map (CommRingCat.ofHom (algebraMap A B))).continuous)
        (Z.coe_preimage_specMap_eq_zeroLocus_map I hZ (CommRingCat.ofHom (algebraMap A B))) n)).comp
        (((Ext.mk₀ (localCohomology.extendScalarsQuotientPowIso (S := B) I n).inv).comp
          ((e.mapExactFunctor (ModuleCat.extendScalars (algebraMap A B))).comp
            (Ext.mk₀ (ModuleCat.extendScalarsAlgebraMapIso M).hom) (add_zero q))
              (zero_add q)).mapExactFunctor
          (tilde.functor B ⋙ Scheme.Modules.toSheaf (Spec B))) (zero_add q) := by
  -- Distribute both functors over the composites and collect the composite functors.
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_mapExactFunctor, ← Ext.comp_mapExactFunctor,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, ← Ext.mk₀_comp_mk₀]
  -- Move the comparison `g⁻¹(-~) ⟶ (B ⊗[A] -)~` across `e` by naturality.
  rw [Ext.mapExactFunctor_comp_mk₀_comp
      (Φ := (tilde.functor A ⋙ Scheme.Modules.toSheaf (Spec A)) ⋙
        (Opens.map (Spec.map (CommRingCat.ofHom (algebraMap A B))).base).sheafPullback
          AddCommGrpCat.{u} (Opens.grothendieckTopology (Spec A))
          (Opens.grothendieckTopology (Spec B)))
      (Ψ := ModuleCat.extendScalars (algebraMap A B) ⋙ tilde.functor B ⋙
        Scheme.Modules.toSheaf (Spec B))
      (tildeSheafPullbackComparison (CommRingCat.ofHom (algebraMap A B))),
    Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc]
  -- What remains is the pullback of the supported generator.
  congr 2
  refine (Iso.eq_comp_inv ((tilde.functor B ⋙ Scheme.Modules.toSheaf (Spec B)).mapIso
    (localCohomology.extendScalarsQuotientPowIso (S := B) I n))).2 ?_
  simp only [Category.assoc]
  exact supportedFreeAbelianSheafToTildeQuotientPow_pullback I Z hZ n

/-- **Flat base change of local cohomology is geometric pullback.** For a flat homomorphism
`A → B` of Noetherian rings, an ideal `I` of `A`, `Z = V(I)` and an `A`-module `M`, let
`g : Spec B ⟶ Spec A`. Under the comparisons `H^q_Z(Spec A, M~) ≃ H^q_I(M)` and
`H^q_{g⁻¹ Z}(Spec B, (B ⊗[A] M)~) ≃ H^q_{IB}(B ⊗[A] M)`, the pullback of cohomology with supports
along `g`, followed by `g^*(M~) ≅ (B ⊗[A] M)~`, sends `x` to the image of `1 ⊗ x` under the
flat base-change isomorphism `localCohomology.baseChangeIso`. -/
theorem cohomologyWithSupportTildeAddEquiv_cohomologyWithSupportPullback
    [IsNoetherianRing A] [IsNoetherianRing B] (q : ℕ)
    (x : (tilde M).cohomologyWithSupport Z ⊤ q) :
    cohomologyWithSupportTildeAddEquiv (I.map (algebraMap A B))
        (Z.preimage (Spec.map (CommRingCat.ofHom (algebraMap A B))).continuous)
        (Z.coe_preimage_specMap_eq_zeroLocus_map I hZ (CommRingCat.ofHom (algebraMap A B)))
        (ModuleCat.of B (B ⊗[A] M)) q
      (Scheme.Modules.cohomologyWithSupportMap _ ⊤
        ((tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap A B))).hom.app M ≫
          (tilde.functor B).map (ModuleCat.extendScalarsAlgebraMapIso M).hom) q
        ((Spec.map (CommRingCat.ofHom (algebraMap A B))).cohomologyWithSupportPullback
          (tilde M) Z ⊤ q x)) =
      (localCohomology.baseChangeIso I q M).hom
        ((1 : B) ⊗ₜ cohomologyWithSupportTildeAddEquiv I Z hZ M q x) := by
  -- Reduce to the class of `e ∈ Ext^q(A ⧸ Iⁿ, M)` in the native colimit, and compare inverse
  -- images under the `B`-side comparison.
  obtain ⟨y, rfl⟩ := (cohomologyWithSupportTildeAddEquiv I Z hZ M q).symm.surjective x
  obtain ⟨⟨⟨n⟩⟩, e, rfl⟩ := localCohomology.exists_ιApp_eq I q M y
  refine ((AddEquiv.symm_apply_eq _).1 ?_).symm.trans (congrArg
    (fun z ↦ (localCohomology.baseChangeIso I q M).hom ((1 : B) ⊗ₜ z))
    ((cohomologyWithSupportTildeAddEquiv I Z hZ M q).apply_symm_apply _).symm)
  rw [localCohomology.baseChangeIso_hom_tmul, one_smul]
  -- `e` is typed by the colimit diagram, whose value at `n` is `Ext^q(A ⧸ Iⁿ, M)` only by
  -- definition, and on `Spec B` the open `g⁻¹ ⊤` is `⊤` only by definition; so the Ext formulas
  -- of both comparisons are rewritten with `erw`.
  erw [cohomologyWithSupportTildeAddEquiv_symm_ιApp, cohomologyWithSupportTildeAddEquiv_symm_ιApp]
  refine Eq.trans ?_ ((pullback_supportedGeneratorExt I Z hZ M q n e).symm.trans ?_)
  · -- The `B`-side classes differ only in the component of `extendScalarsRingModIdealsIso`.
    congr 2
    rw [localCohomology.extendScalarsRingModIdealsIso_inv_app]
    -- The index `unop (unop (op (op n)))` is `n`.
    exact rfl
  · -- Unfold the pullback on cohomology with supports and the induced map on coefficients, which
    -- are compositions of Ext classes; their sources are typed with `g⁻¹ ⊤` instead of `⊤`.
    erw [Scheme.Modules.cohomologyWithSupportMap_apply,
      Scheme.Hom.cohomologyWithSupportPullback_apply, Sheaf.relativeH'.pullback_apply]
    refine Eq.trans ?_ (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm
    refine Eq.trans ?_ (congrArg (fun z ↦ Ext.comp _ z (add_zero q)) (Ext.mk₀_comp_mk₀ _ _).symm)
    congr 2
    rw [tildeSheafPullbackComparison_app]
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Scheme.Modules.toSheaf (Spec B)).map_comp _ _).symm)

end FlatBaseChange

end

end TauCeti.AlgebraicGeometry
