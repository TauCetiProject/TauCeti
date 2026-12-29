/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Basic
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.AutomorphismGroup
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Torsor.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Equivalence
import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.LocallyStandard

/-!
# The torsor of a chain of modules

Let `(B, V, O_B, 𝓛)` be an EL datum over a henselian discrete valuation ring `O` whose order `O_B`
has a uniformizer, and let `𝒢` be the automorphism group scheme over `O` of the standard chain
(`TauCeti.ELDatum.autHopfAlgebra`). Let `R` be an `O`-algebra and `J` a topology on the affine
site of `R` between the Zariski and the fpqc topology. For a chain of modules `M` of type `𝓛` over
`R`, the isomorphisms `A ⊗ (R ⊗ Λ) ≃ A ⊗ M_Λ` form a `𝒢`-torsor on the site, because `M` is locally
on `Spec R` isomorphic to the standard chain. This file constructs the torsor and proves that it
determines the chain: the isomorphisms between two chains are the morphisms between their torsors,
compatibly with composition.

The group `𝒢` is the full automorphism group scheme of the standard chain.

## Main definitions

* `TauCeti.ELDatum.autPointsPresheafIso hϖ R`: the points of `𝒢` in `R`-algebras are the
  automorphisms of the standard chain, as presheaves of groups on the affine site of `R`.
* `TauCeti.ELDatum.autPointsSheaf hϖ hJ`: the sheaf of groups given by `𝒢`.
* `TauCeti.ELDatum.ModuleChain.torsor hϖ hJ hZ M`: the torsor of a chain of modules.

## Main results

* `TauCeti.ELDatum.ModuleChain.isLocallyIso_standard`: a chain of modules is locally isomorphic to
  the standard chain on the affine site.
* `TauCeti.ELDatum.ModuleChain.torsorHomEquiv`: the morphisms between the torsors of two chains are
  the isomorphisms between the chains. By `TauCeti.ELDatum.ModuleChain.torsorHomEquiv_refl` and
  `TauCeti.ELDatum.ModuleChain.torsorHomEquiv_trans` this is compatible with composition.
* `TauCeti.ELDatum.ModuleChain.mk_torsor_eq_mk_torsor_iff`: two chains are isomorphic exactly when
  their torsors have the same class.
* `TauCeti.ELDatum.ModuleChain.mk_torsor_eq_one_iff`: the torsor of a chain is trivial exactly when
  the chain is isomorphic to the standard chain.

## References

* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Theorem 3.11 and
  Proposition A.4.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Theorem 21.6.4,
  Corollary 21.6.6 and Remark 21.6.7.
-/

public section

noncomputable section

open CategoryTheory IsLocalRing Opposite TauCeti.IntegralOrder TensorProduct

universe u

namespace TauCeti.ELDatum

open PeriodicSystem

attribute [local instance 10] algebraTestRing
attribute [local instance] isScalarTower_testRing

variable {O V : Type u} {K B : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B]
  [Algebra K B] [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V]
  [Module B V] [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}

section Localization

variable {R : Type u} [CommRing R] [Algebra O R]

/-- Two periodic systems over `R` become isomorphic over the `R`-algebra `A`. Here `A` is an algebra
over `O` through `R`. -/
private def IsIsoOver (P Q : PeriodicSystem.{u, u} D R) (A : CommAlgCat.{u} R) : Prop :=
  Nonempty ((P.baseChange A).Iso (Q.baseChange A))

/-- If a chain becomes isomorphic to the standard chain over an `A`-algebra `A'`, for some structure
of an `O`-algebra on `A'`, then it does so for the structure given by `R`. -/
private theorem isIsoOver_standard_of_iso (M : ModuleChain.{u, u} D R) (A A' : CommAlgCat.{u} R)
    [Algebra A A'] [IsScalarTower R A A'] {i : Algebra O A'} [IsScalarTower O A A']
    (e : ((M.toPeriodicSystem.baseChange A).baseChange A').Iso (D.standard A')) :
    IsIsoOver (D.standard R) M.toPeriodicSystem A' := by
  obtain rfl : i = algebraTestRing A' := by
    refine Algebra.algebra_ext _ _ fun r ↦ ?_
    rw [IsScalarTower.algebraMap_apply O A A']
    exact (IsScalarTower.algebraMap_apply R A A' _).symm
  exact ⟨(D.latticeSystem.baseChangeTowerIso R A').trans <| e.symm.trans <|
    M.toPeriodicSystem.baseChangeTowerIso A A'⟩

end Localization

variable [IsFractionRing O K] [IsDomain O] [IsDiscreteValuationRing O]
  [HenselianRing O (maximalIdeal O)] {ϖ : D.normalizer} (hϖ : IsUniformizer D.order ϖ)

/-- The automorphism of the standard chain given by the image of a point `f` under `g : A → A'` is
the extension of scalars along `g` of the automorphism given by `f`. -/
theorem mapAlgHom_autPointsEquiv {A A' : Type u} [CommRing A] [Algebra O A] [CommRing A']
    [Algebra O A'] (g : A →ₐ[O] A') (f : WithConv (D.autHopfAlgebra →ₐ[O] A)) :
    (autPointsEquiv hϖ A f).mapAlgHom g = autPointsEquiv hϖ A' (AlgHom.mapValue g f) :=
  Iso.toHom_injective <| Hom.ext_toBaseChange fun Λ v ↦ by
    -- `toBaseChange` is `v ↦ 1 ⊗ₜ v`, and `baseChangeMap` is `rTensor`
    refine (Iso.mapAlgHom_equiv_toBaseChange g _ Λ v).trans <|
      (D.latticeSystem.baseChangeMap_apply g Λ _).trans ?_
    rw [toBaseChange_apply, Iso.toHom_hom, toBaseChange_apply]
    exact (autPointsEquiv_mapValue hϖ g f Λ v).symm

variable {R : Type u} [CommRing R] [Algebra O R]

variable (R) in
/-- The automorphism group scheme of the standard chain over `O`, restricted to `R`-algebras, is
the presheaf of automorphisms of the standard chain over `R`. -/
def autPointsPresheafIso :
    (CommAlgCat.restrictScalars.{u} (algebraMap O R)).op.op ⋙
        HopfAlgebra.pointsGroupPresheaf D.autHopfAlgebra ≅ autPresheaf (D.standard R) :=
  NatIso.ofComponents
    (fun X ↦ ((autPointsEquiv hϖ X.unop.unop).trans
      (D.latticeSystem.baseChangeTowerIso R X.unop.unop).symm.autCongr).toGrpIso)
    fun {_ Y} f ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      (congrArg (D.latticeSystem.baseChangeTowerIso R Y.unop.unop).symm.autCongr
        (mapAlgHom_autPointsEquiv hϖ (f.unop.unop.hom.restrictScalars O) x).symm).trans
      (Iso.mapAlgHom_autCongr_baseChangeTowerIso_symm f.unop.unop.hom _).symm

variable {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}

variable (hJ : J ≤ CommAlgCat.fpqcTopology R) (hZ : CommAlgCat.zariskiTopology R ≤ J)

/-- The sheaf of groups on the affine site of `R` given by the automorphism group scheme of the
standard chain, for a topology `J` coarser than the fpqc topology. -/
@[expose, simps]
def autPointsSheaf : Sheaf J GrpCat.{u} :=
  ⟨(CommAlgCat.restrictScalars.{u} (algebraMap O R)).op.op ⋙
      HopfAlgebra.pointsGroupPresheaf D.autHopfAlgebra,
    (Presheaf.isSheaf_of_iso_iff (autPointsPresheafIso hϖ R)).2
      (autSheaf (D.standard R) hJ).property⟩

/-- The sheaf of groups given by the automorphism group scheme of the standard chain is the sheaf of
automorphisms of the standard chain over `R`. -/
def autPointsSheafIso : autPointsSheaf hϖ hJ ≅ autSheaf (D.standard R) hJ :=
  (fullyFaithfulSheafToPresheaf J _).preimageIso (autPointsPresheafIso hϖ R)

/-- A point of the group scheme over an `R`-algebra `A` acts on `A ⊗ (R ⊗ Λ) ≃ A ⊗ Λ` through
`TauCeti.ELDatum.autPointsEquiv`. -/
theorem autPointsPresheafIso_hom_app_apply (A : CommAlgCat.{u} R)
    (f : WithConv (D.autHopfAlgebra →ₐ[O] A)) :
    (autPointsPresheafIso hϖ R).hom.app (op (op A)) f =
      (D.latticeSystem.baseChangeTowerIso R A).symm.autCongr (autPointsEquiv hϖ A f) :=
  (rfl)

@[simp]
theorem autPointsSheafIso_hom_hom :
    (autPointsSheafIso hϖ hJ).hom.hom = (autPointsPresheafIso hϖ R).hom :=
  (rfl)

@[simp]
theorem autPointsSheafIso_inv_hom :
    (autPointsSheafIso hϖ hJ).inv.hom = (autPointsPresheafIso hϖ R).inv :=
  (rfl)

namespace ModuleChain

include hϖ hZ in
/-- **Chains of modules are locally standard**: for a topology finer than the Zariski topology, a
chain of modules over `R` is locally isomorphic to the standard chain. -/
theorem isLocallyIso_standard (M : ModuleChain.{u, u} D R) :
    IsLocallyIso J (D.standard R) M.toPeriodicSystem := by
  refine (isLocallyIso_iff J).2 fun X ↦ hZ _ ?_
  refine CommAlgCat.mem_zariskiTopology_iff_forall_isMaximal.2 fun m hm ↦ ?_
  obtain ⟨f, hf, ⟨e⟩⟩ := (M.baseChange X.unop).exists_iso_standard hϖ ⟨m, hm.isPrime⟩
  exact ⟨f, hf, ⟨⟨.op (.of R (Localization.Away f)),
    isIsoOver_standard_of_iso M X.unop (.of R (Localization.Away f)) e⟩, ⟨𝟙 _⟩⟩⟩

/-- **The torsor of a chain of modules**: the sheaf `A ↦ Isom(A ⊗ (R ⊗ Λ), A ⊗ M_Λ)` of
isomorphisms with the standard chain, a torsor under the automorphism group scheme of the standard
chain. The body is exposed because its sheaf is, by definition, the sheaf of isomorphisms. -/
@[expose]
def torsor (M : ModuleChain.{u, u} D R) : Sheaf.Torsor (autPointsSheaf hϖ hJ) :=
  .ofIso (autPointsSheafIso hϖ hJ).symm (isoTorsor hJ (M.isLocallyIso_standard hϖ hZ))

@[simp]
theorem torsor_sheaf (M : ModuleChain.{u, u} D R) :
    (M.torsor hϖ hJ hZ).sheaf = isoSheaf (D.standard R) M.toPeriodicSystem hJ :=
  (rfl)

/-- A point `g` of the group scheme acts on an isomorphism `e` from the standard chain to `M` by
`g • e = e ∘ g⁻¹`. -/
theorem torsor_smul (M : ModuleChain.{u, u} D R) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (g : (autPointsSheaf hϖ hJ).obj.obj X)
    (e : ((D.standard R).baseChange X.unop.unop).Iso (M.toPeriodicSystem.baseChange X.unop.unop)) :
    g • (show (M.torsor hϖ hJ hZ).sheaf.obj.obj X from e) =
      (Iso.symm ((autPointsPresheafIso hϖ R).hom.app X g)).trans e :=
  (rfl)

/-- **A chain of modules is determined by its torsor**: the isomorphisms between two chains are the
morphisms between their torsors. The isomorphism `e` corresponds to composition with the extensions
of scalars of `e`. -/
def torsorHomEquiv (M M' : ModuleChain.{u, u} D R) :
    M.toPeriodicSystem.Iso M'.toPeriodicSystem ≃ (M.torsor hϖ hJ hZ ⟶ M'.torsor hϖ hJ hZ) :=
  (isoTorsorHomEquiv hJ (M.isLocallyIso_standard hϖ hZ) (M'.isLocallyIso_standard hϖ hZ)).trans
    (Sheaf.Torsor.congr (autPointsSheafIso hϖ hJ).symm).fullyFaithfulFunctor.homEquiv

@[simp]
theorem torsorHomEquiv_hom_hom_app {M M' : ModuleChain.{u, u} D R}
    (e : M.toPeriodicSystem.Iso M'.toPeriodicSystem) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (φ : ((D.standard R).baseChange X.unop.unop).Iso (M.toPeriodicSystem.baseChange X.unop.unop)) :
    (torsorHomEquiv hϖ hJ hZ M M' e).hom.hom.app X φ = φ.trans (e.baseChange X.unop.unop) :=
  have h : (torsorHomEquiv hϖ hJ hZ M M' e).hom = (isoTorsorMap hJ (M.isLocallyIso_standard hϖ hZ)
      (M'.isLocallyIso_standard hϖ hZ) e).hom :=
    -- the change of the structure group keeps the underlying morphisms of sheaves
    congrArg Sheaf.Torsor.Hom.hom (isoTorsorHomEquiv_apply hJ _ _ e)
  (congrArg (fun f ↦ f.hom.app X φ) h).trans <| isoTorsorMap_hom_hom_app hJ _ _ e X φ

@[simp]
theorem torsorHomEquiv_refl (M : ModuleChain.{u, u} D R) :
    torsorHomEquiv hϖ hJ hZ M M (.refl _) = 𝟙 _ := by
  ext X (φ : PeriodicSystem.Iso _ _)
  exact (torsorHomEquiv_hom_hom_app hϖ hJ hZ _ X φ).trans (congrArg φ.trans Iso.baseChange_refl)

theorem torsorHomEquiv_trans {M M' M'' : ModuleChain.{u, u} D R}
    (e : M.toPeriodicSystem.Iso M'.toPeriodicSystem)
    (e' : M'.toPeriodicSystem.Iso M''.toPeriodicSystem) :
    torsorHomEquiv hϖ hJ hZ M M'' (e.trans e') =
      torsorHomEquiv hϖ hJ hZ M M' e ≫ torsorHomEquiv hϖ hJ hZ M' M'' e' := by
  ext X (φ : PeriodicSystem.Iso _ _)
  refine (torsorHomEquiv_hom_hom_app hϖ hJ hZ _ X φ).trans <|
    (congrArg φ.trans (Iso.baseChange_trans e e')).trans ?_
  exact ((torsorHomEquiv_hom_hom_app hϖ hJ hZ e' X _).trans <|
    congrArg (PeriodicSystem.Iso.trans · _) (torsorHomEquiv_hom_hom_app hϖ hJ hZ e X φ)).symm

/-- Two chains of modules are isomorphic if and only if their torsors have the same class. -/
theorem mk_torsor_eq_mk_torsor_iff {M M' : ModuleChain.{u, u} D R} :
    Sheaf.NonabelianH1.mk (M.torsor hϖ hJ hZ) = .mk (M'.torsor hϖ hJ hZ) ↔
      Nonempty (M.toPeriodicSystem.Iso M'.toPeriodicSystem) :=
  Sheaf.NonabelianH1.mk_eq_mk_iff.trans
    ⟨fun ⟨i⟩ ↦ ⟨(torsorHomEquiv hϖ hJ hZ M M').symm i.hom⟩,
      fun ⟨e⟩ ↦ ⟨asIso (torsorHomEquiv hϖ hJ hZ M M' e)⟩⟩

/-- The torsor of a chain of modules is trivial if and only if the chain is isomorphic to the
standard chain. -/
theorem mk_torsor_eq_one_iff {M : ModuleChain.{u, u} D R} :
    Sheaf.NonabelianH1.mk (M.torsor hϖ hJ hZ) = 1 ↔
      Nonempty ((D.standard R).Iso M.toPeriodicSystem) :=
  (Sheaf.NonabelianH1.mk_eq_one_iff _).trans <|
    Set.nonempty_coe_sort.symm.trans (isoPresheafSectionsEquiv _ _).nonempty_congr.symm

end ModuleChain

end TauCeti.ELDatum
