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

attribute [local instance 10] CommAlgCat.baseAlgebra
attribute [local instance] CommAlgCat.baseScalarTower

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
  obtain rfl : i = CommAlgCat.baseAlgebra O A' := by
    refine Algebra.algebra_ext _ _ fun r ↦ ?_
    rw [IsScalarTower.algebraMap_apply O A A']
    exact (IsScalarTower.algebraMap_apply R A A' _).symm
  exact ⟨(D.latticeSystem.baseChangeTowerIso R A').trans <| e.symm.trans <|
    M.toPeriodicSystem.baseChangeTowerIso A A'⟩

end Localization

variable [IsFractionRing O K] [IsDomain O] [IsDiscreteValuationRing O]
  [HenselianRing O (maximalIdeal O)] {ϖ : D.normalizer} (hϖ : IsUniformizer D.order ϖ)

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
    fun {_ Y} f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      let e := (D.latticeSystem.baseChangeTowerIso R Y.unop.unop).symm.autCongr
      -- the presheaf of points restricts `x` by composition with `f`
      have hx : ((CommAlgCat.restrictScalars.{u} (algebraMap O R)).op.op ⋙
          HopfAlgebra.pointsGroupPresheaf D.autHopfAlgebra).map f x =
            AlgHom.mapValue (f.unop.unop.hom.restrictScalars O) x :=
        HopfAlgebra.pointsPresheaf_map_apply D.autHopfAlgebra
          ((CommAlgCat.restrictScalars.{u} (algebraMap O R)).op.op.map f) x
      -- the components of the isomorphism are the given equivalences, by definition of `toGrpIso`
      exact (congrArg (fun y ↦ e (autPointsEquiv hϖ Y.unop.unop y)) hx).trans <|
        (congrArg e (mapAlgHom_autPointsEquiv hϖ _ x).symm).trans
          ((autPresheaf_map_apply (D.standard R) f _).trans
            (Iso.mapAlgHom_autCongr_baseChangeTowerIso_symm f.unop.unop.hom _)).symm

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

/-- The point of the group scheme over an `R`-algebra `A` given by an automorphism `e` of
`A ⊗ (R ⊗ Λ)` is the point given by the corresponding automorphism of `A ⊗ Λ`. -/
theorem autPointsPresheafIso_inv_app_apply (A : CommAlgCat.{u} R)
    (e : ((D.standard R).baseChange A).Iso ((D.standard R).baseChange A)) :
    (autPointsPresheafIso hϖ R).inv.app (op (op A)) e =
      (autPointsEquiv hϖ A).symm ((D.latticeSystem.baseChangeTowerIso R A).autCongr e) :=
  -- the component is the inverse of the composite of the two equivalences by definition
  congrArg (autPointsEquiv hϖ A).symm <| show
      (D.latticeSystem.baseChangeTowerIso R A).symm.autCongr.symm e = _ by
    rw [Iso.autCongr_symm_apply, Iso.autCongr_apply, Iso.symm_symm]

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
  (Sheaf.Torsor.ofIso_smul (autPointsSheafIso hϖ hJ).symm
    (isoTorsor hJ (M.isLocallyIso_standard hϖ hZ)) g e).trans <| isoTorsor_smul hJ _ X _ e

/-- **A chain of modules is determined by its torsor**: the isomorphisms between two chains are the
morphisms between their torsors. The isomorphism `e` corresponds to composition with the extensions
of scalars of `e`. -/
def torsorHomEquiv (M M' : ModuleChain.{u, u} D R) :
    M.toPeriodicSystem.Iso M'.toPeriodicSystem ≃ (M.torsor hϖ hJ hZ ⟶ M'.torsor hϖ hJ hZ) :=
  (isoTorsorHomEquiv hJ (M.isLocallyIso_standard hϖ hZ) (M'.isLocallyIso_standard hϖ hZ)).trans
    (Sheaf.Torsor.congr (autPointsSheafIso hϖ hJ).symm).fullyFaithfulFunctor.homEquiv

/-- The morphism of torsors given by an isomorphism `e` of chains is the morphism `isoTorsorMap` of
torsors under the automorphisms of the standard chain, with the structure group changed to the
points of the group scheme. -/
private theorem torsorHomEquiv_apply {M M' : ModuleChain.{u, u} D R}
    (e : M.toPeriodicSystem.Iso M'.toPeriodicSystem) :
    torsorHomEquiv hϖ hJ hZ M M' e =
      (Sheaf.Torsor.congr (autPointsSheafIso hϖ hJ).symm).functor.map
        (isoTorsorMap hJ (M.isLocallyIso_standard hϖ hZ) (M'.isLocallyIso_standard hϖ hZ) e) :=
  congrArg (Sheaf.Torsor.congr (autPointsSheafIso hϖ hJ).symm).functor.map
    (isoTorsorHomEquiv_apply hJ _ _ e)

@[simp]
theorem torsorHomEquiv_hom_hom_app {M M' : ModuleChain.{u, u} D R}
    (e : M.toPeriodicSystem.Iso M'.toPeriodicSystem) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (φ : ((D.standard R).baseChange X.unop.unop).Iso (M.toPeriodicSystem.baseChange X.unop.unop)) :
    (torsorHomEquiv hϖ hJ hZ M M' e).hom.hom.app X φ = φ.trans (e.baseChange X.unop.unop) :=
  -- the change of the structure group keeps the underlying morphisms of sheaves
  (congrArg (fun f ↦ f.hom.app X φ) ((congrArg Sheaf.Torsor.Hom.hom
    (torsorHomEquiv_apply hϖ hJ hZ e)).trans (Sheaf.Torsor.congr_functor_map_hom _ _))).trans <|
      isoTorsorMap_hom_hom_app hJ _ _ e X φ

/-- The isomorphism `e : M ≃ M'` given by a morphism `f` of torsors is determined by
`e ∘ φ = f(φ)` for the sections `φ` of the torsor of `M`. -/
@[simp]
theorem trans_baseChange_torsorHomEquiv_symm {M M' : ModuleChain.{u, u} D R}
    (f : M.torsor hϖ hJ hZ ⟶ M'.torsor hϖ hJ hZ) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (φ : ((D.standard R).baseChange X.unop.unop).Iso (M.toPeriodicSystem.baseChange X.unop.unop)) :
    φ.trans (((torsorHomEquiv hϖ hJ hZ M M').symm f).baseChange X.unop.unop) =
      f.hom.hom.app X φ :=
  (torsorHomEquiv_hom_hom_app hϖ hJ hZ _ X φ).symm.trans <|
    congrArg (fun f ↦ f.hom.hom.app X φ) ((torsorHomEquiv hϖ hJ hZ M M').apply_symm_apply f)

@[simp]
theorem torsorHomEquiv_refl (M : ModuleChain.{u, u} D R) :
    torsorHomEquiv hϖ hJ hZ M M (.refl _) = 𝟙 _ :=
  (torsorHomEquiv_apply hϖ hJ hZ _).trans <|
    (congrArg _ (isoTorsorMap_refl hJ _)).trans (CategoryTheory.Functor.map_id _ _)

@[simp]
theorem torsorHomEquiv_trans {M M' M'' : ModuleChain.{u, u} D R}
    (e : M.toPeriodicSystem.Iso M'.toPeriodicSystem)
    (e' : M'.toPeriodicSystem.Iso M''.toPeriodicSystem) :
    torsorHomEquiv hϖ hJ hZ M M'' (e.trans e') =
      torsorHomEquiv hϖ hJ hZ M M' e ≫ torsorHomEquiv hϖ hJ hZ M' M'' e' :=
  (torsorHomEquiv_apply hϖ hJ hZ _).trans <|
    (congrArg _ (isoTorsorMap_trans hJ _ (M'.isLocallyIso_standard hϖ hZ) _ e e')).trans <|
      (CategoryTheory.Functor.map_comp _ _ _).trans <| congrArg₂ (· ≫ ·)
        (torsorHomEquiv_apply hϖ hJ hZ e).symm (torsorHomEquiv_apply hϖ hJ hZ e').symm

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
  -- the sections of the torsor are those of `isoPresheaf` (`torsor_sheaf`)
  (Sheaf.NonabelianH1.mk_eq_one_iff _).trans <|
    Set.nonempty_coe_sort.symm.trans (isoPresheafSectionsEquiv _ _).nonempty_congr.symm

end ModuleChain

end TauCeti.ELDatum
