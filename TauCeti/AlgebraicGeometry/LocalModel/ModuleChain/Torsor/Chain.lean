/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.IsSheafFor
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
compatibly with composition. Every `𝒢`-torsor is the torsor of a chain; this is proved in
`TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Torsor.Descent`.

The group `𝒢` is the full automorphism group scheme of the standard chain.

## Main definitions

* `TauCeti.ELDatum.autPointsPresheafIso hϖ R`: the points of `𝒢` in `R`-algebras are the
  automorphisms of the standard chain, as presheaves of groups on the affine site of `R`.
* `TauCeti.ELDatum.autPointsSheaf D hJ`: the sheaf of groups given by `𝒢`.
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

universe u w w'

namespace TauCeti.ELDatum

open PeriodicSystem

attribute [local instance 10] CommAlgCat.baseAlgebra
attribute [local instance] CommAlgCat.baseScalarTower

section Localization

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}
variable {R : Type u} [CommRing R] [Algebra O R]

/-- Two periodic systems over `R` become isomorphic over the `R`-algebra `A`. Here `A` is an algebra
over `O` through `R`. -/
private def IsIsoOver (P : PeriodicSystem.{u, w} D R) (Q : PeriodicSystem.{u, w'} D R)
    (A : CommAlgCat.{u} R) : Prop :=
  Nonempty ((P.baseChange A).Iso (Q.baseChange A))

/-- If a chain becomes isomorphic to the standard chain over an `A`-algebra `A'`, for some structure
of an `O`-algebra on `A'`, then it does so for the structure given by `R`. -/
private theorem isIsoOver_standard_of_iso (M : ModuleChain.{u, w} D R) (A A' : CommAlgCat.{u} R)
    [Algebra A A'] [IsScalarTower R A A'] {i : Algebra O A'} [IsScalarTower O A A']
    (e : ((M.toPeriodicSystem.baseChange A).baseChange A').Iso (D.standard A')) :
    IsIsoOver (D.standard R) M.toPeriodicSystem A' := by
  obtain rfl : i = CommAlgCat.baseAlgebra O A' := by
    refine Algebra.algebra_ext _ _ fun r ↦ ?_
    rw [IsScalarTower.algebraMap_apply O A A']
    -- the structure map of `CommAlgCat.baseAlgebra` is the composite `O → R → A` by definition
    exact (IsScalarTower.algebraMap_apply R A A' _).symm
  exact ⟨(D.latticeSystem.baseChangeTowerIso R A').trans <| e.symm.trans <|
    M.toPeriodicSystem.baseChangeTowerIso A A'⟩

/-- **Chains of modules are locally standard**: for a topology finer than the Zariski topology, a
chain of modules over `R` is locally isomorphic to the standard chain. -/
theorem ModuleChain.isLocallyIso_standard [IsFractionRing O K] [IsDomain O]
    [IsDiscreteValuationRing O] [HenselianRing O (maximalIdeal O)] {ϖ : D.normalizer}
    (hϖ : IsUniformizer D.order ϖ) {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}
    (hZ : CommAlgCat.zariskiTopology R ≤ J) (M : ModuleChain.{u, w} D R) :
    IsLocallyIso J (D.standard R) M.toPeriodicSystem := by
  refine (isLocallyIso_iff J).2 fun X ↦ hZ _ ?_
  refine CommAlgCat.mem_zariskiTopology_iff_forall_isMaximal.2 fun m hm ↦ ?_
  obtain ⟨f, hf, ⟨e⟩⟩ := (M.baseChange X.unop).exists_iso_standard hϖ ⟨m, hm.isPrime⟩
  -- The periodic system of `M.baseChange X.unop` is the extension of scalars of that of `M`
  -- (`baseChange_toPeriodicSystem`).
  rw [baseChange_toPeriodicSystem, baseChange_toPeriodicSystem] at e
  exact ⟨f, hf, ⟨⟨.op (.of R (Localization.Away f)),
    isIsoOver_standard_of_iso M X.unop (.of R (Localization.Away f)) e⟩, ⟨𝟙 _⟩⟩⟩

end Localization

variable {O V : Type u} {K B : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B]
  [Algebra K B] [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V]
  [Module B V] [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}

section PointsSheaf

variable (D) [IsFractionRing O K] [IsPrincipalIdealRing O] {R : Type u} [CommRing R] [Algebra O R]
  {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}

/-- The sheaf of groups on the affine site of `R` given by the automorphism group scheme of the
standard chain, for a topology `J` coarser than the fpqc topology. -/
@[expose, simps -isSimp]
def autPointsSheaf (hJ : J ≤ CommAlgCat.fpqcTopology R) : Sheaf J GrpCat.{u} :=
  ⟨(CommAlgCat.restrictScalars.{u} (algebraMap O R)).op.op ⋙
      HopfAlgebra.pointsGroupPresheaf D.autHopfAlgebra,
    HopfAlgebra.isSheaf_restrictScalars_pointsFunctor (algebraMap O R) D.autHopfAlgebra hJ⟩

/-- The restriction maps of the sheaf of points are the composition with maps of algebras. -/
@[simp]
theorem autPointsSheaf_obj_map_apply (hJ : J ≤ CommAlgCat.fpqcTopology R)
    {X Y : (CommAlgCat.{u} R)ᵒᵖᵒᵖ} (f : X ⟶ Y)
    (x : WithConv (D.autHopfAlgebra →ₐ[O] X.unop.unop)) :
    (autPointsSheaf D hJ).obj.map f x = AlgHom.mapValue (f.unop.unop.hom.restrictScalars O) x :=
  -- the presheaf underlying the sheaf is the one of the lemma by definition (`autPointsSheaf_obj`)
  HopfAlgebra.restrictScalars_pointsFunctor_map_apply D.autHopfAlgebra f x

end PointsSheaf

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
    fun {X Y} f ↦ ConcreteCategory.hom_ext _ _
      fun x : WithConv (D.autHopfAlgebra →ₐ[O] X.unop.unop) ↦ by
      -- The components of the isomorphism are the given equivalences, by definition of `toGrpIso`.
      calc
        _ = (D.latticeSystem.baseChangeTowerIso R Y.unop.unop).symm.autCongr
              (autPointsEquiv hϖ Y.unop.unop
                (AlgHom.mapValue (f.unop.unop.hom.restrictScalars O) x)) :=
          congrArg (fun y ↦ (D.latticeSystem.baseChangeTowerIso R Y.unop.unop).symm.autCongr
            (autPointsEquiv hϖ Y.unop.unop y))
              (HopfAlgebra.restrictScalars_pointsFunctor_map_apply D.autHopfAlgebra f x)
        _ = ((D.latticeSystem.baseChangeTowerIso R X.unop.unop).symm.autCongr
              (autPointsEquiv hϖ X.unop.unop x)).mapAlgHom f.unop.unop.hom := by
          rw [Iso.mapAlgHom_autCongr_baseChangeTowerIso_symm, mapAlgHom_autPointsEquiv]
        _ = _ := (autPresheaf_map_apply (D.standard R) f _).symm

variable {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}

variable (hJ : J ≤ CommAlgCat.fpqcTopology R) (hZ : CommAlgCat.zariskiTopology R ≤ J)

/-- The sheaf of groups given by the automorphism group scheme of the standard chain is the sheaf of
automorphisms of the standard chain over `R`. -/
def autPointsSheafIso : autPointsSheaf D hJ ≅ autSheaf (D.standard R) hJ :=
  (fullyFaithfulSheafToPresheaf J _).preimageIso (autPointsPresheafIso hϖ R)

-- This lemma and the next one are for `rw`: `simp` first rewrites the composite presheaf in the
-- type of the left-hand side (`Functor.comp_obj`), so they are not in simp normal form.
/-- A point of the group scheme over an `R`-algebra `A` acts on `A ⊗ (R ⊗ Λ) ≃ A ⊗ Λ` through
`TauCeti.ELDatum.autPointsEquiv`. -/
theorem autPointsPresheafIso_hom_app_apply (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (f : WithConv (D.autHopfAlgebra →ₐ[O] X.unop.unop)) :
    (autPointsPresheafIso hϖ R).hom.app X f =
      (D.latticeSystem.baseChangeTowerIso R X.unop.unop).symm.autCongr
        (autPointsEquiv hϖ X.unop.unop f) :=
  (rfl)

/-- The point of the group scheme over an `R`-algebra `A` given by an automorphism `e` of
`A ⊗ (R ⊗ Λ)` is the point given by the corresponding automorphism of `A ⊗ Λ`. -/
theorem autPointsPresheafIso_inv_app_apply (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (e : ((D.standard R).baseChange X.unop.unop).Iso ((D.standard R).baseChange X.unop.unop)) :
    (autPointsPresheafIso hϖ R).inv.app X e = (autPointsEquiv hϖ X.unop.unop).symm
      ((D.latticeSystem.baseChangeTowerIso R X.unop.unop).autCongr e) :=
  have h : (D.latticeSystem.baseChangeTowerIso R X.unop.unop).symm.autCongr.symm =
      (D.latticeSystem.baseChangeTowerIso R X.unop.unop).autCongr := by
    rw [Iso.autCongr_symm, Iso.symm_symm]
  -- the component is the inverse of the composite of the two equivalences by definition
  congrArg (autPointsEquiv hϖ X.unop.unop).symm (DFunLike.congr_fun h e)

@[simp]
theorem autPointsSheafIso_hom_hom :
    (autPointsSheafIso hϖ hJ).hom.hom = (autPointsPresheafIso hϖ R).hom :=
  (rfl)

@[simp]
theorem autPointsSheafIso_inv_hom :
    (autPointsSheafIso hϖ hJ).inv.hom = (autPointsPresheafIso hϖ R).inv :=
  (rfl)

namespace ModuleChain

/-- **The torsor of a chain of modules**: the sheaf `A ↦ Isom(A ⊗ (R ⊗ Λ), A ⊗ M_Λ)` of
isomorphisms with the standard chain, a torsor under the automorphism group scheme of the standard
chain. The body is exposed, and implicitly reducible, because its sheaf is, by definition, the sheaf
of isomorphisms. -/
@[expose, implicit_reducible]
def torsor (M : ModuleChain.{u, u} D R) : Sheaf.Torsor (autPointsSheaf D hJ) :=
  .ofIso (autPointsSheafIso hϖ hJ).symm (isoTorsor hJ (M.isLocallyIso_standard hϖ hZ))

@[simp]
theorem torsor_sheaf (M : ModuleChain.{u, u} D R) :
    (M.torsor hϖ hJ hZ).sheaf = isoSheaf (D.standard R) M.toPeriodicSystem hJ :=
  (rfl)

/-- The restriction maps of the torsor of a chain are the extensions of scalars. -/
@[simp]
theorem torsor_sheaf_obj_map_apply (M : ModuleChain.{u, u} D R) {X Y : (CommAlgCat.{u} R)ᵒᵖᵒᵖ}
    (f : X ⟶ Y)
    (e : ((D.standard R).baseChange X.unop.unop).Iso (M.toPeriodicSystem.baseChange X.unop.unop)) :
    (M.torsor hϖ hJ hZ).sheaf.obj.map f e = e.mapAlgHom f.unop.unop.hom :=
  -- the underlying presheaf is `isoPresheaf` by definition (`torsor_sheaf`)
  isoPresheaf_map_apply _ _ f e

/-- A point `g` of the group scheme acts on an isomorphism `e` from the standard chain to `M` by
`g • e = e ∘ g⁻¹`. -/
@[simp]
theorem torsor_smul (M : ModuleChain.{u, u} D R) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (g : (autPointsSheaf D hJ).obj.obj X) (e : (M.torsor hϖ hJ hZ).sheaf.obj.obj X) :
    g • e = Iso.trans (Iso.symm ((autPointsPresheafIso hϖ R).hom.app X g)) e :=
  -- the torsor is given by `Sheaf.Torsor.ofIso` by definition, and the isomorphism of sheaves by
  -- `autPointsPresheafIso` (`autPointsSheafIso_hom_hom`)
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
    (torsorHomEquiv hϖ hJ hZ M M' e).hom.hom.app X φ = φ.trans (e.baseChange X.unop.unop) := by
  -- the change of the structure group keeps the sheaf (`torsor_sheaf`) and its morphisms
  rw [torsorHomEquiv_apply, Sheaf.Torsor.congr_functor_map_hom]
  exact isoTorsorMap_hom_hom_app hJ _ _ e X φ

/-- The isomorphism `e : M ≃ M'` given by a morphism `f` of torsors is determined by
`e ∘ φ = f(φ)` for the sections `φ` of the torsor of `M`. -/
@[simp]
theorem trans_baseChange_torsorHomEquiv_symm {M M' : ModuleChain.{u, u} D R}
    (f : M.torsor hϖ hJ hZ ⟶ M'.torsor hϖ hJ hZ) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (φ : ((D.standard R).baseChange X.unop.unop).Iso (M.toPeriodicSystem.baseChange X.unop.unop)) :
    φ.trans (((torsorHomEquiv hϖ hJ hZ M M').symm f).baseChange X.unop.unop) =
      f.hom.hom.app X φ := by
  rw [← torsorHomEquiv_hom_hom_app hϖ hJ hZ, Equiv.apply_symm_apply]

@[simp]
theorem torsorHomEquiv_refl (M : ModuleChain.{u, u} D R) :
    torsorHomEquiv hϖ hJ hZ M M (.refl _) = 𝟙 _ := by
  rw [torsorHomEquiv_apply, isoTorsorMap_refl]
  -- `M.torsor` is the image of `isoTorsor` under the functor, by definition, here and below
  exact CategoryTheory.Functor.map_id _ _

@[simp]
theorem torsorHomEquiv_trans {M M' M'' : ModuleChain.{u, u} D R}
    (e : M.toPeriodicSystem.Iso M'.toPeriodicSystem)
    (e' : M'.toPeriodicSystem.Iso M''.toPeriodicSystem) :
    torsorHomEquiv hϖ hJ hZ M M'' (e.trans e') =
      torsorHomEquiv hϖ hJ hZ M M' e ≫ torsorHomEquiv hϖ hJ hZ M' M'' e' := by
  simp only [torsorHomEquiv_apply, isoTorsorMap_trans hJ _ (M'.isLocallyIso_standard hϖ hZ)]
  exact CategoryTheory.Functor.map_comp _ _ _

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
