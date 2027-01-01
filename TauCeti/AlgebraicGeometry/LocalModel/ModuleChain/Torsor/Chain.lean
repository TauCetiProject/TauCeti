/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IsSheafFor
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Basic
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.AutomorphismGroup
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Torsor.IsoSheaf
import TauCeti.Algebra.Algebra.Tower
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

* `TauCeti.ELDatum.autPointsSheafIso hϖ hJ`: the sheaf of points of `𝒢` on the affine site of `R` is
  the sheaf of automorphisms of the standard chain.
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

open CategoryTheory TauCeti.CategoryTheory IsLocalRing Opposite TauCeti.IntegralOrder TensorProduct

universe u v

namespace TauCeti.ELDatum

open PeriodicSystem

attribute [local instance 10] CommAlgCat.baseAlgebra
attribute [local instance] CommAlgCat.baseScalarTower

section Localization

variable {O K B : Type*} {V : Type v} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}
variable {R : Type u} [CommRing R] [Algebra O R]

/-- If a chain becomes isomorphic to the standard chain over an `A`-algebra `A'`, for some structure
of an `O`-algebra on `A'`, then it does so for the structure given by `R`. -/
private theorem nonempty_iso_standard_obj_of_iso (M : ModuleChain.{u, max u v} D R)
    (A A' : CommAlgCat.{u} R) [Algebra A A'] [IsScalarTower R A A'] {i : Algebra O A'}
    [IsScalarTower O A A']
    (e : ((M.toPeriodicSystem.baseChange A).baseChange A').Iso (D.standard A')) :
    Nonempty (((isoGroupoid D R).iso (D.standard R) M.toPeriodicSystem).obj (op (op A'))) := by
  have : IsScalarTower O R A' := .to₁₂₄ O R A A'
  -- `CommAlgCat.baseAlgebra` is, by definition, the restriction of scalars along `O → R`
  obtain rfl : i = CommAlgCat.baseAlgebra O A' := 
    (Algebra.restrictScalars_eq (R := O) (S := R) (A := A')).symm
  exact ⟨(D.latticeSystem.baseChangeTowerIso R A').trans <| e.symm.trans <|
    M.toPeriodicSystem.baseChangeTowerIso A A'⟩

/-- **Chains of modules are locally standard**: for a topology finer than the Zariski topology, a
chain of modules over `R` is locally isomorphic to the standard chain. -/
theorem ModuleChain.isLocallyIso_standard [IsFractionRing O K] [IsDomain O]
    [IsDiscreteValuationRing O] [HenselianRing O (maximalIdeal O)] {ϖ : D.normalizer}
    (hϖ : IsUniformizer D.order ϖ) {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}
    (hZ : CommAlgCat.zariskiTopology R ≤ J) (M : ModuleChain.{u, max u v} D R) :
    (isoGroupoid D R).IsLocallyIso J (D.standard R) M.toPeriodicSystem := by
  refine (isoGroupoid D R).isLocallyIso_iff.2 fun X ↦ hZ _ ?_
  refine CommAlgCat.mem_zariskiTopology_iff_forall_isMaximal.2 fun m hm ↦ ?_
  obtain ⟨f, hf, ⟨e⟩⟩ := (M.baseChange X.unop).exists_iso_standard hϖ ⟨m, hm.isPrime⟩
  -- The periodic system of `M.baseChange X.unop` is the extension of scalars of that of `M`
  -- (`baseChange_toPeriodicSystem`).
  rw [baseChange_toPeriodicSystem, baseChange_toPeriodicSystem] at e
  exact ⟨f, hf, ⟨⟨.op (.of R (Localization.Away f)),
    nonempty_iso_standard_obj_of_iso M X.unop (.of R (Localization.Away f)) e⟩, ⟨𝟙 _⟩⟩⟩

end Localization

variable {O V : Type u} {K B : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B]
  [Algebra K B] [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V]
  [Module B V] [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}

variable [IsFractionRing O K] [IsDomain O] [IsDiscreteValuationRing O]
  [HenselianRing O (maximalIdeal O)] {ϖ : D.normalizer} (hϖ : IsUniformizer D.order ϖ)

variable {R : Type u} [CommRing R] [Algebra O R]

/-- The points of the automorphism group scheme of the standard chain in an `R`-algebra `A` are the
automorphisms of the extension of scalars `A ⊗ (R ⊗ Λ)` of the standard chain over `R`. They act on
`A ⊗ (R ⊗ Λ) ≃ A ⊗ Λ` through `TauCeti.ELDatum.autPointsEquiv`. -/
def autPointsBaseChangeEquiv (A : CommAlgCat.{u} R) : WithConv (D.autHopfAlgebra →ₐ[O] A) ≃*
    ((D.standard R).baseChange A).Iso ((D.standard R).baseChange A) :=
  (autPointsEquiv hϖ A).trans (D.latticeSystem.baseChangeTowerIso R A).symm.autCongr

theorem autPointsBaseChangeEquiv_apply (A : CommAlgCat.{u} R)
    (x : WithConv (D.autHopfAlgebra →ₐ[O] A)) :
    autPointsBaseChangeEquiv hϖ A x =
      (D.latticeSystem.baseChangeTowerIso R A).symm.autCongr (autPointsEquiv hϖ A x) :=
  (rfl)

theorem autPointsBaseChangeEquiv_symm_apply (A : CommAlgCat.{u} R)
    (e : ((D.standard R).baseChange A).Iso ((D.standard R).baseChange A)) :
    (autPointsBaseChangeEquiv hϖ A).symm e =
      (autPointsEquiv hϖ A).symm ((D.latticeSystem.baseChangeTowerIso R A).autCongr e) := by
  rw [MulEquiv.symm_apply_eq, autPointsBaseChangeEquiv_apply, MulEquiv.apply_symm_apply,
    ← Iso.autCongr_symm, MulEquiv.symm_apply_apply]

/-- The identification of the points of the group scheme with automorphisms is natural in the
`R`-algebra. -/
@[simp]
theorem mapAlgHom_autPointsBaseChangeEquiv {A A' : CommAlgCat.{u} R} (f : A →ₐ[R] A')
    (x : WithConv (D.autHopfAlgebra →ₐ[O] A)) :
    (autPointsBaseChangeEquiv hϖ A x).mapAlgHom f =
      autPointsBaseChangeEquiv hϖ A' (AlgHom.mapValue (f.restrictScalars O) x) := by
  rw [autPointsBaseChangeEquiv_apply, autPointsBaseChangeEquiv_apply,
    Iso.mapAlgHom_autCongr_baseChangeTowerIso_symm, mapAlgHom_autPointsEquiv]

variable {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}

variable (hJ : J ≤ CommAlgCat.fpqcTopology R) (hZ : CommAlgCat.zariskiTopology R ≤ J)

/-- The sheaf of points of the automorphism group scheme of the standard chain, on the affine site
of `R`, is the sheaf of automorphisms of the standard chain over `R`. -/
def autPointsSheafIso : HopfAlgebra.restrictScalarsPointsSheaf (k := O) R D.autHopfAlgebra hJ ≅
    PresheafGroupoid.autSheaf (D.standard R) (isSheaf_isoGroupoid hJ) :=
  -- the sections of the sheaf of points over `A` are, with their group law, the points in `A` by
  -- definition
  PresheafGroupoid.isoAutSheaf _ (fun X ↦ (autPointsBaseChangeEquiv hϖ X.unop.unop).toEquiv)
    (fun X g g' ↦ (map_mul (autPointsBaseChangeEquiv hϖ X.unop.unop) g g').trans (Iso.mul_def _ _))
    fun _ Y f x ↦ (congrArg (autPointsBaseChangeEquiv hϖ Y.unop.unop)
      (HopfAlgebra.restrictScalarsPointsSheaf_obj_map_apply R _ hJ f x)).trans
        (mapAlgHom_autPointsBaseChangeEquiv hϖ f.unop.unop.hom x).symm

@[simp]
theorem autPointsSheafIso_hom_hom_app (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (x : (HopfAlgebra.restrictScalarsPointsSheaf (k := O) R D.autHopfAlgebra hJ).obj.obj X) :
    (autPointsSheafIso hϖ hJ).hom.hom.app X x = autPointsBaseChangeEquiv hϖ X.unop.unop x :=
  PresheafGroupoid.isoAutSheaf_hom_hom_app ..

@[simp]
theorem autPointsSheafIso_inv_hom_app (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (e : ((D.standard R).baseChange X.unop.unop).Iso ((D.standard R).baseChange X.unop.unop)) :
    (autPointsSheafIso hϖ hJ).inv.hom.app X e = (autPointsBaseChangeEquiv hϖ X.unop.unop).symm e :=
  PresheafGroupoid.isoAutSheaf_inv_hom_app ..

namespace ModuleChain

/-- **The torsor of a chain of modules**: the sheaf `A ↦ Isom(A ⊗ (R ⊗ Λ), A ⊗ M_Λ)` of
isomorphisms with the standard chain, a torsor under the automorphism group scheme of the standard
chain. A point `g` acts on an isomorphism `e` by `g • e = e ∘ g⁻¹`, and the restriction maps are the
extensions of scalars; `simp` proves both equations. -/
abbrev torsor (M : ModuleChain.{u, u} D R) :
    Sheaf.Torsor (HopfAlgebra.restrictScalarsPointsSheaf (k := O) R D.autHopfAlgebra hJ) :=
  PresheafGroupoid.isoTorsor (autPointsSheafIso hϖ hJ) (M.isLocallyIso_standard hϖ hZ)

/-- **A chain of modules is determined by its torsor**: the isomorphisms between two chains are the
morphisms between their torsors. The isomorphism `e` corresponds to composition with the extensions
of scalars of `e`. -/
def torsorHomEquiv (M M' : ModuleChain.{u, u} D R) :
    M.toPeriodicSystem.Iso M'.toPeriodicSystem ≃ (M.torsor hϖ hJ hZ ⟶ M'.torsor hϖ hJ hZ) :=
  (isoSectionsEquiv _ _).trans (PresheafGroupoid.isoTorsorHomEquiv _ _ _)

@[simp]
theorem torsorHomEquiv_hom_hom_app {M M' : ModuleChain.{u, u} D R}
    (e : M.toPeriodicSystem.Iso M'.toPeriodicSystem) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (φ : ((D.standard R).baseChange X.unop.unop).Iso (M.toPeriodicSystem.baseChange X.unop.unop)) :
    (torsorHomEquiv hϖ hJ hZ M M' e).hom.hom.app X φ = φ.trans (e.baseChange X.unop.unop) := by
  simp [torsorHomEquiv]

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
  ext X φ
  simp

@[simp]
theorem torsorHomEquiv_trans {M M' M'' : ModuleChain.{u, u} D R}
    (e : M.toPeriodicSystem.Iso M'.toPeriodicSystem)
    (e' : M'.toPeriodicSystem.Iso M''.toPeriodicSystem) :
    torsorHomEquiv hϖ hJ hZ M M'' (e.trans e') =
      torsorHomEquiv hϖ hJ hZ M M' e ≫ torsorHomEquiv hϖ hJ hZ M' M'' e' := by
  ext X φ
  simp

/-- Two chains of modules are isomorphic if and only if their torsors have the same class. -/
theorem mk_torsor_eq_mk_torsor_iff {M M' : ModuleChain.{u, u} D R} :
    Sheaf.NonabelianH1.mk (M.torsor hϖ hJ hZ) = .mk (M'.torsor hϖ hJ hZ) ↔
      Nonempty (M.toPeriodicSystem.Iso M'.toPeriodicSystem) := by
  rw [PresheafGroupoid.mk_isoTorsor_eq_mk_isoTorsor_iff, (isoSectionsEquiv _ _).nonempty_congr,
    Set.nonempty_coe_sort]

/-- The torsor of a chain of modules is trivial if and only if the chain is isomorphic to the
standard chain. -/
theorem mk_torsor_eq_one_iff {M : ModuleChain.{u, u} D R} :
    Sheaf.NonabelianH1.mk (M.torsor hϖ hJ hZ) = 1 ↔
      Nonempty ((D.standard R).Iso M.toPeriodicSystem) := by
  rw [PresheafGroupoid.mk_isoTorsor_eq_one_iff, (isoSectionsEquiv _ _).nonempty_congr,
    Set.nonempty_coe_sort]

end ModuleChain

end TauCeti.ELDatum
