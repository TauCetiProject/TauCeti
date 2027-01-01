/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IsSheafFor
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fppf
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.AutomorphismGroup
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.Torsor.IsoSheaf
import TauCeti.Algebra.Algebra.Tower
import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.LocallyStandard

/-!
# The torsor of a polarized chain of modules

Let `D` be a PEL datum over a henselian discrete valuation ring `O` whose order `O_B` has a
uniformizer, and let `𝒢` be the automorphism group scheme over `O` of the standard polarized chain
(`TauCeti.PELDatum.polarizedAutHopfAlgebra`). Its points are the automorphisms of the chain which
preserve the polarization up to a similitude factor, the automorphism of the line. Let `R` be an
`O`-algebra in which `2` is invertible and `J` a topology on the affine site of `R` between the fppf
and the fpqc topology. For a polarized chain of modules `M` over `R`, with values in a line `L`, the
isomorphisms between the extensions of scalars of the standard polarized chain and of `M` form a
`𝒢`-torsor on the site, because `M` is étale-locally isomorphic to the standard polarized chain.
This file constructs the torsor and proves that it determines the polarized chain with its line: the
isomorphisms between two polarized chains are the morphisms between their torsors, compatibly with
composition.

The group `𝒢` is the full automorphism group scheme of the standard polarized chain. That every
`𝒢`-torsor comes from a polarized chain is not proved here.

The hypothesis on `2` is used only for the local isomorphisms with the standard polarized chain. It
cannot be omitted, see `TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.LocallyStandard`.

## Main definitions

* `TauCeti.PELDatum.polarizedAutPointsSheafIso hϖ hJ`: the sheaf of points of `𝒢` on the affine site
  of `R` is the sheaf of automorphisms of the standard polarized chain.
* `TauCeti.PELDatum.PolarizedModuleChain.torsor hϖ hJ hF h2 M`: the torsor of a polarized chain.

## Main results

* `TauCeti.PELDatum.PolarizedModuleChain.isLocallyIso_standard`: a polarized chain is locally
  isomorphic to the standard polarized chain on the affine site.
* `TauCeti.PELDatum.PolarizedModuleChain.torsorHomEquiv`: the morphisms between the torsors of two
  polarized chains are the isomorphisms between the polarized chains. By
  `TauCeti.PELDatum.PolarizedModuleChain.torsorHomEquiv_refl` and
  `TauCeti.PELDatum.PolarizedModuleChain.torsorHomEquiv_trans` this is compatible with composition.
* `TauCeti.PELDatum.PolarizedModuleChain.mk_torsor_eq_mk_torsor_iff`: two polarized chains are
  isomorphic exactly when their torsors have the same class.
* `TauCeti.PELDatum.PolarizedModuleChain.mk_torsor_eq_one_iff`: the torsor of a polarized chain is
  trivial exactly when the polarized chain is isomorphic to the standard one.

## References

* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Theorem 3.16 and Appendix to
  Chapter 3.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Theorem 21.6.4,
  Corollary 21.6.6 and Remark 21.6.7.
-/

public section

noncomputable section

open CategoryTheory TauCeti.CategoryTheory IsLocalRing Opposite TauCeti.IntegralOrder TensorProduct

universe u v

namespace TauCeti.PELDatum

open ELDatum PolarizedModuleChain

attribute [local instance 10] CommAlgCat.baseAlgebra
attribute [local instance] CommAlgCat.baseScalarTower

section Localization

variable {O K B : Type*} {V : Type v} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B]
  [Algebra K B] [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V]
  [Module B V] [IsScalarTower O K V] [IsScalarTower O B V] {D : PELDatum O K B V}
  {R : Type u} [CommRing R] [Algebra O R]

/-- If a polarized chain becomes isomorphic to the standard one over an `A`-algebra `A'`, for some
structure of an `O`-algebra on `A'`, then it does so for the structure given by `R`. -/
private theorem nonempty_iso_standard_obj_of_iso [IsFractionRing O K]
    [∀ Λ : D.Lattice, Module.Projective O Λ.toSubmodule]
    (M : PolarizedModuleChain.{u, max u v, u} D R)
    (A A' : CommAlgCat.{u} R) [Algebra A A'] [IsScalarTower R A A'] {i : Algebra O A'}
    [IsScalarTower O A A']
    (e : ((M.baseChange A).baseChange A').Iso (standard D A')) :
    Nonempty (((isoGroupoid D R).iso (standard D R) M).obj (op (op A'))) := by
  have : IsScalarTower O R A' := .to₁₂₄ O R A A'
  -- `CommAlgCat.baseAlgebra` is, by definition, the restriction of scalars along `O → R`
  obtain rfl : i = CommAlgCat.baseAlgebra O A' := 
    (Algebra.restrictScalars_eq (R := O) (S := R) (A := A')).symm
  exact ⟨(standardBaseChangeIso D R A').trans <| e.symm.trans <| M.baseChangeTowerIso A A'⟩

/-- **Polarized chains of modules are locally standard**: for a topology finer than the fppf
topology, a polarized chain of modules over an `O`-algebra `R` in which `2` is invertible is locally
isomorphic to the standard polarized chain. -/
theorem PolarizedModuleChain.isLocallyIso_standard [IsFractionRing O K] [IsDomain O]
    [IsDiscreteValuationRing O] [HenselianRing O (maximalIdeal O)] {ϖ : D.normalizer}
    (hϖ : IsUniformizer D.order ϖ) {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}
    (hF : CommAlgCat.fppfTopologyAlgebraic R ≤ J) (h2 : IsUnit (2 : R))
    (M : PolarizedModuleChain.{u, max u v, u} D R) :
    (isoGroupoid D R).IsLocallyIso J (standard D R) M := by
  refine (isoGroupoid D R).isLocallyIso_iff.2 fun X ↦ hF _ <|
    CommAlgCat.mem_fppfTopologyAlgebraic_of_forall_primeSpectrum fun p ↦ ?_
  obtain ⟨S, _, _, i, _, _, hp, ⟨e⟩⟩ := (M.baseChange X.unop).exists_etale_iso_standard hϖ
    (map_ofNat (algebraMap R X.unop) 2 ▸ h2.map (algebraMap R X.unop)) p
  -- Regard `S` as an algebra over `R`, and over `O` through `R`.
  let : Algebra R S := Algebra.compHom S (algebraMap R X.unop)
  have : IsScalarTower R X.unop S := .of_algebraMap_eq fun _ ↦ rfl
  exact ⟨.of R S, CommAlgCat.ofHom (IsScalarTower.toAlgHom R X.unop S),
    RingHom.flat_algebraMap_iff.2 inferInstance,
    RingHom.finitePresentation_algebraMap.2 inferInstance, hp,
    ⟨.op (.of R S), nonempty_iso_standard_obj_of_iso M X.unop (.of R S) e⟩, ⟨𝟙 _⟩⟩

end Localization

variable {O V : Type u} {K B : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B]
  [Algebra K B] [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V]
  [Module B V] [IsScalarTower O K V] [IsScalarTower O B V] {D : PELDatum O K B V}
  [IsFractionRing O K] [IsDomain O] [IsDiscreteValuationRing O]
  [HenselianRing O (maximalIdeal O)] {ϖ : D.normalizer} (hϖ : IsUniformizer D.order ϖ)
  {R : Type u} [CommRing R] [Algebra O R] {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}

/-- The points of the automorphism group scheme of the standard polarized chain in an `R`-algebra
`A` are the automorphisms of the extension of scalars along `R → A` of the standard polarized chain
over `R`. They act through `TauCeti.PELDatum.polarizedAutPointsEquiv`. -/
def polarizedAutPointsBaseChangeEquiv (A : CommAlgCat.{u} R) :
    WithConv (D.polarizedAutHopfAlgebra →ₐ[O] A) ≃*
      ((standard D R).baseChange A).Iso ((standard D R).baseChange A) :=
  (polarizedAutPointsEquiv hϖ A).trans (standardBaseChangeIso D R A).symm.autCongr

theorem polarizedAutPointsBaseChangeEquiv_apply (A : CommAlgCat.{u} R)
    (x : WithConv (D.polarizedAutHopfAlgebra →ₐ[O] A)) :
    polarizedAutPointsBaseChangeEquiv hϖ A x =
      (standardBaseChangeIso D R A).symm.autCongr (polarizedAutPointsEquiv hϖ A x) :=
  (rfl)

theorem polarizedAutPointsBaseChangeEquiv_symm_apply (A : CommAlgCat.{u} R)
    (e : ((standard D R).baseChange A).Iso ((standard D R).baseChange A)) :
    (polarizedAutPointsBaseChangeEquiv hϖ A).symm e =
      (polarizedAutPointsEquiv hϖ A).symm ((standardBaseChangeIso D R A).autCongr e) := by
  rw [MulEquiv.symm_apply_eq, polarizedAutPointsBaseChangeEquiv_apply, MulEquiv.apply_symm_apply,
    ← Iso.autCongr_symm, MulEquiv.symm_apply_apply]

/-- A point of the group scheme over an `R`-algebra `A` acts on the line `A ⊗ R ≃ A` by its
similitude factor. -/
theorem polarizedAutPointsBaseChangeEquiv_lineEquiv_one_tmul (A : CommAlgCat.{u} R)
    (x : WithConv (D.polarizedAutHopfAlgebra →ₐ[O] A)) (r : R) :
    (polarizedAutPointsBaseChangeEquiv hϖ A x).lineEquiv (1 ⊗ₜ[R] r) =
      tmul R (M := A) (N := R)
        ((polarizedAutPointsEquiv hϖ A x).lineEquiv (algebraMap R A r)) 1 := by
  rw [polarizedAutPointsBaseChangeEquiv_apply, Iso.autCongr_apply]
  -- the line of the standard polarized chain over `A` is `A` by definition
  exact (congrArg (fun a : A ↦ (AlgebraTensorModule.rid R A A).symm
    ((polarizedAutPointsEquiv hϖ A x).lineEquiv a)) <|
      (AlgebraTensorModule.rid_tmul (R := R) (A := A) (M := A) r 1).trans
        (Algebra.algebraMap_eq_smul_one r).symm).trans (AlgebraTensorModule.rid_symm_apply ..)

/-- The identification of the points of the group scheme with automorphisms is natural in the
`R`-algebra. -/
@[simp]
theorem mapAlgHom_polarizedAutPointsBaseChangeEquiv {A A' : CommAlgCat.{u} R} (f : A →ₐ[R] A')
    (x : WithConv (D.polarizedAutHopfAlgebra →ₐ[O] A)) :
    (polarizedAutPointsBaseChangeEquiv hϖ A x).mapAlgHom f =
      polarizedAutPointsBaseChangeEquiv hϖ A' (AlgHom.mapValue (f.restrictScalars O) x) := by
  refine Iso.ext_baseChange (fun Λ m ↦ ?_) fun (r : R) ↦ ?_
  · suffices h : ((polarizedAutPointsBaseChangeEquiv hϖ A x).mapAlgHom f).toIso =
        (polarizedAutPointsBaseChangeEquiv hϖ A'
          (AlgHom.mapValue (f.restrictScalars O) x)).toIso from
      congrArg (fun e : PeriodicSystem.Iso _ _ ↦ e.equiv Λ _) h
    rw [Iso.toIso_mapAlgHom, polarizedAutPointsBaseChangeEquiv_apply,
      polarizedAutPointsBaseChangeEquiv_apply, Iso.toIso_autCongr, Iso.toIso_autCongr,
      Iso.symm_toIso, Iso.symm_toIso, standardBaseChangeIso_toIso, standardBaseChangeIso_toIso]
    -- The periodic system of `standard D R` is `D.latticeSystem.baseChange R` by definition
    -- (`standard_toModuleChain`, `ModuleChain.standard_toPeriodicSystem`). The types of the
    -- isomorphisms depend on it, so the equations are composed, not rewritten.
    exact (PeriodicSystem.Iso.mapAlgHom_autCongr_baseChangeTowerIso_symm (P := D.latticeSystem)
      (S := R) f _).trans
        (congrArg _ (mapAlgHom_toIso_polarizedAutPointsEquiv hϖ (f.restrictScalars O) x))
  · refine (Iso.lineEquiv_mapAlgHom_one_tmul (M := standard D R) (N := standard D R) f _ r).trans ?_
    -- the lines are tensor products with `R` by definition, so the equations are composed
    refine ((congrArg (f.toLinearMap.rTensor R)
      (polarizedAutPointsBaseChangeEquiv_lineEquiv_one_tmul hϖ A x r)).trans ?_).trans
        (polarizedAutPointsBaseChangeEquiv_lineEquiv_one_tmul hϖ A' _ r).symm
    refine (LinearMap.rTensor_tmul R f.toLinearMap _ _).trans (congrArg (· ⊗ₜ[R] (1 : R)) ?_)
    rw [← f.commutes r]
    exact (polarizedAutPointsEquiv_mapValue_lineEquiv hϖ (f.restrictScalars O) x _).symm

variable (hJ : J ≤ CommAlgCat.fpqcTopology R) (hF : CommAlgCat.fppfTopologyAlgebraic R ≤ J)
  (h2 : IsUnit (2 : R))

/-- The sheaf of points of the automorphism group scheme of the standard polarized chain, on the
affine site of `R`, is the sheaf of automorphisms of the standard polarized chain over `R`. -/
def polarizedAutPointsSheafIso :
    HopfAlgebra.restrictScalarsPointsSheaf (k := O) R D.polarizedAutHopfAlgebra hJ ≅
      PresheafGroupoid.autSheaf (standard D R) (isSheaf_isoGroupoid hJ) :=
  -- the sections of the sheaf of points over `A` are, with their group law, the points in `A` by
  -- definition
  PresheafGroupoid.isoAutSheaf _
    (fun X ↦ (polarizedAutPointsBaseChangeEquiv hϖ X.unop.unop).toEquiv)
    (fun X g g' ↦ (map_mul (polarizedAutPointsBaseChangeEquiv hϖ X.unop.unop) g g').trans
      (Iso.mul_def _ _))
    fun _ Y f x ↦ (congrArg (polarizedAutPointsBaseChangeEquiv hϖ Y.unop.unop)
      (HopfAlgebra.restrictScalarsPointsSheaf_obj_map_apply R _ hJ f x)).trans
        (mapAlgHom_polarizedAutPointsBaseChangeEquiv hϖ f.unop.unop.hom x).symm

@[simp]
theorem polarizedAutPointsSheafIso_hom_hom_app (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (x : (HopfAlgebra.restrictScalarsPointsSheaf (k := O) R
      D.polarizedAutHopfAlgebra hJ).obj.obj X) :
    (polarizedAutPointsSheafIso hϖ hJ).hom.hom.app X x =
      polarizedAutPointsBaseChangeEquiv hϖ X.unop.unop x :=
  PresheafGroupoid.isoAutSheaf_hom_hom_app ..

@[simp]
theorem polarizedAutPointsSheafIso_inv_hom_app (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (e : ((standard D R).baseChange X.unop.unop).Iso ((standard D R).baseChange X.unop.unop)) :
    (polarizedAutPointsSheafIso hϖ hJ).inv.hom.app X e =
      (polarizedAutPointsBaseChangeEquiv hϖ X.unop.unop).symm e :=
  PresheafGroupoid.isoAutSheaf_inv_hom_app ..

namespace PolarizedModuleChain

/-- **The torsor of a polarized chain of modules**: the sheaf of isomorphisms, over `R`-algebras
`A`, from the standard polarized chain to `M`, a torsor under the automorphism group scheme of the
standard polarized chain. A point `g` acts on an isomorphism `e` by `g • e = e ∘ g⁻¹`, and the
restriction maps are the extensions of scalars; `simp` proves both equations. -/
abbrev torsor (M : PolarizedModuleChain.{u, u, u} D R) : Sheaf.Torsor
    (HopfAlgebra.restrictScalarsPointsSheaf (k := O) R D.polarizedAutHopfAlgebra hJ) :=
  PresheafGroupoid.isoTorsor (polarizedAutPointsSheafIso hϖ hJ) (M.isLocallyIso_standard hϖ hF h2)

/-- **A polarized chain of modules is determined by its torsor**: the isomorphisms between two
polarized chains, which are pairs of an isomorphism of chains and an isomorphism of lines, are the
morphisms between their torsors. The isomorphism `e` corresponds to composition with the extensions
of scalars of `e`. -/
def torsorHomEquiv (M M' : PolarizedModuleChain.{u, u, u} D R) :
    M.Iso M' ≃ (M.torsor hϖ hJ hF h2 ⟶ M'.torsor hϖ hJ hF h2) :=
  (isoSectionsEquiv _ _).trans (PresheafGroupoid.isoTorsorHomEquiv _ _ _)

@[simp]
theorem torsorHomEquiv_hom_hom_app {M M' : PolarizedModuleChain.{u, u, u} D R} (e : M.Iso M')
    (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (φ : ((standard D R).baseChange X.unop.unop).Iso (M.baseChange X.unop.unop)) :
    (torsorHomEquiv hϖ hJ hF h2 M M' e).hom.hom.app X φ = φ.trans (e.baseChange X.unop.unop) := by
  simp [torsorHomEquiv]

/-- The isomorphism `e : M ≃ M'` given by a morphism `f` of torsors is determined by
`e ∘ φ = f(φ)` for the sections `φ` of the torsor of `M`. -/
@[simp]
theorem trans_baseChange_torsorHomEquiv_symm {M M' : PolarizedModuleChain.{u, u, u} D R}
    (f : M.torsor hϖ hJ hF h2 ⟶ M'.torsor hϖ hJ hF h2) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (φ : ((standard D R).baseChange X.unop.unop).Iso (M.baseChange X.unop.unop)) :
    φ.trans (((torsorHomEquiv hϖ hJ hF h2 M M').symm f).baseChange X.unop.unop) =
      f.hom.hom.app X φ := by
  rw [← torsorHomEquiv_hom_hom_app hϖ hJ hF h2, Equiv.apply_symm_apply]

@[simp]
theorem torsorHomEquiv_refl (M : PolarizedModuleChain.{u, u, u} D R) :
    torsorHomEquiv hϖ hJ hF h2 M M (.refl _) = 𝟙 _ := by
  ext X φ
  simp

@[simp]
theorem torsorHomEquiv_trans {M M' M'' : PolarizedModuleChain.{u, u, u} D R} (e : M.Iso M')
    (e' : M'.Iso M'') : torsorHomEquiv hϖ hJ hF h2 M M'' (e.trans e') =
      torsorHomEquiv hϖ hJ hF h2 M M' e ≫ torsorHomEquiv hϖ hJ hF h2 M' M'' e' := by
  ext X φ
  simp

/-- Two polarized chains of modules are isomorphic if and only if their torsors have the same
class. -/
theorem mk_torsor_eq_mk_torsor_iff {M M' : PolarizedModuleChain.{u, u, u} D R} :
    Sheaf.NonabelianH1.mk (M.torsor hϖ hJ hF h2) = .mk (M'.torsor hϖ hJ hF h2) ↔
      Nonempty (M.Iso M') := by
  rw [PresheafGroupoid.mk_isoTorsor_eq_mk_isoTorsor_iff, (isoSectionsEquiv _ _).nonempty_congr,
    Set.nonempty_coe_sort]

/-- The torsor of a polarized chain of modules is trivial if and only if the polarized chain is
isomorphic to the standard one. -/
theorem mk_torsor_eq_one_iff {M : PolarizedModuleChain.{u, u, u} D R} :
    Sheaf.NonabelianH1.mk (M.torsor hϖ hJ hF h2) = 1 ↔ Nonempty ((standard D R).Iso M) := by
  rw [PresheafGroupoid.mk_isoTorsor_eq_one_iff, (isoSectionsEquiv _ _).nonempty_congr,
    Set.nonempty_coe_sort]

end PolarizedModuleChain

end TauCeti.PELDatum
