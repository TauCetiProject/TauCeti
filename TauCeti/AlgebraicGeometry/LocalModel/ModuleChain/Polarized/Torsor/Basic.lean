/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.Torsor.IsoSheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic

/-!
# Torsors of isomorphisms between polarized chains of modules

Let `M` be a polarized chain of modules over an `O`-algebra `R`, for a PEL datum, and let `J` be a
topology on the affine site of `R` which is coarser than the fpqc topology. If a polarized chain `N`
is `J`-locally isomorphic to `M`, the sheaf `A ↦ Isom(A ⊗ M, A ⊗ N)` of isomorphisms of polarized
chains, including the isomorphisms of the lines, is a torsor under the sheaf of groups
`A ↦ Aut(A ⊗ M)`, where `g` acts by `g • e = e ∘ g⁻¹`.

The torsor determines `N`: the isomorphisms `N ≃ N'` are the morphisms of torsors. For a morphism
`f` from the torsor of `N` to that of `N'`, the isomorphisms `f(φ) ∘ φ⁻¹ : A ⊗ N ≃ A ⊗ N'`, for the
local isomorphisms `φ`, do not depend on `φ` because `f` is equivariant, so they glue to an
isomorphism `N ≃ N'` which induces `f`.

## Main definitions

* `TauCeti.PELDatum.PolarizedModuleChain.IsLocallyIso J M N`: the polarized chains `M` and `N` are
  locally isomorphic for the topology `J`.
* `TauCeti.PELDatum.PolarizedModuleChain.isoTorsor hJ h`: the torsor of isomorphisms.
* `TauCeti.PELDatum.PolarizedModuleChain.isoTorsorMap hJ h h' e`: the morphism of torsors given by
  an isomorphism `e : N ≃ N'`.

## Main results

* `TauCeti.PELDatum.PolarizedModuleChain.IsLocallyIso.refl`, `.symm`, `.trans`: being locally
  isomorphic is an equivalence relation.
* `TauCeti.PELDatum.PolarizedModuleChain.isoTorsorHomEquiv`: the morphisms between the torsors of
  `N` and `N'` are the isomorphisms `N ≃ N'`.
* `TauCeti.PELDatum.PolarizedModuleChain.mk_isoTorsor_eq_mk_isoTorsor_iff`: the class of the torsor
  determines `N` up to isomorphism.
* `TauCeti.PELDatum.PolarizedModuleChain.mk_isoTorsor_eq_one_iff`: the torsor is trivial exactly
  when `M` and `N` are isomorphic.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Corollary 21.6.6 and
  Remark 21.6.7.
-/

public section

noncomputable section

open CategoryTheory Opposite

universe u w w' w'' x x' x''

namespace TauCeti.PELDatum.PolarizedModuleChain

attribute [local instance 10] CommAlgCat.baseAlgebra
attribute [local instance] CommAlgCat.baseScalarTower

section IsLocallyIso

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : PELDatum O K B V}
  [∀ Λ : D.Lattice, Module.Projective O Λ.toSubmodule]
  {R : Type u} [CommRing R] [Algebra O R]

variable (J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ)

/-- Two polarized chains over `R` are locally isomorphic for a topology `J` on the affine site of
`R` if the `R`-algebras over which they become isomorphic, as polarized chains, cover the site. -/
def IsLocallyIso (M : PolarizedModuleChain.{u, w, x} D R)
    (N : PolarizedModuleChain.{u, w', x'} D R) : Prop :=
  J.CoversTop fun A : {A : (CommAlgCat.{u} R)ᵒᵖ //
    Nonempty ((M.baseChange A.unop).Iso (N.baseChange A.unop))} ↦ A.val

/-- The definition of `IsLocallyIso`. -/
theorem isLocallyIso_iff {M : PolarizedModuleChain.{u, w, x} D R}
    {N : PolarizedModuleChain.{u, w', x'} D R} :
    IsLocallyIso J M N ↔ J.CoversTop fun A : {A : (CommAlgCat.{u} R)ᵒᵖ //
      Nonempty ((M.baseChange A.unop).Iso (N.baseChange A.unop))} ↦ A.val :=
  Iff.rfl

variable {J} {M : PolarizedModuleChain.{u, w, x} D R} {N : PolarizedModuleChain.{u, w', x'} D R}
  {N' : PolarizedModuleChain.{u, w'', x''} D R}

namespace IsLocallyIso

/-- Isomorphic polarized chains are locally isomorphic. -/
theorem of_iso (e : M.Iso N) : IsLocallyIso J M N :=
  (isLocallyIso_iff J).2 fun X ↦ J.superset_covering
    (fun Y _ _ ↦ ⟨⟨Y, ⟨e.baseChange Y.unop⟩⟩, ⟨𝟙 Y⟩⟩) (J.top_mem X)

variable (M) in
/-- Every polarized chain is locally isomorphic to itself. -/
@[refl]
protected theorem refl : IsLocallyIso J M M :=
  of_iso (.refl M)

/-- Being locally isomorphic is symmetric. -/
@[symm]
protected theorem symm (h : IsLocallyIso J M N) : IsLocallyIso J N M := by
  refine (isLocallyIso_iff J).2 fun X ↦ J.superset_covering ?_ ((isLocallyIso_iff J).1 h X)
  rintro _ _ ⟨⟨A, ⟨e⟩⟩, a⟩
  exact ⟨⟨A, ⟨e.symm⟩⟩, a⟩

/-- Being locally isomorphic is transitive. -/
@[trans]
protected theorem trans (h : IsLocallyIso J M N) (h' : IsLocallyIso J N N') :
    IsLocallyIso J M N' := by
  refine (isLocallyIso_iff J).2 fun X ↦ J.superset_covering ?_
    (J.intersection_covering ((isLocallyIso_iff J).1 h X) ((isLocallyIso_iff J).1 h' X))
  -- Over an object `Y` which maps to an object of each covering family, both isomorphisms exist.
  rintro Y _ ⟨⟨⟨_, ⟨e⟩⟩, ⟨a⟩⟩, ⟨⟨_, ⟨e'⟩⟩, ⟨a'⟩⟩⟩
  exact ⟨⟨Y, ⟨(e.mapAlgHom a.unop.hom).trans (e'.mapAlgHom a'.unop.hom)⟩⟩, ⟨𝟙 Y⟩⟩

/-- Polarized chains which are locally isomorphic for a topology are so for every finer one. -/
theorem mono {J' : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ} (hJJ' : J ≤ J')
    (h : IsLocallyIso J M N) : IsLocallyIso J' M N :=
  (isLocallyIso_iff J').2 fun X ↦ hJJ' X ((isLocallyIso_iff J).1 h X)

end IsLocallyIso

end IsLocallyIso

variable {O K B : Type*} {V : Type u} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B]
  [Algebra K B] [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V]
  [Module B V] [IsScalarTower O K V] [IsScalarTower O B V] {D : PELDatum O K B V}
  [∀ Λ : D.Lattice, Module.Projective O Λ.toSubmodule]
  {R : Type u} [CommRing R] [Algebra O R]

variable {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}
  {M N N' N'' : PolarizedModuleChain.{u, u, u} D R}

variable (hJ : J ≤ CommAlgCat.fpqcTopology R)

/-- An automorphism `g` of `A ⊗ M` acts on an isomorphism `e : A ⊗ M ≃ A ⊗ N` by
`g • e = e ∘ g⁻¹`. -/
instance (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    SMul ((autSheaf M hJ).obj.obj X) ((isoSheaf M N hJ).obj.obj X) where
  smul g e := Iso.trans (Iso.symm g) e

/-- The action of automorphisms of `A ⊗ M` on isomorphisms `A ⊗ M ≃ A ⊗ N`. -/
@[simp]
theorem isoSheaf_smul_def (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (g : (autSheaf M hJ).obj.obj X)
    (e : (isoSheaf M N hJ).obj.obj X) : g • e = Iso.trans (Iso.symm g) e :=
  (rfl)

instance (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    MulAction ((autSheaf M hJ).obj.obj X) ((isoSheaf M N hJ).obj.obj X) where
  one_smul e := by
    rw [isoSheaf_smul_def, Iso.one_def]
    simp
  mul_smul g g' e := by
    rw [isoSheaf_smul_def, Iso.mul_def]
    simp

/-- **The torsor of isomorphisms** between `M` and a polarized chain `N` which is locally isomorphic
to `M`: the sheaf `A ↦ Isom(A ⊗ M, A ⊗ N)`, on which the automorphisms `g` of `A ⊗ M` act by
`g • e = e ∘ g⁻¹`. The body is exposed, and implicitly reducible, because its sheaf is, by
definition, `isoSheaf M N hJ`. -/
@[expose, implicit_reducible]
def isoTorsor (h : IsLocallyIso J M N) : Sheaf.Torsor (autSheaf M hJ) where
  sheaf := isoSheaf M N hJ
  map_smul _ _ f g e := by simp
  coversTop := (isLocallyIso_iff J).mp h
  bijective X := Function.bijective_iff_has_inverse.2
    ⟨fun x ↦ (Iso.trans x.2 (Iso.symm x.1), x.2),
      fun x ↦ by simp, fun x ↦ by simp⟩

@[simp]
theorem isoTorsor_sheaf (h : IsLocallyIso J M N) : (isoTorsor hJ h).sheaf = isoSheaf M N hJ :=
  (rfl)

/-- The restriction maps of the torsor of isomorphisms are the extensions of scalars. -/
@[simp]
theorem isoTorsor_sheaf_obj_map_apply (h : IsLocallyIso J M N) {X Y : (CommAlgCat.{u} R)ᵒᵖᵒᵖ}
    (f : X ⟶ Y) (e : (M.baseChange X.unop.unop).Iso (N.baseChange X.unop.unop)) :
    (isoTorsor hJ h).sheaf.obj.map f e = e.mapAlgHom f.unop.unop.hom :=
  -- the presheaf underlying the torsor is `isoPresheaf M N` by definition (`isoTorsor_sheaf`)
  isoPresheaf_map_apply M N f e

/-- An automorphism `g` of `A ⊗ M` acts on a section `e : A ⊗ M ≃ A ⊗ N` of the torsor of
isomorphisms by `g • e = e ∘ g⁻¹`. -/
@[simp]
theorem isoTorsor_smul (h : IsLocallyIso J M N) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (g : (autSheaf M hJ).obj.obj X) (e : (isoTorsor hJ h).sheaf.obj.obj X) :
    g • e = Iso.trans (Iso.symm g) e :=
  -- the action on the torsor is the one on `isoSheaf M N hJ` by definition of `isoTorsor`
  isoSheaf_smul_def hJ X g e

/-- An isomorphism `e : N ≃ N'` gives the morphism `φ ↦ e ∘ φ` from the torsor of isomorphisms
between `M` and `N` to that between `M` and `N'`. -/
def isoTorsorMap (h : IsLocallyIso J M N) (h' : IsLocallyIso J M N') (e : N.Iso N') :
    isoTorsor hJ h ⟶ isoTorsor hJ h' where
  hom := ⟨{
    app X := ↾fun φ : Iso _ _ ↦ φ.trans (e.baseChange X.unop.unop)
    naturality X _ f := ConcreteCategory.hom_ext _ _ fun φ ↦ by
      simp only [types_comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
        isoTorsor_sheaf_obj_map_apply, Iso.mapAlgHom_trans, Iso.mapAlgHom_baseChange] }⟩
  map_smul X g φ := by simp

@[simp]
theorem isoTorsorMap_hom_hom_app (h : IsLocallyIso J M N) (h' : IsLocallyIso J M N')
    (e : N.Iso N') (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (φ : (M.baseChange X.unop.unop).Iso (N.baseChange X.unop.unop)) :
    (isoTorsorMap hJ h h' e).hom.hom.app X φ = φ.trans (e.baseChange X.unop.unop) :=
  (rfl)

/-- Every morphism between torsors of isomorphisms is composition with a unique isomorphism of
polarized chains. -/
theorem isoTorsorMap_bijective (h : IsLocallyIso J M N) (h' : IsLocallyIso J M N') :
    Function.Bijective (isoTorsorMap hJ h h') := by
  refine ⟨fun e e' hee ↦ (isoPresheafSectionsEquiv N N').injective ?_, fun f ↦ ?_⟩
  · refine ((isLocallyIso_iff J).mp h).sections_ext (isoSheaf N N' hJ) fun ⟨A, ⟨φ⟩⟩ ↦ ?_
    have hφ := congrArg (fun f ↦ Iso.trans φ.symm (f.hom.hom.app (op A) φ)) hee
    simpa using hφ
  · -- The family `φ ↦ φ⁻¹ ≫ f φ` is invariant, so it descends to a global isomorphism.
    let k : (isoTorsor hJ h).sheaf ⟶ isoSheaf N N' hJ := ⟨{
      app X := ↾fun φ : Iso _ _ ↦ (Iso.symm φ).trans (f.hom.hom.app X φ)
      naturality X Y a := ConcreteCategory.hom_ext _ _ fun φ ↦ by
        have hf := ConcreteCategory.congr_hom (f.hom.hom.naturality a) φ
        simp only [types_comp_apply, isoTorsor_sheaf_obj_map_apply] at hf
        simp only [types_comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
          isoTorsor_sheaf_obj_map_apply, isoSheaf_obj_map_apply, Iso.mapAlgHom_trans,
          Iso.mapAlgHom_symm, hf] }⟩
    obtain ⟨s, hs⟩ := (isoTorsor hJ h).exists_sections_eq_of_smul_invariant k
      fun X g φ ↦ by
        have hf := f.map_smul X g φ
        simp only [isoTorsor_smul] at hf
        simp [k, hf]
    refine ⟨(isoPresheafSectionsEquiv N N').symm s, ?_⟩
    ext X φ
    simp [← hs X φ, k]

@[simp]
theorem isoTorsorMap_refl (h : IsLocallyIso J M N) : isoTorsorMap hJ h h (.refl N) = 𝟙 _ := by
  ext X φ
  simp

theorem isoTorsorMap_trans (h : IsLocallyIso J M N) (h' : IsLocallyIso J M N')
    (h'' : IsLocallyIso J M N'') (e : N.Iso N') (e' : N'.Iso N'') :
    isoTorsorMap hJ h h'' (e.trans e') = isoTorsorMap hJ h h' e ≫ isoTorsorMap hJ h' h'' e' := by
  ext X φ
  simp

/-- **The torsor of isomorphisms determines the polarized chain**: the isomorphisms `N ≃ N'` are the
morphisms from the torsor of `N` to the torsor of `N'`. -/
def isoTorsorHomEquiv (h : IsLocallyIso J M N) (h' : IsLocallyIso J M N') :
    N.Iso N' ≃ (isoTorsor hJ h ⟶ isoTorsor hJ h') :=
  .ofBijective _ (isoTorsorMap_bijective hJ h h')

@[simp]
theorem isoTorsorHomEquiv_apply (h : IsLocallyIso J M N) (h' : IsLocallyIso J M N')
    (e : N.Iso N') : isoTorsorHomEquiv hJ h h' e = isoTorsorMap hJ h h' e :=
  (rfl)

/-- The isomorphism `N ≃ N'` given by a morphism `f` of torsors is determined by `e ∘ φ = f(φ)` for
the sections `φ` of the torsor of `N`. -/
@[simp]
theorem trans_baseChange_isoTorsorHomEquiv_symm (h : IsLocallyIso J M N)
    (h' : IsLocallyIso J M N') (f : isoTorsor hJ h ⟶ isoTorsor hJ h')
    (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (φ : (M.baseChange X.unop.unop).Iso (N.baseChange X.unop.unop)) :
    φ.trans (((isoTorsorHomEquiv hJ h h').symm f).baseChange X.unop.unop) =
      f.hom.hom.app X φ := by
  rw [← isoTorsorMap_hom_hom_app hJ h h', ← isoTorsorHomEquiv_apply, Equiv.apply_symm_apply]

/-- Two polarized chains which are locally isomorphic to `M` are isomorphic if and only if their
torsors of isomorphisms have the same class. -/
theorem mk_isoTorsor_eq_mk_isoTorsor_iff (h : IsLocallyIso J M N) (h' : IsLocallyIso J M N') :
    Sheaf.NonabelianH1.mk (isoTorsor hJ h) = .mk (isoTorsor hJ h') ↔ Nonempty (N.Iso N') :=
  Sheaf.NonabelianH1.mk_eq_mk_iff.trans
    ⟨fun ⟨i⟩ ↦ ⟨(isoTorsorHomEquiv hJ h h').symm i.hom⟩,
      fun ⟨e⟩ ↦ ⟨asIso (isoTorsorHomEquiv hJ h h' e)⟩⟩

/-- The torsor of isomorphisms between `M` and `N` is trivial if and only if `M` and `N` are
isomorphic. -/
theorem mk_isoTorsor_eq_one_iff (h : IsLocallyIso J M N) :
    Sheaf.NonabelianH1.mk (isoTorsor hJ h) = 1 ↔ Nonempty (M.Iso N) :=
  -- the sections of the torsor are those of `isoPresheaf M N` (`isoTorsor_sheaf`)
  (Sheaf.NonabelianH1.mk_eq_one_iff _).trans <|
    Set.nonempty_coe_sort.symm.trans (isoPresheafSectionsEquiv M N).nonempty_congr.symm

end TauCeti.PELDatum.PolarizedModuleChain
