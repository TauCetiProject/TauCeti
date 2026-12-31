/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Torsor.IsoSheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic

/-!
# Torsors of isomorphisms between periodic systems of modules

Let `P` be a periodic system of modules over an `O`-algebra `R`, for an EL datum `(B, V, O_B, 𝓛)`,
and let `J` be a topology on the affine site of `R` which is coarser than the fpqc topology. If a
periodic system `Q` is `J`-locally isomorphic to `P`, the sheaf `A ↦ Isom(A ⊗ P, A ⊗ Q)` is a torsor
under the sheaf of groups `A ↦ Aut(A ⊗ P)`, where `g` acts by `g • e = e ∘ g⁻¹`.

The torsor determines `Q`: the isomorphisms `Q ≃ Q'` are the morphisms of torsors. For a morphism
`f` from the torsor of `Q` to that of `Q'`, the isomorphisms `f(φ) ∘ φ⁻¹ : A ⊗ Q ≃ A ⊗ Q'`, for the
local isomorphisms `φ`, do not depend on `φ` because `f` is equivariant, so they glue to an
isomorphism `Q ≃ Q'` which induces `f`.

## Main definitions

* `TauCeti.ELDatum.PeriodicSystem.IsLocallyIso J P Q`: the systems `P` and `Q` are locally
  isomorphic for the topology `J`.
* `TauCeti.ELDatum.PeriodicSystem.isoTorsor hJ h`: the torsor of isomorphisms.
* `TauCeti.ELDatum.PeriodicSystem.isoTorsorMap hJ h h' e`: the morphism of torsors given by an
  isomorphism `e : Q ≃ Q'`.

## Main results

* `TauCeti.ELDatum.PeriodicSystem.IsLocallyIso.refl`, `.symm`, `.trans`: being locally isomorphic is
  an equivalence relation.
* `TauCeti.ELDatum.PeriodicSystem.isoTorsorHomEquiv`: the morphisms between the torsors of `Q` and
  `Q'` are the isomorphisms `Q ≃ Q'`.
* `TauCeti.ELDatum.PeriodicSystem.mk_isoTorsor_eq_mk_isoTorsor_iff`: the class of the torsor
  determines `Q` up to isomorphism.
* `TauCeti.ELDatum.PeriodicSystem.mk_isoTorsor_eq_one_iff`: the torsor is trivial exactly when `P`
  and `Q` are isomorphic.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Corollary 21.6.6.
-/

public section

noncomputable section

open CategoryTheory Opposite

universe u w w' w''

namespace TauCeti.ELDatum.PeriodicSystem

attribute [local instance 10] CommAlgCat.baseAlgebra
attribute [local instance] CommAlgCat.baseScalarTower

section IsLocallyIso

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}
  {R : Type u} [CommRing R] [Algebra O R]

variable (J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ)

/-- Two periodic systems over `R` are locally isomorphic for a topology `J` on the affine site of
`R` if the `R`-algebras over which they become isomorphic cover the site. -/
def IsLocallyIso (P : PeriodicSystem.{u, w} D R) (Q : PeriodicSystem.{u, w'} D R) : Prop :=
  J.CoversTop fun A : {A : (CommAlgCat.{u} R)ᵒᵖ //
    Nonempty ((P.baseChange A.unop).Iso (Q.baseChange A.unop))} ↦ A.val

/-- The definition of `IsLocallyIso`. -/
theorem isLocallyIso_iff {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R} :
    IsLocallyIso J P Q ↔ J.CoversTop fun A : {A : (CommAlgCat.{u} R)ᵒᵖ //
      Nonempty ((P.baseChange A.unop).Iso (Q.baseChange A.unop))} ↦ A.val :=
  Iff.rfl

variable {J} {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
  {Q' : PeriodicSystem.{u, w''} D R}

namespace IsLocallyIso

/-- Isomorphic periodic systems are locally isomorphic. -/
theorem of_iso (e : P.Iso Q) : IsLocallyIso J P Q :=
  (isLocallyIso_iff J).2 fun X ↦ J.superset_covering
    (fun Y _ _ ↦ ⟨⟨Y, ⟨e.baseChange Y.unop⟩⟩, ⟨𝟙 Y⟩⟩) (J.top_mem X)

variable (P) in
/-- Every periodic system is locally isomorphic to itself. -/
@[refl]
protected theorem refl : IsLocallyIso J P P :=
  of_iso (.refl P)

/-- Being locally isomorphic is symmetric. -/
@[symm]
protected theorem symm (h : IsLocallyIso J P Q) : IsLocallyIso J Q P := by
  refine (isLocallyIso_iff J).2 fun X ↦ J.superset_covering ?_ ((isLocallyIso_iff J).1 h X)
  rintro _ _ ⟨⟨A, ⟨e⟩⟩, a⟩
  exact ⟨⟨A, ⟨e.symm⟩⟩, a⟩

/-- Being locally isomorphic is transitive. -/
@[trans]
protected theorem trans (h : IsLocallyIso J P Q) (h' : IsLocallyIso J Q Q') :
    IsLocallyIso J P Q' := by
  refine (isLocallyIso_iff J).2 fun X ↦ J.superset_covering ?_
    (J.intersection_covering ((isLocallyIso_iff J).1 h X) ((isLocallyIso_iff J).1 h' X))
  -- Over an object `Y` which maps to an object of each covering family, both isomorphisms exist.
  rintro Y _ ⟨⟨⟨_, ⟨e⟩⟩, ⟨a⟩⟩, ⟨⟨_, ⟨e'⟩⟩, ⟨a'⟩⟩⟩
  exact ⟨⟨Y, ⟨(e.mapAlgHom a.unop.hom).trans (e'.mapAlgHom a'.unop.hom)⟩⟩, ⟨𝟙 Y⟩⟩

/-- Periodic systems which are locally isomorphic for a topology are so for every finer one. -/
theorem mono {J' : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ} (hJJ' : J ≤ J')
    (h : IsLocallyIso J P Q) : IsLocallyIso J' P Q :=
  (isLocallyIso_iff J').2 fun X ↦ hJJ' X ((isLocallyIso_iff J).1 h X)

end IsLocallyIso

end IsLocallyIso

variable {O K B : Type*} {V : Type u} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}
  {R : Type u} [CommRing R] [Algebra O R]

variable {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ} {P Q Q' Q'' : PeriodicSystem.{u, u} D R}

variable (hJ : J ≤ CommAlgCat.fpqcTopology R)

/-- An automorphism `g` of `A ⊗ P` acts on an isomorphism `e : A ⊗ P ≃ A ⊗ Q` by
`g • e = e ∘ g⁻¹`. -/
instance (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    SMul ((autSheaf P hJ).obj.obj X) ((isoSheaf P Q hJ).obj.obj X) where
  smul g e := Iso.trans (Iso.symm g) e

/-- The action of automorphisms of `A ⊗ P` on isomorphisms `A ⊗ P ≃ A ⊗ Q`. -/
@[simp]
theorem isoSheaf_smul_def (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (g : (autSheaf P hJ).obj.obj X)
    (e : (isoSheaf P Q hJ).obj.obj X) : g • e = Iso.trans (Iso.symm g) e :=
  (rfl)

instance (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    MulAction ((autSheaf P hJ).obj.obj X) ((isoSheaf P Q hJ).obj.obj X) where
  one_smul e := by
    rw [isoSheaf_smul_def, Iso.one_def]
    simp
  mul_smul g g' e := by
    rw [isoSheaf_smul_def, Iso.mul_def]
    simp

/-- **The torsor of isomorphisms** between `P` and a periodic system `Q` which is locally isomorphic
to `P`: the sheaf `A ↦ Isom(A ⊗ P, A ⊗ Q)`, on which the automorphisms `g` of `A ⊗ P` act by
`g • e = e ∘ g⁻¹`. The body is exposed, and implicitly reducible, because its sheaf is, by
definition, `isoSheaf P Q hJ`. -/
@[expose, implicit_reducible]
def isoTorsor (h : IsLocallyIso J P Q) : Sheaf.Torsor (autSheaf P hJ) where
  sheaf := isoSheaf P Q hJ
  map_smul _ _ f g e := by simp
  coversTop := (isLocallyIso_iff J).mp h
  bijective X := Function.bijective_iff_has_inverse.2
    ⟨fun x ↦ (Iso.trans x.2 (Iso.symm x.1), x.2),
      fun x ↦ by simp, fun x ↦ by simp⟩

@[simp]
theorem isoTorsor_sheaf (h : IsLocallyIso J P Q) : (isoTorsor hJ h).sheaf = isoSheaf P Q hJ :=
  (rfl)

/-- The restriction maps of the torsor of isomorphisms are the extensions of scalars. -/
@[simp]
theorem isoTorsor_sheaf_obj_map_apply (h : IsLocallyIso J P Q) {X Y : (CommAlgCat.{u} R)ᵒᵖᵒᵖ}
    (f : X ⟶ Y) (e : (P.baseChange X.unop.unop).Iso (Q.baseChange X.unop.unop)) :
    (isoTorsor hJ h).sheaf.obj.map f e = e.mapAlgHom f.unop.unop.hom :=
  -- the presheaf underlying the torsor is `isoPresheaf P Q` by definition (`isoTorsor_sheaf`)
  isoPresheaf_map_apply P Q f e

/-- An automorphism `g` of `A ⊗ P` acts on a section `e : A ⊗ P ≃ A ⊗ Q` of the torsor of
isomorphisms by `g • e = e ∘ g⁻¹`. -/
@[simp]
theorem isoTorsor_smul (h : IsLocallyIso J P Q) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (g : (autSheaf P hJ).obj.obj X) (e : (isoTorsor hJ h).sheaf.obj.obj X) :
    g • e = Iso.trans (Iso.symm g) e :=
  -- the action on the torsor is the one on `isoSheaf P Q hJ` by definition of `isoTorsor`
  isoSheaf_smul_def hJ X g e

/-- An isomorphism `e : Q ≃ Q'` gives the morphism `φ ↦ e ∘ φ` from the torsor of isomorphisms
between `P` and `Q` to that between `P` and `Q'`. -/
def isoTorsorMap (h : IsLocallyIso J P Q) (h' : IsLocallyIso J P Q') (e : Q.Iso Q') :
    isoTorsor hJ h ⟶ isoTorsor hJ h' where
  hom := ⟨{
    app X := ↾fun φ : Iso _ _ ↦ φ.trans (e.baseChange X.unop.unop)
    naturality X _ f := ConcreteCategory.hom_ext _ _ fun φ ↦ by
      simp only [types_comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
        isoTorsor_sheaf_obj_map_apply, Iso.mapAlgHom_trans, Iso.mapAlgHom_baseChange] }⟩
  map_smul X g φ := by simp

@[simp]
theorem isoTorsorMap_hom_hom_app (h : IsLocallyIso J P Q) (h' : IsLocallyIso J P Q')
    (e : Q.Iso Q') (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (φ : (P.baseChange X.unop.unop).Iso (Q.baseChange X.unop.unop)) :
    (isoTorsorMap hJ h h' e).hom.hom.app X φ = φ.trans (e.baseChange X.unop.unop) :=
  (rfl)

/-- Every morphism between torsors of isomorphisms is composition with a unique isomorphism of
periodic systems. -/
theorem isoTorsorMap_bijective (h : IsLocallyIso J P Q) (h' : IsLocallyIso J P Q') :
    Function.Bijective (isoTorsorMap hJ h h') := by
  refine ⟨fun e e' hee ↦ (isoPresheafSectionsEquiv Q Q').injective ?_, fun f ↦ ?_⟩
  · refine ((isLocallyIso_iff J).mp h).sections_ext (isoSheaf Q Q' hJ) fun ⟨A, ⟨φ⟩⟩ ↦ ?_
    have hφ := congrArg (fun f ↦ Iso.trans φ.symm (f.hom.hom.app (op A) φ)) hee
    simpa using hφ
  · -- The family `φ ↦ φ⁻¹ ≫ f φ` is invariant, so it descends to a global isomorphism.
    let k : (isoTorsor hJ h).sheaf ⟶ isoSheaf Q Q' hJ := ⟨{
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
    refine ⟨(isoPresheafSectionsEquiv Q Q').symm s, ?_⟩
    ext X φ
    simp [← hs X φ, k]

@[simp]
theorem isoTorsorMap_refl (h : IsLocallyIso J P Q) : isoTorsorMap hJ h h (.refl Q) = 𝟙 _ := by
  ext X φ
  simp

theorem isoTorsorMap_trans (h : IsLocallyIso J P Q) (h' : IsLocallyIso J P Q')
    (h'' : IsLocallyIso J P Q'') (e : Q.Iso Q') (e' : Q'.Iso Q'') :
    isoTorsorMap hJ h h'' (e.trans e') = isoTorsorMap hJ h h' e ≫ isoTorsorMap hJ h' h'' e' := by
  ext X φ
  simp

/-- **The torsor of isomorphisms determines the periodic system**: the isomorphisms `Q ≃ Q'` are the
morphisms from the torsor of `Q` to the torsor of `Q'`. -/
def isoTorsorHomEquiv (h : IsLocallyIso J P Q) (h' : IsLocallyIso J P Q') :
    Q.Iso Q' ≃ (isoTorsor hJ h ⟶ isoTorsor hJ h') :=
  .ofBijective _ (isoTorsorMap_bijective hJ h h')

@[simp]
theorem isoTorsorHomEquiv_apply (h : IsLocallyIso J P Q) (h' : IsLocallyIso J P Q')
    (e : Q.Iso Q') : isoTorsorHomEquiv hJ h h' e = isoTorsorMap hJ h h' e :=
  (rfl)

/-- The isomorphism `Q ≃ Q'` given by a morphism `f` of torsors is determined by `e ∘ φ = f(φ)` for
the sections `φ` of the torsor of `Q`. -/
@[simp]
theorem trans_baseChange_isoTorsorHomEquiv_symm (h : IsLocallyIso J P Q) (h' : IsLocallyIso J P Q')
    (f : isoTorsor hJ h ⟶ isoTorsor hJ h') (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (φ : (P.baseChange X.unop.unop).Iso (Q.baseChange X.unop.unop)) :
    φ.trans (((isoTorsorHomEquiv hJ h h').symm f).baseChange X.unop.unop) =
      f.hom.hom.app X φ := by
  rw [← isoTorsorMap_hom_hom_app hJ h h', ← isoTorsorHomEquiv_apply, Equiv.apply_symm_apply]

/-- Two periodic systems which are locally isomorphic to `P` are isomorphic if and only if their
torsors of isomorphisms have the same class. -/
theorem mk_isoTorsor_eq_mk_isoTorsor_iff (h : IsLocallyIso J P Q) (h' : IsLocallyIso J P Q') :
    Sheaf.NonabelianH1.mk (isoTorsor hJ h) = .mk (isoTorsor hJ h') ↔ Nonempty (Q.Iso Q') :=
  Sheaf.NonabelianH1.mk_eq_mk_iff.trans
    ⟨fun ⟨i⟩ ↦ ⟨(isoTorsorHomEquiv hJ h h').symm i.hom⟩,
      fun ⟨e⟩ ↦ ⟨asIso (isoTorsorHomEquiv hJ h h' e)⟩⟩

/-- The torsor of isomorphisms between `P` and `Q` is trivial if and only if `P` and `Q` are
isomorphic. -/
theorem mk_isoTorsor_eq_one_iff (h : IsLocallyIso J P Q) :
    Sheaf.NonabelianH1.mk (isoTorsor hJ h) = 1 ↔ Nonempty (P.Iso Q) :=
  -- the sections of the torsor are those of `isoPresheaf P Q` (`isoTorsor_sheaf`)
  (Sheaf.NonabelianH1.mk_eq_one_iff _).trans <|
    Set.nonempty_coe_sort.symm.trans (isoPresheafSectionsEquiv P Q).nonempty_congr.symm

end TauCeti.ELDatum.PeriodicSystem
