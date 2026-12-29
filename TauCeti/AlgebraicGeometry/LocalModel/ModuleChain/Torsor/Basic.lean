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

universe u

namespace TauCeti.ELDatum.PeriodicSystem

variable {O K B : Type*} {V : Type u} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}
  {R : Type u} [CommRing R] [Algebra O R]

attribute [local instance 10] algebraTestRing
attribute [local instance] isScalarTower_testRing

variable (J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ)

/-- Two periodic systems over `R` are locally isomorphic for a topology `J` on the affine site of
`R` if the `R`-algebras over which they become isomorphic cover the site. -/
def IsLocallyIso (P Q : PeriodicSystem.{u, u} D R) : Prop :=
  J.CoversTop fun A : {A : (CommAlgCat.{u} R)ᵒᵖ //
    Nonempty ((P.baseChange A.unop).Iso (Q.baseChange A.unop))} ↦ A.val

/-- The definition of `IsLocallyIso`. -/
theorem isLocallyIso_iff {P Q : PeriodicSystem.{u, u} D R} : IsLocallyIso J P Q ↔
    J.CoversTop fun A : {A : (CommAlgCat.{u} R)ᵒᵖ //
      Nonempty ((P.baseChange A.unop).Iso (Q.baseChange A.unop))} ↦ A.val :=
  Iff.rfl

variable {J} {P Q Q' Q'' : PeriodicSystem.{u, u} D R}
  (hJ : J ≤ CommAlgCat.fpqcTopology R)

/-- An automorphism `g` of `A ⊗ P` acts on an isomorphism `e : A ⊗ P ≃ A ⊗ Q` by
`g • e = e ∘ g⁻¹`. -/
instance (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    MulAction ((autSheaf P hJ).obj.obj X) ((isoSheaf P Q hJ).obj.obj X) where
  smul g e := Iso.trans (Iso.symm g) e
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The action of automorphisms of `A ⊗ P` on isomorphisms `A ⊗ P ≃ A ⊗ Q`. -/
theorem isoSheaf_smul_def (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (g : (P.baseChange X.unop.unop).Iso (P.baseChange X.unop.unop))
    (e : (P.baseChange X.unop.unop).Iso (Q.baseChange X.unop.unop)) :
    (show (autSheaf P hJ).obj.obj X from g) • (show (isoSheaf P Q hJ).obj.obj X from e) =
      g.symm.trans e :=
  (rfl)

/-- **The torsor of isomorphisms** between `P` and a periodic system `Q` which is locally isomorphic
to `P`: the sheaf `A ↦ Isom(A ⊗ P, A ⊗ Q)`, on which the automorphisms `g` of `A ⊗ P` act by
`g • e = e ∘ g⁻¹`. The body is exposed because its sheaf is, by definition, `isoSheaf P Q hJ`. -/
@[expose]
def isoTorsor (h : IsLocallyIso J P Q) : Sheaf.Torsor (autSheaf P hJ) where
  sheaf := isoSheaf P Q hJ
  -- the action is `g • e = g.symm.trans e` by definition (`isoSheaf_smul_def`), here and below
  map_smul _ _ f g e := (isoPresheaf_map_apply P Q f (Iso.trans (Iso.symm g) e)).trans <|
    (Iso.mapAlgHom_trans f.unop.unop.hom (Iso.symm g) e).trans <| congrArg₂ Iso.trans
      ((Iso.mapAlgHom_symm f.unop.unop.hom g).trans
        (congrArg Iso.symm (autPresheaf_map_apply P f g).symm))
      (isoPresheaf_map_apply P Q f e).symm
  coversTop := (isLocallyIso_iff J).mp h
  bijective X := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun x ↦ (Iso.trans x.2 (Iso.symm x.1), x.2),
      fun ⟨(g : Iso _ _), (e : Iso _ _)⟩ ↦ Prod.ext ?_ rfl,
      fun ⟨(e' : Iso _ _), (e : Iso _ _)⟩ ↦ Prod.ext ?_ rfl⟩
    · change e.trans (g.symm.trans e).symm = g
      rw [Iso.symm_trans, ← Iso.trans_assoc, Iso.self_trans_symm, Iso.refl_trans, Iso.symm_symm]
    · change (e.trans e'.symm).symm.trans e = e'
      rw [Iso.symm_trans, Iso.trans_assoc, Iso.symm_trans_self, Iso.trans_refl, Iso.symm_symm]

@[simp]
theorem isoTorsor_sheaf (h : IsLocallyIso J P Q) : (isoTorsor hJ h).sheaf = isoSheaf P Q hJ :=
  (rfl)

/-- An automorphism `g` of `A ⊗ P` acts on a section `e : A ⊗ P ≃ A ⊗ Q` of the torsor of
isomorphisms by `g • e = e ∘ g⁻¹`. -/
theorem isoTorsor_smul (h : IsLocallyIso J P Q) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (g : (P.baseChange X.unop.unop).Iso (P.baseChange X.unop.unop))
    (e : (P.baseChange X.unop.unop).Iso (Q.baseChange X.unop.unop)) :
    (show (autSheaf P hJ).obj.obj X from g) • (show (isoTorsor hJ h).sheaf.obj.obj X from e) =
      g.symm.trans e :=
  isoSheaf_smul_def hJ X g e

/-- An isomorphism `e : Q ≃ Q'` gives the morphism `φ ↦ e ∘ φ` from the torsor of isomorphisms
between `P` and `Q` to that between `P` and `Q'`. -/
def isoTorsorMap (h : IsLocallyIso J P Q) (h' : IsLocallyIso J P Q') (e : Q.Iso Q') :
    isoTorsor hJ h ⟶ isoTorsor hJ h' where
  hom := ⟨{
    app X := ↾fun φ : Iso _ _ ↦ φ.trans (e.baseChange X.unop.unop)
    naturality X _ f := ConcreteCategory.hom_ext _ _ fun φ ↦
      (congrArg (Iso.trans · _) (isoPresheaf_map_apply P Q f φ)).trans <|
        ((isoPresheaf_map_apply P Q' f (φ.trans (e.baseChange X.unop.unop))).trans <|
          (Iso.mapAlgHom_trans f.unop.unop.hom φ (e.baseChange X.unop.unop)).trans
            (congrArg (Iso.trans _) (e.mapAlgHom_baseChange f.unop.unop.hom))).symm }⟩
  map_smul _ _ _ := rfl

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
    have hφ : φ.trans (e.baseChange A.unop) = φ.trans (e'.baseChange A.unop) :=
      congrArg (fun f ↦ f.hom.hom.app (op A) φ) hee
    refine (isoPresheafSectionsEquiv_apply_val Q Q' e _).trans <| Eq.trans ?_
      (isoPresheafSectionsEquiv_apply_val Q Q' e' _).symm
    exact (φ.symm_trans_self_assoc _).symm.trans <|
      (congrArg (Iso.trans φ.symm) hφ).trans (φ.symm_trans_self_assoc _)
  · -- The family `φ ↦ φ⁻¹ ≫ f φ` is invariant, so it descends to a global isomorphism.
    let k : (isoTorsor hJ h).sheaf ⟶ isoSheaf Q Q' hJ := ⟨{
      app X := ↾fun φ : Iso _ _ ↦ (Iso.symm φ).trans (f.hom.hom.app X φ)
      naturality X Y a := ConcreteCategory.hom_ext _ _ fun φ ↦ by
        have hf : f.hom.hom.app Y (Iso.mapAlgHom a.unop.unop.hom φ) =
            Iso.mapAlgHom a.unop.unop.hom (f.hom.hom.app X φ) :=
          (congrArg (f.hom.hom.app Y) (isoPresheaf_map_apply P Q a φ)).symm.trans <|
            (ConcreteCategory.congr_hom (f.hom.hom.naturality a) φ).trans
              (isoPresheaf_map_apply P Q' a _)
        refine (congrArg (fun ψ : Iso _ _ ↦ (Iso.symm ψ).trans (f.hom.hom.app Y ψ))
          (isoPresheaf_map_apply P Q a φ)).trans <| Eq.trans ?_ <|
            ((isoPresheaf_map_apply Q Q' a _).trans
              (Iso.mapAlgHom_trans a.unop.unop.hom (Iso.symm φ) _)).symm
        exact congrArg₂ Iso.trans (Iso.mapAlgHom_symm a.unop.unop.hom φ).symm hf }⟩
    obtain ⟨s, hs⟩ := (isoTorsor hJ h).exists_sections_eq_of_smul_invariant k
      fun X (g : Iso _ _) (φ : Iso _ _) ↦ by
        refine (congrArg (Iso.trans _) (f.map_smul X g φ)).trans ?_
        exact (φ.symm.trans_assoc g _).trans (congrArg _ (g.self_trans_symm_assoc _))
    refine ⟨(isoPresheafSectionsEquiv Q Q').symm s, ?_⟩
    ext X (φ : Iso _ _)
    have hX : ((isoPresheafSectionsEquiv Q Q').symm s).baseChange X.unop.unop = s.val X :=
      (isoPresheafSectionsEquiv_apply_val Q Q' _ X).symm.trans <|
        congrArg (fun t ↦ t.val X) ((isoPresheafSectionsEquiv Q Q').apply_symm_apply s)
    exact (congrArg (Iso.trans φ) (hX.trans (hs X φ).symm)).trans (φ.self_trans_symm_assoc _)

@[simp]
theorem isoTorsorMap_refl (h : IsLocallyIso J P Q) : isoTorsorMap hJ h h (.refl Q) = 𝟙 _ := by
  ext X (φ : Iso _ _)
  exact congrArg (Iso.trans φ) (Iso.baseChange_refl _)

theorem isoTorsorMap_trans (h : IsLocallyIso J P Q) (h' : IsLocallyIso J P Q')
    (h'' : IsLocallyIso J P Q'') (e : Q.Iso Q') (e' : Q'.Iso Q'') :
    isoTorsorMap hJ h h'' (e.trans e') = isoTorsorMap hJ h h' e ≫ isoTorsorMap hJ h' h'' e' := by
  ext X (φ : Iso _ _)
  exact congrArg (Iso.trans φ) (Iso.baseChange_trans _ e e')

/-- **The torsor of isomorphisms determines the periodic system**: the isomorphisms `Q ≃ Q'` are the
morphisms from the torsor of `Q` to the torsor of `Q'`. -/
def isoTorsorHomEquiv (h : IsLocallyIso J P Q) (h' : IsLocallyIso J P Q') :
    Q.Iso Q' ≃ (isoTorsor hJ h ⟶ isoTorsor hJ h') :=
  .ofBijective _ (isoTorsorMap_bijective hJ h h')

@[simp]
theorem isoTorsorHomEquiv_apply (h : IsLocallyIso J P Q) (h' : IsLocallyIso J P Q')
    (e : Q.Iso Q') : isoTorsorHomEquiv hJ h h' e = isoTorsorMap hJ h h' e :=
  (rfl)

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
  (Sheaf.NonabelianH1.mk_eq_one_iff _).trans <|
    Set.nonempty_coe_sort.symm.trans (isoPresheafSectionsEquiv P Q).nonempty_congr.symm

end TauCeti.ELDatum.PeriodicSystem
