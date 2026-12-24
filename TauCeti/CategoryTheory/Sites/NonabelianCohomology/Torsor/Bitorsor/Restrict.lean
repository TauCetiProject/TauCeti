/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.AutSheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Bitorsor.Basic

/-!
# Twisting commutes with restriction

Let `u : C ⥤ D` be a continuous and cocontinuous functor between sites `(C, J)` and `(D, K)`, for
instance the forgetful functor from a slice site. Restriction along `u` sends torsors under a sheaf
of groups `G` on `D` to torsors under the restricted sheaf of groups `u_* G`
(`CategoryTheory.Sheaf.Torsor.restrict`). This file shows that it commutes with the formation of the
sheaves `Isom(P, Q)` and `Aut(P)`, and with the twist by a bitorsor. All comparison isomorphisms
preserve the values of isomorphisms of torsors.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.isomSheafRestrictIso`: the restriction of `Isom(P, Q)` is the sheaf
  of isomorphisms between the restrictions.
* `CategoryTheory.Sheaf.Torsor.autSheafRestrictIso`: the restriction of `Aut(P)` is the sheaf of
  automorphisms of the restriction, as sheaves of groups.
* `CategoryTheory.Sheaf.Bitorsor.restrict`: the restriction of a bitorsor.
* `CategoryTheory.Sheaf.Bitorsor.twistFunctorRestrictIso`: the twist by a bitorsor commutes with
  restriction, naturally in the torsor.

## References

* [Jean Giraud, *Cohomologie non abélienne*][giraud1971], Chapitre III, for the twisting of torsors.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Sheaf

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
  (u : C ⥤ D) [u.IsContinuous J K] [u.IsCocontinuous J K] {G H : Sheaf K GrpCat.{w}}

/-- The restriction `u_* B` of a bitorsor `B` under `G` and `H` along a continuous and cocontinuous
functor `u`, a bitorsor under `u_* G` and `u_* H`. -/
@[expose, simps]
def Bitorsor.restrict (B : Bitorsor G H) :
    Bitorsor ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G)
      ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj H) where
  left := B.left.restrict J u
  right := B.right.restrict J u
  iso := (u.sheafPushforwardContinuous (Type w) J K).mapIso B.iso
  iso_hom_smul_iso_inv_smul U g h q := B.iso_hom_smul_iso_inv_smul (u.op.obj U) g h q

variable [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)]

namespace Torsor

variable (P Q : Torsor G)

/-- The morphism from the restriction of `Isom(P, Q)` to the sheaf of isomorphisms between the
restrictions that keeps the values. -/
private def isomSheafRestrictHom :
    (u.sheafPushforwardContinuous (Type w) J K).obj (isomSheaf P Q) ⟶
      isomSheaf (P.restrict J u) (Q.restrict J u) :=
  isomSheafLift (P := P.restrict J u) (Q := Q.restrict J u) (ObjectProperty.homMk
    { app U := ↾fun a : P.sheaf.obj.obj (u.op.obj U) × (isomSheaf P Q).obj.obj (u.op.obj U) ↦
        isomApply (P := P) (Q := Q) (U := u.op.obj U) a.2 a.1
      naturality U V f := by
        ext a
        exact (map_isomApply (u.op.map f) a.2 a.1).symm })
    fun U g p x ↦ isomApply_smul (P := P) (Q := Q) (U := u.op.obj U) x g p

private lemma isomApply_isomSheafRestrictHom {U : Cᵒᵖ}
    (x : (isomSheaf P Q).obj.obj (u.op.obj U)) (p : P.sheaf.obj.obj (u.op.obj U)) :
    isomApply (P := P.restrict J u) (Q := Q.restrict J u)
      ((isomSheafRestrictHom J u P Q).hom.app U x) p = isomApply x p :=
  isomApply_isomSheafLift (P := P.restrict J u) (Q := Q.restrict J u)
    (X := (u.sheafPushforwardContinuous (Type w) J K).obj (isomSheaf P Q)) _ _ x p

private instance : IsIso (isomSheafRestrictHom J u P Q) :=
  (P.restrict J u).isIso_of_bijective_app _ fun V ⟨p⟩ ↦
    ⟨fun x y h ↦ by
      have h' := (isomApply_isomSheafRestrictHom J u P Q x p).symm.trans ((congrArg
        (isomApply (P := P.restrict J u) (Q := Q.restrict J u) · p) h).trans
          (isomApply_isomSheafRestrictHom J u P Q y p))
      exact (isomApply_eq_iff.1 h').trans (isomMk_isomApply y p),
    fun y ↦ ⟨isomMk (P := P) (Q := Q) (U := op (u.obj V)) p
        (isomApply (P := P.restrict J u) (Q := Q.restrict J u) y p),
      ((isomApply_eq_iff.1 (isomApply_isomSheafRestrictHom J u P Q _ p)).trans
        (congrArg (isomMk _) (isomApply_isomMk _ _))).trans (isomMk_isomApply y p)⟩⟩

/-- The restriction of the sheaf `Isom(P, Q)` along a continuous and cocontinuous functor `u` is the
sheaf of isomorphisms between the restrictions of `P` and `Q`. -/
def isomSheafRestrictIso :
    (u.sheafPushforwardContinuous (Type w) J K).obj (isomSheaf P Q) ≅
      isomSheaf (P.restrict J u) (Q.restrict J u) :=
  asIso (isomSheafRestrictHom J u P Q)

/-- The comparison `isomSheafRestrictIso` keeps the values of isomorphisms of torsors. -/
@[simp]
lemma isomApply_isomSheafRestrictIso_hom {U : Cᵒᵖ}
    (x : (isomSheaf P Q).obj.obj (u.op.obj U)) (p : P.sheaf.obj.obj (u.op.obj U)) :
    isomApply (P := P.restrict J u) (Q := Q.restrict J u)
      ((isomSheafRestrictIso J u P Q).hom.hom.app U x) p = isomApply x p :=
  isomApply_isomSheafRestrictHom J u P Q x p

/-- The comparison `isomSheafRestrictIso` is natural in both torsors. -/
@[reassoc]
lemma isomSheafRestrictIso_hom_naturality {P P' Q Q' : Torsor G} (φ : P ⟶ P') (ψ : Q ⟶ Q') :
    (u.sheafPushforwardContinuous (Type w) J K).map (isomSheafMap φ ψ) ≫
        (isomSheafRestrictIso J u P' Q').hom =
      (isomSheafRestrictIso J u P Q).hom ≫ isomSheafMap (restrictMap J u φ) (restrictMap J u ψ) :=
  hom_isomSheaf_ext (P := P'.restrict J u) (Q := Q'.restrict J u) fun U x p ↦ by
    have key {R R' : Torsor G} (χ : R ⟶ R') (r : R.sheaf.obj.obj (u.op.obj U)) :
        (restrictMap J u χ).hom.hom.app U r = χ.hom.hom.app (u.op.obj U) r :=
      congrArg (fun k ↦ k.hom.app U r) (restrictMap_hom J u χ)
    obtain ⟨p, rfl⟩ := ((isIso_iff_bijective ((restrictMap J u φ).hom.hom.app U)).1
      inferInstance).2 p
    refine (isomApply_isomSheafRestrictIso_hom J u P' Q' _ _).trans ?_
    refine (congrArg _ (key φ p)).trans ((isomApply_isomSheafMap φ ψ x p).trans ?_)
    refine Eq.trans ?_ (isomApply_isomSheafMap (restrictMap J u φ) (restrictMap J u ψ) _ p).symm
    exact ((key ψ _).trans (congrArg _ (isomApply_isomSheafRestrictIso_hom J u P Q x p))).symm

/-- The values of a restriction of the image of `x` under `isomSheafRestrictIso`. -/
private lemma isomApply_map_isomSheafRestrictIso_hom {U V : Cᵒᵖ} (f : U ⟶ V)
    (x : (isomSheaf P Q).obj.obj (u.op.obj U)) (p : P.sheaf.obj.obj (u.op.obj V)) :
    isomApply (P := P.restrict J u) (Q := Q.restrict J u)
      ((isomSheaf (P.restrict J u) (Q.restrict J u)).obj.map f
        ((isomSheafRestrictIso J u P Q).hom.hom.app U x)) p =
      isomApply ((isomSheaf P Q).obj.map (u.op.map f) x) p :=
  (congrArg (isomApply (P := P.restrict J u) (Q := Q.restrict J u) · p)
    (NatTrans.naturality_apply (isomSheafRestrictIso J u P Q).hom.hom f x).symm).trans
      (isomApply_isomSheafRestrictIso_hom J u P Q _ p)

/-- The image of `x` under `isomSheafRestrictIso` is `y` if all restrictions of `x` and `y` have the
same values. -/
private lemma isomSheafRestrictIso_hom_app_eq {U : Cᵒᵖ} {x : (isomSheaf P Q).obj.obj (u.op.obj U)}
    {y : (isomSheaf (P.restrict J u) (Q.restrict J u)).obj.obj U}
    (h : ∀ (V : Cᵒᵖ) (f : U ⟶ V) (p : P.sheaf.obj.obj (u.op.obj V)),
      isomApply ((isomSheaf P Q).obj.map (u.op.map f) x) p =
        isomApply (P := P.restrict J u) (Q := Q.restrict J u)
          ((isomSheaf (P.restrict J u) (Q.restrict J u)).obj.map f y) p) :
    (isomSheafRestrictIso J u P Q).hom.hom.app U x = y :=
  isom_ext fun V f p ↦ (isomApply_map_isomSheafRestrictIso_hom J u P Q f x p).trans (h V f p)

/-- The comparison `isomSheafRestrictIso` for `Q = P` is multiplicative. -/
private lemma isomSheafRestrictIso_mul {U : Cᵒᵖ} (x y : (isomSheaf P P).obj.obj (u.op.obj U)) :
    (isomSheafRestrictIso J u P P).hom.hom.app U (x * y) =
      (show (isomSheaf (P.restrict J u) (P.restrict J u)).obj.obj U from
        (isomSheafRestrictIso J u P P).hom.hom.app U x) *
      (show (isomSheaf (P.restrict J u) (P.restrict J u)).obj.obj U from
        (isomSheafRestrictIso J u P P).hom.hom.app U y) :=
  isomSheafRestrictIso_hom_app_eq J u P P fun V f p ↦ by
    rw [map_isom_mul, isomApply_mul]
    refine Eq.trans ?_ (congrArg (isomApply (P := P.restrict J u) (Q := P.restrict J u) · p)
      (map_isom_mul f _ _)).symm
    refine Eq.trans ?_ (isomApply_mul (P := P.restrict J u) _ _ _).symm
    exact ((congrArg _ (isomApply_map_isomSheafRestrictIso_hom J u P P f y p)).trans
      (isomApply_map_isomSheafRestrictIso_hom J u P P f x _)).symm

/-- The restriction of the sheaf of groups `Aut(P)` along a continuous and cocontinuous functor `u`
is the sheaf of automorphisms of the restriction of `P`. -/
def autSheafRestrictIso :
    (u.sheafPushforwardContinuous GrpCat.{w} J K).obj P.autSheaf ≅ (P.restrict J u).autSheaf :=
  (fullyFaithfulSheafToPresheaf J _).preimageIso <| NatIso.ofComponents
    (fun U ↦ (MulEquiv.mk' (M := (isomSheaf P P).obj.obj (u.op.obj U))
      (N := (isomSheaf (P.restrict J u) (P.restrict J u)).obj.obj U)
      (((sheafToPresheaf J _).mapIso (isomSheafRestrictIso J u P P)).app U).toEquiv
      (isomSheafRestrictIso_mul J u P)).toGrpIso)
    fun f ↦ by
      ext x
      exact NatTrans.naturality_apply (isomSheafRestrictIso J u P P).hom.hom f x

/-- The comparison `autSheafRestrictIso` keeps the values of automorphisms. -/
@[simp]
lemma isomApply_autSheafRestrictIso_hom {U : Cᵒᵖ}
    (x : P.autSheaf.obj.obj (u.op.obj U)) (p : P.sheaf.obj.obj (u.op.obj U)) :
    isomApply (P := P.restrict J u) (Q := P.restrict J u)
      ((autSheafRestrictIso J u P).hom.hom.app U x) p = isomApply (P := P) (Q := P) x p :=
  isomApply_isomSheafRestrictHom J u P P x p

end Torsor

namespace Bitorsor

open Torsor

variable (B : Bitorsor G H)

/-- The comparison `isomSheafRestrictIso` is equivariant for the action of `H` on the twist. -/
private lemma isomSheafRestrictIso_smul (S : Torsor G) {U : Cᵒᵖ} (h : H.obj.obj (u.op.obj U))
    (x : (isomSheaf S B.left).obj.obj (u.op.obj U)) :
    (isomSheafRestrictIso J u S B.left).hom.hom.app U (B.twistSMul S h x) =
      (B.restrict J u).twistSMul (S.restrict J u) h
        ((isomSheafRestrictIso J u S B.left).hom.hom.app U x) :=
  isomSheafRestrictIso_hom_app_eq J u S B.left fun V f p ↦ by
    refine (congrArg (isomApply · p) (B.map_twistSMul S (u.op.map f) h x)).trans
      ((B.isomApply_twistSMul S _ _ p).trans ?_)
    refine Eq.trans ?_ (congrArg (isomApply (P := S.restrict J u) (Q := B.left.restrict J u) · p)
      ((B.restrict J u).map_twistSMul (S.restrict J u) f h _)).symm
    refine Eq.trans ?_ ((B.restrict J u).isomApply_twistSMul (S.restrict J u) _ _ p).symm
    exact congrArg (fun q ↦ B.iso.inv.hom.app (u.op.obj V) (H.obj.map (u.op.map f) h •
      B.iso.hom.hom.app (u.op.obj V) q))
        (isomApply_map_isomSheafRestrictIso_hom J u S B.left f x p).symm

/-- The restriction of the twist of `S` by `B` is the twist of the restriction of `S` by the
restriction of `B`. -/
def twistRestrictIso (S : Torsor G) :
    (B.twist S).restrict J u ≅ (B.restrict J u).twist (S.restrict J u) :=
  isoMk (isomSheafRestrictIso J u S B.left)
    fun U h x ↦ by exact B.isomSheafRestrictIso_smul J u S h x

/-- The components of `twistRestrictIso` have underlying isomorphism `isomSheafRestrictIso`. -/
@[simp]
lemma twistRestrictIso_hom_hom (S : Torsor G) :
    (B.twistRestrictIso J u S).hom.hom = (isomSheafRestrictIso J u S B.left).hom :=
  isoMk_hom_hom _ _

/-- **Twisting commutes with restriction.** Restricting along a continuous and cocontinuous functor
`u` after twisting by `B` is naturally isomorphic to twisting by the restriction of `B` after
restricting. -/
def twistFunctorRestrictIso :
    B.twistFunctor ⋙ restrictFunctor J u H ≅
      restrictFunctor J u G ⋙ (B.restrict J u).twistFunctor :=
  NatIso.ofComponents (B.twistRestrictIso J u) fun {S S'} φ ↦
    isoMk_hom_naturality _ _ _ _ <|
      (congrArg (· ≫ (isomSheafRestrictIso J u S' B.left).hom)
        ((restrictMap_hom J u (B.twistMap φ)).trans (congrArg _ (B.twistMap_hom φ)))).trans <|
      (isomSheafRestrictIso_hom_naturality J u φ (𝟙 B.left)).trans <|
      congrArg ((isomSheafRestrictIso J u S B.left).hom ≫ ·) <|
        (congrArg (isomSheafMap _) (restrictMap_id J u B.left)).trans
          ((B.restrict J u).twistMap_hom (restrictMap J u φ)).symm

/-- The components of `twistFunctorRestrictIso` are the isomorphisms `twistRestrictIso`. -/
@[simp]
lemma twistFunctorRestrictIso_hom_app (S : Torsor G) :
    (B.twistFunctorRestrictIso J u).hom.app S = (B.twistRestrictIso J u S).hom :=
  (rfl)

end Bitorsor

end CategoryTheory.Sheaf
