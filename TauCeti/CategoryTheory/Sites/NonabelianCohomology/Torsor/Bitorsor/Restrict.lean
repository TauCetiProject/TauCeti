/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Bitorsor.Basic

/-!
# Twisting commutes with restriction

Let `u : C ⥤ D` be a continuous and cocontinuous functor between sites `(C, J)` and `(D, K)`, for
instance the forgetful functor from a slice site. Restriction along `u` sends torsors under a sheaf
of groups `G` on `D` to torsors under the restricted sheaf of groups `u_* G`
(`CategoryTheory.Sheaf.Torsor.restrict`). This file shows that it commutes with the twist by a
bitorsor. The comparison is `CategoryTheory.Sheaf.Torsor.isomSheafRestrictIso` on the underlying
sheaves, so it preserves the values of isomorphisms of torsors.

## Main declarations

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

namespace Bitorsor

open Torsor

-- By definition, a section over `U` of the restriction of a sheaf, a torsor or a bitorsor along `u`
-- is a section over `u.op.obj U`. Unfolding these definitions in implicit arguments lets `rw` and
-- `simp` use this.
attribute [local implicit_reducible] Functor.sheafPushforwardContinuous Torsor.restrict restrict
  restrictFunctor

variable (B : Bitorsor G H)

/-- The comparison `isomSheafRestrictIso` is equivariant for the action of `H` on the twist. -/
private lemma isomSheafRestrictIso_smul (S : Torsor G) {U : Cᵒᵖ} (h : H.obj.obj (u.op.obj U))
    (x : (isomSheaf S B.left).obj.obj (u.op.obj U)) :
    (isomSheafRestrictIso S B.left J u).hom.hom.app U (B.twistSMul S h x) =
      (B.restrict J u).twistSMul (S.restrict J u) h
        ((isomSheafRestrictIso S B.left J u).hom.hom.app U x) :=
  isom_ext (P := S.restrict J u) (Q := B.left.restrict J u) fun V f p ↦ by
    -- The value of the right-hand side at `p`. The last step uses that `(B.restrict J u).left` is
    -- `B.left.restrict J u` by definition.
    have key := (B.restrict J u).isomApply_twistSMul (S.restrict J u)
      (((u.sheafPushforwardContinuous GrpCat.{w} J K).obj H).obj.map f h)
      ((isomSheaf _ _).obj.map f ((isomSheafRestrictIso S B.left J u).hom.hom.app U x)) p
    rw [← map_twistSMul] at key
    calc
      _ = isomApply ((isomSheaf S B.left).obj.map (u.op.map f) (B.twistSMul S h x)) p := by
        rw [map_isomSheafRestrictIso_hom, isomApply_isomSheafRestrictIso_hom]
      _ = B.iso.inv.hom.app (u.op.obj V) (H.obj.map (u.op.map f) h •
            B.iso.hom.hom.app (u.op.obj V)
              (isomApply (P := S.restrict J u) (Q := B.left.restrict J u)
                ((isomSheaf _ _).obj.map f ((isomSheafRestrictIso S B.left J u).hom.hom.app U x))
                  p)) := by
        rw [map_twistSMul, isomApply_twistSMul, map_isomSheafRestrictIso_hom,
          isomApply_isomSheafRestrictIso_hom]
      _ = _ := key.symm

/-- The restriction of the twist of `S` by `B` is the twist of the restriction of `S` by the
restriction of `B`. -/
def twistRestrictIso (S : Torsor G) :
    (B.twist S).restrict J u ≅ (B.restrict J u).twist (S.restrict J u) :=
  isoMk (isomSheafRestrictIso S B.left J u)
    fun _ h x ↦ B.isomSheafRestrictIso_smul J u S h x

/-- The components of `twistRestrictIso` have underlying isomorphism `isomSheafRestrictIso`. -/
@[simp]
lemma twistRestrictIso_hom_hom (S : Torsor G) :
    (B.twistRestrictIso J u S).hom.hom = (isomSheafRestrictIso S B.left J u).hom :=
  isoMk_hom_hom _ _

/-- **Twisting commutes with restriction.** Restricting along a continuous and cocontinuous functor
`u` after twisting by `B` is naturally isomorphic to twisting by the restriction of `B` after
restricting. -/
def twistFunctorRestrictIso :
    B.twistFunctor ⋙ restrictFunctor J u H ≅
      restrictFunctor J u G ⋙ (B.restrict J u).twistFunctor :=
  NatIso.ofComponents (B.twistRestrictIso J u) fun {S S'} φ ↦
    isoMk_hom_naturality _ _ _ _ <| by
      have h := isomSheafRestrictIso_hom_naturality J u φ (𝟙 B.left)
      rw [restrictMap_id] at h
      simp only [Functor.comp_map, twistFunctor_map, restrictFunctor_map, twistMap_hom,
        restrictMap_hom]
      -- `h` is the goal, since `(B.restrict J u).left` is `B.left.restrict J u` by definition.
      exact h

/-- The components of `twistFunctorRestrictIso` are the isomorphisms `twistRestrictIso`. -/
@[simp]
lemma twistFunctorRestrictIso_hom_app (S : Torsor G) :
    (B.twistFunctorRestrictIso J u).hom.app S = (B.twistRestrictIso J u S).hom :=
  (rfl)

end Bitorsor

end CategoryTheory.Sheaf
