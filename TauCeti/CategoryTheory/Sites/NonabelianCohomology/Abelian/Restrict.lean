/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.ContractedProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Restrict
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.RestrictionComparison

/-!
# Restriction of products of torsor classes

Restricting torsors along a site functor preserves products of torsor classes. For a representably
flat functor, `NonabelianH1.restrictMulEquiv` bundles this map as a multiplicative equivalence.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Opposite

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.Sheaf.NonabelianH1

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
  [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)]
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  (u : C ⥤ D) [u.IsContinuous J K] [u.IsCocontinuous J K]
  {G : Sheaf K GrpCat.{w}} [∀ U, IsMulCommutative (G.obj.obj U)]

/-- Restriction along a continuous and cocontinuous site functor preserves products of torsor
classes. -/
@[simp]
theorem restrict_mul (x y : NonabelianH1 G) :
    restrict J u (x * y) = restrict J u x * restrict J u y := by
  obtain ⟨P, rfl⟩ := mk_surjective x
  obtain ⟨Q, rfl⟩ := mk_surjective y
  simp only [mk_mul_mk, restrict_mk]
  rw [Torsor.mul_def P Q, Torsor.mul_def (P.restrict J u) (Q.restrict J u)]
  let F := u.sheafPushforwardContinuous GrpCat.{w} J K
  have hmul : grpMul (F.obj G) = F.map (grpMul G) := by
    apply Sheaf.hom_ext
    ext U ⟨a, b⟩
    exact (grpMul_hom_app_apply (G := F.obj G) (U := U) a b).trans
      (grpMul_hom_app_apply (G := G) (U := u.op.obj U) a b).symm
  rw [hmul]
  refine (mk_eq_mk_of_hom ((P.prod Q).mapRestrictComparison u (grpMul G)
    ((P.restrict J u).prod (Q.restrict J u)) (𝟙 _) ?_
    (((P.prod Q).map (grpMul G)).restrict J u) (𝟙 _) ?_).hom).symm
  · intro U g p
    -- The product sheaves have the same sections, and the identity map is pointwise identity.
    change (((P.restrict J u).prod (Q.restrict J u)).mulAction U).smul g p =
      ((P.prod Q).mulAction (u.op.obj U)).smul g p
    exact ((P.restrict J u).prod_smul (Q.restrict J u) g p).trans
      ((congrArg₂ Prod.mk (P.restrict_smul J u g.1 p.1) (Q.restrict_smul J u g.2 p.2)).trans
        (P.prod_smul Q g p).symm)
  · intro U g p
    -- The target is the restricted extension itself, with the identity on its sheaf.
    exact ((P.prod Q).map (grpMul G)).restrict_smul J u g p

variable [RepresentablyFlat u]

/-- Restriction along a representably flat, continuous, and cocontinuous site functor gives a
multiplicative equivalence of classes of torsors under a commutative group sheaf. -/
def restrictMulEquiv (G : Sheaf K GrpCat.{w}) [∀ U, IsMulCommutative (G.obj.obj U)] :
    NonabelianH1 G ≃* NonabelianH1 ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G) where
  toFun := restrict J u
  invFun := pullback (𝟙 _)
  left_inv := pullback_restrict J u
  right_inv := restrict_pullback J u
  map_mul' := restrict_mul u

/-- The forward multiplicative equivalence is restriction of torsor classes. -/
@[simp]
theorem restrictMulEquiv_apply (x : NonabelianH1 G) :
    restrictMulEquiv u G x = restrict J u x :=
  (rfl)

/-- The inverse multiplicative equivalence pulls back along the identity of the restricted
coefficient sheaf. -/
@[simp]
theorem restrictMulEquiv_symm_apply
    (x : NonabelianH1 ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G)) :
    (restrictMulEquiv u G).symm x = pullback (𝟙 _) x :=
  (rfl)

end CategoryTheory.Sheaf.NonabelianH1
