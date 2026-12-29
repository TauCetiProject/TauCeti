/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.ContractedProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Restrict
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Monoidal.Restriction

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
  exact mk_eq_mk_of_hom (Torsor.restrictMulIso J u P Q).hom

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
