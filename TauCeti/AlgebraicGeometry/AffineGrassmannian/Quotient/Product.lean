/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Product
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Basic
public import TauCeti.CategoryTheory.Sites.CosetSheaf.Product

/-!
# The loop Grassmannian of a product of groups

Let `G₁` and `G₂` be affine groups over a commutative ring `k`, with coordinate Hopf algebras `H₁`
and `H₂`. Their product has coordinate Hopf algebra `H₁ ⊗[k] H₂`, and its two projections are given
by the inclusions `CommHopfAlgCat.includeLeft` and `CommHopfAlgCat.includeRight`. The induced maps
of loop Grassmannians give an isomorphism

```text
Gr_{G₁ × G₂} ≅ Gr_{G₁} × Gr_{G₂}
```

of fpqc sheaves on commutative `k`-algebras, nonreduced ones included. It sends the class of a loop
`(g₁, g₂)` to the pair of the classes of `g₁` and `g₂`. The two maps preserve base points and
intertwine the actions of the loop groups, by `CommHopfAlgCat.Hom.loopGrassmannianMap_app_basePoint`
and `CommHopfAlgCat.Hom.loopGrassmannianMap_app_smul`.

Laurent series carry their coefficientwise `k`-algebra structure `HahnSeries.instAlgebra`, as in
`TauCeti.HopfAlgebra.loopGroup`.

## Main declarations

* `CommHopfAlgCat.loopGrassmannianTensorProductIsLimit`: the maps induced by the two projections
  exhibit `Gr_{G₁ × G₂}` as a product of sheaves.
* `CommHopfAlgCat.loopGrassmannianTensorProductEquiv`: the resulting bijection on sections over
  every commutative `k`-algebra, with its inverse on pairs of classes
  (`CommHopfAlgCat.loopGrassmannianTensorProductEquiv_symm_projection_app`).

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.3.
-/

public section

open CategoryTheory Limits Opposite TauCeti TauCeti.HopfAlgebra TauCeti.CategoryTheory
open scoped TensorProduct

universe u v

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace CommHopfAlgCat

noncomputable section

variable {k : Type u} [CommRing k] (H₁ H₂ : CommHopfAlgCat.{v} k)

/-- **The loop Grassmannian of a product of groups.** The maps induced by the two projections of
`G₁ × G₂` exhibit `Gr_{G₁ × G₂}` as the product of `Gr_{G₁}` and `Gr_{G₂}`. -/
def loopGrassmannianTensorProductIsLimit :
    IsLimit (BinaryFan.mk (Hom.loopGrassmannianMap (includeLeft H₁ H₂))
      (Hom.loopGrassmannianMap (includeRight H₁ H₂))) := by
  refine IsLimit.ofIsoLimit (cosetSheaf.isLimitBinaryFanMap.{u + 1, max u v}
    (CommAlgCat.fpqcTopology k) (i := positiveLoopToLoopPresheaf k (H₁ ⊗[k] H₂))
    (i₁ := positiveLoopToLoopPresheaf k H₁) (i₂ := positiveLoopToLoopPresheaf k H₂)
    _ _ _ _ ?_ ?_) (BinaryFan.ext (Iso.refl _)
      ((Hom.loopGrassmannianMap_def (includeLeft H₁ H₂)).symm.trans (Category.id_comp _).symm)
      ((Hom.loopGrassmannianMap_def (includeRight H₁ H₂)).symm.trans (Category.id_comp _).symm))
  · intro A g₁ g₂
    obtain ⟨g, hg⟩ := (AffineGroup.Product.pointsMulEquiv (R := k) (H₁ := H₁) (H₂ := H₂)
      (A := LaurentSeries A.unop.unop)).surjective (g₁, g₂)
    exact ⟨g, (loopGroupFunctor_map_includeLeft_app_apply H₁ H₂ _ g).trans (congrArg Prod.fst hg),
      (loopGroupFunctor_map_includeRight_app_apply H₁ H₂ _ g).trans (congrArg Prod.snd hg)⟩
  · intro A g h₁ h₂
    exact mem_range_positiveLoopToLoop_app_tensorProduct_iff.mpr
      ⟨(congrArg (· ∈ ((positiveLoopToLoop k H₁).app A.unop.unop).hom.range)
          (loopGroupFunctor_map_includeLeft_app_apply H₁ H₂ _ g)).mp h₁,
        (congrArg (· ∈ ((positiveLoopToLoop k H₂).app A.unop.unop).hom.range)
          (loopGroupFunctor_map_includeRight_app_apply H₁ H₂ _ g)).mp h₂⟩

/-- **Sections of the loop Grassmannian of a product.** For every commutative
`k`-algebra `R`, the set `Gr_{G₁ × G₂}(R)` is the product of `Gr_{G₁}(R)` and `Gr_{G₂}(R)`. -/
def loopGrassmannianTensorProductEquiv (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    (loopGrassmannian k (H₁ ⊗[k] H₂)).obj.obj A ≃
      (loopGrassmannian k H₁).obj.obj A × (loopGrassmannian k H₂).obj.obj A :=
  ((mapIsLimitOfPreservesOfIsLimit
      (sheafToPresheaf _ _ ⋙ (evaluation _ (Type (max (u + 1) v))).obj A) _ _
      (loopGrassmannianTensorProductIsLimit H₁ H₂)).conePointUniqueUpToIso
    (Types.binaryProductLimit _ _)).toEquiv

/-- The components of a section of `Gr_{G₁ × G₂}` are its images under the maps induced by the two
projections of `G₁ × G₂`. -/
@[simp]
theorem loopGrassmannianTensorProductEquiv_apply (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (z : (loopGrassmannian k (H₁ ⊗[k] H₂)).obj.obj A) :
    loopGrassmannianTensorProductEquiv H₁ H₂ A z =
      ((Hom.loopGrassmannianMap (includeLeft H₁ H₂)).hom.app A z,
        (Hom.loopGrassmannianMap (includeRight H₁ H₂)).hom.app A z) := by
  let l := mapIsLimitOfPreservesOfIsLimit
      (sheafToPresheaf _ _ ⋙ (evaluation _ (Type (max (u + 1) v))).obj A) _ _
      (loopGrassmannianTensorProductIsLimit H₁ H₂)
  exact Prod.ext
    (congrArg (fun α ↦ α z)
      (l.conePointUniqueUpToIso_hom_comp (Types.binaryProductLimit _ _) ⟨WalkingPair.left⟩))
    (congrArg (fun α ↦ α z)
      (l.conePointUniqueUpToIso_hom_comp (Types.binaryProductLimit _ _) ⟨WalkingPair.right⟩))

/-- The pair of the classes of two loops `g₁` and `g₂` is the class of the loop `(g₁, g₂)` of the
product. -/
@[simp]
theorem loopGrassmannianTensorProductEquiv_symm_projection_app (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (g₁ : (loopGroup k H₁).obj A.unop.unop) (g₂ : (loopGroup k H₂).obj A.unop.unop) :
    dsimp% (loopGrassmannianTensorProductEquiv H₁ H₂ A).symm
        ((loopGrassmannianProjection k H₁).app A (ULift.up g₁),
          (loopGrassmannianProjection k H₂).app A (ULift.up g₂)) =
      (loopGrassmannianProjection k (H₁ ⊗[k] H₂)).app A
        (ULift.up (AffineGroup.Product.pointsMulEquiv.symm (g₁, g₂))) := by
  rw [Equiv.symm_apply_eq, loopGrassmannianTensorProductEquiv_apply]
  set g := (AffineGroup.Product.pointsMulEquiv (R := k) (H₁ := H₁) (H₂ := H₂)
    (A := LaurentSeries A.unop.unop)).symm (g₁, g₂) with hg
  have h := (Equiv.eq_symm_apply _).mp hg
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (Hom.loopGrassmannianMap_app_projection_app (includeLeft H₁ H₂) A g).symm
    exact congrArg (fun g ↦ (loopGrassmannianProjection k H₁).app A (ULift.up g))
      ((loopGroupFunctor_map_includeLeft_app_apply H₁ H₂ _ g).trans (congrArg Prod.fst h)).symm
  · refine Eq.trans ?_ (Hom.loopGrassmannianMap_app_projection_app (includeRight H₁ H₂) A g).symm
    exact congrArg (fun g ↦ (loopGrassmannianProjection k H₂).app A (ULift.up g))
      ((loopGroupFunctor_map_includeRight_app_apply H₁ H₂ _ g).trans (congrArg Prod.snd h)).symm

end

end CommHopfAlgCat
