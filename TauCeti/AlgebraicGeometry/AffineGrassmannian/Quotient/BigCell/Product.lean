/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.BigCell.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Product
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.BigCell.ClosedSubgroup

/-!
# The big cell of a product of groups

Let `G₁` and `G₂` be affine groups over a commutative ring `k`. Under the isomorphism
`Gr_{G₁ × G₂} ≅ Gr_{G₁} × Gr_{G₂}` the big cell of `Gr_{G₁ × G₂}` is the product of the big cells,
because a loop of `G₁ × G₂` is strictly negative exactly when both components are. So it is open if
the big cells of `Gr_{G₁}` and `Gr_{G₂}` are.

## Main results

* `CommHopfAlgCat.loopGrassmannianBigCell_tensorProduct`: the big cell of a product of groups.
* `CommHopfAlgCat.isOpenSubfunctor_loopGrassmannianBigCell_tensorProduct`: it is open if the big
  cells of the two factors are.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §2.3,
  for the negative loop group and its orbit through the base point.
-/

public section

open CategoryTheory Opposite TauCeti TauCeti.HopfAlgebra TauCeti.FunctorOfPoints
open scoped TensorProduct

universe u v

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace CommHopfAlgCat

variable {k : Type u} [CommRing k] (H₁ H₂ : CommHopfAlgCat.{v} k)

/-- **The big cell of a product of groups.** A point of `Gr_{G₁ × G₂}` lies in the big cell exactly
when its images in `Gr_{G₁}` and `Gr_{G₂}` do. -/
theorem loopGrassmannianBigCell_tensorProduct :
    loopGrassmannianBigCell k (H₁ ⊗[k] H₂) =
      (loopGrassmannianBigCell k H₁).preimage (includeLeft H₁ H₂).loopGrassmannianMap.hom ⊓
        (loopGrassmannianBigCell k H₂).preimage (includeRight H₁ H₂).loopGrassmannianMap.hom := by
  refine le_antisymm (le_inf (includeLeft H₁ H₂).loopGrassmannianBigCell_le_preimage
    (includeRight H₁ H₂).loopGrassmannianBigCell_le_preimage) fun A z ⟨h₁, h₂⟩ ↦ ?_
  obtain ⟨g₁, hg₁, h₁⟩ := mem_loopGrassmannianBigCell_iff.1 h₁
  obtain ⟨g₂, hg₂, h₂⟩ := mem_loopGrassmannianBigCell_iff.1 h₂
  have hg : AffineGroup.Product.pointsMulEquiv.symm (g₁, g₂) ∈
      negativeLoopSubgroup k (H₁ ⊗[k] H₂) A.unop.unop := by
    rw [mem_negativeLoopSubgroup_tensorProduct_iff, MulEquiv.apply_symm_apply]
    exact ⟨hg₁, hg₂⟩
  refine mem_loopGrassmannianBigCell_iff.2 ⟨_, hg,
    (loopGrassmannianTensorProductEquiv_symm_projection_app H₁ H₂ A g₁ g₂).symm.trans ?_⟩
  rw [Equiv.symm_apply_eq, loopGrassmannianTensorProductEquiv_apply]
  exact Prod.ext h₁ h₂

variable {H₁ H₂} in
/-- The big cell of `Gr_{G₁ × G₂}` is open if the big cells of `Gr_{G₁}` and `Gr_{G₂}` are. -/
theorem isOpenSubfunctor_loopGrassmannianBigCell_tensorProduct
    (h₁ : IsOpenSubfunctor (loopGrassmannianBigCell k H₁))
    (h₂ : IsOpenSubfunctor (loopGrassmannianBigCell k H₂)) :
    IsOpenSubfunctor (loopGrassmannianBigCell k (H₁ ⊗[k] H₂)) := by
  rw [loopGrassmannianBigCell_tensorProduct]
  exact (h₁.preimage _).inf (h₂.preimage _)

end CommHopfAlgCat
