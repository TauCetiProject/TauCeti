/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Negative
public import TauCeti.Algebra.AlgebraicGroup.Product

/-!
# Loop groups of products of groups

Let `G₁` and `G₂` be the affine groups over a commutative ring `k` with coordinate Hopf algebras
`H₁` and `H₂`. The product `G₁ × G₂` has coordinate Hopf algebra `H₁ ⊗[k] H₂`, and
`TauCeti.AffineGroup.Product.pointsMulEquiv`, applied to Laurent series, identifies its loops with
the pairs of a loop of `G₁` and a loop of `G₂`. This file records that a loop of `G₁ × G₂` is
positive, or strictly negative, exactly when both of its components are.

## Main results

* `TauCeti.HopfAlgebra.mem_range_positiveLoopToLoop_app_tensorProduct_iff`: positivity of a loop of
  a product of groups.
* `TauCeti.HopfAlgebra.mem_negativeLoopSubgroup_tensorProduct_iff`: strict negativity of a loop of a
  product of groups.
* `CommHopfAlgCat.loopGroupFunctor_map_includeLeft_app_apply` and
  `CommHopfAlgCat.loopGroupFunctor_map_includeRight_app_apply`: the maps of loop groups induced by
  the two projections of the product are the components of `pointsMulEquiv`.
-/

public section

open CategoryTheory WithConv LaurentSeries
open scoped TensorProduct

universe u v v' w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

variable {k : Type u} [CommRing k] {H₁ : Type v} [Semiring H₁] [_root_.HopfAlgebra k H₁]
  {H₂ : Type v'} [Semiring H₂] [_root_.HopfAlgebra k H₂]

open AffineGroup.Product in
/-- **Positive loops of a product of groups.** A loop of `G₁ × G₂` is positive exactly when its two
components are positive loops of `G₁` and of `G₂`. -/
theorem mem_range_positiveLoopToLoop_app_tensorProduct_iff {R : CommAlgCat.{w} k}
    {g : WithConv (H₁ ⊗[k] H₂ →ₐ[k] R⸨X⸩)} :
    g ∈ ((positiveLoopToLoop k (H₁ ⊗[k] H₂)).app R).hom.range ↔
      (pointsMulEquiv g).1 ∈ ((positiveLoopToLoop k H₁).app R).hom.range ∧
        (pointsMulEquiv g).2 ∈ ((positiveLoopToLoop k H₂).app R).hom.range := by
  constructor
  · rintro ⟨p, hp⟩
    have hg : g = AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p :=
      hp.symm.trans (positiveLoopToLoop_app_apply k _ R p)
    have h := (congrArg pointsMulEquiv hg).trans (pointsMulEquiv_mapValue _ _)
    exact ⟨⟨_, (positiveLoopToLoop_app_apply k H₁ R _).trans (congrArg Prod.fst h).symm⟩,
      ⟨_, (positiveLoopToLoop_app_apply k H₂ R _).trans (congrArg Prod.snd h).symm⟩⟩
  · rintro ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩
    refine ⟨pointsMulEquiv.symm (p₁, p₂), (positiveLoopToLoop_app_apply k _ R _).trans ?_⟩
    refine (mapValue_pointsMulEquiv_symm_apply _ _).trans ?_
    rw [MulEquiv.symm_apply_eq]
    exact Prod.ext ((positiveLoopToLoop_app_apply k H₁ R p₁).symm.trans hp₁)
      ((positiveLoopToLoop_app_apply k H₂ R p₂).symm.trans hp₂)

open AffineGroup.Product in
/-- **Strictly negative loops of a product of groups.** A loop of `G₁ × G₂` is strictly negative
exactly when its two components are strictly negative loops of `G₁` and of `G₂`. -/
theorem mem_negativeLoopSubgroup_tensorProduct_iff {R : Type w} [CommRing R] [Algebra k R]
    {g : WithConv (H₁ ⊗[k] H₂ →ₐ[k] R⸨X⸩)} :
    g ∈ negativeLoopSubgroup k (H₁ ⊗[k] H₂) R ↔
      (pointsMulEquiv g).1 ∈ negativeLoopSubgroup k H₁ R ∧
        (pointsMulEquiv g).2 ∈ negativeLoopSubgroup k H₂ R := by
  constructor
  · rw [pointsMulEquiv_apply]
    exact fun hg ↦ ⟨negativeLoopSubgroup_le_comap_mapDomain _ hg,
      negativeLoopSubgroup_le_comap_mapDomain _ hg⟩
  · rw [← pointsMulEquiv.symm_apply_apply g, MulEquiv.apply_symm_apply]
    obtain ⟨g₁, g₂⟩ := pointsMulEquiv g
    rintro ⟨h₁, h₂⟩
    -- The loop `(g₁, g₂)` is the product of the images of `g₁` and `g₂` under the two inclusions.
    have h₁' := negativeLoopSubgroup_le_comap_mapDomain
      (Bialgebra.TensorProduct.projectLeft (R := k) (H₁ := H₁) (H₂ := H₂)) h₁
    have h₂' := negativeLoopSubgroup_le_comap_mapDomain
      (Bialgebra.TensorProduct.projectRight (R := k) (H₁ := H₁) (H₂ := H₂)) h₂
    rw [Subgroup.mem_comap, BialgHom.mapDomain_apply] at h₁' h₂'
    rw [← mul_one g₁, ← one_mul g₂, ← Prod.mk_mul_mk, map_mul, ← mapDomain_projectLeft,
      ← mapDomain_projectRight]
    exact mul_mem h₁' h₂'

end TauCeti.HopfAlgebra

namespace CommHopfAlgCat

open TauCeti AffineGroup.Product

variable {k : Type u} [CommRing k] (H₁ H₂ : CommHopfAlgCat.{v} k) (R : CommAlgCat.{w} k)
  (g : WithConv (H₁ ⊗[k] H₂ →ₐ[k] R⸨X⸩))

/-- The projection `G₁ × G₂ ⟶ G₁` sends a loop to its first component. -/
theorem loopGroupFunctor_map_includeLeft_app_apply :
    ((TauCeti.CommHopfAlgCat.loopGroupFunctor k).map (includeLeft H₁ H₂).op).app R g =
      (pointsMulEquiv g).1 :=
  (TauCeti.CommHopfAlgCat.loopGroupFunctor_map_app_apply k (includeLeft H₁ H₂).op R g).trans
    (congrArg Prod.fst (pointsMulEquiv_apply g)).symm

/-- The projection `G₁ × G₂ ⟶ G₂` sends a loop to its second component. -/
theorem loopGroupFunctor_map_includeRight_app_apply :
    ((TauCeti.CommHopfAlgCat.loopGroupFunctor k).map (includeRight H₁ H₂).op).app R g =
      (pointsMulEquiv g).2 :=
  (TauCeti.CommHopfAlgCat.loopGroupFunctor_map_app_apply k (includeRight H₁ H₂).op R g).trans
    (congrArg Prod.snd (pointsMulEquiv_apply g)).symm

end CommHopfAlgCat
