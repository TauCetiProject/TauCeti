/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor

/-!
# The point topology on a finite product of affine groups

Let `G i = Spec (H i)`, for `i` in a finite type, be affine groups over `R` and let `A` be a
topological `R`-algebra. This file shows that the identification of the points of `∏ i, G i` with
the families of points of the groups `G i` is an isomorphism of topological groups
`(∏ i, G i)(A) ≃ ∏ i, G i (A)`. For the product of two affine groups see
`TauCeti.AffineGroup.Product.pointsContinuousMulEquiv`.

## Main declarations

* `CommHopfAlgCat.continuous_points_iteratedTensorProduct_iff`: a map to the points of the product
  is continuous exactly when its coordinates are.
* `CommHopfAlgCat.iteratedTensorProductPointsContinuousMulEquiv`: points of the product are families
  of points, as topological groups.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Prop. 2.1, p. 2 (compatibility of the point topology with fibre products).
-/

public section

open TauCeti TauCeti.PointTopology WithConv

namespace CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] {ι : Type*} [Finite ι] {H : ι → CommHopfAlgCat.{max u w} R}
  {A : Type v} [CommRing A] [Algebra R A] [TopologicalSpace A] [IsTopologicalSemiring A]

/-- A map to the points of a finite product of affine groups is continuous exactly when its
composites with the projections to the factors are. -/
theorem continuous_points_iteratedTensorProduct_iff {X : Type*} [TopologicalSpace X]
    {f : X → WithConv (iteratedTensorProduct R H →ₐ[R] A)} :
    Continuous f ↔
      ∀ i, Continuous fun x ↦ BialgHom.mapDomain (includeFactor R H i).hom (f x) := by
  refine ⟨fun hf i ↦ (BialgHom.continuous_mapDomain _).comp hf, fun hf ↦ ?_⟩
  -- The point topology is induced by the values on the generators of the coordinate ring that come
  -- from the factors.
  have hgen : Algebra.adjoin R (Set.range fun a : Σ i, H i ↦ (includeFactor R H a.1).hom a.2) =
      ⊤ := by
    rw [Set.range_sigma_eq_iUnion_range]
    exact adjoin_iUnion_range_includeFactor R H
  rw [isHomeomorph_ofConv.isEmbedding.continuous_iff,
    (isEmbedding_eval_generators hgen).continuous_iff]
  refine continuous_pi fun a ↦ ?_
  simpa [Function.comp_def] using (continuous_eval_ofConv a.2).comp (hf a.1)

variable (R A H) in
/-- **The points of a finite product of affine groups**, as a topological group, are the families of
points of the factors. -/
noncomputable def iteratedTensorProductPointsContinuousMulEquiv :
    WithConv (iteratedTensorProduct R H →ₐ[R] A) ≃ₜ* ∀ i, WithConv (H i →ₐ[R] A) where
  toMulEquiv := iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) H
  continuous_toFun := continuous_pi fun i ↦
    (BialgHom.continuous_mapDomain (includeFactor R H i).hom).congr fun p ↦
      (iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain R (CommAlgCat.of R A) H p i).symm
  continuous_invFun := continuous_points_iteratedTensorProduct_iff.2 fun i ↦
    (continuous_apply i).congr fun p ↦
      (mapDomain_iteratedTensorProductPointsMulEquiv_symm R (CommAlgCat.of R A) H p i).symm

/-- As a function, `iteratedTensorProductPointsContinuousMulEquiv` is
`iteratedTensorProductPointsMulEquiv`. -/
theorem coe_iteratedTensorProductPointsContinuousMulEquiv :
    ⇑(iteratedTensorProductPointsContinuousMulEquiv R H A) =
      ⇑(iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) H) :=
  (rfl)

/-- The inverse of `iteratedTensorProductPointsContinuousMulEquiv` is, as a function, the inverse of
`iteratedTensorProductPointsMulEquiv`. -/
theorem coe_iteratedTensorProductPointsContinuousMulEquiv_symm :
    ⇑(iteratedTensorProductPointsContinuousMulEquiv R H A).symm =
      ⇑(iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) H).symm :=
  (rfl)

/-- The coordinate `i` of a point of the product is its image in the factor `i`. -/
@[simp]
theorem iteratedTensorProductPointsContinuousMulEquiv_apply
    (p : WithConv (iteratedTensorProduct R H →ₐ[R] A)) (i : ι) :
    iteratedTensorProductPointsContinuousMulEquiv R H A p i =
      BialgHom.mapDomain (includeFactor R H i).hom p := by
  rw [coe_iteratedTensorProductPointsContinuousMulEquiv]
  exact iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain R (CommAlgCat.of R A) H p i

/-- The point with the coordinates `p` has the image `p i` in the factor `i`. -/
@[simp↓]
theorem mapDomain_iteratedTensorProductPointsContinuousMulEquiv_symm
    (p : ∀ i, WithConv (H i →ₐ[R] A)) (i : ι) :
    BialgHom.mapDomain (includeFactor R H i).hom
      ((iteratedTensorProductPointsContinuousMulEquiv R H A).symm p) = p i := by
  rw [coe_iteratedTensorProductPointsContinuousMulEquiv_symm]
  exact mapDomain_iteratedTensorProductPointsMulEquiv_symm R (CommAlgCat.of R A) H p i

end CommHopfAlgCat
