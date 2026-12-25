/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Topology.Algebra.PointTopology.Functoriality
public import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# The point topology on a product of affine groups

For bialgebras `H₁` and `H₂` over `R` and a commutative topological `R`-algebra `A`, the points of
`Spec (H₁ ⊗[R] H₂)` with values in `A` are the pairs of points of `Spec H₁` and `Spec H₂`
(`TauCeti.AffineGroup.Product.pointsMulEquiv`). This file shows that this identification is an
isomorphism of topological monoids for the point topology, so that for Hopf algebras it is the
isomorphism of topological groups `(G₁ × G₂)(A) ≃ G₁(A) × G₂(A)`.

The forward map is the pair of precompositions with the two tensor inclusions, which are
continuous. The inverse sends a pair `(x, y)` to the point `a ⊗ₜ b ↦ x a * y b`, whose values on
pure tensors depend continuously on `(x, y)`; this determines continuity on all of `H₁ ⊗[R] H₂`.

## Main declarations

* `TauCeti.AffineGroup.Product.pointsContinuousMulEquiv`: points of `Spec (H₁ ⊗[R] H₂)` are pairs
  of points, as topological monoids.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Prop. 2.1, p. 2 (compatibility of the point topology with fibre products).
-/

public section

open TensorProduct WithConv TauCeti.PointTopology

namespace TauCeti.AffineGroup.Product

open _root_.TauCeti.Bialgebra.TensorProduct

variable {R H₁ H₂ A : Type*} [CommSemiring R]
  [Semiring H₁] [Semiring H₂] [_root_.Bialgebra R H₁] [_root_.Bialgebra R H₂]
  [CommSemiring A] [Algebra R A] [TopologicalSpace A] [IsTopologicalSemiring A]

variable (R H₁ H₂ A) in
/-- The points of `Spec (H₁ ⊗[R] H₂)` with values in a topological algebra `A` are the pairs of
points of `Spec H₁` and `Spec H₂`, as topological monoids for the convolution product and the point
topology. This is `TauCeti.AffineGroup.Product.pointsMulEquiv` with its continuity in both
directions; for Hopf algebras it is the isomorphism of topological groups
`(G₁ × G₂)(A) ≃ G₁(A) × G₂(A)`. -/
noncomputable def pointsContinuousMulEquiv :
    WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A) ≃ₜ* WithConv (H₁ →ₐ[R] A) × WithConv (H₂ →ₐ[R] A) where
  toMulEquiv := pointsMulEquiv
  continuous_toFun :=
    ((BialgHom.continuous_mapDomain includeLeft).prodMk
      (BialgHom.continuous_mapDomain includeRight)).congr fun f ↦ (pointsMulEquiv_apply f).symm
  continuous_invFun := by
    refine (continuous_induced_rng.2 (continuous_of_continuous_tmul
      (fun p : WithConv (H₁ →ₐ[R] A) × WithConv (H₂ →ₐ[R] A) ↦
        Algebra.TensorProduct.productMap p.1.ofConv p.2.ofConv) fun a b ↦ ?_)).congr
      fun p ↦ (pointsMulEquiv_symm_apply p).symm
    simp only [Algebra.TensorProduct.productMap_apply_tmul]
    exact ((continuous_eval_ofConv (k := R) (R := A) a).comp continuous_fst).fun_mul
      ((continuous_eval_ofConv (k := R) (R := A) b).comp continuous_snd)

/-- As a function, `pointsContinuousMulEquiv` is `pointsMulEquiv`. -/
theorem coe_pointsContinuousMulEquiv :
    ⇑(pointsContinuousMulEquiv R H₁ H₂ A) = ⇑(pointsMulEquiv (R := R) (H₁ := H₁) (H₂ := H₂)) :=
  (rfl)

/-- `pointsContinuousMulEquiv` restricts a point to the two tensor factors. -/
@[simp]
theorem pointsContinuousMulEquiv_apply (f : WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A)) :
    pointsContinuousMulEquiv R H₁ H₂ A f =
      (BialgHom.mapDomain includeLeft f, BialgHom.mapDomain includeRight f) :=
  pointsMulEquiv_apply f

/-- The inverse of `pointsContinuousMulEquiv` is the tensor-product product map. -/
@[simp]
theorem pointsContinuousMulEquiv_symm_apply
    (p : WithConv (H₁ →ₐ[R] A) × WithConv (H₂ →ₐ[R] A)) :
    (pointsContinuousMulEquiv R H₁ H₂ A).symm p =
      toConv (Algebra.TensorProduct.productMap p.1.ofConv p.2.ofConv) :=
  pointsMulEquiv_symm_apply p

end TauCeti.AffineGroup.Product
