/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear.Basic
public import TauCeti.Algebra.Bialgebra.TensorProduct

/-!
# The semilinear action of a point on functions

Let `G` be an affine group over `R` with coordinate ring `H`, let `σ` be an endomorphism of a
commutative `R`-algebra `A`, and let `b ∈ G(A)`. On functions, that is, on the regular comodule, the
semilinear action of `b` on `A ⊗[R] H` (`TauCeti.Comodule.semilinearEndOfPoint`) is `σ ⊗ id`
followed by right translation by `b`. For a point `(b, b')` of a product `G × G'` the action on the
function `(x, y) ↦ f(x) f'(y)` is the product of the actions of `b` on `f` and of `b'` on `f'`.

This is separate from
`TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear.Basic`, so that the general
theory of the semilinear action does not depend on translations.

## Main results

* `TauCeti.Comodule.semilinearEndOfPoint_regular_apply`: the formula for the action.
* `TauCeti.Comodule.baseChangeTensorAlgEquiv_symm_map_semilinearEndOfPoint`: the action on functions
  on a product of groups.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R H A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] [CommSemiring A]
  [Algebra R A]

/-- **The semilinear action on functions.** On the regular comodule the semilinear action of `b` is
`σ ⊗ id` followed by right translation by the point of `A ⊗[R] H` that `b` defines. -/
theorem semilinearEndOfPoint_regular_apply (σ : A →ₐ[R] A) (b : WithConv (H →ₐ[R] A))
    (x : A ⊗[R] H) :
    semilinearEndOfPoint H σ b x = HopfAlgebra.rightTranslationAlgHom
      (AlgHom.baseChangePointsMulEquiv (K := A) b) (σ.toLinearMap.rTensor H x) := by
  rw [semilinearEndOfPoint_apply, HopfAlgebra.rightTranslationAlgHom_baseChangePointsMulEquiv]

/-- `BialgHom.baseChange_semilinearEndOfPoint_regular` with the scalar extension of the morphism as
a homomorphism of algebras. -/
private theorem map_semilinearEndOfPoint_regular {R H K A : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] [Semiring K] [Bialgebra R K] [CommSemiring A] [Algebra R A] (f : H →ₐc[R] K)
    (σ : A →ₐ[R] A) (b : WithConv (K →ₐ[R] A)) (x : A ⊗[R] H) :
    _root_.Algebra.TensorProduct.map (AlgHom.id A A) f.toAlgHom
        (semilinearEndOfPoint H σ (BialgHom.mapDomain f b) x) =
      semilinearEndOfPoint K σ b
        (_root_.Algebra.TensorProduct.map (AlgHom.id A A) f.toAlgHom x) := by
  have h : f.toLinearMap = f.toAlgHom.toLinearMap := LinearMap.ext (BialgHom.toCoalgHom_apply f)
  simpa only [h, AlgHom.coe_tensorProduct_map_id] using
    f.baseChange_semilinearEndOfPoint_regular σ b x

/-- **The semilinear action on functions on a product.** Let `p` be a point of `G × G'`. The
multiplication `f ⊗ f' ↦ ((x, y) ↦ f(x) f'(y))` intertwines the tensor product of the semilinear
actions of the two components of `p` with the action of `p`. -/
theorem baseChangeTensorAlgEquiv_symm_map_semilinearEndOfPoint {R H H' A : Type*} [CommSemiring R]
    [Semiring H] [Bialgebra R H] [Semiring H'] [Bialgebra R H'] [CommSemiring A] [Algebra R A]
    (σ : A →ₐ[R] A) (p : WithConv (H ⊗[R] H' →ₐ[R] A)) (t : (A ⊗[R] H) ⊗[A] (A ⊗[R] H')) :
    (Algebra.TensorProduct.baseChangeTensorAlgEquiv R A H H').symm (TensorProduct.map
        (semilinearEndOfPoint H σ (BialgHom.mapDomain Bialgebra.TensorProduct.includeLeft p))
        (semilinearEndOfPoint H' σ (BialgHom.mapDomain Bialgebra.TensorProduct.includeRight p))
        t) =
      semilinearEndOfPoint (H ⊗[R] H') σ p
        ((Algebra.TensorProduct.baseChangeTensorAlgEquiv R A H H').symm t) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.map_tmul,
      Algebra.TensorProduct.baseChangeTensorAlgEquiv_symm_tmul_eq_mul,
      ← Bialgebra.TensorProduct.includeLeft_toAlgHom,
      ← Bialgebra.TensorProduct.includeRight_toAlgHom, map_semilinearEndOfPoint_regular,
      isRightComoduleAlgebra_regular.semilinearEndOfPoint_mul]

end TauCeti.Comodule
