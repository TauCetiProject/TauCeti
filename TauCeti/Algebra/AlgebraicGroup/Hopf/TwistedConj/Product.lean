/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj
public import TauCeti.Algebra.AlgebraicGroup.Product

/-!
# Twisted conjugacy on the points of a product of affine groups

Let `G₁` and `G₂` be affine groups over `R` with coordinate rings `H` and `H'`. The product
`G₁ × G₂` has the coordinate ring `H ⊗[R] H'`. For an endomorphism `σ` of an `R`-algebra `A`, two
points of `G₁ × G₂` over `A` are `σ`-conjugate when both of their components are. So the
`σ`-conjugacy classes of `(G₁ × G₂)(A)` are the pairs of a class for `G₁` and a class for `G₂`.

For `A` the completed maximal unramified extension of a local field and `σ` its Frobenius, this is
the bijection `B(G₁ × G₂) ≃ B(G₁) × B(G₂)`.

## Main definitions

* `AlgHom.TwistedConjClasses.tensorProductEquiv σ H H'`: the bijection.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §6.5.
-/

public section

open TauCeti.AffineGroup.Product TauCeti.Bialgebra.TensorProduct
open scoped TensorProduct

namespace AlgHom.TwistedConjClasses

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (σ : A →ₐ[R] A)
  (H H' : Type*) [Semiring H] [HopfAlgebra R H] [Semiring H'] [HopfAlgebra R H']

/-- **Twisted conjugacy classes of the points of a product.** The `σ`-conjugacy classes of the
`A`-valued points of the product of the affine groups with coordinate rings `H` and `H'` are the
pairs of a class for `H` and a class for `H'`. -/
noncomputable def tensorProductEquiv :
    σ.TwistedConjClasses (H ⊗[R] H') ≃ σ.TwistedConjClasses H × σ.TwistedConjClasses H' :=
  (MonoidHom.TwistedConjClasses.congr (G := WithConv (H ⊗[R] H' →ₐ[R] A))
    (G' := WithConv (H →ₐ[R] A) × WithConv (H' →ₐ[R] A))
    (τ := (mapValue (H := H) σ).prodMap (mapValue (H := H') σ)) pointsMulEquiv
    (MonoidHom.ext fun f ↦ pointsMulEquiv_mapValue σ f)).trans
    (MonoidHom.TwistedConjClasses.prodEquiv (mapValue (H := H) σ) (mapValue (H := H') σ))

/-- The components of the bijection are induced by the two projections of the product. -/
@[simp]
theorem tensorProductEquiv_apply (c : σ.TwistedConjClasses (H ⊗[R] H')) :
    tensorProductEquiv σ H H' c = (mapDomain σ includeLeft c, mapDomain σ includeRight c) := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  rw [tensorProductEquiv, Equiv.trans_apply, MonoidHom.TwistedConjClasses.congr_mk,
    MonoidHom.TwistedConjClasses.prodEquiv_mk, pointsMulEquiv_apply, mapDomain_mk, mapDomain_mk]

/-- The pair of the classes of `b` and `b'` corresponds to the class of the point with components
`b` and `b'`. -/
@[simp]
theorem tensorProductEquiv_symm_mk (b : WithConv (H →ₐ[R] A)) (b' : WithConv (H' →ₐ[R] A)) :
    (tensorProductEquiv σ H H').symm (.mk _ b, .mk _ b') =
      .mk (mapValue σ) (pointsMulEquiv.symm (b, b')) := by
  rw [tensorProductEquiv, Equiv.symm_trans_apply, MonoidHom.TwistedConjClasses.prodEquiv_symm_mk,
    MonoidHom.TwistedConjClasses.congr_symm_mk]

end AlgHom.TwistedConjClasses
