/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Product

/-!
# Points of a product with the multiplicative group

The coordinate ring of `𝔾_m × G`, for an affine monoid scheme `G` with coordinate bialgebra `K` over
`R`, is `R[T;T⁻¹] ⊗[R] K`. A point of `𝔾_m × G` is a pair of a unit and a point of `G`. This file
reads off the unit from the coordinate `T ⊗ 1`.

## Main results

* `TauCeti.MultiplicativeGroup.val_pointsMulEquiv_fst_pointsMulEquiv`: the unit of a point of
  `𝔾_m × G` is its value at `T ⊗ 1`.
-/

public section

open TensorProduct WithConv
open scoped LaurentPolynomial

namespace TauCeti.MultiplicativeGroup

/-- The first component of a point of `𝔾_m × G` is its value at the coordinate of `𝔾_m`. -/
theorem val_pointsMulEquiv_fst_pointsMulEquiv {R K A : Type*} [CommSemiring R] [Semiring K]
    [_root_.Bialgebra R K] [CommSemiring A] [Algebra R A]
    (x : WithConv (R[T;T⁻¹] ⊗[R] K →ₐ[R] A)) :
    (pointsMulEquiv (AffineGroup.Product.pointsMulEquiv x).1 : A) =
      x.ofConv ((LaurentPolynomial.T 1 : R[T;T⁻¹]) ⊗ₜ[R] 1) := by
  rw [← ofConv_T_one, AffineGroup.Product.pointsMulEquiv_apply, BialgHom.mapDomain_apply_apply,
    Bialgebra.TensorProduct.includeLeft_apply]

end TauCeti.MultiplicativeGroup
