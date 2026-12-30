/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Equivalence
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Abelianization

/-!
# Tensor automorphisms as points of the abelianization

Let `H` be a flat Hopf algebra over a commutative noetherian ring `k`. The algebra `H` need not
be commutative. For a commutative semiring `A` with a `k`-algebra structure, the tensor
automorphisms of scalar extension to `A` on finitely generated `H`-comodules are the `A`-points
of the commutative Hopf algebra
`H ⧸ TauCeti.commutatorIdeal H`.

## Main declarations

* `TauCeti.Tannaka.fgAbelianizationPointTensorIsoEquiv`: this isomorphism of groups.
* `TauCeti.Tannaka.fgAbelianizationPointTensorIsoEquiv_mapValue`: the isomorphism commutes
  with change of the value algebra.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.Tannaka

universe u

variable (k H A : Type u) [CommRing k] [IsNoetherianRing k] [Ring H] [HopfAlgebra k H]
variable [Module.Flat k H] [CommSemiring A] [Algebra k A]

/-- The `A`-points of the abelianization of `H` are the tensor automorphisms of scalar extension
to `A` on finitely generated `H`-comodules. -/
noncomputable def fgAbelianizationPointTensorIsoEquiv :
    WithConv (H ⧸ TauCeti.commutatorIdeal H →ₐ[k] A) ≃*
      Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H A) :=
  (TauCeti.commutatorIdealQuotientPointsMulEquiv k H A).trans (fgPointTensorIsoEquiv k H A)

/-- A point of the abelianization acts as the point of `H` that it defines. -/
@[simp]
theorem fgAbelianizationPointTensorIsoEquiv_apply
    (g : WithConv (H ⧸ TauCeti.commutatorIdeal H →ₐ[k] A)) :
    fgAbelianizationPointTensorIsoEquiv k H A g =
      fgPointTensorIso k H A (TauCeti.commutatorIdealQuotientPointsMulEquiv k H A g) := by
  rw [fgAbelianizationPointTensorIsoEquiv, MulEquiv.trans_apply, fgPointTensorIsoEquiv_apply]

/-- The inverse reconstructs a point and factors it through the abelianization. -/
@[simp]
theorem fgAbelianizationPointTensorIsoEquiv_symm_apply
    (η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H A)) :
    (fgAbelianizationPointTensorIsoEquiv k H A).symm η =
      (commutatorIdealQuotientPointsMulEquiv k H A).symm (reconstructedPoint k H A η) := by
  rw [fgAbelianizationPointTensorIsoEquiv, MulEquiv.symm_trans_apply,
    fgPointTensorIsoEquiv_symm_apply]

/-- The identification of tensor automorphisms with points is natural in the value algebra. -/
theorem fgAbelianizationPointTensorIsoEquiv_mapValue
    (B : Type u) [CommSemiring B] [Algebra k B] (φ : A →ₐ[k] B)
    (g : WithConv (H ⧸ commutatorIdeal H →ₐ[k] A)) :
    tensorAutMapValue k H A B φ (fgAbelianizationPointTensorIsoEquiv k H A g) =
      fgAbelianizationPointTensorIsoEquiv k H B (AlgHom.mapValue φ g) := by
  rw [fgAbelianizationPointTensorIsoEquiv_apply, fgAbelianizationPointTensorIsoEquiv_apply,
    tensorAutMapValue_fgPointTensorIso, commutatorIdealQuotientPointsMulEquiv_mapValue]

end TauCeti.Tannaka
