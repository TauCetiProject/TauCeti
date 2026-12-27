/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Equivalence
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Abelianization

/-!
# Tensor automorphisms are represented by the abelianization

Let `H` be a flat Hopf algebra over a noetherian ring `k`, not necessarily commutative, and `A` a
commutative `k`-algebra. The tensor automorphisms of scalar extension to `A` on finitely
generated `H`-comodules are the `A`-points of the commutative Hopf algebra
`H ⧸ Ideal.commutator H`.

## Main declarations

* `TauCeti.Tannaka.fgAbelianizationPointTensorIsoEquiv`: this isomorphism of groups.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.Tannaka

universe u

variable (k H A : Type u) [CommRing k] [IsNoetherianRing k] [Ring H] [HopfAlgebra k H]
variable [Module.Flat k H] [CommRing A] [Algebra k A]

/-- The `A`-points of the abelianization of `H` are the tensor automorphisms of scalar extension
to `A` on finitely generated `H`-comodules. -/
noncomputable def fgAbelianizationPointTensorIsoEquiv :
    WithConv (H ⧸ Ideal.commutator H →ₐ[k] A) ≃*
      Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H A) :=
  (Ideal.commutatorQuotientPointsMulEquiv k H A).trans (fgPointTensorIsoEquiv k H A)

/-- A point of the abelianization acts as the point of `H` that it defines. -/
@[simp]
theorem fgAbelianizationPointTensorIsoEquiv_apply
    (g : WithConv (H ⧸ Ideal.commutator H →ₐ[k] A)) :
    fgAbelianizationPointTensorIsoEquiv k H A g =
      fgPointTensorIso k H A (Ideal.commutatorQuotientPointsMulEquiv k H A g) := by
  rw [fgAbelianizationPointTensorIsoEquiv, MulEquiv.trans_apply, fgPointTensorIsoEquiv_apply]

end TauCeti.Tannaka
