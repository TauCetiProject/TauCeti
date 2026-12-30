/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.RightAction
public import TauCeti.LinearAlgebra.Dual.Transfer

/-!
# Equivariance of transfer for module duals

Postcomposition with `t : A →ₗ[k] k` identifies the algebra-valued dual of a left or
right `A`-module with its ground dual. No finiteness hypothesis on the module is required.
For a left module, `LinearMap.homTransferEquiv` uses bijectivity of `x ↦ (a ↦ t (a * x))`.
For a right module it uses the action of `Aᵐᵒᵖ` on `A` and bijectivity of
`x ↦ (op a ↦ t (x * a))`.

A symmetric multiplication pairing makes the comparisons equivariant for the
actions on the duals, even for maps `t` with values in an arbitrary `k`-module.
-/

public section

open MulOpposite

namespace LinearMap

variable {k A M F : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [AddCommMonoid M] [Module k M] [AddCommMonoid F] [Module k F] (t : A →ₗ[k] F)

/-- A symmetric pairing intertwines right multiplication on values with
precomposition by left multiplication on the module. -/
theorem homTransferEquiv_op_smul [Module A M] [IsScalarTower k A M]
    (ht : Function.Bijective (t.smulPairing A)) (hs : ∀ a b, t (a * b) = t (b * a))
    (a : A) (f : M →ₗ[A] A) :
    t.homTransferEquiv ht (op a • f) =
      TauCeti.linearMapOpAction k M F (op a) (t.homTransferEquiv ht f) := by
  ext m
  simp [hs (f m) a]

/-- A symmetric pairing intertwines left multiplication on values with
precomposition by right multiplication on the module. -/
theorem homTransferEquiv_smul [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
    (ht : Function.Bijective (t.smulPairing Aᵐᵒᵖ)) (hs : ∀ a b, t (a * b) = t (b * a))
    (a : A) (f : M →ₗ[Aᵐᵒᵖ] A) :
    t.homTransferEquiv ht (a • f) =
      TauCeti.linearMapRightAction k M F a (t.homTransferEquiv ht f) := by
  ext m
  simp [hs a (f m)]

end LinearMap
