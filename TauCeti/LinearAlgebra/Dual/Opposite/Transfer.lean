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
`x ↦ (op a ↦ t (x * a))`. For a perfect multiplication pairing, these follow from
`LinearMap.bijective_smulPairing_of_isPerfPair` and
`LinearMap.bijective_smulPairing_op_of_isPerfPair`, respectively.

A symmetric multiplication pairing makes the comparisons equivariant for the
actions on the duals, even for maps `t` with values in an arbitrary `k`-module.
-/

public section

open MulOpposite

namespace LinearMap

/-- A perfect multiplication pairing identifies `A` with the ground dual of `Aᵐᵒᵖ`
by sending `x` to the functional `op a ↦ t (x * a)`. -/
theorem bijective_smulPairing_op_of_isPerfPair {k A : Type*} [CommSemiring k]
    [Semiring A] [Algebra k A] (t : A →ₗ[k] k) [((mul k A).compr₂ t).IsPerfPair] :
    Function.Bijective (t.smulPairing Aᵐᵒᵖ) := by
  convert (opLinearEquiv k (M := A)).symm.dualMap.bijective.comp
    (IsPerfPair.bijective_left ((mul k A).compr₂ t)) using 1
  ext x a
  simp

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
