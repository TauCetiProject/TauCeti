/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Basic

/-!
# A basis of the quotient of a square-zero cycle

The first `n - 1` cycle components form an integral basis modulo the null class.
Their Gram matrix is the negative Cartan matrix of type A.
-/

public section

open Module

namespace TauCeti.IntegralLattice.SquareZeroCycle

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)

/-- The integral basis of `M/ℤδ` formed by the classes of the first `n - 1` cycle components
`D₀, …, D_{n-2}`. -/
noncomputable def cycleQuotientBasis : Basis (Fin (n - 1)) ℤ C.cycleQuotientLattice :=
  C.cycleQuotientIsometryNegZeroSum.symm.carrierBasisEquiv (Fin (n - 1))
    (zeroSumSimpleRootBasis (n - 1))

/-- The basis vector indexed by `k` is the class of `C.comp k`. -/
@[simp]
theorem cycleQuotientBasis_apply (k : Fin (n - 1)) :
    C.cycleQuotientBasis k = C.toCycleQuotient ⟨C.comp (k : ℕ), C.comp_mem_spanSubmodule _⟩ := by
  apply C.cycleQuotientIsometryNegZeroSum.carrierEquiv.injective
  apply Subtype.ext
  apply Subtype.ext
  simp only [cycleQuotientBasis, Isometry.carrierBasisEquiv_apply, Basis.map_apply,
    Isometry.carrierEquiv_symm, LinearEquiv.apply_symm_apply, Isometry.coe_carrierEquiv_apply,
    C.cycleQuotientIsometryNegZeroSum_apply_comp]
  exact coe_zeroSumSimpleRootBasis_apply _ k

/-- The cycle pairing in the component basis is the negative Cartan matrix. -/
@[simp] theorem gramMatrix_cycleQuotientBasis :
    C.cycleQuotientLattice.gramMatrix C.cycleQuotientBasis = -CartanMatrix.A (n - 1) := by
  rw [cycleQuotientBasis, C.cycleQuotientIsometryNegZeroSum.symm.gramMatrix_carrierBasisEquiv,
    gramMatrix_neg, gramMatrix_zeroSumSimpleRootBasis]

end TauCeti.IntegralLattice.SquareZeroCycle
