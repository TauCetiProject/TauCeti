/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import TauCeti.KnotTheory.Grid.Unblocked

/-!
# Base change for the unblocked grid complex `GC⁻`

Extending scalars from a commutative semiring `F` to an `F`-algebra `R` identifies `R ⊗[F] GC⁻(F)`
with `GC⁻(R)` (`GridChainMinus.baseChangeChainEquiv`), mapping polynomial coefficients along
`algebraMap F R` and scaling by the left tensor factor. Because this identification intertwines the
unblocked differentials (`GridDiagram.baseChangeChainEquiv_comp_baseChange_unblockedDifferential`),
it transfers chain-level kernel and differential arguments from `ZMod 2` to arbitrary
commutative rings of characteristic two.

The restriction of scalar extension to monomial-degree supported submodules lives in
`TauCeti.KnotTheory.Grid.Grading.Unblocked.BaseChange`.

## Main definitions

* `TauCeti.GridChainMinus.baseChangeChainEquiv`: scalar extension of `GC⁻` along `F →+* R`.

## Main results

* `TauCeti.GridChainMinus.baseChangeChainEquiv_tmul`,
  `TauCeti.GridChainMinus.baseChangeChainEquiv_symm_single_monomial`: evaluation of
  `baseChangeChainEquiv` on pure tensors and of its inverse on monomial generators.
* `TauCeti.GridDiagram.baseChangeChainEquiv_comp_baseChange_unblockedDifferential`: scalar
  extension on `GC⁻` intertwines the unblocked differentials.
-/

public section

namespace TauCeti

open MvPolynomial
open scoped TensorProduct

namespace GridChainMinus

section Semiring

variable (n : ℕ) (F R : Type*) [CommSemiring F] [CommSemiring R] [Algebra F R]

/-- Scalar extension of the unblocked chain module `GC⁻` along an algebra map `F →+* R`,
identifying `R ⊗[F] GC⁻(F)` with `GC⁻(R)` by mapping polynomial coefficients along `algebraMap F R`
and scaling by the left tensor factor. -/
noncomputable def baseChangeChainEquiv :
    R ⊗[F] GridChainMinus F n ≃ₗ[R] GridChainMinus R n :=
  (TensorProduct.finsuppRight F R R (MvPolynomial (Fin n) F) (GridState n)).trans
    (Finsupp.mapRange.linearEquiv (MvPolynomial.algebraTensorAlgEquiv F R).toLinearEquiv)

/-- Scalar extension on `GC⁻` sends a pure tensor `r ⊗ₜ[F] c` to `r` times the chain obtained by
mapping every polynomial coefficient along `algebraMap F R`. -/
@[simp]
theorem baseChangeChainEquiv_tmul {n : ℕ} {F R : Type*} [CommSemiring F] [CommSemiring R]
    [Algebra F R] (r : R) (c : GridChainMinus F n) :
    baseChangeChainEquiv n F R (r ⊗ₜ[F] c) =
      r • c.mapRange (MvPolynomial.map (algebraMap F R)) (map_zero _) := by
  ext x
  simp [baseChangeChainEquiv]

/-- The inverse scalar extension on `GC⁻` sends a monomial generator `V^e · x` over `R` to
`1 ⊗ₜ[F]` of the same generator over `F`. -/
@[simp]
theorem baseChangeChainEquiv_symm_single_monomial {n : ℕ} {F R : Type*} [CommSemiring F]
    [CommSemiring R] [Algebra F R] (x : GridState n) (e : Fin n →₀ ℕ) :
    (baseChangeChainEquiv n F R).symm (Finsupp.single x (monomial e 1) : GridChainMinus R n) =
      1 ⊗ₜ[F] (Finsupp.single x (monomial e 1) : GridChainMinus F n) := by
  simp [LinearEquiv.symm_apply_eq]

end Semiring

end GridChainMinus

namespace GridDiagram

/-- Scalar extension on `GC⁻` intertwines the base-changed unblocked differential over `F` with
the unblocked differential over `R`. -/
theorem baseChangeChainEquiv_comp_baseChange_unblockedDifferential {n : ℕ} (G : GridDiagram n)
    (F R : Type*) [CommSemiring F] [CommSemiring R] [Algebra F R] :
    (GridChainMinus.baseChangeChainEquiv n F R).toLinearMap.comp
        (((G.unblockedDifferential F).restrictScalars F).baseChange R) =
      ((G.unblockedDifferential R).restrictScalars R).comp
        (GridChainMinus.baseChangeChainEquiv n F R).toLinearMap := by
  refine ((GridChainMinus.monomialChainBasis (n := n) F).baseChange R).ext fun i ↦ ?_
  simp

end GridDiagram

end TauCeti
