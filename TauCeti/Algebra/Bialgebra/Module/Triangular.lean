/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.Braiding

import TauCeti.RingTheory.TensorProduct.Comm

/-!
# Triangular R-matrices and the double braiding of bialgebra modules

Let `R` be an R-matrix of a bialgebra `H` over a commutative semiring `k`, with braiding
`c_{M,N} : M ⊗ N → N ⊗ M` on `H`-modules (`TauCeti.BialgebraModule.braiding`). The double braiding
`c_{N,M} ∘ c_{M,N}` is the action of the monodromy `R₂₁ R` on `M ⊗ N`, and the braiding of the
reverse R-matrix `R₂₁⁻¹` is the reversed braiding `c_{N,M}⁻¹`.

So the braiding of a triangular R-matrix, one with `R₂₁ R = 1`, is symmetric:
`c_{N,M} ∘ c_{M,N} = id`. Conversely, the double braiding on the regular module `H ⊗ H` sends
`1 ⊗ 1` to `R₂₁ R`, so `R` is triangular as soon as the double braiding is the identity on two
modules isomorphic to the regular module.

## Main statements

* `TauCeti.BialgebraModule.braiding_reverse`: the braiding of `R₂₁⁻¹` is `c_{N,M}⁻¹`.
* `TauCeti.BialgebraModule.tensorEquiv_braiding_braiding`: on underlying tensor products, the
  double braiding is the action of the monodromy `R₂₁ R`.
* `TauCeti.BialgebraModule.braiding_braiding_of_isTriangular`: a triangular R-matrix has
  `c_{N,M} ∘ c_{M,N} = id`.
* `TauCeti.BialgebraModule.braiding_symm_of_isTriangular`: a triangular R-matrix has
  `c_{M,N}⁻¹ = c_{N,M}`.
* `TauCeti.BialgebraModule.isTriangular_of_braiding_braiding`: an R-matrix is triangular if its
  double braiding is the identity on two copies of the regular module.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Chapter VIII.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 8.3.
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti.BialgebraModule

variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] (r : RMatrix k H)

variable {M N : Type*}
  [AddCommMonoid M] [Module k M] [Module H M] [IsScalarTower k H M]
  [AddCommMonoid N] [Module k N] [Module H N] [IsScalarTower k H N]

variable (M N) in
/-- The braiding `c'_{M,N}` of the reverse R-matrix `R₂₁⁻¹` is the inverse of the braiding
`c_{N,M}` of `R`. -/
@[simp]
theorem braiding_reverse : braiding r.reverse M N = (braiding r N M).symm := by
  refine LinearEquiv.ext fun x => (tensorEquiv k H N M).injective ?_
  rw [tensorEquiv_braiding, tensorEquiv_braiding_symm, comm_tensorPairAction,
    RMatrix.coe_reverse_R, ← Algebra.TensorProduct.comm_toLinearEquiv,
    AlgEquiv.toLinearEquiv_apply, Algebra.TensorProduct.comm_comm]

/-- On the underlying tensor products, the double braiding `c_{N,M} ∘ c_{M,N}` is the action of
the monodromy `R₂₁ R`. -/
theorem tensorEquiv_braiding_braiding (x : Tensor k H M N) :
    tensorEquiv k H M N (braiding r N M (braiding r M N x)) =
      tensorPairAction k M N (r.monodromy : H ⊗[k] H) (tensorEquiv k H M N x) := by
  rw [tensorEquiv_braiding, tensorEquiv_braiding, comm_tensorPairAction, TensorProduct.comm_comm,
    ← Algebra.TensorProduct.comm_toLinearEquiv, AlgEquiv.toLinearEquiv_apply,
    RMatrix.coe_monodromy, map_mul, mul_apply_eq_comp]

/-- The braiding of a triangular R-matrix is symmetric: `c_{N,M} ∘ c_{M,N} = id`. -/
theorem braiding_braiding_of_isTriangular (hr : r.IsTriangular) (x : Tensor k H M N) :
    braiding r N M (braiding r M N x) = x := by
  apply (tensorEquiv k H M N).injective
  rw [tensorEquiv_braiding_braiding, r.isTriangular_iff_monodromy_eq_one.1 hr, Units.val_one,
    map_one, one_apply_eq_self]

/-- The braiding of a triangular R-matrix is symmetric in the form `c_{M,N}⁻¹ = c_{N,M}`. -/
theorem braiding_symm_of_isTriangular (hr : r.IsTriangular) :
    (braiding r M N).symm = braiding r N M := by
  rw [← braiding_reverse, r.reverse_eq_self_iff.2 hr]

/-- An R-matrix is triangular if its double braiding `c_{N,M} ∘ c_{M,N}` is the identity for two
modules `M` and `N` isomorphic to the regular module `H`: evaluated at the element corresponding to
`1 ⊗ 1`, the double braiding is the monodromy `R₂₁ R`. -/
theorem isTriangular_of_braiding_braiding (eM : M ≃ₗ[H] H) (eN : N ≃ₗ[H] H)
    (h : ∀ x : Tensor k H M N, braiding r N M (braiding r M N x) = x) : r.IsTriangular := by
  have hx := congrArg (fun x => TensorProduct.map (eM.toLinearMap.restrictScalars k)
    (eN.toLinearMap.restrictScalars k) (tensorEquiv k H M N x))
    (h (tmul k H (eM.symm 1) (eN.symm 1)))
  simp only [tensorEquiv_braiding_braiding, tensorEquiv_tmul, tensorPairAction_natural,
    TensorProduct.map_tmul, LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, tensorPairAction_eq_mulLeft, LinearMap.mulLeft_apply,
    ← Algebra.TensorProduct.one_def, mul_one] at hx
  exact r.isTriangular_iff_monodromy_eq_one.2 (Units.ext (hx.trans Units.val_one.symm))

end TauCeti.BialgebraModule
