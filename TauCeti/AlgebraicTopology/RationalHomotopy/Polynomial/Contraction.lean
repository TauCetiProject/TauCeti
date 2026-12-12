/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.RationalHomotopy.PathObject
public import TauCeti.Algebra.Homology.Contraction.Linear.Basic

/-!
# Contraction data for the tensor polynomial interval

Package the contraction already proved in `PathObject.lean` as a native
`LinearContraction`, with constant inclusion, evaluation and the signed interval
integral. The homotopy formula, integral and quasi-isomorphisms are the native
polynomial path-object results; this file provides their contraction data interface.
-/

public section

open Polynomial

namespace TauCeti.PolynomialInterval

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {dA : A →ₗ[K] A} [CharZero K]

/-- The native polynomial path-object homotopy, packaged with its constant inclusion
and evaluation as contraction data. -/
@[expose]
noncomputable def tensorLinearContraction (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    LinearContraction
      (dgTensorDifferential 𝒜 (trivSqZeroExtGrading K K[X] K[X]) dA
        (derivative' (R := K)).trivSqZeroExtDifferential) dA where
  incl := (dgTensorIncludeLeft hA (isDGAlgebra K)).toGradedAlgHom.toAlgHom.toLinearMap
  proj := (tensorEval hA a).toGradedAlgHom.toAlgHom.toLinearMap
  homotopy := tensorIntegralFrom 𝒜 a
  dM_comp_incl := LinearMap.ext fun x => (dgTensorIncludeLeft hA (isDGAlgebra K)).map_d x
  proj_comp_dM := LinearMap.ext fun x => ((tensorEval hA a).map_d x).symm
  proj_comp_incl := by
    apply LinearMap.ext
    intro x
    change tensorEval hA a (dgTensorIncludeLeft hA (isDGAlgebra K) x) = x
    simp
  dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun z =>
    dgTensorDifferential_tensorIntegralFrom_add_tensorIntegralFrom_dgTensorDifferential hA a z

@[simp]
theorem tensorLinearContraction_incl (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    (tensorLinearContraction hA a).incl =
      (dgTensorIncludeLeft hA (isDGAlgebra K)).toGradedAlgHom.toAlgHom.toLinearMap := rfl

@[simp]
theorem tensorLinearContraction_proj (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    (tensorLinearContraction hA a).proj =
      (tensorEval hA a).toGradedAlgHom.toAlgHom.toLinearMap := rfl

@[simp]
theorem tensorLinearContraction_homotopy (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    (tensorLinearContraction hA a).homotopy = tensorIntegralFrom 𝒜 a := rfl

end TauCeti.PolynomialInterval
