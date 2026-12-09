/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.RationalHomotopy.Polynomial.Homotopy
import TauCeti.Algebra.Homology.Contraction.Linear.TensorProduct

/-!
# Contracting the tensor polynomial interval

Evaluation on `A ⊗ Λ(t, dt)` retracts the inclusion of constant families. In characteristic
zero the interval integral, with the Koszul twist on `A`, contracts the tensor interval
onto `A`. Consequently every evaluation induces a bijection on cohomology.

The contraction uses `PolynomialInterval.linearContraction` and
`LinearContraction.lTensor`, transported through the graded tensor product's module
identification. The coefficient algebra may be noncommutative.
-/

public section

open Polynomial
open scoped TensorProduct

namespace TauCeti.PolynomialInterval

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {dA : A →ₗ[K] A}

/-- Integrate the interval factor from `a` to its variable endpoint, with the Koszul
twist on the coefficient algebra. -/
noncomputable def tensorIntegralFrom (a : K) :
    (𝒜 ᵍ⊗[K] trivSqZeroExtGrading K K[X] K[X]) →ₗ[K]
      (𝒜 ᵍ⊗[K] trivSqZeroExtGrading K K[X] K[X]) :=
  (GradedTensorProduct.of K 𝒜 (trivSqZeroExtGrading K K[X] K[X])).toLinearMap ∘ₗ
    TensorProduct.map ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1) (integralFrom a) ∘ₗ
    (GradedTensorProduct.of K 𝒜 (trivSqZeroExtGrading K K[X] K[X])).symm.toLinearMap

@[simp]
theorem tensorIntegralFrom_tmul (a : K) (x : A) (y : PolynomialInterval K) :
    tensorIntegralFrom (𝒜 := 𝒜) a (x ᵍ⊗ₜ[K] y) =
      (InternalGrading.ofDecomposition 𝒜).koszulTwist 1 x ᵍ⊗ₜ[K] integralFrom a y := by
  simp [tensorIntegralFrom, GradedTensorProduct.tmul]

private noncomputable def intervalTensorContraction [CharZero K]
    (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    LinearContraction
      (dA.rTensor (PolynomialInterval K) +
        TensorProduct.map ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1)
          (derivative' (R := K)).trivSqZeroExtDifferential)
      (dA.rTensor K + TensorProduct.map
        ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1) (0 : Module.End K K)) :=
  (linearContraction a).lTensor (K := InternalGrading.ofDecomposition 𝒜) (by
    rw [LinearMap.isHomogeneous_def]
    intro p x hx
    have hx' : x ∈ 𝒜 p := by
      simpa only [InternalGrading.ofDecomposition_piece] using hx
    simpa only [InternalGrading.ofDecomposition_piece] using hA.map_mem hx')

private theorem tensorRetract_of [CharZero K] (hA : IsDGAlgebra 𝒜 dA) (a : K)
    (v : A ⊗[K] PolynomialInterval K) :
    GradedTensorProduct.of K 𝒜 (trivSqZeroExtGrading K K[X] K[X])
        ((intervalTensorContraction hA a).incl ((intervalTensorContraction hA a).proj v)) =
      dgTensorIncludeLeft hA (isDGAlgebra K)
        (tensorEval hA a (GradedTensorProduct.of K 𝒜
          (trivSqZeroExtGrading K K[X] K[X]) v)) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    simp [intervalTensorContraction, GradedTensorProduct.tmul,
      Algebra.algebraMap_eq_smul_one]
  | add v w hv hw => simp [map_add, hv, hw]

/-- In characteristic zero the interval homotopy contracts every tensor family onto its
constant family at `a`. -/
theorem tensorIntegralFrom_homotopy [CharZero K] (hA : IsDGAlgebra 𝒜 dA) (a : K)
    (z : 𝒜 ᵍ⊗[K] trivSqZeroExtGrading K K[X] K[X]) :
    dgTensorDifferential 𝒜 (trivSqZeroExtGrading K K[X] K[X]) dA
        (derivative' (R := K)).trivSqZeroExtDifferential (tensorIntegralFrom a z) +
      tensorIntegralFrom a (dgTensorDifferential 𝒜 (trivSqZeroExtGrading K K[X] K[X]) dA
        (derivative' (R := K)).trivSqZeroExtDifferential z) =
      z - dgTensorIncludeLeft hA (isDGAlgebra K) (tensorEval hA a z) := by
  let e := GradedTensorProduct.of K 𝒜 (trivSqZeroExtGrading K K[X] K[X])
  let c := intervalTensorContraction hA a
  obtain ⟨v, rfl⟩ := e.surjective z
  have h := congrArg e
    (LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM v)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, map_add, map_sub] at h
  rw [tensorRetract_of] at h
  simpa [tensorIntegralFrom, intervalTensorContraction, c, e,
    dgTensorDifferential_of, LinearMap.rTensor] using h

/-- In characteristic zero the tensor polynomial interval contracts onto its coefficient
DG algebra, with constant inclusion and evaluation at `a`. -/
@[expose]
noncomputable def tensorLinearContraction [CharZero K] (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    LinearContraction
      (dgTensorDifferential 𝒜 (trivSqZeroExtGrading K K[X] K[X]) dA
        (derivative' (R := K)).trivSqZeroExtDifferential) dA where
  incl := (dgTensorIncludeLeft hA (isDGAlgebra K)).toGradedAlgHom.toAlgHom.toLinearMap
  proj := (tensorEval hA a).toGradedAlgHom.toAlgHom.toLinearMap
  homotopy := tensorIntegralFrom a
  dM_comp_incl := LinearMap.ext fun x => ((dgTensorIncludeLeft hA (isDGAlgebra K)).map_d x)
  proj_comp_dM := LinearMap.ext fun x => ((tensorEval hA a).map_d x).symm
  proj_comp_incl := by
    apply LinearMap.ext
    intro x
    change tensorEval hA a (dgTensorIncludeLeft hA (isDGAlgebra K) x) = x
    simp
  dM_comp_homotopy_add_homotopy_comp_dM :=
    LinearMap.ext fun z => tensorIntegralFrom_homotopy hA a z

@[simp]
theorem tensorLinearContraction_incl [CharZero K] (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    (tensorLinearContraction hA a).incl =
      (dgTensorIncludeLeft hA (isDGAlgebra K)).toGradedAlgHom.toAlgHom.toLinearMap := rfl

@[simp]
theorem tensorLinearContraction_proj [CharZero K] (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    (tensorLinearContraction hA a).proj =
      (tensorEval hA a).toGradedAlgHom.toAlgHom.toLinearMap := rfl

@[simp]
theorem tensorLinearContraction_homotopy [CharZero K] (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    (tensorLinearContraction hA a).homotopy = tensorIntegralFrom a := rfl

/-- Every evaluation of the tensor polynomial interval is a quasi-isomorphism in
characteristic zero. -/
theorem tensorEval_cohomologyMap_bijective [CharZero K] (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    Function.Bijective (tensorEval hA a).cohomologyMap := by
  let i := dgTensorIncludeLeft hA (isDGAlgebra K)
  let p := tensorEval hA a
  have hi : Function.LeftInverse i.cohomologyMap p.cohomologyMap := by
    have h := DGAlgHom.cohomologyMap_eq_of_homotopy
      (DGAlgHom.id (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K))) (i.comp p)
      (tensorIntegralFrom a) (fun z => by
        simpa only [DGAlgHom.id_apply, DGAlgHom.comp_apply] using
          (tensorIntegralFrom_homotopy hA a z).symm)
    intro z
    have hz := GradedAlgHom.congr_fun h z
    simpa only [DGAlgHom.cohomologyMap_id, DGAlgHom.cohomologyMap_comp,
      GradedAlgHom.id_apply, GradedAlgHom.comp_apply] using hz.symm
  have hp : Function.RightInverse i.cohomologyMap p.cohomologyMap := by
    have h := congrArg DGAlgHom.cohomologyMap (tensorEval_comp_dgTensorIncludeLeft hA a)
    intro z
    have hz := GradedAlgHom.congr_fun h z
    change (tensorEval hA a).cohomologyMap
      ((dgTensorIncludeLeft hA (isDGAlgebra K)).cohomologyMap z) = z
    simpa only [DGAlgHom.cohomologyMap_comp, DGAlgHom.cohomologyMap_id,
      GradedAlgHom.comp_apply, GradedAlgHom.id_apply] using hz
  exact ⟨hi.injective, hp.surjective⟩

end TauCeti.PolynomialInterval
