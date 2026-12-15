/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RingTheory.Semisimple.DetPoly
import Mathlib.Algebra.CharP.Lemmas

/-!
# Examples of the classification of modules by determinant polynomials

* In characteristic `p`, the field `k` acting by scalars on `k ^ p` and on `0` gives two modules
  with the same (zero) trace function. Their determinant polynomials, with respect to the basis
  `1` of `k`, are `X ^ p` and `1`. Traces do not classify modules in positive characteristic, while
  determinant polynomials do (`IsSemisimpleModule.nonempty_linearEquiv_iff_detPoly_eq`).
* For the matrix algebra `M₂(R)` over a commutative ring `R`, with its basis of matrix units, the
  determinant polynomial of the standard module `R²` is the generic determinant
  `X₀₀ X₁₁ - X₀₁ X₁₀`, and that of two copies of the standard module is its square. When `R` is a
  field, `M₂(R)` is a noncommutative simple algebra and `R²` is its simple module, whose
  determinant polynomial is therefore the generic `2 × 2` determinant.
-/

public section

open Module MvPolynomial

namespace TauCeti.DetPolyClassifyExamples

section CharP

variable (k : Type*) [Field k] (p : ℕ)

/-- In characteristic `p`, the trace of a scalar `a` on `k ^ p` is zero, as it is on `0`. -/
theorem trace_lsmul_fin_eq [CharP k p] (a : k) :
    LinearMap.trace k (Fin p → k) (Algebra.lsmul k k (Fin p → k) a) =
      LinearMap.trace k (Fin 0 → k) (Algebra.lsmul k k (Fin 0 → k) a) := by
  have h : ∀ n, Algebra.lsmul k k (Fin n → k) a = a • LinearMap.id := fun n ↦ by
    ext
    simp
  simp [h, LinearMap.trace_id]

/-- For `p ≠ 0`, the scalar modules `k ^ p` and `0` have different determinant polynomials,
`X ^ p` and `1`. In characteristic `p` they have the same traces (`trace_lsmul_fin_eq`), so by
`IsSemisimpleModule.nonempty_linearEquiv_iff_detPoly_eq` the determinant polynomial separates two
modules that traces do not. -/
theorem detPoly_lsmul_fin_ne [NeZero p] :
    (Algebra.lsmul k k (Fin p → k)).toLinearMap.detPoly (Basis.singleton Unit k) ≠
      (Algebra.lsmul k k (Fin 0 → k)).toLinearMap.detPoly (Basis.singleton Unit k) := by
  have h : (Algebra.lsmul k k (Fin p → k)).toLinearMap =
      (LinearMap.id : k →ₗ[k] k).smulRight (LinearMap.id : Module.End k (Fin p → k)) := by
    ext
    simp
  rw [h, LinearMap.detPoly_smulRight_id, LinearMap.detPoly_of_subsingleton]
  intro hp
  have := congrArg (eval 0) hp
  simp [NeZero.ne p] at this

end CharP

section Matrix

variable (R : Type*) [CommRing R]

/-- The determinant polynomial of the standard module `R²` of `M₂(R)`, with respect to the basis
of matrix units, is the generic determinant `X₀₀ X₁₁ - X₀₁ X₁₀`. -/
theorem detPoly_toLin' :
    LinearMap.detPoly (Matrix.toLin' : Matrix (Fin 2) (Fin 2) R ≃ₗ[R] _).toLinearMap
        (Matrix.stdBasis R (Fin 2) (Fin 2)) =
      X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0) := by
  rw [LinearMap.detPoly_eq_det_sum_X_smul,
    ← LinearMap.det_toMatrix (Algebra.TensorProduct.basis _ (Pi.basisFun R (Fin 2))),
    Matrix.det_fin_two]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.stdBasis_eq_single]

/-- The determinant polynomial of two copies of the standard module of `M₂(R)`, on which a
matrix acts diagonally on `R² × R²`, is the square of the generic determinant. -/
theorem detPoly_prodMap_toLin' :
    LinearMap.detPoly (LinearMap.prodMapLinear R (Fin 2 → R) (Fin 2 → R) (Fin 2 → R) (Fin 2 → R) R
        ∘ₗ (Matrix.toLin'.toLinearMap.prod Matrix.toLin'.toLinearMap))
        (Matrix.stdBasis R (Fin 2) (Fin 2)) =
      (X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0)) ^ 2 := by
  rw [sq, ← detPoly_toLin']
  exact LinearMap.detPoly_eq_mul_of_exact _ _ LinearMap.inl_injective Function.Exact.inl_snd
    LinearMap.snd_surjective (fun _ ↦ by ext <;> simp) (fun _ ↦ by ext <;> simp)

end Matrix

end TauCeti.DetPolyClassifyExamples
