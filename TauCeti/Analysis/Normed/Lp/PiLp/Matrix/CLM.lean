/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Normed.Lp.PiLp.Topology
public import TauCeti.Topology.Algebra.Module.Matrix

/-!
# Matrices as continuous linear maps between `Lᵖ` products

For a matrix `A : Matrix m n R` with `n` finite, over a commutative ring with continuous
addition and multiplication, and for exponents `p q`, the continuous linear map
`TauCeti.matrixCLM p q A` from `PiLp p (fun _ : n ↦ R)` to `PiLp q (fun _ : m ↦ R)` is
`Matrix.mulVecCLM A` transported along the continuous linear equivalences
`PiLp.continuousLinearEquiv` between `PiLp` and the plain product: on `PiLp` the topology is the
product topology for every exponent. Its underlying linear map is Mathlib's
`Matrix.toLpLin p q A`. No condition `1 ≤ p` or `1 ≤ q` is needed.

## Main results

* `TauCeti.matrixCLM`: the continuous linear map `x ↦ A *ᵥ x` from `PiLp p` to `PiLp q`.
* `TauCeti.matrixCLM_def`: it is `Matrix.mulVecCLM A` between the identifications of `PiLp` with
  the plain product.
* `TauCeti.toLinearMap_matrixCLM`: its underlying linear map is `Matrix.toLpLin p q A`.
* `TauCeti.matrixCLM_apply`, `TauCeti.matrixCLM_toLp`, `TauCeti.ofLp_matrixCLM`: evaluation.
* `TauCeti.matrixCLM_eq_toContinuousLinearMap`: over a complete nontrivially normed field it is
  `LinearMap.toContinuousLinearMap (Matrix.toLpLin p q A)`.
* `TauCeti.matrixCLM_one`, `TauCeti.matrixCLM_mul`: identity and composition.
-/

public section

open scoped ENNReal Matrix
open WithLp (toLp ofLp)

namespace TauCeti

variable {R : Type*} [CommRing R] [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]
  {m n o : Type*} [Fintype n]

/-- The matrix `A : Matrix m n R` acting from `PiLp p (fun _ : n ↦ R)` to
`PiLp q (fun _ : m ↦ R)` by `x ↦ A *ᵥ x`, as a continuous linear map: `Matrix.mulVecCLM A`
between the identifications of `PiLp` with the plain product, and the continuous version of
`Matrix.toLpLin p q A`. -/
def matrixCLM (p q : ℝ≥0∞) (A : Matrix m n R) :
    PiLp p (fun _ : n ↦ R) →L[R] PiLp q (fun _ : m ↦ R) :=
  (PiLp.continuousLinearEquiv q R _).symm.toContinuousLinearMap ∘L A.mulVecCLM ∘L
    (PiLp.continuousLinearEquiv p R _).toContinuousLinearMap

variable (p q : ℝ≥0∞)

/-- `matrixCLM p q A` is `Matrix.mulVecCLM A` between the identifications of `PiLp` with the
plain product. -/
theorem matrixCLM_def (A : Matrix m n R) :
    matrixCLM p q A = (PiLp.continuousLinearEquiv q R _).symm.toContinuousLinearMap ∘L
      A.mulVecCLM ∘L (PiLp.continuousLinearEquiv p R _).toContinuousLinearMap :=
  (rfl)

/-- `matrixCLM p q A` acts by `x ↦ A *ᵥ x`. -/
theorem matrixCLM_apply (A : Matrix m n R) (x : PiLp p (fun _ : n ↦ R)) :
    matrixCLM p q A x = toLp q (A *ᵥ ofLp x) := by
  rw [matrixCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, PiLp.coe_continuousLinearEquiv,
    PiLp.coe_symm_continuousLinearEquiv, Matrix.mulVecCLM_apply]

/-- On `toLp p x`, `matrixCLM p q A` acts as `toLp q (A *ᵥ x)`. -/
@[simp] theorem matrixCLM_toLp (A : Matrix m n R) (x : n → R) :
    matrixCLM p q A (toLp p x) = toLp q (A *ᵥ x) := by
  rw [matrixCLM_apply, WithLp.ofLp_toLp]

/-- The coordinates of `matrixCLM p q A x` are those of `A *ᵥ x`. -/
@[simp] theorem ofLp_matrixCLM (A : Matrix m n R) (x : PiLp p (fun _ : n ↦ R)) :
    ofLp (matrixCLM p q A x) = A *ᵥ ofLp x := by
  rw [matrixCLM_apply, WithLp.ofLp_toLp]

/-- The underlying linear map of `matrixCLM p q A` is `Matrix.toLpLin p q A`. -/
@[simp] theorem toLinearMap_matrixCLM [DecidableEq n] (A : Matrix m n R) :
    (matrixCLM p q A : PiLp p (fun _ : n ↦ R) →ₗ[R] PiLp q (fun _ : m ↦ R)) =
      Matrix.toLpLin p q A := by
  ext x : 1
  rw [ContinuousLinearMap.coe_coe, matrixCLM_apply, Matrix.toLpLin_apply]

/-! The algebraic operations are transferred from those of `Matrix.mulVecCLM`. -/

@[simp] theorem matrixCLM_zero :
    matrixCLM p q (0 : Matrix m n R) = 0 := by
  rw [matrixCLM_def, Matrix.mulVecCLM_zero, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero]

@[simp] theorem matrixCLM_add (A B : Matrix m n R) :
    matrixCLM p q (A + B) = matrixCLM p q A + matrixCLM p q B := by
  simp only [matrixCLM_def, Matrix.mulVecCLM_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add]

@[simp] theorem matrixCLM_smul (c : R) (A : Matrix m n R) :
    matrixCLM p q (c • A) = c • matrixCLM p q A := by
  simp only [matrixCLM_def, Matrix.mulVecCLM_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul]

section
variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalAddGroup S] [ContinuousMul S]

@[simp] theorem matrixCLM_neg (A : Matrix m n S) :
    matrixCLM p q (-A) = - matrixCLM p q A := by
  rw [← neg_one_smul S A, matrixCLM_smul, neg_one_smul]

@[simp] theorem matrixCLM_sub (A B : Matrix m n S) :
    matrixCLM p q (A - B) = matrixCLM p q A - matrixCLM p q B := by
  rw [sub_eq_add_neg, matrixCLM_add, matrixCLM_neg, sub_eq_add_neg]

end

theorem matrixCLM_injective :
    Function.Injective (matrixCLM (R := R) (m := m) (n := n) p q) := by
  classical
  intro A B h
  apply (Matrix.toLpLin p q).injective
  simpa only [toLinearMap_matrixCLM] using congrArg ContinuousLinearMap.toLinearMap h

@[simp] theorem matrixCLM_inj {A B : Matrix m n R} :
    matrixCLM p q A = matrixCLM p q B ↔ A = B :=
  (matrixCLM_injective p q).eq_iff

/-- The identity matrix acts as the identity of `PiLp p`. -/
@[simp] theorem matrixCLM_one [DecidableEq n] :
    matrixCLM p p (1 : Matrix n n R) = ContinuousLinearMap.id R _ := by
  ext x : 1
  rw [matrixCLM_apply, Matrix.one_mulVec, WithLp.toLp_ofLp, ContinuousLinearMap.id_apply]

/-- A product of matrices acts as the composition of the factors, through any intermediate
exponent `r`. -/
theorem matrixCLM_mul (r : ℝ≥0∞) [Fintype o] (A : Matrix m n R) (B : Matrix n o R) :
    matrixCLM p q (A * B) = matrixCLM r q A ∘L matrixCLM p r B := by
  ext x : 1
  rw [ContinuousLinearMap.comp_apply, matrixCLM_apply, matrixCLM_apply, matrixCLM_apply,
    WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

/-- Over a complete nontrivially normed field, `matrixCLM p q A` is the continuous linear map
that Mathlib attaches to the linear map `Matrix.toLpLin p q A` on a finite-dimensional space. -/
theorem matrixCLM_eq_toContinuousLinearMap {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [DecidableEq n] (A : Matrix m n 𝕜) :
    matrixCLM p q A = LinearMap.toContinuousLinearMap (Matrix.toLpLin p q A) :=
  ContinuousLinearMap.coe_injective <| by
    rw [toLinearMap_matrixCLM, LinearMap.coe_toContinuousLinearMap]

end TauCeti
