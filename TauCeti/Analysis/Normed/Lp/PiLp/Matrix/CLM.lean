/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Normed.Lp.PiLp.Topology

/-!
# Matrices as continuous linear maps between `Lᵖ` products

For a matrix `A : Matrix m n R` with `n` finite, over a commutative ring with continuous
addition and multiplication, and for exponents `p q`, the continuous linear map
`TauCeti.matrixCLM p q A` from `PiLp p (fun _ : n ↦ R)` to `PiLp q (fun _ : m ↦ R)` is Mathlib's
`Matrix.toLpLin p q A` together with its continuity: on `PiLp` the topology is the product
topology for every exponent, and a linear map out of a finite product is continuous. No
condition `1 ≤ p` or `1 ≤ q` is needed.

## Main results

* `TauCeti.matrixCLM`: the continuous linear map `x ↦ A *ᵥ x` from `PiLp p` to `PiLp q`.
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
  {m n o : Type*} [Fintype n] [DecidableEq n]

/-- The matrix `A : Matrix m n R` acting from `PiLp p (fun _ : n ↦ R)` to
`PiLp q (fun _ : m ↦ R)` by `x ↦ A *ᵥ x`, as a continuous linear map: the continuous version of
`Matrix.toLpLin p q A`. -/
def matrixCLM (p q : ℝ≥0∞) (A : Matrix m n R) :
    PiLp p (fun _ : n ↦ R) →L[R] PiLp q (fun _ : m ↦ R) where
  toLinearMap := Matrix.toLpLin p q A
  cont := (PiLp.continuous_toLp q _).comp <|
    (LinearMap.continuous_on_pi (Matrix.toLin' A)).comp (PiLp.continuous_ofLp p _)

variable (p q : ℝ≥0∞)

/-- The underlying linear map of `matrixCLM p q A` is `Matrix.toLpLin p q A`. -/
@[simp] theorem toLinearMap_matrixCLM (A : Matrix m n R) :
    (matrixCLM p q A : PiLp p (fun _ : n ↦ R) →ₗ[R] PiLp q (fun _ : m ↦ R)) =
      Matrix.toLpLin p q A :=
  (rfl)

/-- `matrixCLM p q A` acts by `x ↦ A *ᵥ x`. -/
theorem matrixCLM_apply (A : Matrix m n R) (x : PiLp p (fun _ : n ↦ R)) :
    matrixCLM p q A x = toLp q (A *ᵥ ofLp x) := by
  rw [← ContinuousLinearMap.coe_coe, toLinearMap_matrixCLM, Matrix.toLpLin_apply]

/-- On `toLp p x`, `matrixCLM p q A` acts as `toLp q (A *ᵥ x)`. -/
@[simp] theorem matrixCLM_toLp (A : Matrix m n R) (x : n → R) :
    matrixCLM p q A (toLp p x) = toLp q (A *ᵥ x) := by
  rw [matrixCLM_apply, WithLp.ofLp_toLp]

/-- The coordinates of `matrixCLM p q A x` are those of `A *ᵥ x`. -/
@[simp] theorem ofLp_matrixCLM (A : Matrix m n R) (x : PiLp p (fun _ : n ↦ R)) :
    ofLp (matrixCLM p q A x) = A *ᵥ ofLp x := by
  rw [matrixCLM_apply, WithLp.ofLp_toLp]

@[simp] theorem matrixCLM_zero :
    matrixCLM p q (0 : Matrix m n R) = 0 :=
  ContinuousLinearMap.coe_injective (map_zero (Matrix.toLpLin p q))

@[simp] theorem matrixCLM_add (A B : Matrix m n R) :
    matrixCLM p q (A + B) = matrixCLM p q A + matrixCLM p q B :=
  ContinuousLinearMap.coe_injective (map_add (Matrix.toLpLin p q) A B)

@[simp] theorem matrixCLM_smul (c : R) (A : Matrix m n R) :
    matrixCLM p q (c • A) = c • matrixCLM p q A :=
  ContinuousLinearMap.coe_injective (map_smul (Matrix.toLpLin p q) c A)

section
variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalAddGroup S] [ContinuousMul S]

@[simp] theorem matrixCLM_neg (A : Matrix m n S) :
    matrixCLM p q (-A) = - matrixCLM p q A :=
  ContinuousLinearMap.coe_injective (map_neg (Matrix.toLpLin p q) A)

@[simp] theorem matrixCLM_sub (A B : Matrix m n S) :
    matrixCLM p q (A - B) = matrixCLM p q A - matrixCLM p q B :=
  ContinuousLinearMap.coe_injective (map_sub (Matrix.toLpLin p q) A B)

end

theorem matrixCLM_injective :
    Function.Injective (matrixCLM (R := R) (m := m) (n := n) p q) := by
  intro A B h
  apply (Matrix.toLpLin p q).injective
  simpa only [toLinearMap_matrixCLM] using congrArg ContinuousLinearMap.toLinearMap h

@[simp] theorem matrixCLM_inj {A B : Matrix m n R} :
    matrixCLM p q A = matrixCLM p q B ↔ A = B :=
  (matrixCLM_injective p q).eq_iff

/-- The identity matrix acts as the identity of `PiLp p`. -/
@[simp] theorem matrixCLM_one : matrixCLM p p (1 : Matrix n n R) = ContinuousLinearMap.id R _ :=
  ContinuousLinearMap.coe_injective <| by
    rw [toLinearMap_matrixCLM, Matrix.toLpLin_one, ContinuousLinearMap.coe_id]

/-- A product of matrices acts as the composition of the factors, through any intermediate
exponent `r`. -/
theorem matrixCLM_mul (r : ℝ≥0∞) [Fintype o] [DecidableEq o] (A : Matrix m n R)
    (B : Matrix n o R) :
    matrixCLM p q (A * B) = matrixCLM r q A ∘L matrixCLM p r B :=
  ContinuousLinearMap.coe_injective <| by
    rw [toLinearMap_matrixCLM, ContinuousLinearMap.toLinearMap_comp, toLinearMap_matrixCLM,
      toLinearMap_matrixCLM, Matrix.toLpLin_mul p r q]

/-- Over a complete nontrivially normed field, `matrixCLM p q A` is the continuous linear map
that Mathlib attaches to the linear map `Matrix.toLpLin p q A` on a finite-dimensional space. -/
theorem matrixCLM_eq_toContinuousLinearMap {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (A : Matrix m n 𝕜) :
    matrixCLM p q A = LinearMap.toContinuousLinearMap (Matrix.toLpLin p q A) :=
  ContinuousLinearMap.coe_injective <| by
    rw [toLinearMap_matrixCLM, LinearMap.coe_toContinuousLinearMap]

end TauCeti
