/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Coordinate equivalence for self-adjoint matrices

For a linearly ordered index type `n`, a self-adjoint `n × n` matrix over a star module `K` is
uniquely determined by its self-adjoint diagonal entries `i ↦ A i i` and its strict
upper-triangular entries `(i, j) ↦ A i j` (`i < j`), via conjugate reflection below the diagonal.

## Main declarations

* `Matrix.selfAdjointCoordinatesEquiv`: the `R`-linear equivalence
  `selfAdjoint.submodule R (Matrix n n K) ≃ₗ[R] (n → selfAdjoint K) ×`
  `({p : n × n // p.1 < p.2} → K)`.
* `RCLike.selfAdjointEquivReal`: the `ℝ`-linear equivalence `selfAdjoint 𝕜 ≃ₗ[ℝ] ℝ` for any
  `RCLike 𝕜`.
-/

public section

namespace Matrix

/-- Linear equivalence decomposing a self-adjoint matrix over a linearly ordered index type into
its self-adjoint diagonal entries and its strict upper-triangular entries. -/
def selfAdjointCoordinatesEquiv (R : Type*) [Semiring R] [StarMul R] [TrivialStar R]
    {n K : Type*} [LinearOrder n] [AddCommGroup K] [StarAddMonoid K]
    [Module R K] [StarModule R K] :
    selfAdjoint.submodule R (Matrix n n K) ≃ₗ[R]
      (n → selfAdjoint K) × ({p : n × n // p.1 < p.2} → K) where
  toFun A :=
    (fun i ↦ ⟨A.val i i, (Matrix.isHermitian_iff_isSelfAdjoint.mpr A.property).apply i i⟩,
      fun p ↦ A.val p.val.1 p.val.2)
  invFun x :=
    ⟨Matrix.of fun i j ↦
      if hij : i < j then x.2 ⟨(i, j), hij⟩
      else if hji : j < i then star (x.2 ⟨(j, i), hji⟩)
      else (x.1 i).val, by
      refine Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.IsHermitian.ext fun i j ↦ ?_)
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.not_gt]
      · simp [(x.1 i).property.star_eq]
      · simp [h, h.not_gt]⟩
  left_inv A := Subtype.ext <| by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h]
    · simp
    · simpa [h, h.not_gt] using (Matrix.isHermitian_iff_isSelfAdjoint.mpr A.property).apply i j
  right_inv x := Prod.ext
    (funext fun i ↦ Subtype.ext (by simp))
    (funext fun p ↦ by simp [p.property])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Simp

variable {R n K : Type*} [Semiring R] [StarMul R] [TrivialStar R]
  [LinearOrder n] [AddCommGroup K] [StarAddMonoid K] [Module R K] [StarModule R K]

@[simp]
theorem selfAdjointCoordinatesEquiv_apply_fst
    (A : selfAdjoint.submodule R (Matrix n n K)) (i : n) :
    ((selfAdjointCoordinatesEquiv R A).1 i : K) = A.val i i := by
  rfl

@[simp]
theorem selfAdjointCoordinatesEquiv_apply_snd
    (A : selfAdjoint.submodule R (Matrix n n K)) (p : {p : n × n // p.1 < p.2}) :
    (selfAdjointCoordinatesEquiv R A).2 p = A.val p.val.1 p.val.2 := by
  rfl

@[simp]
theorem coe_selfAdjointCoordinatesEquiv_symm_apply_diag
    (x : (n → selfAdjoint K) × ({p : n × n // p.1 < p.2} → K)) (i : n) :
    ((selfAdjointCoordinatesEquiv R).symm x : Matrix n n K) i i = (x.1 i : K) := by
  simp [selfAdjointCoordinatesEquiv]

@[simp]
theorem coe_selfAdjointCoordinatesEquiv_symm_apply_of_lt
    (x : (n → selfAdjoint K) × ({p : n × n // p.1 < p.2} → K)) {i j : n} (h : i < j) :
    ((selfAdjointCoordinatesEquiv R).symm x : Matrix n n K) i j = x.2 ⟨(i, j), h⟩ := by
  simp [selfAdjointCoordinatesEquiv, h]

@[simp]
theorem coe_selfAdjointCoordinatesEquiv_symm_apply_of_gt
    (x : (n → selfAdjoint K) × ({p : n × n // p.1 < p.2} → K)) {i j : n} (h : j < i) :
    ((selfAdjointCoordinatesEquiv R).symm x : Matrix n n K) i j = star (x.2 ⟨(j, i), h⟩) := by
  simp [selfAdjointCoordinatesEquiv, h, h.not_gt]

end Simp

end Matrix

namespace RCLike

/-- The `ℝ`-linear equivalence between self-adjoint elements of an `RCLike` field and `ℝ`. -/
def selfAdjointEquivReal (𝕜 : Type*) [RCLike 𝕜] : selfAdjoint 𝕜 ≃ₗ[ℝ] ℝ where
  toFun x := RCLike.re x.val
  invFun r := ⟨(r : 𝕜), by rw [selfAdjoint.mem_iff, RCLike.star_def, RCLike.conj_ofReal]⟩
  left_inv x := Subtype.ext (RCLike.conj_eq_iff_re.mp x.property)
  right_inv r := RCLike.ofReal_re r
  map_add' x y := map_add RCLike.re x.val y.val
  map_smul' r x := by simp [RCLike.smul_re]

@[simp]
theorem selfAdjointEquivReal_apply {𝕜 : Type*} [RCLike 𝕜] (x : selfAdjoint 𝕜) :
    selfAdjointEquivReal 𝕜 x = RCLike.re x.val := by
  rfl

@[simp]
theorem coe_selfAdjointEquivReal_symm_apply {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) :
    ((selfAdjointEquivReal 𝕜).symm r : 𝕜) = (r : 𝕜) := by
  rfl

end RCLike
