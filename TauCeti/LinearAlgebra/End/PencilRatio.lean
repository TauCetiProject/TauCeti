/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Linear pencil ratio operators and determinant ratios

For an endomorphism `B` of an `R`-module `M` with `1 - B` an automorphism `S : M ≃ₗ[R] M`, the
*linear pencil ratio* at `t : R` is `TauCeti.pencilRatio B S t = (1 - t • B) ∘ₗ S.symm.toLinearMap`.
It maps `B v - v` to `t • B v - v` (`TauCeti.pencilRatio_apply_sub_left`), satisfies
`(pencilRatio B S t).det * (1 - B).det = (1 - t • B).det` (`TauCeti.det_pencilRatio_mul_det`), and
over a field gives `(pencilRatio B S t).det = (1 - t • B).det / (1 - B).det`
(`TauCeti.det_pencilRatio`). Given `P : Polynomial k` with `P.eval t = P.eval 0 * (1 - t • B).det`
and `P.eval 1 ≠ 0`, `1 - B` is invertible, `B` has no nonzero fixed points, and coordinate
conjugation yields a matrix of determinant `P.eval t / P.eval 1`.

## Main definitions

* `TauCeti.pencilRatio` (with `pencilRatio_def`, `pencilRatio_apply`): `(1 - t • B) ∘ₗ S.symm`.

## Main results

* `TauCeti.pencilRatio_comp_eq`, `TauCeti.comp_pencilRatio_eq`,
  `TauCeti.pencilRatio_apply_sub_left`, `TauCeti.conj_pencilRatio_apply_sub`: composition with
  `1 - B` and action on `B v - v` and conjugated differences.
* `TauCeti.eq_zero_of_apply_eq_self`: fixed-point rigidity when `1 - B` is an automorphism.
* `TauCeti.det_pencilRatio_mul_det`, `TauCeti.det_pencilRatio`,
  `TauCeti.eval_det_one_sub_X_smul_map_C`: determinant identities and polynomial matrix witness.
* `TauCeti.det_one_sub_ne_zero_of_eval_eq`, `TauCeti.eq_zero_of_apply_eq_of_eval_eq`,
  `TauCeti.det_pencilRatio_eq_eval_div`, `TauCeti.exists_matrix_det_eq_eval_div_mulVec`:
  invertibility, fixed-point vanishing, determinant ratio `P.eval t / P.eval 1`, and coordinate
  matrix realization from a tangent polynomial `P`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/Cohomology/Hodge/FixedPointFormula.lean`
(`New.Variety.IsTangentPoly.hasJacobianRatio_eval_div`, `constIfCoincident`).
-/

public section

namespace TauCeti

section CommRing

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The linear pencil ratio `(1 - t • B) ∘ₗ S.symm.toLinearMap` for an endomorphism `B` and a
linear equivalence `S : M ≃ₗ[R] M` (typically with `S.toLinearMap = 1 - B`). -/
def pencilRatio (B : Module.End R M) (S : M ≃ₗ[R] M) (t : R) : Module.End R M :=
  (1 - t • B) ∘ₗ S.symm.toLinearMap

/-- Unfolding `pencilRatio`. -/
theorem pencilRatio_def (B : Module.End R M) (S : M ≃ₗ[R] M) (t : R) :
    pencilRatio B S t = (1 - t • B) ∘ₗ S.symm.toLinearMap := by rfl

/-- Evaluation formula for `pencilRatio`. -/
@[simp] theorem pencilRatio_apply (B : Module.End R M) (S : M ≃ₗ[R] M) (t : R) (x : M) :
    pencilRatio B S t x = S.symm x - t • B (S.symm x) := by rfl

/-- Composing `pencilRatio B S t` on the right with `1 - B` gives `1 - t • B`. -/
theorem pencilRatio_comp_eq {B : Module.End R M} {S : M ≃ₗ[R] M} (hS : S.toLinearMap = 1 - B)
    (t : R) : pencilRatio B S t ∘ₗ (1 - B) = 1 - t • B := by
  rw [pencilRatio, ← hS, LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.comp_id]

/-- Composing `pencilRatio B S t` on the left with `1 - B` gives `1 - t • B`. -/
theorem comp_pencilRatio_eq {B : Module.End R M} {S : M ≃ₗ[R] M} (hS : S.toLinearMap = 1 - B)
    (t : R) : (1 - B) ∘ₗ pencilRatio B S t = 1 - t • B := by
  have hcomm : (1 - B) ∘ₗ (1 - t • B) = (1 - t • B) ∘ₗ (1 - B) := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, one_apply_eq_self,
      LinearMap.smul_apply, map_sub, map_smul, smul_sub]
    abel
  rw [pencilRatio, ← LinearMap.comp_assoc, hcomm, LinearMap.comp_assoc, ← hS,
    LinearEquiv.comp_symm, LinearMap.comp_id]

/-- `pencilRatio B S t` maps `B v - v` to `t • B v - v`. -/
theorem pencilRatio_apply_sub_left {B : Module.End R M} {S : M ≃ₗ[R] M} (hS : S.toLinearMap = 1 - B)
    (t : R) (v : M) : pencilRatio B S t (B v - v) = t • B v - v := by
  have h : pencilRatio B S t (v - B v) = v - t • B v := by
    simpa using LinearMap.congr_fun (pencilRatio_comp_eq hS t) v
  rw [← neg_sub v (B v), map_neg, h, neg_sub]

/-- If `1 - B` is an automorphism, then `B` has no nonzero fixed points. -/
theorem eq_zero_of_apply_eq_self {B : Module.End R M} {S : M ≃ₗ[R] M} (hS : S.toLinearMap = 1 - B)
    {v : M} (hv : B v = v) : v = 0 := by
  have hker : S v = 0 := by
    rw [← LinearEquiv.coe_toLinearMap, hS, LinearMap.sub_apply, one_apply_eq_self, hv, sub_self]
  exact S.injective (hker.trans (map_zero S).symm)

/-- Conjugating `pencilRatio B S t` by `D : M ≃ₗ[R] N` sends `D (B v) - D v` to
`t • D (B v) - D v`. -/
theorem conj_pencilRatio_apply_sub {B : Module.End R M} {S : M ≃ₗ[R] M}
    (hS : S.toLinearMap = 1 - B) (D : M ≃ₗ[R] N) (t : R) (v : M) :
    (D.toLinearMap ∘ₗ pencilRatio B S t ∘ₗ D.symm.toLinearMap) (D (B v) - D v) =
      t • D (B v) - D v := by
  rw [← map_sub, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, pencilRatio_apply_sub_left hS t v,
    map_sub, map_smul]

/-- Multiplicative determinant identity for `pencilRatio`. -/
theorem det_pencilRatio_mul_det {B : Module.End R M} {S : M ≃ₗ[R] M} (hS : S.toLinearMap = 1 - B)
    (t : R) : (pencilRatio B S t).det * (1 - B).det = (1 - t • B).det := by
  rw [← LinearMap.det_comp, pencilRatio_comp_eq hS]

/-- For a square matrix `A`, `det (1 - X • A)` evaluates at `t` to `det (1 - t • A)`. -/
theorem eval_det_one_sub_X_smul_map_C {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (t : R) :
    ((1 : Matrix n n (Polynomial R)) -
      (Polynomial.X : Polynomial R) • A.map Polynomial.C).det.eval t = (1 - t • A).det := by
  have h := RingHom.map_det (Polynomial.evalRingHom t)
    ((1 : Matrix n n (Polynomial R)) - (Polynomial.X : Polynomial R) • A.map Polynomial.C)
  rw [Polynomial.coe_evalRingHom] at h
  rw [h]; congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, apply_ite (Polynomial.eval t),
    Polynomial.eval_one, Polynomial.eval_zero]

end CommRing

section Field

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- Over a field, `(pencilRatio B S t).det = (1 - t • B).det / (1 - B).det`. -/
theorem det_pencilRatio {B : Module.End k M} {S : M ≃ₗ[k] M} (hS : S.toLinearMap = 1 - B) (t : k) :
    (pencilRatio B S t).det = (1 - t • B).det / (1 - B).det := by
  rw [pencilRatio, LinearMap.det_comp, S.det_coe_symm, hS, div_eq_mul_inv]

/-- If `P.eval t = P.eval 0 * (1 - t • B).det` and `P.eval 1 ≠ 0`, then `(1 - B).det ≠ 0`. -/
theorem det_one_sub_ne_zero_of_eval_eq {B : Module.End k M} {P : Polynomial k}
    (hP : ∀ t : k, P.eval t = P.eval 0 * (1 - t • B).det) (hP₁ : P.eval 1 ≠ 0) :
    (1 - B).det ≠ 0 :=
  fun hzero ↦ hP₁ (by rw [hP 1, one_smul, hzero, mul_zero])

/-- Fixed-point vanishing for `B` from a tangent polynomial `P` with `P.eval 1 ≠ 0`. -/
theorem eq_zero_of_apply_eq_of_eval_eq [Module.Finite k M] {B : Module.End k M} {P : Polynomial k}
    (hP : ∀ t : k, P.eval t = P.eval 0 * (1 - t • B).det) (hP₁ : P.eval 1 ≠ 0)
    {v : M} (hv : B v = v) : v = 0 :=
  eq_zero_of_apply_eq_self (S := (1 - B).equivOfDetNeZero (det_one_sub_ne_zero_of_eval_eq hP hP₁))
    rfl hv

/-- Determinant ratio of `pencilRatio B S t` in terms of a tangent polynomial `P`. -/
theorem det_pencilRatio_eq_eval_div {B : Module.End k M} {S : M ≃ₗ[k] M}
    (hS : S.toLinearMap = 1 - B) {P : Polynomial k}
    (hP : ∀ t : k, P.eval t = P.eval 0 * (1 - t • B).det) (hP₁ : P.eval 1 ≠ 0) (t : k) :
    (pencilRatio B S t).det = P.eval t / P.eval 1 := by
  have hP₀ : P.eval 0 ≠ 0 := fun hzero ↦ hP₁ (by rw [hP 1, hzero, zero_mul])
  rw [det_pencilRatio hS t, hP t, hP 1, one_smul, mul_div_mul_left _ _ hP₀]

/-- Coordinate-matrix realization of `pencilRatio` from a tangent polynomial `P`: for any
`D : M ≃ₗ[k] (Fin d → k)` and `t : k`, there is `N : Matrix (Fin d) (Fin d) k` with
`N.det = P.eval t / P.eval 1` and `t • D (B v) - D v = N.mulVec (D (B v) - D v)`. -/
theorem exists_matrix_det_eq_eval_div_mulVec {d : ℕ} {B : Module.End k M} {P : Polynomial k}
    (hP : ∀ t : k, P.eval t = P.eval 0 * (1 - t • B).det) (hP₁ : P.eval 1 ≠ 0)
    (D : M ≃ₗ[k] (Fin d → k)) (t : k) :
    ∃ N : Matrix (Fin d) (Fin d) k,
      N.det = P.eval t / P.eval 1 ∧ ∀ v : M, t • D (B v) - D v = N.mulVec (D (B v) - D v) := by
  have : Module.Finite k M := Module.Finite.equiv D.symm
  let S : M ≃ₗ[k] M := (1 - B).equivOfDetNeZero (det_one_sub_ne_zero_of_eval_eq hP hP₁)
  refine ⟨(D.toLinearMap ∘ₗ pencilRatio B S t ∘ₗ D.symm.toLinearMap).toMatrix', ?_, fun v ↦ ?_⟩
  · rw [LinearMap.det_toMatrix', LinearMap.det_conj, det_pencilRatio_eq_eval_div rfl hP hP₁ t]
  · rw [LinearMap.toMatrix'_mulVec, conj_pencilRatio_apply_sub rfl D t v]

end Field

end TauCeti
