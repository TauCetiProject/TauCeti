/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction

/-!
# Gram matrices of a Hermitian action

Let `h : TauCeti.IsHermitianAction L F B β` be a Hermitian action on a complex normed space `V`,
and let `b : Basis ι ℂ V` be a `ℂ`-basis of `V`. For each `a : R`, the Gram matrix
`gramMatrix F B b a` has `(i, j)`-entry `B (b i) (F a (b j))`.

## Main results

* `TauCeti.IsHermitianAction.gramMatrix`: the matrix `(B (b i) (F a (b j)))_{i, j}`.
* `TauCeti.IsHermitianAction.posDef_gramMatrix_one`: `gramMatrix F B b 1` is positive definite.
* `TauCeti.IsHermitianAction.gramMatrix_conjTranspose`:
  `(gramMatrix F B b a)ᴴ = gramMatrix F B b (star a)`.
* `TauCeti.IsHermitianAction.star_dotProduct_mulVec_gramMatrix`: quadratic form evaluation
  `star x ⬝ᵥ gramMatrix F B b a *ᵥ x = B (b.equivFun.symm x) (F a (b.equivFun.symm x))`.
* `TauCeti.IsHermitianAction.gramMatrix_mul`:
  `gramMatrix F B b (a₁ * a₂) = gramMatrix F B b a₁ * LinearMap.toMatrix b b (F a₂)`.
* `TauCeti.IsHermitianAction.conj_det_star_eq_det`: `conj (det (F (star c))) = det (F c)`.

## Provenance

Adapted from the Gram-matrix linear-algebra lemmas in
`grh/src/Lib/Shimura/GoodReduction/GaussSums.lean` in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from a commutative domain and `Module.finBasis` to an arbitrary `StarRing R` and any
finite `ℂ`-basis `b : Basis ι ℂ V`.
-/

public section

open Complex Matrix Module
open scoped ComplexConjugate ComplexOrder

namespace TauCeti.IsHermitianAction

section Basic

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [Ring R]

/-- The Gram matrix `(B (b i) (F a (b j)))_{i, j}` associated to `F`, `B`, a `ℂ`-basis `b`, and an
element `a : R`. -/
noncomputable def gramMatrix {ι : Type*} (F : R →+* (V →L[ℂ] V)) (B : V →L[ℝ] V →L[ℂ] ℂ)
    (b : Basis ι ℂ V) (a : R) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ B (b i) (F a (b j))

/-- Entry formula for `IsHermitianAction.gramMatrix`. -/
@[simp]
theorem gramMatrix_apply {ι : Type*} (F : R →+* (V →L[ℂ] V)) (B : V →L[ℝ] V →L[ℂ] ℂ)
    (b : Basis ι ℂ V) (a : R) (i j : ι) :
    gramMatrix F B b a i j = B (b i) (F a (b j)) :=
  (rfl)

/-- `gramMatrix F B b` sends `0` to the zero matrix. -/
@[simp]
theorem gramMatrix_zero {ι : Type*} (F : R →+* (V →L[ℂ] V)) (B : V →L[ℝ] V →L[ℂ] ℂ)
    (b : Basis ι ℂ V) : gramMatrix F B b 0 = 0 := by
  ext i j; simp [gramMatrix_apply]

/-- `gramMatrix F B b` is additive in the ring element. -/
@[simp]
theorem gramMatrix_add {ι : Type*} (F : R →+* (V →L[ℂ] V)) (B : V →L[ℝ] V →L[ℂ] ℂ)
    (b : Basis ι ℂ V) (a₁ a₂ : R) :
    gramMatrix F B b (a₁ + a₂) = gramMatrix F B b a₁ + gramMatrix F B b a₂ := by
  ext i j; simp [gramMatrix_apply]

/-- `gramMatrix F B b` commutes with subtraction of ring elements. -/
@[simp]
theorem gramMatrix_sub {ι : Type*} (F : R →+* (V →L[ℂ] V)) (B : V →L[ℝ] V →L[ℂ] ℂ)
    (b : Basis ι ℂ V) (a₁ a₂ : R) :
    gramMatrix F B b (a₁ - a₂) = gramMatrix F B b a₁ - gramMatrix F B b a₂ := by
  ext i j; simp [gramMatrix_apply]

/-- Negating the ring element negates `gramMatrix F B b`. -/
@[simp]
theorem gramMatrix_neg {ι : Type*} (F : R →+* (V →L[ℂ] V)) (B : V →L[ℝ] V →L[ℂ] ℂ)
    (b : Basis ι ℂ V) (a : R) : gramMatrix F B b (-a) = -gramMatrix F B b a := by
  ext i j; simp [gramMatrix_apply]

/-- Right multiplication on `gramMatrix F B b` factors through the matrix of `F a₂` in `b`. -/
theorem gramMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (F : R →+* (V →L[ℂ] V))
    (B : V →L[ℝ] V →L[ℂ] ℂ) (b : Basis ι ℂ V) (a₁ a₂ : R) :
    gramMatrix F B b (a₁ * a₂) =
      gramMatrix F B b a₁ * LinearMap.toMatrix b b (F a₂ : V →ₗ[ℂ] V) := by
  ext i j
  simp only [gramMatrix_apply, Matrix.mul_apply, map_mul, mul_apply_eq_comp]
  conv_lhs => rw [← b.sum_repr (F a₂ (b j)), map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [LinearMap.toMatrix_apply, map_smul, smul_eq_mul, mul_comm]

end Basic

section Hermitian

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  [Ring R] [StarRing R] {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ} {β : R}
  (h : IsHermitianAction L F B β)

include h

/-- Taking the conjugate transpose of `gramMatrix F B b a` applies `star` to `a`. -/
theorem gramMatrix_conjTranspose {ι : Type*} (b : Basis ι ℂ V) (a : R) :
    (gramMatrix F B b a)ᴴ = gramMatrix F B b (star a) := by
  ext i j
  rw [Matrix.conjTranspose_apply, gramMatrix_apply, gramMatrix_apply, RCLike.star_def,
    h.conj_apply, h.apply_map]

/-- Evaluation of the quadratic form `star x ⬝ᵥ gramMatrix F B b a *ᵥ x`. -/
theorem star_dotProduct_mulVec_gramMatrix {ι : Type*} [Fintype ι] (b : Basis ι ℂ V) (a : R)
    (x : ι → ℂ) :
    star x ⬝ᵥ gramMatrix F B b a *ᵥ x = B (b.equivFun.symm x) (F a (b.equivFun.symm x)) := by
  rw [Basis.equivFun_symm_apply, map_sum, map_sum]
  simp only [sum_apply, dotProduct, mulVec, gramMatrix_apply, Pi.star_apply, RCLike.star_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [h.apply_smul_left, mul_comm]

/-- For self-adjoint `a`, `gramMatrix F B b a` is Hermitian. -/
theorem isHermitian_gramMatrix {ι : Type*} (b : Basis ι ℂ V) {a : R} (ha : IsSelfAdjoint a) :
    (gramMatrix F B b a).IsHermitian := by
  rw [Matrix.IsHermitian, h.gramMatrix_conjTranspose, ha.star_eq]

/-- The Gram matrix `gramMatrix F B b 1` of `B` itself is positive definite. -/
theorem posDef_gramMatrix_one {ι : Type*} [Finite ι] (b : Basis ι ℂ V) :
    (gramMatrix F B b 1).PosDef :=
  have := Fintype.ofFinite ι
  Matrix.PosDef.of_dotProduct_mulVec_pos (h.isHermitian_gramMatrix b (IsSelfAdjoint.one R))
    fun x hx ↦ by
      rw [h.star_dotProduct_mulVec_gramMatrix, map_one, one_apply_eq_self]
      exact h.apply_self_pos fun h0 ↦ hx (b.equivFun.symm.injective (by simpa using h0))

/-- For a Hermitian action, `conj (det (F (star c))) = det (F c)`. -/
theorem conj_det_star_eq_det (c : R) :
    conj (LinearMap.det (F (star c) : V →ₗ[ℂ] V)) = LinearMap.det (F c : V →ₗ[ℂ] V) := by
  by_cases hfin : Module.Finite ℂ V
  swap
  · simp [LinearMap.det_eq_one_of_not_module_finite hfin]
  let b : Basis (Fin (Module.finrank ℂ V)) ℂ V := Module.finBasis ℂ V
  -- Write `gramMatrix F B b a = G₁ * toMatrix (F a)` with `G₁ = gramMatrix F B b 1`.
  have hG (a : R) : gramMatrix F B b a =
      gramMatrix F B b 1 * LinearMap.toMatrix b b (F a : V →ₗ[ℂ] V) := by
    simpa only [one_mul] using gramMatrix_mul F B b 1 a
  have hconj1 : conj (gramMatrix F B b 1).det = (gramMatrix F B b 1).det := by
    rw [← RCLike.star_def, ← Matrix.det_conjTranspose,
      h.isHermitian_gramMatrix b (IsSelfAdjoint.one R)]
  -- Taking determinants of `(gramMatrix F B b (star c))ᴴ = gramMatrix F B b c`.
  have key : (gramMatrix F B b 1).det * conj (LinearMap.det (F (star c) : V →ₗ[ℂ] V)) =
      (gramMatrix F B b 1).det * LinearMap.det (F c : V →ₗ[ℂ] V) := by
    have hdet := congrArg Matrix.det (h.gramMatrix_conjTranspose b (star c))
    rw [star_star, Matrix.det_conjTranspose, hG (star c), hG c, Matrix.det_mul, Matrix.det_mul,
      RCLike.star_def, map_mul, LinearMap.det_toMatrix, LinearMap.det_toMatrix, hconj1] at hdet
    exact hdet
  exact mul_left_cancel₀ (h.posDef_gramMatrix_one b).det_pos.ne' key

end Hermitian

end TauCeti.IsHermitianAction
