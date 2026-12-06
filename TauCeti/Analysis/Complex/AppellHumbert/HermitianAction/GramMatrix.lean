/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction
public import TauCeti.Analysis.Matrix.Accretive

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
* `TauCeti.IsHermitianAction.det_gramMatrix_mul`:
  `det (gramMatrix F B b (a₁ * a₂)) = det (gramMatrix F B b a₁) * det (F a₂)`.
* `TauCeti.IsHermitianAction.conj_det_star_eq_det`: `conj (det (F (star c))) = det (F c)`.
* `TauCeti.IsHermitianAction.conj_det_gramMatrix_of_star_eq_neg`: for skew-adjoint `a`,
  `conj (det (gramMatrix F B b a)) = (-1) ^ card ι * det (gramMatrix F B b a)`.
* `TauCeti.IsHermitianAction.conj_det_gramMatrix_pow_of_star_eq_neg`: for skew-adjoint `a` and
  even `n`, `det (gramMatrix F B b a) ^ n` is fixed by complex conjugation.
* `TauCeti.IsHermitianAction.det_neg_gramMatrix_mul`: determinant factorization of
  `-gramMatrix F B b (a * c)` in terms of `conj (det (F (star c)))`.
* `TauCeti.IsHermitianAction.posDef_gramMatrix_star_mul`: `gramMatrix F B b (star a * a)` is
  positive definite whenever `F a` is injective.
* `TauCeti.IsHermitianAction.isStrictlyAccretive_neg_gramMatrix_sub_star_mul`:
  `-gramMatrix F B b ((c - star c) * c)` is strictly accretive whenever `c` commutes with
  `star c` and `F (c - star c)` is injective.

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

/-- Determinant factorization of `gramMatrix F B b (a₁ * a₂)`. -/
theorem det_gramMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (F : R →+* (V →L[ℂ] V))
    (B : V →L[ℝ] V →L[ℂ] ℂ) (b : Basis ι ℂ V) (a₁ a₂ : R) :
    (gramMatrix F B b (a₁ * a₂)).det =
      (gramMatrix F B b a₁).det * LinearMap.det (F a₂ : V →ₗ[ℂ] V) := by
  have : FiniteDimensional ℂ V := Module.Finite.of_basis b
  rw [gramMatrix_mul, Matrix.det_mul, LinearMap.det_toMatrix]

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

/-- If `F a` is injective, then `gramMatrix F B b (star a * a)` is positive definite. -/
theorem posDef_gramMatrix_star_mul {ι : Type*} (b : Basis ι ℂ V) {a : R}
    (ha : Function.Injective (F a)) :
    (gramMatrix F B b (star a * a)).PosDef := by
  refine ⟨h.isHermitian_gramMatrix b (IsSelfAdjoint.star_mul_self a), fun x hx ↦ ?_⟩
  have hv : F a (b.repr.symm x) ≠ 0 := fun h0 ↦
    hx (b.repr.symm.injective (ha (by simpa using h0)))
  -- The quadratic form at finitely supported coordinates `x` is `B (F a v) (F a v)` for
  -- `v = b.repr.symm x`.
  convert h.apply_self_pos hv using 1
  rw [h.apply_map, ← mul_apply_eq_comp, ← map_mul, Basis.repr_symm_apply,
    Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, map_sum, map_smul, sum_apply, h.apply_smul_left]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum, mul_comm, mul_left_comm]

/-- The Gram matrix `gramMatrix F B b 1` of `B` itself is positive definite. -/
theorem posDef_gramMatrix_one {ι : Type*} (b : Basis ι ℂ V) :
    (gramMatrix F B b 1).PosDef := by
  simpa using h.posDef_gramMatrix_star_mul b (a := 1) (by simpa using Function.injective_id)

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
  -- Take determinants of `(gramMatrix F B b (star c))ᴴ = gramMatrix F B b c` and cancel the
  -- nonzero factor `det (gramMatrix F B b 1)`.
  have hdet := congrArg Matrix.det (h.gramMatrix_conjTranspose b (star c))
  rw [star_star, hG (star c), hG c] at hdet
  simpa [Matrix.det_mul, hconj1, mul_comm, (h.posDef_gramMatrix_one b).det_pos.ne'] using hdet

/-- For skew-adjoint `a` (`star a = -a`), conjugation scales `det (gramMatrix F B b a)` by
`(-1) ^ Fintype.card ι`. -/
theorem conj_det_gramMatrix_of_star_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ V) {a : R} (ha : star a = -a) :
    conj (gramMatrix F B b a).det = (-1 : ℂ) ^ Fintype.card ι * (gramMatrix F B b a).det := by
  rw [← RCLike.star_def, ← Matrix.det_conjTranspose, h.gramMatrix_conjTranspose, ha,
    gramMatrix_neg, Matrix.det_neg]

/-- For skew-adjoint `a` (`star a = -a`) and even `n`, the `n`-th power of
`det (gramMatrix F B b a)` is fixed by complex conjugation. -/
theorem conj_det_gramMatrix_pow_of_star_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ V) {a : R} (ha : star a = -a) {n : ℕ} (hn : Even n) :
    conj (gramMatrix F B b a).det ^ n = (gramMatrix F B b a).det ^ n := by
  rw [h.conj_det_gramMatrix_of_star_eq_neg b ha, mul_pow, ← pow_mul,
    (hn.mul_left _).neg_one_pow, one_mul]

/-- Determinant factorization of `-gramMatrix F B b (a * c)` in terms of `F (star c)`. -/
theorem det_neg_gramMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ V) (a c : R) :
    (-gramMatrix F B b (a * c)).det =
      (-1 : ℂ) ^ Fintype.card ι * (gramMatrix F B b a).det *
        conj (LinearMap.det (F (star c) : V →ₗ[ℂ] V)) := by
  rw [Matrix.det_neg, det_gramMatrix_mul, h.conj_det_star_eq_det, mul_assoc]

/-- Whenever `c` commutes with `star c` and `F (c - star c)` is injective, the matrix
`-gramMatrix F B b ((c - star c) * c)` is strictly accretive. -/
theorem isStrictlyAccretive_neg_gramMatrix_sub_star_mul {ι : Type*}
    (b : Basis ι ℂ V) (c : R) (hcomm : Commute c (star c))
    (hκ : Function.Injective (F (c - star c))) :
    (-gramMatrix F B b ((c - star c) * c)).IsStrictlyAccretive := by
  rw [Matrix.isStrictlyAccretive_iff_posDef]
  have hadd : -gramMatrix F B b ((c - star c) * c) +
      (-gramMatrix F B b ((c - star c) * c))ᴴ =
      gramMatrix F B b (star (c - star c) * (c - star c)) := by
    rw [Matrix.conjTranspose_neg, h.gramMatrix_conjTranspose, ← gramMatrix_neg, ← gramMatrix_neg,
      ← gramMatrix_add]
    congr 1
    simp only [star_mul, star_sub, star_star, mul_sub, sub_mul, hcomm.eq]
    abel
  rw [hadd]
  exact h.posDef_gramMatrix_star_mul b hκ

end Hermitian

end TauCeti.IsHermitianAction
