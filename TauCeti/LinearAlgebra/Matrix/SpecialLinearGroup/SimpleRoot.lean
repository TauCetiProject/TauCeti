/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.SimpleRoot
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Transvection
import TauCeti.Algebra.BigOperators.Fin.ConsecutivePairs

/-!
# The simple roots on the special linear group

Let `R` be a commutative ring. A tuple `b` of units of `R` consists of the values `tⱼ / tⱼ₊₁` of the
simple roots at a diagonal matrix `t` of determinant one exactly when `∏ⱼ bⱼ ^ (j + 1)` is an
`(n + 1)`-th power. So the quotient of `(Rˣ)ⁿ` by the values of the simple roots on `SLₙ₊₁(R)` is
`Rˣ ⧸ (Rˣ)ⁿ⁺¹`.

## Main declarations

* `TauCeti.UpperUnitriangularGroup.comap_toGL_simpleRootSubgroup`: the simple root subgroups of
  `GLₙ₊₁(R)` restrict to transvection subgroups of `SLₙ₊₁(R)`.
* `Matrix.SpecialLinearGroup.mem_simpleRootValues_range_toGL_iff`: the values of the simple roots
  on `SLₙ₊₁(R)`.
* `Matrix.SpecialLinearGroup.quotientSimpleRootValuesEquiv`: the quotient of `(Rˣ)ⁿ` by these values
  is `Rˣ ⧸ (Rˣ)ⁿ⁺¹`.
-/

public section

open Matrix TauCeti

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The simple root subgroups of `GLₙ₊₁(R)` restrict to the transvection subgroups of
`SLₙ₊₁(R)`. -/
theorem TauCeti.UpperUnitriangularGroup.comap_toGL_simpleRootSubgroup (i : Fin n) :
    (simpleRootSubgroup R i).comap SpecialLinearGroup.toGL =
      (SpecialLinearGroup.transvectionHom (A := R) i.castSucc_lt_succ.ne).range := by
  ext g
  simp only [Subgroup.mem_comap, mem_simpleRootSubgroup_iff, MonoidHom.mem_range,
    Multiplicative.exists, SpecialLinearGroup.transvectionHom_apply, toAdd_ofAdd,
    ← toGL_transvection_eq_transvectionUnit, SpecialLinearGroup.toGL_injective.eq_iff]

namespace Matrix.SpecialLinearGroup

/-- A tuple `b` consists of the values of the simple roots at an upper-triangular element of
`SLₙ₊₁(R)` exactly when `∏ⱼ bⱼ ^ (j + 1)` is an `(n + 1)`-th power. -/
theorem mem_simpleRootValues_range_toGL_iff {b : Fin n → Rˣ} :
    b ∈ (toGL : SpecialLinearGroup (Fin (n + 1)) R →* _).range.simpleRootValues ↔
      ∏ j, b j ^ (j + 1 : ℕ) ∈ (powMonoidHom (n + 1) : Rˣ →* Rˣ).range := by
  simp only [Subgroup.mem_simpleRootValues_iff, range_toGL_eq_ker_det, MonoidHom.mem_ker,
    UpperTriangularGroup.det_coe_eq_prod_diag]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨(UpperTriangularGroup.diag g (Fin.last n))⁻¹, ?_⟩
    rw [← Fin.prod_castSucc_div_succ_pow_mul] at hg
    simpa [inv_pow] using inv_eq_of_mul_eq_one_left hg
  · rintro ⟨c, hc⟩
    obtain ⟨t, ht⟩ := UpperTriangularGroup.exists_simpleRootHom_diagonalHom_eq b
    have ht' (j : Fin n) : t j.castSucc / t j.succ = b j := by
      simpa using congrFun ht j
    -- rescale `t` so that the determinant becomes one
    let s : Fin (n + 1) → Rˣ := fun j ↦ (c * t (Fin.last n))⁻¹ * t j
    have hs (j : Fin n) : s j.castSucc / s j.succ = b j := by
      simp only [s, mul_div_mul_left_eq_div, ht']
    refine ⟨UpperTriangularGroup.diagonalHom s, ?_, funext fun j ↦ by simp [hs]⟩
    rw [UpperTriangularGroup.diag_diagonalHom, ← Fin.prod_castSucc_div_succ_pow_mul]
    simp only [hs, ← hc, powMonoidHom_apply, ← mul_pow, s]
    simp

variable (R n) in
/-- The homomorphism `b ↦ ∏ⱼ bⱼ ^ (j + 1)` to `Rˣ ⧸ (Rˣ)ⁿ⁺¹`. -/
private def weightHom : (Fin n → Rˣ) →* Rˣ ⧸ (powMonoidHom (n + 1) : Rˣ →* Rˣ).range where
  toFun b := ((∏ j, b j ^ (j + 1 : ℕ) : Rˣ) : Rˣ ⧸ _)
  map_one' := by simp
  map_mul' a b := by simp [mul_pow, Finset.prod_mul_distrib]

private theorem weightHom_apply (b : Fin n → Rˣ) :
    weightHom R n b = ((∏ j, b j ^ (j + 1 : ℕ) : Rˣ) : Rˣ ⧸ _) :=
  rfl

private theorem weightHom_surjective : Function.Surjective (weightHom R n) := by
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  cases n with
  | zero =>
    -- every unit is a first power
    refine ⟨1, ?_⟩
    rw [map_one, eq_comm, QuotientGroup.eq_one_iff]
    exact ⟨x, by simp⟩
  | succ n =>
    refine ⟨Pi.mulSingle 0 x, ?_⟩
    rw [weightHom_apply, Fintype.prod_eq_single 0 fun j hj ↦ by simp [Pi.mulSingle_eq_of_ne hj]]
    simp

private theorem simpleRootValues_range_toGL_eq_ker :
    (toGL : SpecialLinearGroup (Fin (n + 1)) R →* _).range.simpleRootValues =
      (weightHom R n).ker := by
  ext b
  rw [mem_simpleRootValues_range_toGL_iff, MonoidHom.mem_ker, weightHom_apply,
    QuotientGroup.eq_one_iff]

variable (R n) in
/-- The quotient of `(Rˣ)ⁿ` by the values of the simple roots on the upper-triangular elements of
`SLₙ₊₁(R)` is `Rˣ ⧸ (Rˣ)ⁿ⁺¹`, by sending the class of `b` to the class of `∏ⱼ bⱼ ^ (j + 1)`. -/
noncomputable def quotientSimpleRootValuesEquiv :
    ((Fin n → Rˣ) ⧸
        (toGL : SpecialLinearGroup (Fin (n + 1)) R →* _).range.simpleRootValues) ≃*
      Rˣ ⧸ (powMonoidHom (n + 1) : Rˣ →* Rˣ).range :=
  QuotientGroup.liftEquiv _ weightHom_surjective simpleRootValues_range_toGL_eq_ker

@[simp]
theorem quotientSimpleRootValuesEquiv_mk (b : Fin n → Rˣ) :
    quotientSimpleRootValuesEquiv R n b = ((∏ j, b j ^ (j + 1 : ℕ) : Rˣ) : Rˣ ⧸ _) := by
  rw [quotientSimpleRootValuesEquiv, QuotientGroup.liftEquiv_coe, weightHom_apply]

end Matrix.SpecialLinearGroup
