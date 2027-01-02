/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.LowerTriCosets
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Function.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Spherical functions of `GL₂` along the powers of `diag(π, 1)`

Let `R` be a commutative ring embedded in a commutative ring `K`, let `ϖ ∈ R` generate a maximal
ideal whose residue ring `R ⧸ ϖ` has `q` elements, and let the image `π` of `ϖ` in `K` be a unit.
Let `U` be the image of `GL₂(R)` in `GL₂(K)` and `t = diag(π, 1)`.

Let `φ` be the spherical function of a character of the Hecke algebra of `(GL₂(K), U)` over a
semifield in which the numbers of left cosets in the double cosets of `U` are nonzero. It satisfies

`q φ(t ^ (m + 2)) + φ(π) φ(t ^ m) = (q + 1) φ(t) φ(t ^ (m + 1))`,

where `φ(π)` is the value at the scalar matrix `π`. This is the functional equation of `φ` for the
double coset `U t U`, which consists of the `q` left cosets of `!![π, b; 0, 1]` and the left coset
of `diag(1, π)`.

If `ϖ` is not a unit, then the elements `!![1, b; 0, 1] t ^ m`, for `m : ℕ` and `b` in a set of
representatives of `R ⧸ ϖ ^ m`, lie in distinct left cosets of `Z U`, where `Z` is the centre. All
the `q ^ m` elements belonging to `m` lie in the double coset of `t ^ m`. So if `φ` is
complex-valued with `|φ(z)| = 1` for all `z ∈ Z`, then `|φ| ^ 2` is a function on `GL₂(K) ⧸ Z U`,
and its sum is at least the sum of `q ^ m |φ(t ^ m)| ^ 2` over `m`.

## Main results

* `AlgHom.sphericalFunction_diagGL_pow_add_two`: the recurrence.
* `TauCeti.transvectionUnit_mul_diagGL_pow_inv_mul_mem_center_sup_integralGL_iff`: two
  elements `!![1, b; 0, 1] t ^ m` and `!![1, c; 0, 1] t ^ n` lie in the same left coset of `Z U` if
  and only if `m = n` and `b ≡ c` modulo `ϖ ^ m`.

## References

* I. G. Macdonald, *Spherical functions on a group of p-adic type*, Publ. Ramanujan Inst. 2 (1971),
  Chapter V.
* D. Bump, *Automorphic Forms and Representations*, §4.6.
-/

public section

open Matrix
open scoped Pointwise

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [FaithfulSMul R K] {ϖ : R} {π : Kˣ}

namespace TauCeti

omit [FaithfulSMul R K] in
/-- For `b ∈ R`, the matrix `t ^ m * !![1, b; 0, 1]` is `!![1, π ^ m * b; 0, 1] * t ^ m`, where
`t = diag(π, 1)` and `π` is the image of `ϖ ∈ R`. -/
theorem diagGL_pow_mul_transvectionUnit_algebraMap (hπ : algebraMap R K ϖ = π) (m : ℕ) (b : R) :
    GeneralLinearGroup.diagonal ![π, 1] ^ m *
        transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (algebraMap R K b) =
      transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (algebraMap R K (ϖ ^ m * b)) *
        GeneralLinearGroup.diagonal ![π, 1] ^ m := by
  rw [← map_pow, ← mul_inv_eq_iff_eq_mul, diagGL_mul_transvectionUnit_mul_inv]
  simp [hπ]

/-- **Distinct cosets of `Z GL₂(R)`.** Let `ϖ` be a nonunit whose image `π` in `K` is a unit, and
let `t = diag(π, 1)`. For `b, c ∈ R`, the left cosets of `!![1, b; 0, 1] * t ^ m` and
`!![1, c; 0, 1] * t ^ n` for the product of the centre of `GL₂(K)` and `GL₂(R)` are equal if and
only if `m = n` and `b ≡ c` modulo `ϖ ^ m`. -/
theorem transvectionUnit_mul_diagGL_pow_inv_mul_mem_center_sup_integralGL_iff (hϖ : ¬ IsUnit ϖ)
    (hπ : algebraMap R K ϖ = π) {m n : ℕ} {b c : R} :
    (transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (algebraMap R K b) *
          GeneralLinearGroup.diagonal ![π, 1] ^ m)⁻¹ *
        (transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (algebraMap R K c) *
          GeneralLinearGroup.diagonal ![π, 1] ^ n) ∈
      Subgroup.center (GL (Fin 2) K) ⊔ HeckeRing.GLn.integralGL R K (Fin 2) ↔
    m = n ∧ c - b ∈ Ideal.span {ϖ ^ m} := by
  refine ⟨fun h ↦ ?_, ?_⟩
  swap
  · rintro ⟨rfl, hbc⟩
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 hbc
    obtain rfl : c = b + ϖ ^ m * d := by rw [← hd, add_sub_cancel]
    -- `!![1, c; 0, 1] * t ^ m = !![1, b; 0, 1] * t ^ m * !![1, d; 0, 1]`
    rw [map_add, transvectionUnit_add, mul_assoc,
      ← diagGL_pow_mul_transvectionUnit_algebraMap hπ, ← mul_assoc (transvectionUnit _ _),
      inv_mul_cancel_left]
    exact Subgroup.mem_sup_right (HeckeRing.GLn.transvectionUnit_algebraMap_mem_integralGL _ _)
  obtain ⟨z, hz, _, ⟨k, rfl⟩, hzk⟩ := Subgroup.mem_sup_of_normal_left.1 h
  rw [GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨u, rfl⟩ := hz
  rw [eq_inv_mul_iff_mul_eq] at hzk
  -- the entries of `!![π ^ m, b; 0, 1] * (u • k) = !![π ^ n, c; 0, 1]`
  obtain ⟨⟨h00, h01⟩, h10, h11⟩ :
      ((π : K) ^ m * (u * algebraMap R K (k 0 0)) +
            algebraMap R K b * (u * algebraMap R K (k 1 0)) = (π : K) ^ n ∧
          (π : K) ^ m * (u * algebraMap R K (k 0 1)) +
            algebraMap R K b * (u * algebraMap R K (k 1 1)) = algebraMap R K c) ∧
        k 1 0 = 0 ∧ u * algebraMap R K (k 1 1) = 1 := by
    have he (i j : Fin 2) := congr($hzk i j)
    simpa [← map_pow, Matrix.mul_apply, coe_transvectionUnit_eq_one_add_single] using he
  have hinj := FaithfulSMul.algebraMap_injective R K
  have hdiag : ϖ ^ m * k 0 0 = ϖ ^ n * k 1 1 := hinj <| by
    simp only [h10, map_mul, map_pow, map_zero, hπ] at h00 ⊢
    linear_combination algebraMap R K (k 1 1) * h00 - (π : K) ^ m * algebraMap R K (k 0 0) * h11
  have hoff : k 1 1 * (c - b) = ϖ ^ m * k 0 1 := hinj <| by
    simp only [map_mul, map_pow, map_sub, hπ]
    linear_combination (π : K) ^ m * algebraMap R K (k 0 1) * h11 +
      algebraMap R K b * algebraMap R K (k 1 1) * h11 - algebraMap R K (k 1 1) * h01
  have hdet : IsUnit (k 0 0 * k 1 1) := by
    simpa [Matrix.det_fin_two, h10] using isUnits_det_units k
  obtain ⟨hk0, hk1⟩ := IsUnit.mul_iff.1 hdet
  -- a power of `ϖ` times a unit is not divisible by a higher power of `ϖ`
  have hle {i j : ℕ} {x y : R} (hx : IsUnit x) (hxy : ϖ ^ i * x = ϖ ^ j * y) : j ≤ i := by
    by_contra! hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    refine hϖ (isUnit_of_dvd_unit ⟨ϖ ^ d * y, hinj ?_⟩ hx)
    refine (π ^ i).isUnit.mul_left_cancel ?_
    have h := congrArg (algebraMap R K) hxy
    simp only [map_mul, map_pow, hπ, Units.val_pow_eq_pow_val] at h ⊢
    linear_combination h
  exact ⟨(hle hk1 hdiag.symm).antisymm (hle hk0 hdiag),
    Ideal.mem_span_singleton.2 <| hk1.dvd_mul_left.1 ⟨_, hoff⟩⟩

end TauCeti

namespace AlgHom

open TauCeti

variable {A : Type*} [Semifield A] [FiniteStabilizerOrbits (GL (Fin 2) K)
  (GL (Fin 2) K ⧸ HeckeRing.GLn.integralGL R K (Fin 2))]
  (χ : (HeckeRing.GLn.integralGL R K (Fin 2)).HeckeFunctionAlgebra A →ₐ[A] A)

/-- **The recurrence of a spherical function of `GL₂`.** Let `ϖ R` be a maximal ideal, `π` the image
of `ϖ` in `K` and `q` the number of elements of `R ⧸ ϖ`. If the numbers of left cosets in the double
cosets of `GL₂(R)` are nonzero in `A`, the values of a spherical function `φ` at the powers of
`t = diag(π, 1)` satisfy
`q φ(t ^ (m + 2)) + φ(π) φ(t ^ m) = (q + 1) φ(t) φ(t ^ (m + 1))`. -/
theorem sphericalFunction_diagGL_pow_add_two [(Ideal.span {ϖ}).IsMaximal]
    (hK : ∀ g : GL (Fin 2) K, ((ConjAct.toConjAct g • HeckeRing.GLn.integralGL R K (Fin 2)).relIndex
      (HeckeRing.GLn.integralGL R K (Fin 2)) : A) ≠ 0)
    (hπ : algebraMap R K ϖ = π) (m : ℕ) :
    Nat.card (R ⧸ Ideal.span {ϖ}) *
          χ.sphericalFunction (GeneralLinearGroup.diagonal ![π, 1] ^ (m + 2)) +
        χ.sphericalFunction (GeneralLinearGroup.scalar (Fin 2) π) *
          χ.sphericalFunction (GeneralLinearGroup.diagonal ![π, 1] ^ m) =
      (Nat.card (R ⧸ Ideal.span {ϖ}) + 1) *
        (χ.sphericalFunction (GeneralLinearGroup.diagonal ![π, 1]) *
          χ.sphericalFunction (GeneralLinearGroup.diagonal ![π, 1] ^ (m + 1))) := by
  have hsys := isCosetSystem_diagGL_upperTriangular_out (K := K) hπ
  have := hsys.finite_of_isFiniteRelIndex
  have : _root_.Finite (R ⧸ Ideal.span {ϖ}) := Finite.of_injective _ (Option.some_injective _)
  have := Fintype.ofFinite (R ⧸ Ideal.span {ϖ})
  have h := χ.sum_sphericalFunction_mul_of_isCosetSystem hK
    (GeneralLinearGroup.diagonal ![π, 1] ^ (m + 1)) hsys
  -- the coset of `diag(1, π)` contributes the value at `t ^ (m + 1) * diag(1, π) = π * t ^ m`
  have hnone : GeneralLinearGroup.diagonal ![π, 1] ^ (m + 1) * GeneralLinearGroup.diagonal ![1, π] =
      GeneralLinearGroup.scalar (Fin 2) π * GeneralLinearGroup.diagonal ![π, 1] ^ m := by
    rw [← diagGL_const, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    ext i
    fin_cases i <;> simp [pow_succ']
  -- the other cosets contribute the value at `t ^ (m + 2)`
  have hsome (b : R) : χ.sphericalFunction (GeneralLinearGroup.diagonal ![π, 1] ^ (m + 1) *
      (transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (algebraMap R K b) *
        GeneralLinearGroup.diagonal ![π, 1])) =
      χ.sphericalFunction (GeneralLinearGroup.diagonal ![π, 1] ^ (m + 2)) := by
    rw [← mul_assoc, diagGL_pow_mul_transvectionUnit_algebraMap hπ, mul_assoc, ← pow_succ]
    exact χ.biInvariant_sphericalFunction.mul_left _
      (HeckeRing.GLn.transvectionUnit_algebraMap_mem_integralGL _ _)
  rw [Fintype.sum_option, Option.elim_none, hnone, relIndex_diagGL_two hπ,
    χ.sphericalFunction_mul_of_mem_normalizer
      (Subgroup.center_le_normalizer _ (scalar_mem_center π))] at h
  simp only [Option.elim_some, hsome, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, Nat.cast_add_one] at h
  rw [add_comm, h, mul_comm (χ.sphericalFunction (_ ^ (m + 1)))]

end AlgHom
