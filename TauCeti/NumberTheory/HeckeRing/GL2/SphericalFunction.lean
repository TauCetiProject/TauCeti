/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.LowerTriCosets
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Function.Basic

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

## Main results

* `AlgHom.sphericalFunction_diagGL_pow_add_two`: the recurrence.

## References

* I. G. Macdonald, *Spherical functions on a group of p-adic type*, Publ. Ramanujan Inst. 2 (1971),
  Chapter V.
* D. Bump, *Automorphic Forms and Representations*, §4.6.
-/

public section

open Matrix
open scoped Pointwise

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [FaithfulSMul R K] {ϖ : R} {π : Kˣ}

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
