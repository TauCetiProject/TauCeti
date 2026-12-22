/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Order.WellFoundedSet
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Nonsingular matrices with rows from a separating set

Let `R : S →+* D` be a ring homomorphism from a commutative ring `S` to a nontrivial
non-associative semiring `D`, and let `X : Set (d → S)` be a set of vectors over `S` indexed by a
finite type `d`. Suppose `X` separates vectors modulo `R` in the sense that whenever `t : d → S`
satisfies `R (t ⬝ᵥ x) = 0` for all `x ∈ X`, we have `R (t i) = 0` for all `i : d`. Then there
exists a square matrix `N : Matrix d d S` whose rows all lie in `X` and whose determinant has
nonzero image `R N.det ≠ 0` (`Matrix.exists_map_det_ne_zero_of_forall_dotProduct_eq_zero`).

The proof picks a matrix `N` with `R N.det ≠ 0` maximizing the set `{k | N k ∈ X}` of rows lying
in `X` (starting from the identity matrix). If some row `k` is not in `X`, replacing row `k` by
any `x ∈ X` produces a matrix with strictly more rows in `X`, so `R` kills its determinant
`((N.adjugate · k) ⬝ᵥ x)`. By the separation hypothesis `R` kills the entire `k`-th column of
`N.adjugate`, contradicting `R N.det ≠ 0` via the cofactor expansion along row `k`.

Conversely, when `D` is a commutative ring and `R N.det` is a non-zero-divisor, any `t : d → S`
with `R (t ⬝ᵥ N k) = 0` for all `k` satisfies `R (t i) = 0` for all `i`
(`Matrix.forall_map_eq_zero_of_map_det_mem_nonZeroDivisors`). Over an integral domain `D`,
separation modulo `R` is therefore equivalent to the existence of a square matrix with rows in `X`
and `R N.det ≠ 0` (`Matrix.exists_map_det_ne_zero_iff`).

## Main results

* `Matrix.exists_map_det_ne_zero_of_forall_dotProduct_eq_zero`: a separating set `X ⊆ d → S`
  modulo `R : S →+* D` contains the rows of a matrix `N` with `R N.det ≠ 0`.
* `Matrix.exists_map_det_ne_zero_and_mulVec_eq_linearMap`: functional-row form for a separating
  family of `S`-linear functionals `f : ι → (A →ₗ[S] S)` applied to rows of a matrix `Q` over an
  `S`-algebra `A`.
* `Matrix.exists_map_det_ne_zero_cols_of_forall_dotProduct_eq_zero`: the column version.
* `Matrix.exists_det_ne_zero_of_forall_dotProduct_eq_zero`,
  `Matrix.exists_det_ne_zero_cols_of_forall_dotProduct_eq_zero`: specializations to `R = id`.
* `Matrix.forall_map_eq_zero_of_map_det_mem_nonZeroDivisors`: converse when `R N.det` is a
  non-zero-divisor in a commutative ring `D`.
* `Matrix.exists_map_det_ne_zero_iff`, `Matrix.exists_det_ne_zero_iff`: equivalence between
  separation and the existence of a matrix with rows in `X` and nonzero (mapped) determinant over
  an integral domain.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean` (`New.Lift.Chart.exists_det_ne_zero` and
`exists_det_ne_zero_and_mulVec_eq_coord`), generalized to `[NonAssocSemiring D]` and complemented
with the column form, `R = id` specializations, and the integral-domain equivalence.
-/

public section

namespace Matrix

variable {d S : Type*} [Fintype d] [DecidableEq d] [CommRing S]

/-- Let `R : S →+* D` be a homomorphism from a commutative ring to a nontrivial non-associative
semiring and `X` a set of vectors over `S`. If `R (t ⬝ᵥ x) = 0` for all `x ∈ X` forces
`R (t i) = 0` for all `i`, then some square matrix `N` with rows in `X` has `R N.det ≠ 0`. -/
theorem exists_map_det_ne_zero_of_forall_dotProduct_eq_zero {D : Type*} [NonAssocSemiring D]
    [Nontrivial D] (R : S →+* D) (X : Set (d → S))
    (hsep : ∀ t : d → S, (∀ x ∈ X, R (t ⬝ᵥ x) = 0) → ∀ i : d, R (t i) = 0) :
    ∃ N : Matrix d d S, R N.det ≠ 0 ∧ ∀ k : d, N k ∈ X := by
  -- Among matrices with `R N.det ≠ 0`, choose one maximizing the set of rows lying in `X`.
  obtain ⟨N, hN, hmax⟩ := exists_maximalFor_of_wellFoundedGT
    (fun N : Matrix d d S ↦ R N.det ≠ 0) (fun N ↦ {k | N k ∈ X}) ⟨1, by simp⟩
  refine ⟨N, hN, fun k ↦ by_contra fun hk ↦ hN ?_⟩
  -- If row `k` is not in `X`, column `k` of `N.adjugate` pairs to `0` with every `x ∈ X` under `R`,
  -- since the dot product is `det (N.updateRow k x)` and `N.updateRow k x` has more rows in `X`.
  have hkill (x : d → S) (hx : x ∈ X) : R ((N.adjugate · k) ⬝ᵥ x) = 0 := by
    by_contra hne
    have hdet : R (N.updateRow k x).det ≠ 0 := by
      rwa [det_updateRow_eq_dotProduct_adjugate]
    have hsub : {l | N l ∈ X} ⊆ {l | N.updateRow k x l ∈ X} := fun l hl ↦ by
      by_cases hlk : l = k
      · exact hlk ▸ by simpa using hx
      · simpa [updateRow_ne hlk] using hl
    exact hk (hmax hdet hsub (by simpa using hx))
  have hcol : ∀ i : d, R (N.adjugate i k) = 0 := hsep (N.adjugate · k) hkill
  simp [N.det_eq_sum_mul_adjugate_row k, hcol]

/-- If a family of `S`-linear functionals `f : ι → (A →ₗ[S] S)` separates vectors modulo
`R : S →+* D` after multiplication by `Q : Matrix d d A`, then some square matrix `N` over `S`
with `R N.det ≠ 0` has `(N *ᵥ t) k = f (σ k) ((Q *ᵥ (algebraMap S A ∘ t)) (τ k))`. -/
theorem exists_map_det_ne_zero_and_mulVec_eq_linearMap {A D ι : Type*}
    [Semiring A] [Algebra S A] [NonAssocSemiring D] [Nontrivial D]
    (R : S →+* D) (f : ι → (A →ₗ[S] S)) (Q : Matrix d d A)
    (hsep : ∀ t : d → S,
      (∀ (i : ι) (j : d), R (f i ((Q *ᵥ (algebraMap S A ∘ t)) j)) = 0) →
      ∀ k : d, R (t k) = 0) :
    ∃ (N : Matrix d d S) (σ : d → ι) (τ : d → d),
      R N.det ≠ 0 ∧
      ∀ (k : d) (t : d → S),
        (N *ᵥ t) k = f (σ k) ((Q *ᵥ (algebraMap S A ∘ t)) (τ k)) := by
  have hdot (i : ι) (j : d) (t : d → S) :
      t ⬝ᵥ (f i ∘ Q j) = f i ((Q *ᵥ (algebraMap S A ∘ t)) j) := by
    simp only [dotProduct, mulVec, Function.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]
  let X : Set (d → S) := {x | ∃ (i : ι) (j : d), f i ∘ Q j = x}
  obtain ⟨N, hN, hrows⟩ := exists_map_det_ne_zero_of_forall_dotProduct_eq_zero R X fun t ht ↦
    hsep t fun i j ↦ by simpa only [hdot] using ht (f i ∘ Q j) ⟨i, j, rfl⟩
  choose σ τ hστ using hrows
  exact ⟨N, σ, τ, hN, fun k t ↦ by rw [mulVec, dotProduct_comm, ← hστ k, hdot]⟩

/-- Column form of `Matrix.exists_map_det_ne_zero_of_forall_dotProduct_eq_zero`: under the same
separation hypothesis, some square matrix `N` with columns in `X` has `R N.det ≠ 0`. -/
theorem exists_map_det_ne_zero_cols_of_forall_dotProduct_eq_zero {D : Type*} [NonAssocSemiring D]
    [Nontrivial D] (R : S →+* D) (X : Set (d → S))
    (hsep : ∀ t : d → S, (∀ x ∈ X, R (t ⬝ᵥ x) = 0) → ∀ i : d, R (t i) = 0) :
    ∃ N : Matrix d d S, R N.det ≠ 0 ∧ ∀ k : d, (N · k) ∈ X := by
  obtain ⟨N, hN, hrows⟩ := exists_map_det_ne_zero_of_forall_dotProduct_eq_zero R X hsep
  exact ⟨Nᵀ, by simpa [det_transpose] using hN, hrows⟩

/-- Over a nontrivial commutative ring `S`, if a set `X` of vectors separates vectors by dot product
(`(∀ x ∈ X, t ⬝ᵥ x = 0) → t = 0`), then some square matrix `N` with rows in `X` has `N.det ≠ 0`. -/
theorem exists_det_ne_zero_of_forall_dotProduct_eq_zero [Nontrivial S] (X : Set (d → S))
    (hsep : ∀ t : d → S, (∀ x ∈ X, t ⬝ᵥ x = 0) → t = 0) :
    ∃ N : Matrix d d S, N.det ≠ 0 ∧ ∀ k : d, N k ∈ X :=
  exists_map_det_ne_zero_of_forall_dotProduct_eq_zero (RingHom.id S) X fun t ht ↦
    congrFun (hsep t ht)

/-- Column form of `Matrix.exists_det_ne_zero_of_forall_dotProduct_eq_zero`. -/
theorem exists_det_ne_zero_cols_of_forall_dotProduct_eq_zero [Nontrivial S] (X : Set (d → S))
    (hsep : ∀ t : d → S, (∀ x ∈ X, t ⬝ᵥ x = 0) → t = 0) :
    ∃ N : Matrix d d S, N.det ≠ 0 ∧ ∀ k : d, (N · k) ∈ X :=
  exists_map_det_ne_zero_cols_of_forall_dotProduct_eq_zero (RingHom.id S) X fun t ht ↦
    congrFun (hsep t ht)

/-- Conversely, for a homomorphism `R : S →+* D` between commutative rings, if `R N.det` is a
non-zero-divisor in `D` and `R (t ⬝ᵥ N k) = 0` for every row `k`, then `R (t i) = 0` for all `i`.
-/
theorem forall_map_eq_zero_of_map_det_mem_nonZeroDivisors {D : Type*} [CommRing D] (R : S →+* D)
    {N : Matrix d d S} (hN : R N.det ∈ nonZeroDivisors D) {t : d → S}
    (ht : ∀ k : d, R (t ⬝ᵥ N k) = 0) (i : d) : R (t i) = 0 := by
  have hmul : N.map R *ᵥ (R ∘ t) = 0 := funext fun k ↦ by
    rw [← RingHom.map_mulVec, mulVec, dotProduct_comm]
    exact ht k
  exact congrFun
    (eq_zero_of_det_mem_nonZeroDivisors_of_mulVec_eq_zero
      (by rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det]) hmul) i

/-- Over an integral domain `D`, a set `X` of vectors over `S` contains the rows of a square matrix
`N` with `R N.det ≠ 0` if and only if `X` separates vectors modulo `R`. -/
theorem exists_map_det_ne_zero_iff {D : Type*} [CommRing D] [IsDomain D] (R : S →+* D)
    (X : Set (d → S)) :
    (∃ N : Matrix d d S, R N.det ≠ 0 ∧ ∀ k : d, N k ∈ X) ↔
      ∀ t : d → S, (∀ x ∈ X, R (t ⬝ᵥ x) = 0) → ∀ i : d, R (t i) = 0 :=
  ⟨fun ⟨_, hN, hNX⟩ _ ht ↦ forall_map_eq_zero_of_map_det_mem_nonZeroDivisors R
      (mem_nonZeroDivisors_of_ne_zero hN) fun k ↦ ht _ (hNX k),
    exists_map_det_ne_zero_of_forall_dotProduct_eq_zero R X⟩

/-- Over an integral domain `S`, a set `X` of vectors contains the rows of a nonsingular square
matrix if and only if `X` separates vectors by dot product. -/
theorem exists_det_ne_zero_iff [IsDomain S] (X : Set (d → S)) :
    (∃ N : Matrix d d S, N.det ≠ 0 ∧ ∀ k : d, N k ∈ X) ↔
      ∀ t : d → S, (∀ x ∈ X, t ⬝ᵥ x = 0) → t = 0 := by
  simpa [funext_iff] using exists_map_det_ne_zero_iff (RingHom.id S) X

end Matrix
