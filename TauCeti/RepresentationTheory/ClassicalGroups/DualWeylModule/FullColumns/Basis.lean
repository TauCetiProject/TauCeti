/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.FullColumns.Basic

import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Integrality

/-!
# Determinant-shifted standard basis and additive-subgroup integrality

Let `R` be a commutative ring, `μ` a Young diagram with at most `N` rows, `d : ℕ`, and `N ≤ n`.
If `ν` is `μ` with `d` columns of full height `N` prepended (`∀ i < N, ν.rowLen i = μ.rowLen i + d`
and `ν.colLen 0 ≤ N`), then splitting off the full columns
(`TauCeti.DualWeylModule.bideterminant_ssytFilling_eq_pow_mul`) reindexes the standard
bideterminant basis of `dualWeylModule R N (fun s => ν.rowLen s)` to a basis indexed by
`BoundedSSYT N μ`, whose elements are `Δ ^ d * bideterminant R μ (hμ.trans hN) (ssytFilling T)`
(`TauCeti.DualWeylModule.fullColumnsBasis`), where `Δ` is the leading `N × N` minor.

Combining this reindexing with `TauCeti.DualWeylModule.exists_int_dual_coeffs_bideterminant`
gives finite integer dual functionals on monomial coefficients for `Δ ^ d * b_T`
(`TauCeti.DualWeylModule.exists_int_dual_coeffs_pow_mul_bideterminant`), and
`AddSubgroup.mem_of_forall_coeff_sum_smul_map_intCast_mem` then yields the determinant-shifted
additive-subgroup integrality property: if an additive subgroup `A ≤ R` contains all polynomial
coefficients of `∑ T, x T • (Δ ^ d * bideterminant R μ (hμ.trans hN) (ssytFilling T))`, then `A`
contains every scalar `x T`.

## Main definitions

* `TauCeti.DualWeylModule.fullColumnsBasis`: the `R`-basis of
  `dualWeylModule R N (fun s : Fin n => ν.rowLen s)` indexed by `BoundedSSYT N μ` given by
  `Δ ^ d * bideterminant R μ (hμ.trans hN) (ssytFilling T)`.

## Main results

* `TauCeti.DualWeylModule.coe_fullColumnsBasis`: the basis vector at `T` is
  `mvPolynomialMinor R id (Fin.castLE hN) ^ d * bideterminant R μ (hμ.trans hN) (ssytFilling T)`.
* `TauCeti.DualWeylModule.exists_int_dual_coeffs_pow_mul_bideterminant`: finite integer dual
  functionals on monomial coefficients for determinant-shifted standard bideterminants
  `Δ ^ d * b_T`.
* `AddSubgroup.mem_of_forall_coeff_sum_smul_pow_mul_bideterminant_mem`: if an additive subgroup
  `A ≤ R` contains all coefficients of `∑ T, x T • (Δ ^ d * b_T)` when `μ.colLen 0 ≤ N ≤ n`, it
  contains all `x T`.

## References

* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129-165.

Statements adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic PBC),
`grh/src/Lib/GLn/SchurModule/SchurMatrix` (`New.GL.linearIndependent_nablaBasis_mul_detPow`,
`New.GL.coord_mem_of_coeff_mem`).
-/

public section

open Matrix MvPolynomial Finset

namespace TauCeti.DualWeylModule

section FullColumnsBasis

variable (R : Type*) [CommRing R] {N n d : ℕ} {μ ν : YoungDiagram}

/-- For `ν` obtained from `μ` by prepending `d` columns of full height `N` (`N ≤ n`), the
products `Δ ^ d * b_T` (`T : BoundedSSYT N μ`) form an `R`-basis of
`dualWeylModule R N (fun s : Fin n => ν.rowLen s)`. -/
noncomputable def fullColumnsBasis (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) (hN : N ≤ n) :
    Module.Basis (BoundedSSYT N μ) R (dualWeylModule R N fun s : Fin n => ν.rowLen s) :=
  (standardBasis R N (hν.trans hN)).reindex (BoundedSSYT.fullColumnsEquiv hμ hν h)

/-- The `T`-th element of `fullColumnsBasis` is `Δ ^ d` times the standard bideterminant of `T`. -/
@[simp]
theorem coe_fullColumnsBasis (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) (hN : N ≤ n) (T : BoundedSSYT N μ) :
    (fullColumnsBasis R hμ hν h hN T : MvPolynomial (Fin N × Fin n) R) =
      mvPolynomialMinor R id (Fin.castLE hN) ^ d *
        bideterminant R μ (hμ.trans hN) (ssytFilling T) := by
  rw [fullColumnsBasis, Module.Basis.reindex_apply, coe_standardBasis,
    bideterminant_ssytFilling_eq_pow_mul hμ hν h hN, Equiv.apply_symm_apply]

end FullColumnsBasis

/-- Determinant-shifted standard bideterminants `Δ ^ d * b_T` over `ℤ` (where `Δ` is the minor of
the `N × n` matrix of variables on all rows and the first `N` columns) admit finite integer dual
functionals on monomial coefficients. -/
theorem exists_int_dual_coeffs_pow_mul_bideterminant {N n d : ℕ} (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ N) (hN : N ≤ n) [DecidableEq (BoundedSSYT N μ)] :
    ∃ (S : Finset (Fin N × Fin n →₀ ℕ)) (c : BoundedSSYT N μ → (Fin N × Fin n →₀ ℕ) → ℤ),
      ∀ T U : BoundedSSYT N μ,
        ∑ m ∈ S, c T m * (mvPolynomialMinor ℤ id (Fin.castLE hN) ^ d *
          bideterminant ℤ μ (hμ.trans hN) (ssytFilling U)).coeff m =
          if T = U then 1 else 0 := by
  classical
  let ν : YoungDiagram :=
    YoungDiagram.ofRowLensFin (fun i : Fin N => μ.rowLen i + d)
      (fun _ _ h => Nat.add_le_add_right (μ.rowLen_anti _ _ h) d)
  have hν : ν.colLen 0 ≤ N := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hrow : ∀ i < N, ν.rowLen i = μ.rowLen i + d := fun i hi =>
    YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  let e := BoundedSSYT.fullColumnsEquiv hμ hν hrow
  obtain ⟨S, c, hc⟩ := exists_int_dual_coeffs_bideterminant N ν (hν.trans hN)
  refine ⟨S, fun T m ↦ c (e.symm T) m, fun T U ↦ ?_⟩
  have hU : mvPolynomialMinor ℤ id (Fin.castLE hN) ^ d *
      bideterminant ℤ μ (hμ.trans hN) (ssytFilling U) =
      bideterminant ℤ ν (hν.trans hN) (ssytFilling (e.symm U)) := by
    rw [bideterminant_ssytFilling_eq_pow_mul hμ hν hrow hN, Equiv.apply_symm_apply]
  rw [hU, hc (e.symm T) (e.symm U)]
  simp only [e.symm.injective.eq_iff]

/-- **Additive-subgroup integrality for determinant-shifted standard bideterminants.** Over any
commutative ring `R`, if `μ.colLen 0 ≤ N ≤ n` and an additive subgroup `A ≤ R` contains every
polynomial coefficient of `∑ T, x T • (Δ ^ d * bideterminant R μ (hμ.trans hN) (ssytFilling T))`,
then `A` contains every scalar `x T`. -/
theorem _root_.AddSubgroup.mem_of_forall_coeff_sum_smul_pow_mul_bideterminant_mem {R : Type*}
    [CommRing R] (A : AddSubgroup R) {N n d : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N)
    (hN : N ≤ n) {x : BoundedSSYT N μ → R}
    (hx : ∀ m, (∑ T : BoundedSSYT N μ,
      x T • (mvPolynomialMinor R id (Fin.castLE hN) ^ d *
        bideterminant R μ (hμ.trans hN) (ssytFilling T))).coeff m ∈ A)
    (T : BoundedSSYT N μ) : x T ∈ A := by
  classical
  obtain ⟨S, c, hc⟩ := exists_int_dual_coeffs_pow_mul_bideterminant (d := d) μ hμ hN
  refine A.mem_of_forall_coeff_sum_smul_map_intCast_mem
    (fun U ↦ mvPolynomialMinor ℤ id (Fin.castLE hN) ^ d *
      bideterminant ℤ μ (hμ.trans hN) (ssytFilling U)) hc (fun m ↦ ?_) T
  simpa only [map_mul, map_pow, map_mvPolynomialMinor, map_bideterminant] using hx m

end TauCeti.DualWeylModule
