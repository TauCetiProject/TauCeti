/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multiplicative characters of matrix determinants

This file collects algebraic identities for multiplicative characters `χ : MulChar R S` composed
with the matrix determinant `Matrix.det : Matrix n n R → R`:

* `Matrix.prod_range_card_sub_rank_one_sub_pow`: over any field `k` and commutative ring `R`, for
  any `q : R` and `x : Matrix n n k`, the corank product
  `∏ l ∈ Finset.range (Fintype.card n - x.rank), (1 - q ^ l)` equals `(1 : MulChar k R) x.det`
  (i.e. `1` when `x` is invertible and `0` otherwise).
* `Matrix.mulChar_det_eq_sum_gl`: over a finite commutative ring `R`, the function `x ↦ χ x.det`
  expands as `∑ y : GL n R, χ (y : Matrix n n R).det • Pi.single (y : Matrix n n R) 1`.
* `Matrix.linearMap_mulChar_det_eq_sum_gl`: evaluating any `S`-linear map
  `Φ : (Matrix n n R → S) →ₗ[S] M` on `x ↦ χ x.det` equals
  `∑ y : GL n R, χ (y : Matrix n n R).det • Φ (Pi.single (y : Matrix n n R) 1)`.
* `Matrix.smul_mulChar_det_inv_mul_eq`: left-translation invariance of `x ↦ χ x.det` under
  `k : GL n R`, scaled by `χ (k : Matrix n n R).det`.

## Provenance

Adapted from `New.Rows.prod_range_corank_one_sub_q_pow`, `New.Rows.detPeriod_eq_stdClassSum_sum`,
and `New.Rows.stdLevel_le_rightStabilizer_detKernel` in
`grh/src/New/OneLift/HeckeValues/PeriodAtOne.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from residue fields of a CM field and `ℂ`
to arbitrary fields/finite commutative rings `k`, `R` and arbitrary commutative semirings/monoids
with zero `S`.
-/

public section

namespace Matrix

section CorankProduct

variable {k R n : Type*} [Field k] [CommRing R] [Fintype n] [DecidableEq n]

/-- For a square matrix `x : Matrix n n k` over a field and any element `q` of a commutative ring
`R`, the product `∏ l ∈ Finset.range (Fintype.card n - x.rank), (1 - q ^ l)` equals
`(1 : MulChar k R) x.det` (`1` if `x` is invertible and `0` otherwise). -/
theorem prod_range_card_sub_rank_one_sub_pow (q : R) (x : Matrix n n k) :
    ∏ l ∈ Finset.range (Fintype.card n - x.rank), (1 - q ^ l) = (1 : MulChar k R) x.det := by
  have hrank_eq : x.rank = Module.finrank k (LinearMap.range x.mulVecLin) := by
    rw [Matrix.rank, Matrix.cRank, Module.finrank, Matrix.range_mulVecLin]
  by_cases hx : IsUnit x
  · have hrank : x.rank = Fintype.card n := by
      have hinj : Function.Injective x.mulVecLin := Matrix.mulVec_injective_iff_isUnit.2 hx
      rw [hrank_eq, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
    rw [hrank, Nat.sub_self, Finset.range_zero, Finset.prod_empty,
      MulChar.one_apply ((Matrix.isUnit_iff_isUnit_det x).1 hx)]
  · have hker_ne : LinearMap.ker x.mulVecLin ≠ ⊥ := by
      intro hbot
      exact hx (Matrix.mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 hbot))
    have : Nontrivial (LinearMap.ker x.mulVecLin) := Submodule.nontrivial_iff_ne_bot.2 hker_ne
    have hker_pos : 0 < Module.finrank k (LinearMap.ker x.mulVecLin) := Module.finrank_pos
    have hrank_add := LinearMap.finrank_range_add_finrank_ker x.mulVecLin
    rw [Module.finrank_pi] at hrank_add
    have hcorank : 0 < Fintype.card n - x.rank := by
      rw [hrank_eq]
      omega
    rw [MulChar.map_nonunit _ (mt (Matrix.isUnit_iff_isUnit_det x).2 hx)]
    exact Finset.prod_eq_zero (i := 0) (Finset.mem_range.2 hcorank) (by simp)

end CorankProduct

section GLExpansion

variable {R S n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Scaling the left-translated determinant character `y ↦ χ (k⁻¹ * y).det` by `χ k.det` recovers
`y ↦ χ y.det` for every `k : GL n R`. -/
theorem smul_mulChar_det_inv_mul_eq [CommMonoidWithZero S] (χ : MulChar R S) (k : GL n R) :
    χ (k : Matrix n n R).det • (fun y : Matrix n n R ↦ χ (((k⁻¹ : GL n R) : Matrix n n R) * y).det)
      = fun y : Matrix n n R ↦ χ y.det := by
  funext y
  rw [Pi.smul_apply, smul_eq_mul, ← map_mul, ← Matrix.det_mul, ← Matrix.mul_assoc,
    Units.mul_inv, Matrix.one_mul]

variable [CommSemiring S] [Fintype R] [DecidableEq R]

/-- Over a finite commutative ring `R`, the determinant character `x ↦ χ x.det` expands as the sum
over `GL n R` of `χ y.det` times the indicator `Pi.single y 1`. -/
theorem mulChar_det_eq_sum_gl (χ : MulChar R S) :
    (fun x : Matrix n n R ↦ χ x.det) =
      ∑ y : GL n R, χ (y : Matrix n n R).det • Pi.single (y : Matrix n n R) (1 : S) := by
  funext x
  rw [Finset.sum_apply]
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [Finset.sum_eq_single u]
    · simp
    · intro y _ hy
      have hne : (y : Matrix n n R) ≠ (u : Matrix n n R) := fun h ↦ hy (Units.ext h)
      simp [hne]
    · intro hu
      exact (hu (Finset.mem_univ u)).elim
  · rw [MulChar.map_nonunit _ (mt (Matrix.isUnit_iff_isUnit_det x).2 hx)]
    symm
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hne : x ≠ (y : Matrix n n R) := fun h ↦ hx (h ▸ y.isUnit)
    simp [hne]

/-- Evaluating an `S`-linear map `Φ : (Matrix n n R → S) →ₗ[S] M` on `x ↦ χ x.det` equals
`∑ y : GL n R, χ y.det • Φ (Pi.single y 1)`. -/
theorem linearMap_mulChar_det_eq_sum_gl {M : Type*} [AddCommMonoid M] [Module S M]
    (χ : MulChar R S) (Φ : (Matrix n n R → S) →ₗ[S] M) :
    Φ (fun x : Matrix n n R ↦ χ x.det) =
      ∑ y : GL n R, χ (y : Matrix n n R).det • Φ (Pi.single (y : Matrix n n R) 1) := by
  rw [mulChar_det_eq_sum_gl χ, map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul]

end GLExpansion

end Matrix
