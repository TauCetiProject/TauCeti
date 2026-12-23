/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RingTheory.IntegralOrder.Star
public import TauCeti.RingTheory.IntegralOrder.Discriminant.ReducedTrace
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.QuadraticAlgebra
import TauCeti.GroupTheory.Perm.Prod.Comm

/-!
# Reduced trace discriminants of some orders

* `ℤ[i]`: in the basis `1, i` the matrix of the trace form is `diag(2, -2)`, so the discriminant is
  `-4`.
* `ℤ[2i]`: it has index `2` in `ℤ[i]`, so the discriminant is `2² · (-4) = -16`.
* `M_n(ℤ)`: the discriminant is `(-1) ^ (n (n - 1) / 2)`, so it is a unit. For `n = 2` it is `-1`,
  whereas the trace of left multiplication on `M₂(ℚ)` is twice the reduced trace, and gives
  `2⁴ · (-1) = -16`.
-/

public section

open Module Matrix QuadraticAlgebra TauCeti.IntegralOrder.StarOrderExample

open TauCeti.Algebra (semisimpleReducedTrace)

namespace TauCeti.IntegralOrder.ReducedTraceDiscriminantExample

/-! ### The orders `ℤ[i]` and `ℤ[2i]` -/

/-- There is no rational square root of `-1`, so `ℚ(i)` is a field. -/
local instance fact_sq_ne : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) :=
  ⟨fun r h ↦ by nlinarith [sq_nonneg r]⟩

/-- `ℤ[i]` is an order in `ℚ(i)`. -/
theorem isOrder_adjoin_omega :
    IsOrder ℚ (Algebra.adjoin ℤ {(ω : QuadraticAlgebra ℚ (-1) 0)}) :=
  isOrder_adjoin_of_im_ne_zero isIntegral_omega_neg_one (by simp)

/-- The basis `1, i` of `ℤ[i]`. -/
noncomputable def basisAdjoinOmega :
    Basis (Fin 2) ℤ (Algebra.adjoin ℤ {(ω : QuadraticAlgebra ℚ (-1) 0)}) :=
  .mk (v := ![1, ⟨ω, Algebra.self_mem_adjoin_singleton ℤ ω⟩])
    (LinearIndependent.pair_iff.mpr fun s t h ↦ by
      have h := congrArg Subtype.val h
      simpa [QuadraticAlgebra.ext_iff] using h)
    fun ⟨x, hx⟩ _ ↦ by
      obtain ⟨m, k, rfl⟩ := mem_adjoin_omega.mp hx
      rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
      exact ⟨m, k, Subtype.ext (by ext <;> simp)⟩

@[simp]
theorem coe_basisAdjoinOmega_zero : (basisAdjoinOmega 0 : QuadraticAlgebra ℚ (-1) 0) = 1 := by
  simp [basisAdjoinOmega]

@[simp]
theorem coe_basisAdjoinOmega_one : (basisAdjoinOmega 1 : QuadraticAlgebra ℚ (-1) 0) = ω := by
  simp [basisAdjoinOmega]

/-- **The discriminant of `ℤ[i]` is `-4`.** -/
theorem discr_adjoin_omega : isOrder_adjoin_omega.discr = -4 := by
  apply Int.cast_injective (α := ℚ)
  rw [isOrder_adjoin_omega.cast_discr_eq_det basisAdjoinOmega, Matrix.det_fin_two]
  norm_num [QuadraticAlgebra.trace_def]

/-- `ℤ[2i]` is an order in `ℚ(i)`. -/
theorem isOrder_adjoin_two_omega :
    IsOrder ℚ (Algebra.adjoin ℤ {(2 * ω : QuadraticAlgebra ℚ (-1) 0)}) :=
  isOrder_adjoin_of_im_ne_zero
    ((isIntegral_algebraMap (x := (2 : ℤ))).mul isIntegral_omega_neg_one) (by simp)

/-- **The discriminant of `ℤ[2i]` is `-16`**, the square of its index in `ℤ[i]` times the
discriminant of `ℤ[i]`. -/
theorem discr_adjoin_two_omega : isOrder_adjoin_two_omega.discr = -16 := by
  rw [isOrder_adjoin_two_omega.discr_eq_relIndex_sq_mul_discr isOrder_adjoin_omega
    adjoin_two_omega_le_adjoin_omega, relIndex_adjoin_two_omega, discr_adjoin_omega]
  norm_num

-- At an odd prime the order `ℤ[2i]` is maximal, although it is not maximal at `2`.
example (P : Ideal ℤ) [P.IsPrime] (h : (2 : ℤ) ∉ P) (S : Type*) [CommRing S] [Algebra S ℚ]
    [IsLocalization.AtPrime S P] :
    IsMaximalOrder ℚ (Algebra.adjoin S (Algebra.adjoin ℤ
      {(2 * ω : QuadraticAlgebra ℚ (-1) 0)} : Set (QuadraticAlgebra ℚ (-1) 0))) := by
  refine isOrder_adjoin_two_omega.isMaximalOrder_adjoin_of_discr_notMem S P fun hd ↦ h ?_
  rw [discr_adjoin_two_omega, show (-16 : ℤ) = -(2 ^ 4) by norm_num, neg_mem_iff] at hd
  exact ‹P.IsPrime›.mem_of_pow_mem 4 hd

/-! ### The matrix orders `M_n(ℤ)` -/

/-- `M_n(ℤ)` is an order in `M_n(ℚ)`. -/
theorem isOrder_matrix (n : ℕ) :
    IsOrder ℚ ((⊥ : Subalgebra ℤ ℚ).matrix : Subalgebra ℤ (Matrix (Fin n) (Fin n) ℚ)) :=
  (isOrder_bot (R := ℤ) (F := ℚ)).matrix

/-- The basis of `M_n(ℤ)` consisting of the matrix units. -/
noncomputable def basisMatrix (n : ℕ) : Basis (Fin n × Fin n) ℤ
    ((⊥ : Subalgebra ℤ ℚ).matrix : Subalgebra ℤ (Matrix (Fin n) (Fin n) ℚ)) :=
  .mk (v := fun p ↦ ⟨single p.1 p.2 1,
      (single_mem_matrix (⊥ : Subalgebra ℤ ℚ).zero_mem).mpr (⊥ : Subalgebra ℤ ℚ).one_mem⟩)
    (Fintype.linearIndependent_iff.mpr fun g h ⟨i, j⟩ ↦ by
      have h := congrFun (congrFun (congrArg Subtype.val h) i) j
      simpa [-zsmul_eq_mul, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.single_apply, ite_and]
        using h)
    fun ⟨x, hx⟩ _ ↦ by
      choose m hm using fun i j ↦ Algebra.mem_bot.mp (hx i j)
      refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨fun p ↦ m p.1 p.2, Subtype.ext ?_⟩
      ext i j
      simp [-zsmul_eq_mul, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.single_apply, ite_and,
        ← hm]

@[simp]
theorem coe_basisMatrix (n : ℕ) (p : Fin n × Fin n) :
    (basisMatrix n p : Matrix (Fin n) (Fin n) ℚ) = single p.1 p.2 1 := by
  simp [basisMatrix]

/-- **The reduced trace discriminant of `M_n(ℤ)` is `(-1) ^ (n (n - 1) / 2)`.** The matrix of the
reduced trace form in the matrix units is the matrix of the permutation `Eᵢⱼ ↦ Eⱼᵢ`. -/
theorem discr_matrix (n : ℕ) : (isOrder_matrix n).discr = (-1) ^ (n * (n - 1) / 2) := by
  apply Int.cast_injective (α := ℚ)
  rw [(isOrder_matrix n).cast_discr_eq_det (basisMatrix n)]
  have h : (Matrix.of fun p q ↦ semisimpleReducedTrace ℚ (Matrix (Fin n) (Fin n) ℚ)
      ((basisMatrix n p : Matrix (Fin n) (Fin n) ℚ) * basisMatrix n q)) =
        Equiv.Perm.permMatrix ℚ (Equiv.prodComm (Fin n) (Fin n)) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    by_cases hjk : j = k <;> by_cases hil : i = l <;>
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hjk, hil,
        single_mul_single_same, single_mul_single_of_ne, Matrix.trace_single_eq_of_ne]
  rw [h, Matrix.det_permutation, Equiv.Perm.sign_prodComm, Fintype.card_fin]
  simp

-- So the discriminant ideal of `M_n(ℤ)` is the unit ideal.
example (n : ℕ) : discrIdeal ℚ
    ((⊥ : Subalgebra ℤ ℚ).matrix : Subalgebra ℤ (Matrix (Fin n) (Fin n) ℚ)) = ⊤ := by
  refine (isOrder_matrix n).discrIdeal_eq_span_discr.trans ?_
  rw [Ideal.span_singleton_eq_top, discr_matrix]
  exact (isUnit_one.neg).pow _

/-- The discriminant of `M₂(ℤ)` for the trace of left multiplication is `-16`, not `-1`. So `2`
divides it, although it does not divide the reduced trace discriminant. -/
theorem regularDiscr_matrix_two :
    Algebra.regularDiscr ℚ (fun p ↦ (basisMatrix 2 p : Matrix (Fin 2) (Fin 2) ℚ)) = -16 := by
  rw [TauCeti.Algebra.regularDiscr_eq_deg_pow_mul_semisimpleReducedTraceDiscr,
    ← (isOrder_matrix 2).cast_discr_eq_semisimpleReducedTraceDiscr, discr_matrix,
    TauCeti.Algebra.deg_matrix, TauCeti.Algebra.deg_self]
  norm_num

end TauCeti.IntegralOrder.ReducedTraceDiscriminantExample
