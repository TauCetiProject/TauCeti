/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.AsymptoticSpectrum.Rank
public import TauCeti.LinearAlgebra.CoordTensor.MatMulExponent.Basic
public import TauCeti.LinearAlgebra.CoordTensor.StrassenPreorder

import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic rank of matrix multiplication

Over a semifield and with at least two parties (here the three parties of `⟨n, n, n⟩`), restriction
of coordinate tensors is a Strassen preorder whose rank is the tensor rank. The asymptotic rank of a
tensor is the infimum of `R(tᵏ)^{1/k}` over `k ≥ 1`. For the `n × n` matrix multiplication tensor
`⟨n, n, n⟩` with `n ≥ 2`, over a nontrivial commutative semiring, this is `n^ω`, where `ω` is the
exponent of matrix multiplication.

Since `⟨n, n, n⟩` contains the unit tensor for `n ≠ 0`, over a semifield `n^ω` is also the largest
value at `⟨n, n, n⟩` of a point of the asymptotic spectrum of restriction.

## Main results

* `TauCeti.CoordTensor.rpow_matMulExponent_eq_asympRank_mmTensor`: `n^ω` is the asymptotic rank
  of `⟨n, n, n⟩` for `n ≥ 2`.
* `TauCeti.CoordTensor.isGreatest_rpow_matMulExponent`: `n^ω` is the largest spectral value at
  `⟨n, n, n⟩` for `n ≠ 0`.

## References

* V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152.
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications and extensions*, 2022,
  Example 2.21.
-/

public section

open Filter Topology

namespace TauCeti

namespace CoordTensor

variable (F : Type*)

section CommSemiring

variable [CommSemiring F]

/-- Over a commutative semiring F, for any natural numbers n and k, the abstract rank for
restriction of the k-th Kronecker power of ⟨n, n, n⟩ is the tensor rank of ⟨nᵏ, nᵏ, nᵏ⟩. These are
the ranks whose k-th roots give the asymptotic rank of ⟨n, n, n⟩. -/
theorem abstractRank_npowRec_mmTensor (n k : ℕ) :
    abstractRank restrictLE (npowRec k (mmTensor F n)) = (mmTensor F (n ^ k)).tensorRank := by
  rw [abstractRank_restrictLE, tensorRank_npowRec_mmTensor]

end CommSemiring

section CommSemiring

variable [CommSemiring F]

/-- Over a commutative semiring F, suppose that for real numbers τ and C the tensor rank of
⟨m, m, m⟩ is at most C * m ^ τ for every natural number m ≥ 1. Then for every n ≥ 1 the asymptotic
rank for restriction of ⟨n, n, n⟩ is at most n ^ τ. Restricting the bound to m = n ^ k and taking
k-th roots removes the constant C in the limit. -/
theorem asympRank_mmTensor_le_rpow {n : ℕ} {τ C : ℝ} (hn : 1 ≤ n)
    (h : ∀ m : ℕ, 1 ≤ m → ((mmTensor F m).tensorRank : ℝ) ≤ C * (m : ℝ) ^ τ) :
    asympRank restrictLE (mmTensor F n) ≤ (n : ℝ) ^ τ := by
  have hle : ∀ k : ℕ, ((mmTensor F (n ^ k)).tensorRank : ℝ) ≤ ((n : ℝ) ^ τ) ^ k * C := by
    intro k
    have hk := h (n ^ k) (Nat.one_le_pow _ _ hn)
    rwa [Nat.cast_pow, ← Real.rpow_pow_comm (Nat.cast_nonneg n), mul_comm] at hk
  have hC0 : 0 ≤ C := by
    simpa using (Nat.cast_nonneg _).trans (h 1 le_rfl)
  rcases hC0.eq_or_lt with rfl | hC
  · refine (asympRank_le_rpow restrictLE (mmTensor F n) one_ne_zero).trans ?_
    have hz : ((mmTensor F (n ^ 1)).tensorRank : ℝ) = 0 :=
      le_antisymm (by simpa using hle 1) (Nat.cast_nonneg _)
    rw [abstractRank_npowRec_mmTensor, hz, Real.zero_rpow (by norm_num)]
    positivity
  · refine ge_of_tendsto (Real.tendsto_pow_mul_const_rpow_one_div_natCast_atTop
      (c := (n : ℝ) ^ τ) (by positivity) hC.ne') ?_
    filter_upwards [eventually_ne_atTop 0] with k hk
    refine (asympRank_le_rpow restrictLE (mmTensor F n) hk).trans ?_
    rw [abstractRank_npowRec_mmTensor, one_div]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (hle k) (by positivity)

end CommSemiring

section Nontrivial

variable [CommSemiring F] [Nontrivial F]

/-- Over a nontrivial commutative semiring F, for any natural number n, the asymptotic rank for
restriction of the matrix multiplication tensor ⟨n, n, n⟩ is at least n². Indeed, the flattening
bound gives tensor rank at least (nᵏ)² = (n²)ᵏ for each Kronecker power k. -/
theorem sq_le_asympRank_mmTensor (n : ℕ) :
    (n : ℝ) ^ 2 ≤ asympRank restrictLE (mmTensor F n) := by
  refine (le_asympRank_iff (by positivity)).2 fun k _ => ?_
  rw [abstractRank_npowRec_mmTensor]
  have hsq := sq_le_tensorRank_mmTensor F (n ^ k)
  have : ((n : ℝ) ^ 2) ^ k = ((n ^ k : ℕ) : ℝ) ^ 2 := by
    push_cast
    ring
  rw [this]
  exact_mod_cast hsq

/-- Over a nontrivial commutative semiring F, for every n ≥ 2, n ^ ω equals the asymptotic rank for
restriction of the matrix multiplication tensor ⟨n, n, n⟩, where ω = matMulExponent F is the
exponent of matrix multiplication over F. -/
theorem rpow_matMulExponent_eq_asympRank_mmTensor {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ matMulExponent F = asympRank restrictLE (mmTensor F n) := by
  have hb : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hb
  refine le_antisymm ?_ ?_
  · refine (le_asympRank_iff (Real.rpow_nonneg hn0.le _)).2 fun k _ => ?_
    rw [abstractRank_npowRec_mmTensor, Real.rpow_pow_comm hn0.le, ← Nat.cast_pow]
    exact rpow_matMulExponent_le_tensorRank_mmTensor F (n ^ k)
  · refine le_of_forall_gt_imp_ge_of_dense fun τ hτ => ?_
    have hτ0 : 0 < τ := (Real.rpow_pos_of_pos hn0 _).trans hτ
    obtain ⟨C, hC⟩ := exists_tensorRank_mmTensor_le_of_matMulExponent_lt F
      ((Real.lt_logb_iff_rpow_lt hb hτ0).2 hτ)
    have := asympRank_mmTensor_le_rpow F (le_trans (by norm_num) hn) hC
    rwa [Real.rpow_logb hn0 hb.ne' hτ0] at this

/-- Over a nontrivial commutative semiring F, 2 ^ ω equals the asymptotic rank for restriction of
the 2 × 2 matrix multiplication tensor ⟨2, 2, 2⟩, where ω = matMulExponent F is the exponent of
matrix multiplication over F. -/
theorem two_rpow_matMulExponent_eq_asympRank_mmTensor_two :
    (2 : ℝ) ^ matMulExponent F = asympRank restrictLE (mmTensor F 2) := by
  simpa using rpow_matMulExponent_eq_asympRank_mmTensor F (n := 2) le_rfl

end Nontrivial

section Semifield

variable [Semifield F]

/-- Over a semifield F, for every n ≠ 0, n ^ ω is the largest value that a point of the asymptotic
spectrum of tensor restriction takes at ⟨n, n, n⟩, where ω = matMulExponent F is the exponent of
matrix multiplication over F. -/
theorem isGreatest_rpow_matMulExponent {n : ℕ} (hn : n ≠ 0) :
    IsGreatest ((fun φ => φ (mmTensor F n)) '' asymptoticSpectrum restrictLE)
      ((n : ℝ) ^ matMulExponent F) := by
  suffices h : (n : ℝ) ^ matMulExponent F = asympRank restrictLE (mmTensor F n) by
    rw [h]
    exact isGreatest_asympRank isStrassenPreorder_restrictLE (one_restrictLE_mmTensor F hn)
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    apply le_antisymm
    · simpa using sq_le_asympRank_mmTensor F 1
    · refine (asympRank_le_rpow restrictLE (mmTensor F 1) one_ne_zero).trans ?_
      rw [abstractRank_npowRec_mmTensor, one_pow, mmTensor_one,
        ← tensorRank_eq_of_antisymmRel antisymmRel_restrictLE_unaryCast_one,
        tensorRank_unaryCast]
      simp
  · exact rpow_matMulExponent_eq_asympRank_mmTensor F h

/-- Over a semifield F, 2 ^ ω is the largest value that a point of the asymptotic spectrum of tensor
restriction takes at ⟨2, 2, 2⟩, where ω = matMulExponent F is the exponent of matrix multiplication
over F. -/
theorem isGreatest_two_rpow_matMulExponent :
    IsGreatest ((fun φ => φ (mmTensor F 2)) '' asymptoticSpectrum restrictLE)
      ((2 : ℝ) ^ matMulExponent F) := by
  simpa using isGreatest_rpow_matMulExponent F (n := 2) two_ne_zero

end Semifield

end CoordTensor

end TauCeti
