/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.AsymptoticSpectrum.Rank
public import TauCeti.LinearAlgebra.CoordTensor.MatMulExponent
public import TauCeti.LinearAlgebra.CoordTensor.StrassenPreorder

import Mathlib.Data.Nat.Log
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic rank of matrix multiplication

Over a semifield, restriction of coordinate tensors is a Strassen preorder whose rank is the
tensor rank. The asymptotic rank of a tensor is the limit of `R(tⁿ)^{1/n}`. For the `2 × 2`
matrix multiplication tensor `⟨2, 2, 2⟩`, this limit is `2^ω`, where `ω` is the exponent of
matrix multiplication.

Since `⟨2, 2, 2⟩` contains the unit tensor, `2^ω` is also the largest value at `⟨2, 2, 2⟩` of a
point of the asymptotic spectrum of restriction.

## Main results

* `TauCeti.CoordTensor.two_rpow_matMulExponent_eq_asympRank_mmTensor_two`: `2^ω` is the
  asymptotic rank of `⟨2, 2, 2⟩`.
* `TauCeti.CoordTensor.isGreatest_two_rpow_matMulExponent`: `2^ω` is the largest spectral value
  at `⟨2, 2, 2⟩`.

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

section Nontrivial

variable [CommSemiring F] [Nontrivial F]

/-- Over a nontrivial commutative semiring F, the asymptotic rank for restriction of the 2 × 2
matrix multiplication tensor ⟨2, 2, 2⟩ is at least 4. Indeed, the flattening bound gives tensor rank
at least (2ᵏ)² = 4ᵏ for each Kronecker power k. -/
theorem four_le_asympRank_mmTensor_two :
    (4 : ℝ) ≤ asympRank restrictLE (mmTensor F 2) := by
  refine (le_asympRank_iff (by positivity)).2 fun n _ => ?_
  rw [abstractRank_npowRec_mmTensor]
  have hsq := sq_le_tensorRank_mmTensor F (2 ^ n)
  have : (4 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [this]
  exact_mod_cast hsq

end Nontrivial

section Semifield

variable [Semifield F]

/-- Over a semifield F, suppose that for real numbers τ and C the tensor rank of ⟨n, n, n⟩ is at
most C * n ^ τ for every natural number n ≥ 1. Then the asymptotic rank for restriction of ⟨2, 2, 2⟩
is at most 2 ^ τ. Restricting the bound to n = 2 ^ k and taking k-th roots removes the constant C in
the limit. -/
theorem asympRank_mmTensor_two_le_two_rpow {τ C : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → ((mmTensor F n).tensorRank : ℝ) ≤ C * (n : ℝ) ^ τ) :
    asympRank restrictLE (mmTensor F 2) ≤ (2 : ℝ) ^ τ := by
  have hR2 : (4 : ℝ) ≤ (mmTensor F 2).tensorRank := by
    exact_mod_cast sq_le_tensorRank_mmTensor F 2
  have hC : 0 < C := by
    have := h 2 (by norm_num)
    have : (0 : ℝ) < C * (2 : ℝ) ^ τ := lt_of_lt_of_le (by positivity) (hR2.trans this)
    exact pos_of_mul_pos_left this (Real.rpow_nonneg (by positivity) _)
  have htend := tendsto_abstractRank_npowRec_rpow (isStrassenPreorder_restrictLE (F := F)
    (ι := Fin 3)) (mmTensor F 2)
  have hbound : ∀ k : ℕ, k ≠ 0 →
      ((mmTensor F (2 ^ k)).tensorRank : ℝ) ^ (k : ℝ)⁻¹ ≤
        C ^ (k : ℝ)⁻¹ * (2 : ℝ) ^ τ := by
    intro k hk
    have hRk := h (2 ^ k) (Nat.one_le_pow _ _ (by norm_num))
    have hpow : ((2 ^ k : ℕ) : ℝ) ^ τ = (2 : ℝ) ^ (k * τ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hle : ((mmTensor F (2 ^ k)).tensorRank : ℝ) ≤ C * (2 : ℝ) ^ (k * τ) := by
      rwa [hpow] at hRk
    have hinv : 0 ≤ (k : ℝ)⁻¹ := by positivity
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hle hinv).trans_eq ?_
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity),
      mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hk), one_mul]
  have hlim : Tendsto (fun k : ℕ => C ^ (k : ℝ)⁻¹ * (2 : ℝ) ^ τ) atTop
      (𝓝 ((2 : ℝ) ^ τ)) := by
    simpa [one_div] using
      (Real.tendsto_const_rpow_one_div_natCast_atTop hC.ne').mul_const ((2 : ℝ) ^ τ)
  refine le_of_tendsto_of_tendsto htend hlim ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  simpa [abstractRank_npowRec_mmTensor] using hbound k hk

/-- Over a semifield F, for every real ε > 0, there is a positive constant C such that the tensor
rank of ⟨2ᵏ, 2ᵏ, 2ᵏ⟩ is at most C * (ρ + ε) ^ k for every natural number k, where ρ is the
asymptotic rank for restriction of ⟨2, 2, 2⟩. -/
private theorem exists_tensorRank_mmTensor_two_pow_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      ((mmTensor F (2 ^ k)).tensorRank : ℝ) ≤
        C * (asympRank restrictLE (mmTensor F 2) + ε) ^ k := by
  set ρ := asympRank restrictLE (mmTensor F 2)
  set σ := ρ + ε
  have hσ : 1 < σ := by
    have := four_le_asympRank_mmTensor_two F
    linarith
  have htend : Tendsto (fun k : ℕ => ((mmTensor F (2 ^ k)).tensorRank : ℝ) ^ (k : ℝ)⁻¹)
      atTop (𝓝 ρ) := by
    simpa [abstractRank_npowRec_mmTensor] using
      tendsto_abstractRank_npowRec_rpow (isStrassenPreorder_restrictLE (F := F) (ι := Fin 3))
        (mmTensor F 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually_lt_const (lt_add_of_pos_right ρ hε))
  let C := max 1 ((Finset.range (max N 1)).sup' (by simp) fun k =>
    ((mmTensor F (2 ^ k)).tensorRank : ℝ) / σ ^ k)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k => ?_⟩
  have hσk : 0 < σ ^ k := pow_pos (lt_trans zero_lt_one hσ) _
  rcases le_or_gt (max N 1) k with hk | hk
  · have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (by omega) hk)
    have hlt : ((mmTensor F (2 ^ k)).tensorRank : ℝ) ^ (k : ℝ)⁻¹ < σ :=
      hN k (le_trans (le_max_left _ _) hk)
    have hR : ((mmTensor F (2 ^ k)).tensorRank : ℝ) < σ ^ k := by
      have := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (Nat.cast_nonneg _) _) hk0
      rwa [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hk0] at this
    exact hR.le.trans (le_mul_of_one_le_left hσk.le (le_max_left _ _))
  · have hmem : k ∈ Finset.range (max N 1) := Finset.mem_range.2 hk
    have hratio : ((mmTensor F (2 ^ k)).tensorRank : ℝ) / σ ^ k ≤ C :=
      (Finset.le_sup' (fun k => ((mmTensor F (2 ^ k)).tensorRank : ℝ) / σ ^ k) hmem).trans
        (le_max_right _ _)
    rwa [div_le_iff₀ hσk] at hratio

/-- Over a semifield F, for every real ε > 0, the exponent of matrix multiplication is at most log₂
(ρ + ε), where ρ is the asymptotic rank for restriction of ⟨2, 2, 2⟩. -/
private theorem matMulExponent_le_logb_asympRank_add {ε : ℝ} (hε : 0 < ε) :
    matMulExponent F ≤ Real.logb 2 (asympRank restrictLE (mmTensor F 2) + ε) := by
  obtain ⟨C, hC, hbound⟩ := exists_tensorRank_mmTensor_two_pow_le F hε
  set ρ := asympRank restrictLE (mmTensor F 2)
  set σ := ρ + ε
  have hσ : 1 < σ := by
    have := four_le_asympRank_mmTensor_two F
    linarith
  have hlog : 0 ≤ Real.logb 2 σ := Real.logb_nonneg (by norm_num) hσ.le
  refine matMulExponent_le_of_tensorRank_mmTensor_le F (C := C * σ) fun n hn => ?_
  set k := Nat.clog 2 n
  have hle : n ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) n
  have hge : 2 ^ (k - 1) ≤ n := by
    rcases hn.eq_or_lt with rfl | hn
    · simp [k]
    · exact (Nat.pow_pred_clog_lt_self 2 hn).le
  have hR : ((mmTensor F n).tensorRank : ℝ) ≤ C * σ ^ k :=
    (Nat.cast_le.2 (tensorRank_mmTensor_mono F hle)).trans (hbound k)
  have hpow : σ ^ (k - 1) ≤ (n : ℝ) ^ Real.logb 2 σ := by
    calc σ ^ (k - 1) = ((2 : ℝ) ^ Real.logb 2 σ) ^ (k - 1) := by
          rw [Real.rpow_logb (by positivity) (by norm_num) (lt_trans zero_lt_one hσ)]
      _ = ((2 : ℝ) ^ (k - 1)) ^ Real.logb 2 σ := Real.rpow_pow_comm (by positivity) _ _
      _ ≤ (n : ℝ) ^ Real.logb 2 σ :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hge) hlog
  calc ((mmTensor F n).tensorRank : ℝ) ≤ C * σ ^ k := hR
    _ ≤ C * σ * σ ^ (k - 1) := by
      rcases k.eq_zero_or_pos with hk | hk
      · have : C * σ ^ k = C := by simp [hk]
        rw [this]
        simpa [hk] using le_mul_of_one_le_right hC.le hσ.le
      · have : σ ^ k = σ * σ ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        rw [this]
        exact le_of_eq (by ring)
    _ ≤ C * σ * (n : ℝ) ^ Real.logb 2 σ := by gcongr

/-- Over a semifield F, 2 ^ ω equals the asymptotic rank for restriction of the 2 × 2 matrix
multiplication tensor ⟨2, 2, 2⟩, where ω = matMulExponent F is the exponent of matrix multiplication
over F. -/
theorem two_rpow_matMulExponent_eq_asympRank_mmTensor_two :
    (2 : ℝ) ^ matMulExponent F = asympRank restrictLE (mmTensor F 2) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
    have hε : 0 < a - asympRank restrictLE (mmTensor F 2) := sub_pos.2 ha
    have hσ : 0 < asympRank restrictLE (mmTensor F 2) +
        (a - asympRank restrictLE (mmTensor F 2)) :=
      add_pos_of_nonneg_of_pos (asympRank_nonneg _ _) hε
    have := (Real.le_logb_iff_rpow_le hb hσ).1
      (matMulExponent_le_logb_asympRank_add F hε)
    rwa [add_sub_cancel] at this
  · refine le_of_forall_gt_imp_ge_of_dense fun τ hτ => ?_
    have hτ0 : 0 < τ := (Real.rpow_pos_of_pos (by positivity) _).trans hτ
    obtain ⟨C, hC⟩ := exists_tensorRank_mmTensor_le_of_matMulExponent_lt F
      ((Real.lt_logb_iff_rpow_lt hb hτ0).2 hτ)
    have := asympRank_mmTensor_two_le_two_rpow F hC
    rwa [Real.rpow_logb (by positivity) (by norm_num) hτ0] at this

/-- Over a semifield F, 2 ^ ω is the largest value that a point of the asymptotic spectrum of tensor
restriction takes at ⟨2, 2, 2⟩, where ω = matMulExponent F is the exponent of matrix multiplication
over F. -/
theorem isGreatest_two_rpow_matMulExponent :
    IsGreatest ((fun φ => φ (mmTensor F 2)) '' asymptoticSpectrum restrictLE)
      ((2 : ℝ) ^ matMulExponent F) := by
  rw [two_rpow_matMulExponent_eq_asympRank_mmTensor_two]
  exact isGreatest_asympRank isStrassenPreorder_restrictLE (one_restrictLE_mmTensor F two_ne_zero)

end Semifield

end CoordTensor

end TauCeti
