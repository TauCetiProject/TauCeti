/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.GelfandWidth.L1Ball.Basic
public import TauCeti.Statistics.HighDimensional.SparseRecovery.Nullspace
import TauCeti.Data.ENNReal.Inv
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.Statistics.HighDimensional.SparseRecovery.MeasurementBound
import TauCeti.Statistics.HighDimensional.SparseRecovery.StableNullspace

/-!
# A lower bound for the Gelfand widths of the ℓ¹ ball

For `1 ≤ p ≤ ∞` and `m < N`, the Gelfand `m`-width of the ℓ¹ unit ball of `ℝᴺ` in `ℓᵖ` satisfies

`d^m(B₁ᴺ, ℓᵖ) ≥ (1/50) · min(1, log(eN/m)/m) ^ (1 - 1/p)`

(`PiLp.le_gelfandWidth_l1Ball`). Together with the comparison of widths and recovery errors this
bounds from below the worst-case error of every scheme that recovers the vectors of the ℓ¹ ball
from `m` linear measurements.

The argument is that of Foucart and Rauhut. The width is the Gelfand number of the coordinate
identity from ℓ¹ to ℓᵖ, so if it is below `d`, then `‖v‖_p ≤ d ‖v‖₁` on a subspace `L` of
codimension at most `m`. By Hölder's inequality, `‖v_S‖₁ ≤ |S| ^ (1 - 1/p) ‖v‖_p`, so a
measurement matrix with `m` rows whose kernel lies in `L` has the null space property for every
set `S` with `2 |S| ^ (1 - 1/p) d < 1`
(`Matrix.hasRestrictedNullspace_of_norm_le_mul_restrictedL1Norm`). For the null space property
of order `2s`, exact recovery of `2s`-sparse vectors then forces `4s ≤ m` and
`s log(N/(5s)) ≤ m log 9`, hence `s log(eN/m) ≤ 9m`; with `s` of order `m/log(eN/m)` this is
impossible when `d` is small.

## Main results

* `PiLp.le_gelfandWidth_l1Ball`: the lower bound for the Gelfand widths of the ℓ¹ ball.
* `PiLp.le_compressiveWidth_l1Ball`: the same lower bound for its compressive widths.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Theorem 10.10, p. 319, proof pp. 321–322; the two-sided form is Theorem 10.5, p. 315;
  for compressive widths, Corollary 10.6, p. 315.
  The proof here uses the measurement bound with `5s` in place of `4s` of Theorem 10.11, which
  changes only the absolute constant.
-/

public section

open Finset EuclideanSpace TauCeti
open scoped ENNReal

namespace PiLp

/-- A subspace of `ℓᵖ(Fin N)` of codimension at most `m` contains the kernel of a measurement
matrix with `m` rows, read on the same coordinates. -/
private theorem exists_matrix_of_rank_quotient_le {p : ℝ≥0∞} {m N : ℕ}
    {L : Submodule ℝ (PiLp p fun _ : Fin N ↦ ℝ)}
    (hL : Module.rank ℝ ((PiLp p fun _ : Fin N ↦ ℝ) ⧸ L) ≤ m) :
    ∃ A : Matrix (Fin m) (Fin N) ℝ, ∀ v : EuclideanSpace ℝ (Fin N),
      Matrix.toEuclideanLin A v = 0 → WithLp.toLp p (WithLp.ofLp v) ∈ L := by
  obtain ⟨f, hf⟩ := L.exists_linearMap_ker_eq_of_lift_rank_quotient_le
    (N := Fin m → ℝ) (by simpa using hL)
  let e : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] PiLp p fun _ : Fin N ↦ ℝ :=
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).trans (WithLp.linearEquiv p ℝ (Fin N → ℝ)).symm
  let g : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap
  refine ⟨Matrix.toEuclideanLin.symm g, fun v hv ↦ ?_⟩
  rw [LinearEquiv.apply_symm_apply] at hv
  rw [← hf, LinearMap.mem_ker]
  simpa [g, e] using hv

/-- The counting step: if `4s ≤ m < N` and `s log(N/(5s)) / log 9 ≤ m`, then
`s log(eN/m) ≤ 9m`. -/
private theorem mul_log_le_of_le_measurementBound {m N s : ℝ} (hs : 0 < s) (h4 : 4 * s ≤ m)
    (hmN : m < N) (h : s / Real.log 9 * Real.log (N / (5 * s)) ≤ m) :
    s * Real.log (Real.exp 1 * N / m) ≤ 9 * m := by
  have hm : 0 < m := by linarith
  have hN0 : 0 < N := hm.trans hmN
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hlog9' : Real.log 9 ≤ 8 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num)]
  rw [div_mul_eq_mul_div, div_le_iff₀ hlog9] at h
  -- `N/(5s) = (eN/m) · (m/(4s)) · (4/(5e))`
  have hsplit : Real.log (N / (5 * s)) = Real.log (Real.exp 1 * N / m) +
      Real.log (m / (4 * s)) + Real.log (4 / (5 * Real.exp 1)) := by
    rw [← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have h1 : 0 ≤ Real.log (m / (4 * s)) := Real.log_nonneg ((one_le_div (by positivity)).2 h4)
  have h2 : -(5 / 4) ≤ Real.log (4 / (5 * Real.exp 1)) := by
    have h54 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    rw [show (4 : ℝ) / (5 * Real.exp 1) = (5 / 4 * Real.exp 1)⁻¹ by field_simp,
      Real.log_inv, Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    linarith
  rw [hsplit] at h
  nlinarith [mul_le_mul_of_nonneg_left h1 hs.le, mul_le_mul_of_nonneg_left h2 hs.le,
    mul_le_mul_of_nonneg_left hlog9' hm.le]

/-- For `0 < β ≤ 1`, some positive integer `s` (namely `⌊10/β⌋`) satisfies `9 < s β ≤ 10`. -/
private theorem exists_nat_lt_mul_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ s : ℕ, 0 < s ∧ 9 < s * β ∧ s * β ≤ 10 := by
  have hsβ : 9 < ⌊10 / β⌋₊ * β := by
    have := Nat.lt_floor_add_one (10 / β)
    rw [div_lt_iff₀ hβ0] at this
    nlinarith
  refine ⟨⌊10 / β⌋₊, Nat.pos_of_ne_zero fun h ↦ ?_, hsβ, ?_⟩
  · rw [h, Nat.cast_zero, zero_mul] at hsβ
    norm_num at hsβ
  · have := Nat.floor_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 10) hβ0.le)
    rwa [le_div_iff₀ hβ0] at this

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The core of the lower bound: if `m < N` and every kernel vector `v` of `A` satisfies
`‖v‖_p ≤ d ‖v‖₁` with `2 (2s) ^ (1 - 1/p) d < 1`, then `A` has the null space property of order
`2s`, so `4s ≤ m` and `s log(N/(5s)) ≤ m log 9`, hence `s log(eN/m) ≤ 9m`. -/
private theorem mul_log_le_of_forall_norm_le {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {d : ℝ}
    (hmN : m < N) (hs : 0 < s) (hd0 : 0 ≤ d)
    (hd : 2 * (2 * s : ℝ) ^ (1 - 1 / p.toReal) * d < 1)
    (h : ∀ v : EuclideanSpace ℝ (Fin N), Matrix.toEuclideanLin A v = 0 →
      ‖WithLp.toLp p (WithLp.ofLp v)‖ ≤ d * v.restrictedL1Norm univ) :
    s * Real.log (Real.exp 1 * N / m) ≤ 9 * m := by
  have hNSP (S : Finset (Fin N)) (hS : #S ≤ 2 * s) : A.HasRestrictedNullspace S := by
    refine Matrix.hasRestrictedNullspace_of_norm_le_mul_restrictedL1Norm (hd.trans_le' ?_) h
    have hS' : (#S : ℝ) ≤ 2 * s := by exact_mod_cast hS
    have hp := ENNReal.one_sub_one_div_toReal_nonneg (Fact.out : 1 ≤ p)
    gcongr
  -- the null space property of order `2s` forces at least `4s` rows
  have h4 : 4 * s ≤ m := by
    have := Matrix.min_two_mul_le_of_hasRestrictedNullspace (s := 2 * s) hNSP
    simp only [Fintype.card_fin] at this
    omega
  -- and, by exact recovery of `2s`-sparse vectors, `s log(N/(5s)) ≤ m log 9`
  have hBP := Matrix.le_of_forall_isBasisPursuitSolution (A := A) (s := s) fun x hx ↦
    (hNSP {j | x j ≠ 0} hx).isBasisPursuitSolution fun j hj ↦ by simpa using hj
  exact mul_log_le_of_le_measurementBound (by exact_mod_cast hs) (by exact_mod_cast h4)
    (by exact_mod_cast hmN) hBP

/-- **A lower bound for the Gelfand widths of the ℓ¹ ball** (Foucart–Rauhut, Theorem 10.10). For
`1 ≤ p ≤ ∞` and `m < N`, the Gelfand `m`-width of the ℓ¹ unit ball of `ℝᴺ` in `ℓᵖ` is at least
`min(1, log(eN/m)/m) ^ (1 - 1/p) / 50`. -/
theorem le_gelfandWidth_l1Ball {m N : ℕ} (hmN : m < N) :
    ENNReal.ofReal (min 1 (Real.log (Real.exp 1 * N / m) / m) ^ (1 - p⁻¹.toReal) / 50) ≤
      gelfandWidth (l1Ball p (Fin N)) m := by
  have hqp : 1 - 1 / p.toReal = 1 - p⁻¹.toReal := by rw [one_div, ENNReal.toReal_inv]
  set q : ℝ := 1 - p⁻¹.toReal
  have hq0 : 0 ≤ q := hqp ▸ ENNReal.one_sub_one_div_toReal_nonneg (Fact.out : 1 ≤ p)
  have hq1 : q ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := p⁻¹)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- with no measurements the width is one, and the bound is at most `1/50`
    have : Nonempty (Fin N) := ⟨⟨0, hmN⟩⟩
    rw [Nat.cast_zero, gelfandWidth_l1Ball_zero, div_zero, min_eq_right zero_le_one]
    exact ENNReal.ofReal_le_one.2 (by linarith [Real.rpow_le_one le_rfl zero_le_one hq0 (x := 0)])
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : (m : ℝ) < N := by exact_mod_cast hmN
  have ha1 : 1 < Real.log (Real.exp 1 * N / m) := by
    rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (div_pos (hm'.trans hN) hm').ne',
      Real.log_exp]
    linarith [Real.log_pos ((one_lt_div hm').2 hN)]
  set β := min 1 (Real.log (Real.exp 1 * N / m) / m)
  have hβ0 : 0 < β := lt_min one_pos (by positivity)
  -- the order `s` of the null space property: `9 < s β ≤ 10`
  obtain ⟨s, hs0, hsβ, hsβ'⟩ := exists_nat_lt_mul_le hβ0 (min_le_left _ _)
  -- `2 (2s) ^ q β ^ q / 50 = 2 (2sβ) ^ q / 50 ≤ 2 (2sβ) / 50 < 1`
  have hd : 2 * (2 * s : ℝ) ^ (1 - 1 / p.toReal) * (β ^ q / 50) < 1 := by
    rw [hqp, mul_div_assoc', mul_assoc, ← Real.mul_rpow (by positivity) hβ0.le]
    have h2sβ : 1 ≤ 2 * s * β := by nlinarith
    have := Real.rpow_le_rpow_of_exponent_le h2sβ hq1
    rw [Real.rpow_one] at this
    nlinarith
  -- the width is the Gelfand number of the coordinate identity `ℓ¹ → ℓᵖ`
  rw [gelfandWidth_l1Ball_eq_gelfandNumber, ENNReal.ofReal, ENNReal.coe_le_coe]
  set T := ((continuousLinearEquiv 1 ℝ fun _ : Fin N ↦ ℝ).trans
    (continuousLinearEquiv p ℝ fun _ : Fin N ↦ ℝ).symm).toContinuousLinearMap
  refine ContinuousLinearMap.le_gelfandNumber_iff.2 fun M _ hM ↦ not_lt.1 fun hlt ↦ ?_
  rw [Real.lt_toNNReal_iff_coe_lt, coe_nnNorm] at hlt
  obtain ⟨A, hA⟩ := exists_matrix_of_rank_quotient_le hM
  have hcount := mul_log_le_of_forall_norm_le p (A := A) hmN hs0 (by positivity) hd fun v hv ↦ by
    have hle := (T ∘L M.subtypeL).le_opNorm ⟨_, hA v hv⟩
    have hTv : (T ∘L M.subtypeL) ⟨_, hA v hv⟩ = WithLp.toLp p (WithLp.ofLp v) := by
      simp [T, PiLp.coe_continuousLinearEquiv]
    have hv1 : ‖(⟨_, hA v hv⟩ : M)‖ = v.restrictedL1Norm univ := by
      simp [restrictedL1Norm_def, PiLp.norm_eq_of_L1]
    rw [hTv, hv1] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hlt.le (v.restrictedL1Norm_nonneg univ))
  have h' : 9 < s * (Real.log (Real.exp 1 * N / m) / m) :=
    hsβ.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg s))
  rw [mul_div_assoc', lt_div_iff₀ hm'] at h'
  linarith

/-- **A lower bound for the compressive widths of the ℓ¹ ball** (Foucart–Rauhut, Corollary 10.6).
For `1 ≤ p ≤ ∞` and `m < N`, every scheme that recovers the vectors of the ℓ¹ unit ball of `ℝᴺ`
from `m` linear measurements has worst-case `ℓᵖ` error at least
`min(1, log(eN/m)/m) ^ (1 - 1/p) / 50`. -/
theorem le_compressiveWidth_l1Ball {m N : ℕ} (hmN : m < N) :
    ENNReal.ofReal (min 1 (Real.log (Real.exp 1 * N / m) / m) ^ (1 - p⁻¹.toReal) / 50) ≤
      compressiveWidth (l1Ball p (Fin N)) m :=
  (le_gelfandWidth_l1Ball p hmN).trans (gelfandWidth_l1Ball_le_compressiveWidth p (Fin N) m)

end PiLp
