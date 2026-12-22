/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.GelfandWidth.L1Ball.Basic
public import TauCeti.Statistics.HighDimensional.SparseRecovery.Nullspace
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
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

The argument is that of Foucart and Rauhut. If a subspace `L` of codimension at most `m` meets the
ℓ¹ ball only in vectors of `ℓᵖ` norm below `d`, then `‖v‖_p ≤ d ‖v‖₁` on `L`. By Hölder's
inequality, `‖v_S‖₁ ≤ |S| ^ (1 - 1/p) ‖v‖_p`, so a measurement matrix with kernel `L` has the
null space property for every set `S` with `2 |S| ^ (1 - 1/p) d < 1`
(`Matrix.hasRestrictedNullspace_of_norm_le_mul_restrictedL1Norm`). For the null space property
of order `2s`, exact recovery of `2s`-sparse vectors then forces `4s ≤ m` and
`s log(N/(5s)) ≤ m log 9`, hence `s log(eN/m) ≤ 9m`; with `s` of order `m/log(eN/m)` this is
impossible when `d` is small.

## Main results

* `Matrix.hasRestrictedNullspace_of_norm_le_mul_restrictedL1Norm`: a bound `‖v‖_p ≤ d ‖v‖₁` on
  the kernel gives the null space property for every set `S` with `2 |S| ^ (1 - 1/p) d < 1`.
* `PiLp.le_gelfandWidth_l1Ball`: the lower bound for the Gelfand widths of the ℓ¹ ball.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Theorem 10.10, p. 319, proof pp. 321–322; the two-sided form is Theorem 10.5, p. 315.
  The proof here uses the measurement bound with `5s` in place of `4s` of Theorem 10.11, which
  changes only the absolute constant.
-/

public section

open Finset EuclideanSpace TauCeti
open scoped ENNReal

namespace Matrix

variable {m ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The null space property from a norm comparison on the kernel.** For `p ≥ 1`, if every
kernel vector `v` of `A` satisfies `‖v‖_p ≤ d ‖v‖₁` and `2 |S| ^ (1 - 1/p) d < 1`, then `A` has
the restricted nullspace property with respect to `S`. -/
theorem hasRestrictedNullspace_of_norm_le_mul_restrictedL1Norm {A : Matrix m ι ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℝ} {S : Finset ι}
    (hd : 2 * (#S : ℝ) ^ (1 - 1 / p.toReal) * d < 1)
    (h : ∀ v : EuclideanSpace ℝ ι, toEuclideanLin A v = 0 →
      ‖WithLp.toLp p (WithLp.ofLp v)‖ ≤ d * v.restrictedL1Norm univ) :
    A.HasRestrictedNullspace S := by
  rw [hasRestrictedNullspace_def]
  intro v hv hcone
  set c : ℝ := (#S : ℝ) ^ (1 - 1 / p.toReal)
  have hc : 0 ≤ c := by positivity
  have hS : v.restrictedL1Norm S ≤ c * (d * v.restrictedL1Norm univ) := by
    have hHolder := PiLp.sum_norm_le_card_rpow_mul_norm (WithLp.toLp p (WithLp.ofLp v)) S
    simp only [Real.norm_eq_abs] at hHolder
    rw [restrictedL1Norm_def]
    exact hHolder.trans (mul_le_mul_of_nonneg_left (h v hv) hc)
  have hsplit := v.restrictedL1Norm_add_restrictedL1Norm_compl S
  have h0 : v.restrictedL1Norm univ ≤ 0 := by nlinarith [v.restrictedL1Norm_nonneg univ]
  have hzero := restrictedL1Norm_eq_zero_iff.1 (h0.antisymm (v.restrictedL1Norm_nonneg univ))
  ext j
  exact hzero j (mem_univ j)

end Matrix

namespace PiLp

/-- If the ℓ¹ ball meets `L` only in vectors of norm below `d`, then `‖v‖ ≤ d ‖v‖₁` on `L`. -/
private theorem norm_le_mul_sum_abs_of_iSup_lt {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*}
    [Fintype ι] {L : Submodule ℝ (PiLp p fun _ : ι ↦ ℝ)} {d : ℝ}
    (hL : (⨆ x ∈ l1Ball p ι ∩ (L : Set (PiLp p fun _ : ι ↦ ℝ)), ‖x‖ₑ) < ENNReal.ofReal d)
    {v : PiLp p fun _ : ι ↦ ℝ} (hv : v ∈ L) : ‖v‖ ≤ d * ∑ i, |v i| := by
  have ht0 : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)
  rcases ht0.eq_or_lt with h0 | hpos
  · have hv0 : v = 0 := by
      ext i
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (v i)).1 h0.symm i
        (mem_univ i)
    rw [← h0, mul_zero, hv0, norm_zero]
  have hw : (∑ i, |v i|)⁻¹ • v ∈ l1Ball p ι ∩ (L : Set _) := by
    refine ⟨(mem_l1Ball _).2 ?_, L.smul_mem _ hv⟩
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hpos, ← mul_sum,
      inv_mul_cancel₀ hpos.ne', le_refl]
  have hlt := (le_iSup₂ (f := fun x _ ↦ ‖x‖ₑ) _ hw).trans_lt hL
  rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff', norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hpos, inv_mul_lt_iff₀ hpos] at hlt
  linarith [hlt.1]

/-- A subspace of `ℓᵖ(Fin N)` of codimension at most `m` is the kernel of a measurement matrix
with `m` rows, read on the same coordinates. -/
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
    have hp : 0 ≤ 1 - 1 / p.toReal := by
      rw [one_div, ← ENNReal.toReal_inv, sub_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using ENNReal.inv_le_one.2 Fact.out)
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
  have hpinv : p⁻¹.toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ENNReal.inv_le_one.2 Fact.out)
  set q : ℝ := 1 - p⁻¹.toReal
  have hq0 : 0 ≤ q := by linarith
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
  set s : ℕ := ⌊10 / β⌋₊ with hs
  have hsβ : 9 < s * β := by
    have := Nat.lt_floor_add_one (10 / β)
    rw [← hs, div_lt_iff₀ hβ0] at this
    nlinarith [min_le_left 1 (Real.log (Real.exp 1 * N / m) / m)]
  have hsβ' : s * β ≤ 10 := by
    have := Nat.floor_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 10) hβ0.le)
    rwa [← hs, le_div_iff₀ hβ0] at this
  have hs0 : 0 < s := by
    by_contra hneg
    simp only [not_lt, nonpos_iff_eq_zero] at hneg
    simp [hneg] at hsβ
    linarith
  refine le_gelfandWidth_iff.2 fun L hL ↦ not_lt.1 fun hlt ↦ ?_
  obtain ⟨A, hA⟩ := exists_matrix_of_rank_quotient_le hL
  -- `2 (2s) ^ q β ^ q / 50 = 2 (2sβ) ^ q / 50 ≤ 2 (2sβ) / 50 < 1`
  have hd : 2 * (2 * s : ℝ) ^ (1 - 1 / p.toReal) * (β ^ q / 50) < 1 := by
    rw [hqp, mul_div_assoc', mul_assoc, ← Real.mul_rpow (by positivity) hβ0.le]
    have h2sβ : 1 ≤ 2 * s * β := by nlinarith
    have := Real.rpow_le_rpow_of_exponent_le h2sβ hq1
    rw [Real.rpow_one] at this
    nlinarith
  have hcount := mul_log_le_of_forall_norm_le p hmN hs0 (by positivity) hd fun v hv ↦ by
    simpa [restrictedL1Norm_def] using norm_le_mul_sum_abs_of_iSup_lt hlt (hA v hv)
  have h' : 9 < s * (Real.log (Real.exp 1 * N / m) / m) :=
    hsβ.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg s))
  rw [mul_div_assoc', lt_div_iff₀ hm'] at h'
  linarith

end PiLp
