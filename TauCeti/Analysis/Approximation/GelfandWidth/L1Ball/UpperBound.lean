/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.GelfandWidth.L1Ball.Basic
public import TauCeti.Statistics.HighDimensional.SparseRecovery.Robust.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Data.ENNReal.Inv
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.Statistics.HighDimensional.SparseRecovery.Concentration

/-!
# An upper bound for the Gelfand widths of the ℓ¹ ball

For `1 ≤ p ≤ 2` and `m ≥ 1`, the Gelfand `m`-width of the ℓ¹ unit ball of `ℝᴺ` in `ℓᵖ` satisfies

`d^m(B₁ᴺ, ℓᵖ) ≤ 128 · min(1, log(eN/m)/m) ^ (1 - 1/p)`

(`PiLp.gelfandWidth_l1Ball_le`). For `m < N` the lower bound `PiLp.le_gelfandWidth_l1Ball` has the
same form, so the two determine these widths up to an absolute constant; for `m ≥ N` the width is
`0`. The compressive widths, the least worst-case errors of recovering the vectors of the ℓ¹ ball
from `m` linear measurements, are at most twice as large
(`PiLp.compressiveWidth_l1Ball_le_two_mul_gelfandWidth`), which bounds them by the same expression
with constant `256` (`PiLp.compressiveWidth_l1Ball_le`).

The kernel of a matrix `A` with `m` rows is a subspace of codimension at most `m`. If `A` has the
`ℓ²`-robust null space property of order `s > 0` with constant `ρ`, then for `1 ≤ p ≤ 2`
`‖v‖_p ≤ (1 + ρ) s ^ (1/p - 1) ‖v‖₁` on this kernel, which bounds the width
(`PiLp.gelfandWidth_l1Ball_le_of_hasRobustNullspace`). A matrix with restricted isometry constant
`δ₂ₛ ≤ 1/2` has this property with some `ρ < 1`, and such a matrix exists when `s` is of order
`m/log(eN/m)`, by the tail bound for Gaussian matrices. If `m` is below a multiple of `log(eN/m)`,
the trivial bound `d^m ≤ 1` is enough.

## Main results

* `PiLp.gelfandWidth_l1Ball_le_of_hasRobustNullspace`: the width bound from one matrix with the
  robust null space property.
* `PiLp.gelfandWidth_l1Ball_le`: the upper bound for the Gelfand widths of the ℓ¹ ball.
* `PiLp.compressiveWidth_l1Ball_le`: the upper bound for its compressive widths.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Theorem 10.9, p. 317, proof pp. 317–319, and Corollary 10.6, p. 315. Their constant is
  `1152 √2 (1 + e⁻¹)`; the proof here bounds the norms on the kernel directly instead of passing
  through the error of basis pursuit.
-/

public section

open Finset EuclideanSpace TauCeti
open scoped ENNReal

namespace PiLp

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- **The Gelfand width of the ℓ¹ ball from the robust null space property.** If a matrix `A` with
`m` rows has the `ℓ²`-robust null space property of order `s > 0` with constants `ρ` and `τ`,
then for `1 ≤ p ≤ 2` the Gelfand `m`-width of the ℓ¹ ball in `ℓᵖ` is at most
`(1 + ρ) s ^ (1/p - 1)`. -/
theorem gelfandWidth_l1Ball_le_of_hasRobustNullspace {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] {A : Matrix κ ι ℝ} {s : ℕ} {ρ τ : ℝ} (hp : p ≤ 2) (hs : 0 < s)
    (hA : A.HasRobustNullspace s ρ τ) :
    gelfandWidth (l1Ball p ι) (Fintype.card κ) ≤
      ENNReal.ofReal ((1 + ρ) * (s : ℝ) ^ (p⁻¹.toReal - 1)) := by
  have hptop : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp
  have hp1 : 1 ≤ p.toReal := p.dichotomy.resolve_left hptop
  have hp2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp
  -- `A` as a map from `ℓᵖ` to the Euclidean space of measurements.
  let f : (PiLp p fun _ : ι ↦ ℝ) →ₗ[ℝ] EuclideanSpace ℝ κ := Matrix.toLpLin p 2 A
  have hrank : Module.rank ℝ ((PiLp p fun _ : ι ↦ ℝ) ⧸ LinearMap.ker f) ≤ Fintype.card κ := by
    simpa [(WithLp.linearEquiv 2 ℝ (κ → ℝ)).rank_eq] using f.lift_rank_quotient_ker_le
  refine (gelfandWidth_le hrank).trans (iSup₂_le fun x hx ↦ ?_)
  -- The vector `x`, read in the Euclidean space with the same coordinates.
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (WithLp.ofLp x)
  have hx1 : y.restrictedL1Norm univ ≤ 1 := by
    simpa [restrictedL1Norm_def, y] using (mem_l1Ball x).1 hx.1
  have hAx : Matrix.toEuclideanLin A y = 0 := by
    simpa only [f, y, Matrix.toLpLin_apply, WithLp.ofLp_toLp] using LinearMap.mem_ker.1 hx.2
  rcases lt_or_ge ρ 0 with hρ | hρ
  · -- For `ρ < 0` the property with `S = ∅` forces `x = 0`.
    have h := (A.hasRobustNullspace_def s ρ τ).1 hA y ∅ (by simp)
    rw [hAx, sum_empty, Real.sqrt_zero, norm_zero, mul_zero, add_zero, compl_empty] at h
    have hy : y.restrictedL1Norm univ = 0 := by
      refine le_antisymm (not_lt.1 fun hpos ↦ h.not_gt ?_) (y.restrictedL1Norm_nonneg _)
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hρ hpos) (by positivity)
    have hx0 : x = 0 := by
      ext j
      simpa [y] using restrictedL1Norm_eq_zero_iff.1 hy j (mem_univ j)
    simp [hx0]
  have hnorm : ‖x‖ = y.lpNorm p.toReal := by
    rw [lpNorm_eq_norm_toLp _ (by linarith), ENNReal.ofReal_toReal hptop]
  rw [← ofReal_norm, hnorm, ENNReal.toReal_inv]
  refine ENNReal.ofReal_le_ofReal ((hA.lpNorm_le hs hρ hp1 hp2 y).trans ?_)
  rw [hAx, norm_zero, mul_zero, add_zero]
  exact mul_le_of_le_one_right (by positivity) hx1

/-- The choice of the order: if `1 ≤ m < N` and `2048 log(eN/m) ≤ m`, some `s ≥ 1` of order
`m/log(eN/m)` satisfies the sample size condition for `δ₂ₛ ≤ 1/2`. -/
private theorem exists_order {m N : ℕ} (hm : 0 < m) (hmN : m < N)
    (h : 2048 * Real.log (Real.exp 1 * N / m) ≤ m) :
    ∃ s : ℕ, 0 < s ∧ 2 * s ≤ N ∧
      (s : ℝ)⁻¹ ≤ 4096 * (Real.log (Real.exp 1 * N / m) / m) ∧
      8 / (1 / 2 : ℝ) ^ 2 * (((2 * s : ℕ) : ℝ) * (9 + 2 * Real.log (N / ((2 * s : ℕ) : ℝ))) +
        2 * Real.log 2) < m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : (m : ℝ) < N := by exact_mod_cast hmN
  have hN0 : (0 : ℝ) < N := hm'.trans hN
  have hsplit : Real.log (Real.exp 1 * N / m) = 1 + Real.log (N / m) := by
    rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have hL1 : 1 ≤ Real.log (Real.exp 1 * N / m) := by
    linarith [Real.log_nonneg ((one_le_div hm').2 hN.le)]
  set L := Real.log (Real.exp 1 * N / m)
  have hx1 : 1 ≤ m / (2048 * L) := (one_le_div (by positivity)).2 h
  set s := ⌊m / (2048 * L)⌋₊
  have hs : 0 < s := Nat.floor_pos.2 hx1
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  -- `2048 s L ≤ m ≤ 4096 s L`
  have hsm : s * (2048 * L) ≤ m := (le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity))
  have hms : m ≤ 4096 * L * s := by
    have := (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one (m / (2048 * L)))
    nlinarith
  have hsL : (s : ℝ) ≤ s * L := le_mul_of_one_le_right (by positivity) hL1
  refine ⟨s, hs, ?_, ?_, ?_⟩
  · have : (2 * s : ℝ) ≤ N := by linarith
    exact_mod_cast this
  · rw [mul_div_assoc', inv_le_comm₀ (by positivity) (by positivity), inv_div,
      div_le_iff₀ (by positivity)]
    linarith
  · -- `N/(2s) ≤ (N/m) · 2048 · L`, and `log L ≤ L - 1`
    have hlog2 := Real.log_two_lt_d9
    have hlog : Real.log (N / ((2 * s : ℕ) : ℝ)) ≤ 8 * L := by
      have hle : N / ((2 * s : ℕ) : ℝ) ≤ N / m * (2 ^ 11 * L) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hm']
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hms hN0.le]
      have := Real.log_le_log (by positivity) hle
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_pow] at this
      push_cast at this ⊢
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < L)]
    push_cast at hlog ⊢
    nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ s)]

/-- For `1 ≤ p ≤ 2` the exponent `1 - 1/p` is at most `1/2`, so `y ≤ 4096 β` gives
`y ^ (1 - 1/p) ≤ 64 β ^ (1 - 1/p)`. -/
private theorem rpow_le_of_le_mul (hp : p ≤ 2) {y β : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ 4096 * β) : y ^ (1 - p⁻¹.toReal) ≤ 64 * β ^ (1 - p⁻¹.toReal) := by
  have hβ0 : 0 ≤ β := by linarith
  have hq0 : 0 ≤ 1 - p⁻¹.toReal := by
    simpa [ENNReal.toReal_inv] using ENNReal.one_sub_one_div_toReal_nonneg (Fact.out : 1 ≤ p)
  have hq1 : 1 - p⁻¹.toReal ≤ 1 / 2 := by
    have := ENNReal.one_div_toReal_sub_one_div_toReal_nonneg (one_pos.trans_le Fact.out).ne' hp
    rw [ENNReal.toReal_ofNat, one_div p.toReal, ← ENNReal.toReal_inv] at this
    linarith
  have h64 : (4096 : ℝ) ^ (1 - p⁻¹.toReal) ≤ 64 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1).trans_eq ?_
    rw [← Real.sqrt_eq_rpow, show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine (Real.rpow_le_rpow hy0 hy hq0).trans ?_
  rw [Real.mul_rpow (by norm_num) hβ0]
  gcongr

/-- **An upper bound for the Gelfand widths of the ℓ¹ ball** (Foucart–Rauhut, Theorem 10.9). For
`1 ≤ p ≤ 2` and `m ≥ 1`, the Gelfand `m`-width of the ℓ¹ unit ball of `ℝᴺ` in `ℓᵖ` is at most
`128 min(1, log(eN/m)/m) ^ (1 - 1/p)`. -/
theorem gelfandWidth_l1Ball_le {m N : ℕ} (hp : p ≤ 2) (hm : 0 < m) :
    gelfandWidth (l1Ball p (Fin N)) m ≤
      ENNReal.ofReal
        (128 * min 1 (Real.log (Real.exp 1 * N / m) / m) ^ (1 - p⁻¹.toReal)) := by
  rcases le_or_gt N m with hNm | hmN
  · -- with at least `N` measurements the width vanishes
    rw [gelfandWidth_l1Ball_eq_zero p (Fin N) (by simpa using hNm)]
    exact zero_le
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : 0 < Real.log (Real.exp 1 * N / m) := by
    refine Real.log_pos ((one_lt_div hm').2 ?_)
    have hN : (m : ℝ) < N := by exact_mod_cast hmN
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  set β := min 1 (Real.log (Real.exp 1 * N / m) / m) with hβ
  rcases le_or_gt (2048 * Real.log (Real.exp 1 * N / m)) m with h | h
  · obtain ⟨s, hs, hsN, hsβ, hsize⟩ := exists_order hm hmN h
    obtain ⟨A, hA⟩ := exists_restrictedIsometryConstant_le (Fin m) (Fin N) (s := 2 * s)
      (by simpa using hsN) (δ := 1 / 2) (by norm_num) (by simpa using hsize)
    have h41 : (1 / 2 : ℝ) < 4 / √41 := by
      rw [div_lt_div_iff₀ two_pos (by positivity), one_mul, Real.sqrt_lt' (by norm_num)]
      norm_num
    obtain ⟨-, hρ1, -, hNSP⟩ :=
      Matrix.hasRobustNullspace_of_restrictedIsometryConstant_lt rfl (hA.trans_lt h41)
    have hβs : (s : ℝ)⁻¹ ≤ 4096 * β := by
      rwa [hβ, min_eq_right ((div_le_one hm').2 (by linarith))]
    have hw := gelfandWidth_l1Ball_le_of_hasRobustNullspace p hp hs hNSP
    rw [Fintype.card_fin] at hw
    refine hw.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← neg_sub 1, Real.rpow_neg (Nat.cast_nonneg s), ← Real.inv_rpow (Nat.cast_nonneg s)]
    have h1 := rpow_le_of_le_mul p hp (by positivity) hβs
    have h2 : 0 ≤ (s : ℝ)⁻¹ ^ (1 - p⁻¹.toReal) := by positivity
    nlinarith
  · -- with few measurements the width is at most one
    refine (gelfandWidth_l1Ball_le_one p (Fin N) m).trans (ENNReal.one_le_ofReal.2 ?_)
    have h1 : 1 ≤ 4096 * β := by
      rw [hβ, mul_min_of_nonneg _ _ (by norm_num), mul_div_assoc']
      exact le_min (by norm_num) ((one_le_div hm').2 (by linarith))
    have := rpow_le_of_le_mul p hp zero_le_one h1
    rw [Real.one_rpow] at this
    linarith

/-- **An upper bound for the compressive widths of the ℓ¹ ball** (Foucart–Rauhut, Corollary 10.6).
For `1 ≤ p ≤ 2` and `m ≥ 1`, the vectors of the ℓ¹ unit ball of `ℝᴺ` can be recovered from `m`
linear measurements with worst-case `ℓᵖ` error at most
`256 min(1, log(eN/m)/m) ^ (1 - 1/p)`, up to an arbitrarily small excess. -/
theorem compressiveWidth_l1Ball_le {m N : ℕ} (hp : p ≤ 2) (hm : 0 < m) :
    compressiveWidth (l1Ball p (Fin N)) m ≤
      ENNReal.ofReal
        (256 * min 1 (Real.log (Real.exp 1 * N / m) / m) ^ (1 - p⁻¹.toReal)) := by
  refine (compressiveWidth_l1Ball_le_two_mul_gelfandWidth p (Fin N) m).trans ?_
  rw [show (256 : ℝ) = 2 * 128 by norm_num, mul_assoc, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat]
  gcongr
  exact gelfandWidth_l1Ball_le p hp hm

end PiLp
