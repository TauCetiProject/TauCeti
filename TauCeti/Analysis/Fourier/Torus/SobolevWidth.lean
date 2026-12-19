/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.ApproximationNumber
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

/-!
# Two-sided bounds for the widths of Sobolev balls on the torus

The approximation numbers `aₙ` of the embedding of the isotropic Sobolev space `Hˢ(𝕋ᵈ)` into
`L²(𝕋ᵈ)`, the Fourier multiplier `sobolevMultiplier d s` with symbol `(1 + |k|²) ^ (-s/2)`, are of
the order `n ^ (-s/d)`. Both bounds count lattice points in cubes: the symbol is at most
`3ˢ n ^ (-s/d)` outside a cube of at most `n` frequencies, and at least
`(1 + d) ^ (-s/2) (n + 1) ^ (-s/d)` on a cube of more than `n` frequencies.

## Main statements

* `TauCeti.UnitAddTorus.singularValue_sobolevMultiplier_le`: for `n ≥ 1`,
  `aₙ ≤ 3ˢ n ^ (-s/d)`.
* `TauCeti.UnitAddTorus.le_singularValue_sobolevMultiplier`: for `d ≥ 1` and every `n`,
  `(1 + d) ^ (-s/2) (n + 1) ^ (-s/d) ≤ aₙ`.

For `n = 0` the upper bound fails when `d ≥ 1` and `s > 0`: then `a₀ = 1` (the symbol is `1` at
`k = 0`) while `0 ^ (-s/d) = 0`.

## References

* A. Pinkus, *n-Widths in Approximation Theory*, Ergebnisse der Mathematik 7, Springer, 1985,
  Chapter IV, for the circle; the cube counts here give the classical order `n ^ (-s/d)`.
-/

public section

noncomputable section

open scoped NNReal

namespace TauCeti.UnitAddTorus

/-- The norm of the entry of the Sobolev symbol at `k` is `sobolevWeight d s k`. -/
private theorem nnnorm_sobolevSymbol (d : ℕ) (s : ℝ≥0) (k : Fin d → ℤ) :
    (‖boundedSymbol (sobolevWeight d s) (abs_sobolevWeight_le_one d s) k‖₊ : ℝ) =
      sobolevWeight d s k := by
  rw [coe_nnNorm, norm_boundedSymbol, abs_of_nonneg (sobolevWeight_nonneg d s k)]

/-- The cube `{k : |kⱼ| ≤ m}` in `ℤᵈ` has `(2m + 1) ^ d` points. -/
private theorem card_piFinset_Icc (d m : ℕ) :
    (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(m : ℤ)) m).card = (2 * m + 1) ^ d := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

/-- If `x² ≤ |k|²` for some `x > 0`, then the Sobolev symbol at `k` is at most `x ^ (-s)`. -/
private theorem sobolevWeight_le_rpow {d : ℕ} (s : ℝ≥0) {k : Fin d → ℤ} {x : ℝ} (hx : 0 < x)
    (h : x ^ 2 ≤ ∑ i, ((k i : ℤ) : ℝ) ^ 2) : sobolevWeight d s k ≤ x ^ (-(s : ℝ)) := by
  calc sobolevWeight d s k ≤ (x ^ 2) ^ (-((s : ℝ) / 2)) := by
        rw [sobolevWeight_def]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
          (neg_nonpos.2 (by positivity))
    _ = x ^ (-(s : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      ring_nf

/-- For `n ≥ 1` the approximation numbers of the Sobolev embedding satisfy `aₙ ≤ 3ˢ n ^ (-s/d)`.
For `d = 0` there is a single frequency and `aₙ = 0`. For `n = 0`, `d ≥ 1` and `s > 0` the bound
fails, since `a₀ = 1` while `0 ^ (-s/d) = 0`. -/
theorem singularValue_sobolevMultiplier_le {d : ℕ} (s : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    ((sobolevMultiplier d s).singularValue n : ℝ) ≤
      (3 : ℝ) ^ (s : ℝ) * (n : ℝ) ^ (-((s : ℝ) / d)) := by
  -- The side `r = n ^ (1/d)` of a cube of volume `n`, and the integer `m = ⌊r/3⌋`.
  set r : ℝ := (n : ℝ) ^ ((d : ℝ)⁻¹) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  set m := ⌊r / 3⌋₊ with hm
  have hmr : r / 3 ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have hmr' : 2 * (m : ℝ) + 1 ≤ r := by
    rcases lt_or_ge r 3 with h | h
    · rw [hm, Nat.floor_eq_zero.2 (by linarith)]
      norm_num
      exact hr1
    · linarith [Nat.floor_le (show 0 ≤ r / 3 by positivity)]
  -- At most `n` frequencies lie in the cube `|kⱼ| ≤ m`.
  have hcard : (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(m : ℤ)) m).card ≤ n := by
    rw [card_piFinset_Icc]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simpa using hn
    have h : ((2 * m + 1 : ℕ) : ℝ) ^ d ≤ n := by
      rw [← Real.rpow_inv_natCast_pow n.cast_nonneg hd.ne', ← hr]
      gcongr
      push_cast
      exact hmr'
    exact_mod_cast h
  rw [sobolevMultiplier_def, singularValue_fourierMultiplier]
  have ht : 0 ≤ (3 : ℝ) ^ (s : ℝ) * (n : ℝ) ^ (-((s : ℝ) / d)) := by positivity
  refine (NNReal.coe_le_coe.2 (lp.singularValue_diagonalCLM_le _ hcard
    (C := Real.toNNReal _) fun k hk ↦ ?_)).trans_eq (Real.coe_toNNReal _ ht)
  -- Outside the cube some `|kⱼ| ≥ m + 1`, so the symbol is at most `(m + 1) ^ (-s)`.
  rw [Fintype.mem_piFinset, not_forall] at hk
  obtain ⟨j, hj⟩ := hk
  have hkj : ((m : ℤ) + 1) ^ 2 ≤ k j ^ 2 := by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    rcases hj with hj | hj <;> nlinarith
  have hsum : ((m : ℝ) + 1) ^ 2 ≤ ∑ i, ((k i : ℤ) : ℝ) ^ 2 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ ((k i : ℤ) : ℝ) ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))
    exact_mod_cast hkj
  refine NNReal.coe_le_coe.1 ?_
  rw [nnnorm_sobolevSymbol, Real.coe_toNNReal _ ht]
  calc sobolevWeight d s k ≤ ((m : ℝ) + 1) ^ (-(s : ℝ)) :=
        sobolevWeight_le_rpow s (by positivity) hsum
    _ ≤ (r / 3) ^ (-(s : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hmr (neg_nonpos.2 s.coe_nonneg)
    _ = (3 : ℝ) ^ (s : ℝ) * (n : ℝ) ^ (-((s : ℝ) / d)) := by
      rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
        div_inv_eq_mul, mul_comm, hr, ← Real.rpow_mul n.cast_nonneg]
      ring_nf

/-- For `d ≥ 1` the approximation numbers of the Sobolev embedding satisfy
`(1 + d) ^ (-s/2) (n + 1) ^ (-s/d) ≤ aₙ`. For `d = 0` the bound reads `1 ≤ aₙ`, which fails for
`n ≥ 1`. -/
theorem le_singularValue_sobolevMultiplier {d : ℕ} (hd : 1 ≤ d) (s : ℝ≥0) (n : ℕ) :
    (1 + (d : ℝ)) ^ (-((s : ℝ) / 2)) * ((n : ℝ) + 1) ^ (-((s : ℝ) / d)) ≤
      ((sobolevMultiplier d s).singularValue n : ℝ) := by
  -- The side `r = (n + 1) ^ (1/d)` of a cube of volume `n + 1`, and `L = ⌈(r - 1)/2⌉ ≤ r`.
  set r : ℝ := ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
  have hrd : r ^ d = n + 1 := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  set L := ⌈(r - 1) / 2⌉₊
  have hLr : r ≤ 2 * L + 1 := by linarith [Nat.le_ceil ((r - 1) / 2)]
  have hLr' : (L : ℝ) ≤ r := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (r - 1) / 2 by linarith)]
  -- More than `n` frequencies lie in the cube `|kⱼ| ≤ L`.
  have hcard : n < (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) L).card := by
    rw [card_piFinset_Icc]
    have h : (n : ℝ) < ((2 * L + 1 : ℕ) : ℝ) ^ d := by
      calc (n : ℝ) < n + 1 := lt_add_one _
        _ = r ^ d := hrd.symm
        _ ≤ ((2 * L + 1 : ℕ) : ℝ) ^ d := by gcongr; push_cast; exact hLr
    exact_mod_cast h
  rw [sobolevMultiplier_def, singularValue_fourierMultiplier]
  have hc : 0 ≤ (1 + (d : ℝ)) ^ (-((s : ℝ) / 2)) * ((n : ℝ) + 1) ^ (-((s : ℝ) / d)) := by
    positivity
  refine (Real.coe_toNNReal _ hc).symm.trans_le (NNReal.coe_le_coe.2
    (lp.le_singularValue_diagonalCLM _ hcard (c := Real.toNNReal _) fun k hk ↦ ?_))
  -- On the cube `|k|² ≤ d L² ≤ d r²`, and `1 + d r² ≤ (1 + d) r²`.
  rw [Fintype.mem_piFinset] at hk
  have hsum : 1 + ∑ i, ((k i : ℤ) : ℝ) ^ 2 ≤ (1 + d) * r ^ 2 := by
    have hk2 (i : Fin d) : ((k i : ℤ) : ℝ) ^ 2 ≤ r ^ 2 := by
      have := Finset.mem_Icc.1 (hk i)
      have h2 : ((k i : ℤ) : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
        have h2 : k i ^ 2 ≤ (L : ℤ) ^ 2 := sq_le_sq' this.1 this.2
        exact_mod_cast h2
      exact h2.trans (pow_le_pow_left₀ L.cast_nonneg hLr' 2)
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hk2 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    nlinarith
  refine NNReal.coe_le_coe.1 ?_
  rw [nnnorm_sobolevSymbol, Real.coe_toNNReal _ hc, sobolevWeight_def]
  have hs : -((s : ℝ) / 2) ≤ 0 := neg_nonpos.2 (by positivity)
  calc (1 + (d : ℝ)) ^ (-((s : ℝ) / 2)) * ((n : ℝ) + 1) ^ (-((s : ℝ) / d))
      = ((1 + d) * r ^ 2) ^ (-((s : ℝ) / 2)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), hr, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
        ring_nf
    _ ≤ (1 + ∑ i, ((k i : ℤ) : ℝ) ^ 2) ^ (-((s : ℝ) / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hsum hs

end TauCeti.UnitAddTorus
