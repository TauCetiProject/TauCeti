/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Fourier.Torus.Sobolev
public import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Data.Int.Interval
import TauCeti.Order.Northcott.Enumeration

/-!
# Approximation numbers of Fourier multipliers on the torus

The Fourier multiplier `TauCeti.UnitAddTorus.fourierMultiplier m` on `L²(𝕋ᵈ)` has the same
approximation numbers as the diagonal operator `lp.diagonalCLM m` on `ℓ²(ℤᵈ)`
(`TauCeti.UnitAddTorus.singularValue_fourierMultiplier`). This reduces its approximation numbers
to a count of frequencies: `aₙ ≤ C` exactly when `‖m k‖ ≤ C` outside a set of at most `n`
frequencies (`lp.singularValue_diagonalCLM_le_iff`), and `c ≤ aₙ` when `c ≤ ‖m k‖` on a set of
more than `n` frequencies (`lp.le_singularValue_diagonalCLM`). If the magnitudes `‖m k‖` decrease
along an enumeration `e : ℕ ≃ ℤᵈ`, then `aₙ = ‖m (e n)‖` (`lp.singularValue_diagonalCLM_of_equiv`).

The isotropic Sobolev space `Hˢ(𝕋ᵈ)` with the squared norm `∑ₖ (1 + |k|²)ˢ |f̂(k)|²` is isometric to
`L²(𝕋ᵈ)` by the inverse multiplier, so the widths of its unit ball in `L²(𝕋ᵈ)` are the approximation
numbers of the multiplier with the symbol `(1 + |k|²) ^ (-s/2)` (`sobolevMultiplier d s`). The
circle Sobolev spaces `TauCeti.CircleSobolev` use the weight `(1 + |k|)^(2s)`; their inclusion
into `L²` is the multiplier with symbol `(1 + |k|)^(-s)`, which differs from `(1 + k²)^(-s/2)` by
a factor between `1` and `2^(s/2)`. On the circle the values `1 + k²`, `k ∈ ℤ`, in increasing
order are `1, 2, 2, 5, 5, ...`, and the approximation numbers are `aₙ = (1 + ⌈n/2⌉²) ^ (-s/2)`.

## Main statements

* `TauCeti.UnitAddTorus.singularValue_fourierMultiplier`:
  `aₙ(fourierMultiplier m) = aₙ(lp.diagonalCLM m)`.
* `TauCeti.UnitAddTorus.exists_equiv_singularValue_sobolevMultiplier`: ordering frequencies by
  length gives the approximation numbers for all Sobolev orders.
* `TauCeti.UnitAddTorus.singularValue_sobolevMultiplier_one`: on the circle,
  `aₙ = (1 + ((n + 1) / 2)²) ^ (-s/2)`, with the division in `ℕ`.
* `TauCeti.UnitAddTorus.singularValue_sobolevMultiplier_le`: for `n ≥ 1`,
  `aₙ ≤ 3ˢ n ^ (-s/d)`.
* `TauCeti.UnitAddTorus.le_singularValue_sobolevMultiplier`: for `d ≥ 1` and every `n`,
  `(1 + d) ^ (-s/2) (n + 1) ^ (-s/d) ≤ aₙ`.

For `n = 0` the upper bound fails when `d ≥ 1` and `s > 0`: then `a₀ = 1` (the symbol is `1` at
`k = 0`) while `0 ^ (-s/d) = 0`.

## References

* A. Pinkus, *n-Widths in Approximation Theory*, Ergebnisse der Mathematik 7, Springer, 1985.
  The statement on the circle is adapted from Chapter IV, Corollary 4.3, p. 97.
-/

public section

noncomputable section

open scoped lp ENNReal NNReal

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

/-- A Fourier multiplier has the same approximation numbers as the diagonal operator with the same
symbol on `ℓ²(ℤᵈ)`. -/
theorem singularValue_fourierMultiplier {d : Type*} [Fintype d] (m : ℓ^∞(d → ℤ, ℂ)) (n : ℕ) :
    (fourierMultiplier m).singularValue n = (lp.diagonalCLM (p := 2) m).singularValue n := by
  rw [fourierMultiplier_eq_diagonal, HilbertBasis.singularValue_diagonal]

/-- A single enumeration of the frequencies in order of length gives the approximation
numbers for every nonnegative Sobolev order, starting with the zero frequency at index zero. -/
theorem exists_equiv_singularValue_sobolevMultiplier {d : ℕ} (hd : 1 ≤ d) :
    ∃ e : ℕ ≃ (Fin d → ℤ), Monotone (fun n ↦ ‖latticePoint (e n)‖) ∧
      ∀ (s : ℝ≥0) (n : ℕ), ((sobolevMultiplier d s).singularValue n : ℝ) =
        (1 + ‖latticePoint (e n)‖ ^ 2) ^ (-((s : ℝ) / 2)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨e, he⟩ := exists_equiv_monotone_comp_of_finite_setOf_le
    (fun k : Fin d → ℤ ↦ ‖latticePoint k‖) finite_setOf_norm_latticePoint_le
  refine ⟨e, he, fun s n ↦ ?_⟩
  let w := boundedSymbol (sobolevWeight d s) (abs_sobolevWeight_le_one d s)
  have hw : Antitone fun i ↦ ‖w (e i)‖ := by
    intro i j hij
    simp only [w, norm_boundedSymbol_sobolevWeight]
    apply sobolevWeight_le_sobolevWeight
    have hij' : ‖latticePoint (e i)‖ ≤ ‖latticePoint (e j)‖ := he hij
    simpa only [EuclideanSpace.real_norm_sq_eq, latticePoint_apply] using
      pow_le_pow_left₀ (norm_nonneg _) hij' 2
  rw [sobolevMultiplier_def, singularValue_fourierMultiplier,
    lp.singularValue_diagonalCLM_of_equiv _ e hw]
  simp only [w, coe_nnNorm, norm_boundedSymbol_sobolevWeight, sobolevWeight_def,
    EuclideanSpace.real_norm_sq_eq, latticePoint_apply]

/-- On the circle the approximation numbers are `(1 + ⌈n/2⌉²) ^ (-s/2)`, with `⌈n/2⌉` written
`(n + 1) / 2` in `ℕ`. -/
theorem singularValue_sobolevMultiplier_one (s : ℝ≥0) (n : ℕ) :
    ((sobolevMultiplier 1 s).singularValue n : ℝ) =
      (1 + (((n + 1) / 2 : ℕ) : ℝ) ^ 2) ^ (-((s : ℝ) / 2)) := by
  set w := boundedSymbol (sobolevWeight 1 s) (abs_sobolevWeight_le_one 1 s)
  generalize hq : (n + 1) / 2 = q
  set m : ℤ := (q : ℤ) with hm
  -- The frequencies of the circle are the functions `Fin 1 → ℤ`, identified with `ℤ`.
  set φ := (Equiv.funUnique (Fin 1) ℤ).symm
  have hsum : ∀ k : Fin 1 → ℤ, ∑ j, ((k j : ℤ) : ℝ) ^ 2 = ((φ.symm k : ℤ) : ℝ) ^ 2 := fun k ↦ by
    simp [φ]
  have hval : sobolevWeight 1 s (φ m) = (1 + (q : ℝ) ^ 2) ^ (-((s : ℝ) / 2)) := by
    simp [sobolevWeight_def, φ, hm]
  rw [← hval, ← norm_boundedSymbol_sobolevWeight, ← coe_nnNorm, NNReal.coe_inj,
    sobolevMultiplier_def, singularValue_fourierMultiplier]
  refine le_antisymm ?_ ?_
  · -- At most `n` frequencies satisfy `|k| < m`; all others have a weight at most that of `m`.
    refine lp.singularValue_diagonalCLM_le w (s := (Finset.Ioo (-m) m).map φ.toEmbedding)
      (by rw [Finset.card_map, Int.card_Ioo]; omega) fun k hk ↦ ?_
    rw [Finset.mem_map_equiv, Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hk
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, norm_boundedSymbol_sobolevWeight,
      norm_boundedSymbol_sobolevWeight]
    refine sobolevWeight_le_sobolevWeight s ?_
    rw [hsum, hsum, Equiv.symm_apply_apply]
    have : 0 ≤ m := by omega
    have : m ^ 2 ≤ (φ.symm k) ^ 2 := by
      rcases hk with hk | hk <;> nlinarith
    exact_mod_cast this
  · -- More than `n` frequencies satisfy `|k| ≤ m`, and their weights are at least that of `m`.
    refine lp.le_singularValue_diagonalCLM w (s := (Finset.Icc (-m) m).map φ.toEmbedding)
      (by rw [Finset.card_map, Int.card_Icc]; omega) fun k hk ↦ ?_
    rw [Finset.mem_map_equiv, Finset.mem_Icc] at hk
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, norm_boundedSymbol_sobolevWeight,
      norm_boundedSymbol_sobolevWeight]
    refine sobolevWeight_le_sobolevWeight s ?_
    rw [hsum, hsum, Equiv.symm_apply_apply]
    exact_mod_cast sq_le_sq' hk.1 hk.2

/-- On the circle with `s = 1` the approximation number `a₁` is `2 ^ (-1/2)`, although the
frequencies `1` and `-1` are distinct. -/
example : ((sobolevMultiplier 1 1).singularValue 1 : ℝ) = 2 ^ (-(1 / 2 : ℝ)) := by
  rw [singularValue_sobolevMultiplier_one]
  norm_num

/-- If `x² ≤ |k|²` for some `x > 0`, then the Sobolev symbol at `k` is at most `x ^ (-s)`. -/
private theorem sobolevWeight_le_rpow {d : ℕ} (s : ℝ≥0) {k : Fin d → ℤ} {x : ℝ} (hx : 0 < x)
    (h : x ^ 2 ≤ ∑ i, ((k i : ℤ) : ℝ) ^ 2) : sobolevWeight d s k ≤ x ^ (-(s : ℝ)) := by
  calc sobolevWeight d s k ≤ (x ^ 2) ^ (-((s : ℝ) / 2)) := by
        rw [sobolevWeight_def]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
          (neg_nonpos.2 (by positivity))
    _ = x ^ (-(s : ℝ)) := by rw [← neg_div, Real.sq_rpow_div_two hx.le]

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
      simpa using hr1
    · linarith [Nat.floor_le (show 0 ≤ r / 3 by positivity)]
  -- At most `n` frequencies lie in the cube `|kⱼ| ≤ m`.
  have hcard : (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(m : ℤ)) m).card ≤ n := by
    rw [Fintype.card_piFinset_const, Int.card_Icc_neg_natCast_natCast]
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
  rw [coe_nnNorm, norm_boundedSymbol_sobolevWeight, Real.coe_toNNReal _ ht]
  calc sobolevWeight d s k ≤ ((m : ℝ) + 1) ^ (-(s : ℝ)) :=
        sobolevWeight_le_rpow s (by positivity) hsum
    _ ≤ (r / 3) ^ (-(s : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hmr (neg_nonpos.2 s.coe_nonneg)
    _ = (3 : ℝ) ^ (s : ℝ) * (n : ℝ) ^ (-((s : ℝ) / d)) := by
      rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
        div_inv_eq_mul, mul_comm]
      simp only [hr, ← Real.rpow_mul n.cast_nonneg, inv_mul_eq_div, neg_div]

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
    rw [Fintype.card_piFinset_const, Int.card_Icc_neg_natCast_natCast]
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
  rw [coe_nnNorm, norm_boundedSymbol_sobolevWeight, Real.coe_toNNReal _ hc, sobolevWeight_def]
  have hs : -((s : ℝ) / 2) ≤ 0 := neg_nonpos.2 (by positivity)
  calc (1 + (d : ℝ)) ^ (-((s : ℝ) / 2)) * ((n : ℝ) + 1) ^ (-((s : ℝ) / d))
      = ((1 + d) * r ^ 2) ^ (-((s : ℝ) / 2)) := by
        rw [← neg_div, Real.mul_rpow (by positivity) (by positivity),
          Real.sq_rpow_div_two (by positivity)]
        simp only [hr, ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) + 1), inv_mul_eq_div, neg_div]
    _ ≤ (1 + ∑ i, ((k i : ℤ) : ℝ) ^ 2) ^ (-((s : ℝ) / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hsum hs

end TauCeti.UnitAddTorus
