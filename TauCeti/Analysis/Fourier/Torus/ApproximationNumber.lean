/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Fourier.Torus.Sobolev
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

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
* `TauCeti.UnitAddTorus.singularValue_sobolevMultiplier_one`: on the circle,
  `aₙ = (1 + ((n + 1) / 2)²) ^ (-s/2)`, with the division in `ℕ`.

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
  have hnorm : ∀ k, (‖w k‖₊ : ℝ) = sobolevWeight 1 s k := fun k ↦ by
    rw [coe_nnNorm, norm_boundedSymbol, abs_of_nonneg (sobolevWeight_nonneg 1 s k)]
  have hval : sobolevWeight 1 s (φ m) = (1 + (q : ℝ) ^ 2) ^ (-((s : ℝ) / 2)) := by
    simp [sobolevWeight_def, φ, hm]
  rw [← hval, ← hnorm, NNReal.coe_inj, sobolevMultiplier_def, singularValue_fourierMultiplier]
  refine le_antisymm ?_ ?_
  · -- At most `n` frequencies satisfy `|k| < m`; all others have a weight at most that of `m`.
    refine lp.singularValue_diagonalCLM_le w (s := (Finset.Ioo (-m) m).map φ.toEmbedding)
      (by rw [Finset.card_map, Int.card_Ioo]; omega) fun k hk ↦ ?_
    rw [Finset.mem_map_equiv, Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hk
    rw [← NNReal.coe_le_coe, hnorm, hnorm]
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
    rw [← NNReal.coe_le_coe, hnorm, hnorm]
    refine sobolevWeight_le_sobolevWeight s ?_
    rw [hsum, hsum, Equiv.symm_apply_apply]
    exact_mod_cast sq_le_sq' hk.1 hk.2

/-- On the circle with `s = 1` the approximation number `a₁` is `2 ^ (-1/2)`, although the
frequencies `1` and `-1` are distinct. -/
example : ((sobolevMultiplier 1 1).singularValue 1 : ℝ) = 2 ^ (-(1 / 2 : ℝ)) := by
  rw [singularValue_sobolevMultiplier_one]
  norm_num

end TauCeti.UnitAddTorus
