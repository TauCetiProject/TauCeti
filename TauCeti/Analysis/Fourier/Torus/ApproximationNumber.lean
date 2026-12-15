/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Fourier.Torus.Multiplier
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Isometry

/-!
# Approximation numbers of Fourier multipliers on the torus

A diagonal operator `b.diagonal m` in a Hilbert basis `b` is the diagonal operator
`lp.diagonalCLM m` on `ℓ²` conjugated by the linear isometric equivalence `b.repr`, so the two
operators have the same approximation numbers (`HilbertBasis.singularValue_diagonal`). For the
Fourier multipliers `TauCeti.UnitAddTorus.fourierMultiplier m` on `L²(𝕋ᵈ)`, this reduces the
approximation numbers to a count of frequencies: `aₙ ≤ C` exactly when `‖m k‖ ≤ C` outside a set
of at most `n` frequencies (`lp.singularValue_diagonalCLM_le_iff`), and `c ≤ aₙ` when `c ≤ ‖m k‖`
on a set of more than `n` frequencies (`lp.le_singularValue_diagonalCLM`). If the magnitudes
`‖m k‖` decrease along an enumeration `e : ℕ ≃ ℤᵈ`, then `aₙ = ‖m (e n)‖`
(`lp.singularValue_diagonalCLM_of_equiv`).

The isotropic Sobolev space `Hˢ(𝕋ᵈ)` with the norm `∑ₖ (1 + |k|²)ˢ |f̂(k)|²` is isometric to
`L²(𝕋ᵈ)` by the inverse multiplier, so the widths of its unit ball in `L²(𝕋ᵈ)` are the approximation
numbers of the multiplier with the symbol `(1 + |k|²) ^ (-s/2)` (`sobolevMultiplier d s`). This
normalization differs from the weight `(1 + |k|)^(2s)` of `TauCeti.CircleSobolev` by a factor
between `1` and `2^(s/2)`. On the circle the values `1 + k²`, `k ∈ ℤ`, in increasing order are
`1, 2, 2, 5, 5, ...`, and the approximation numbers are `aₙ = (1 + ⌈n/2⌉²) ^ (-s/2)`.

## Main definitions

* `TauCeti.UnitAddTorus.boundedSymbol`: a real symbol bounded by `1`, as an element of `ℓ^∞`.
* `TauCeti.UnitAddTorus.sobolevWeight`: the symbol `(1 + ∑ⱼ kⱼ²) ^ (-s/2)`.
* `TauCeti.UnitAddTorus.sobolevMultiplier`: the Fourier multiplier with symbol `sobolevWeight d s`.

## Main statements

* `HilbertBasis.singularValue_diagonal`: `aₙ(b.diagonal m) = aₙ(lp.diagonalCLM m)`.
* `TauCeti.UnitAddTorus.singularValue_sobolevMultiplier_one`: on the circle,
  `aₙ = (1 + ((n + 1) / 2)²) ^ (-s/2)`, with the division in `ℕ`.

## References

* A. Pinkus, *n-Widths in Approximation Theory*, Ergebnisse der Mathematik 7, Springer, 1985.
  The statement on the circle is adapted from Chapter IV, Corollary 4.3, p. 97.
-/

public section

noncomputable section

open scoped lp ENNReal NNReal

namespace HilbertBasis

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A diagonal operator in a Hilbert basis has the same approximation numbers as the diagonal
operator with the same entries on `ℓ²`. -/
theorem singularValue_diagonal (b : HilbertBasis ι 𝕜 E) (m : ℓ^∞(ι, 𝕜)) (n : ℕ) :
    (b.diagonal m).singularValue n = (lp.diagonalCLM (p := 2) m).singularValue n := by
  have h : b.diagonal m = b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
      lp.diagonalCLM (p := 2) m ∘L b.repr.toLinearIsometry.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x ↦ by simp [b.coe_diagonal_eq_comp m]
  rw [h, ContinuousLinearMap.singularValue_comp_linearIsometryEquiv]

end HilbertBasis

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

/-- A real symbol bounded by `1`, as an element of `ℓ^∞`. -/
def boundedSymbol {d : ℕ} (w : (Fin d → ℤ) → ℝ) (hw : ∀ k, |w k| ≤ 1) :
    lp (fun _ : Fin d → ℤ => ℂ) ∞ :=
  ⟨fun k => (w k : ℂ), memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    simpa [Complex.norm_real, Real.norm_eq_abs] using hw k⟩⟩

/-- The entry of `boundedSymbol w hw` at `k` is `w k`. -/
@[simp]
theorem boundedSymbol_apply {d : ℕ} (w : (Fin d → ℤ) → ℝ) (hw : ∀ k, |w k| ≤ 1)
    (k : Fin d → ℤ) : boundedSymbol w hw k = (w k : ℂ) := by
  rw [boundedSymbol]

/-- The isotropic Sobolev symbol `(1 + |k|²) ^ (-s/2)`. -/
def sobolevWeight (d : ℕ) (s : ℝ≥0) (k : Fin d → ℤ) : ℝ :=
  (1 + ∑ j, ((k j : ℤ) : ℝ) ^ 2) ^ (-((s : ℝ) / 2))

/-- The isotropic Sobolev symbol is nonnegative. -/
theorem sobolevWeight_nonneg (d : ℕ) (s : ℝ≥0) (k : Fin d → ℤ) : 0 ≤ sobolevWeight d s k :=
  Real.rpow_nonneg (by positivity) _

/-- The isotropic Sobolev symbol is bounded by `1`, so that it defines a bounded multiplier. -/
theorem abs_sobolevWeight_le_one (d : ℕ) (s : ℝ≥0) (k : Fin d → ℤ) :
    |sobolevWeight d s k| ≤ 1 := by
  unfold sobolevWeight
  have h1 : (1 : ℝ) ≤ 1 + ∑ j, ((k j : ℤ) : ℝ) ^ 2 :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg _)
  rw [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by
    have : (0 : ℝ) ≤ (s : ℝ) := s.property
    linarith)

/-- The isotropic Sobolev symbol decreases in `∑ⱼ kⱼ²`. -/
theorem sobolevWeight_le_sobolevWeight {d : ℕ} (s : ℝ≥0) {k l : Fin d → ℤ}
    (h : ∑ j, ((k j : ℤ) : ℝ) ^ 2 ≤ ∑ j, ((l j : ℤ) : ℝ) ^ 2) :
    sobolevWeight d s l ≤ sobolevWeight d s k :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
    (neg_nonpos.mpr (by positivity))

/-- The embedding of the isotropic Sobolev space `Hˢ(𝕋ᵈ)` into `L²(𝕋ᵈ)`, realised on `L²` as the
multiplier with symbol `sobolevWeight d s`. -/
def sobolevMultiplier (d : ℕ) (s : ℝ≥0) :=
  fourierMultiplier (boundedSymbol (sobolevWeight d s) (abs_sobolevWeight_le_one d s))

/-- The approximation numbers of `sobolevMultiplier d s` are those of the diagonal operator with
entries `sobolevWeight d s` on `ℓ²(ℤᵈ)`. -/
theorem singularValue_sobolevMultiplier (d : ℕ) (s : ℝ≥0) (n : ℕ) :
    (sobolevMultiplier d s).singularValue n = (lp.diagonalCLM (p := 2)
      (boundedSymbol (sobolevWeight d s) (abs_sobolevWeight_le_one d s))).singularValue n := by
  rw [sobolevMultiplier, fourierMultiplier_eq_diagonal, HilbertBasis.singularValue_diagonal]

/-- The norm of the Sobolev symbol at `k` is `sobolevWeight d s k`. -/
theorem norm_boundedSymbol_sobolevWeight (d : ℕ) (s : ℝ≥0) (k : Fin d → ℤ) :
    ‖boundedSymbol (sobolevWeight d s) (abs_sobolevWeight_le_one d s) k‖ =
      sobolevWeight d s k := by
  rw [boundedSymbol_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sobolevWeight_nonneg d s k)]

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
  have hnorm : ∀ k, (‖w k‖₊ : ℝ) = sobolevWeight 1 s k := fun k ↦
    norm_boundedSymbol_sobolevWeight 1 s k
  have hval : sobolevWeight 1 s (φ m) = (1 + (q : ℝ) ^ 2) ^ (-((s : ℝ) / 2)) := by
    simp [sobolevWeight, φ, hm]
  rw [← hval, ← hnorm, NNReal.coe_inj, singularValue_sobolevMultiplier]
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
