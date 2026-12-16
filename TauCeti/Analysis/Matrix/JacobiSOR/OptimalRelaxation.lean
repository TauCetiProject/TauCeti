/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import TauCeti.Analysis.Matrix.JacobiSOR.Kahan
public import TauCeti.Analysis.Matrix.JacobiSOR.YoungFormula

/-!
# The optimal relaxation parameter of SOR

Let `A` be a consistently ordered complex matrix of order at least one with nonzero diagonal
entries, whose Jacobi matrix has real spectrum and spectral radius `β < 1`, and put
`ω_opt = 2 / (1 + √(1 - β ^ 2))`. Then the SOR matrix `L_ω` has the smallest spectral radius
exactly at `ω = ω_opt`, among all real relaxation parameters: `ρ(L_ω_opt) = ω_opt - 1`, and
`ρ(L_ω) > ω_opt - 1` for every real `ω ≠ ω_opt`. Gauss–Seidel (`ω = 1`) has `ρ(L_1) = β ^ 2`.

The proof reads the values off Young's formula
(`Matrix.IsConsistentlyOrdered.spectralRadius_sorMatrix_eq`) for `0 ≤ ω < 2`, and uses Kahan's
bound `ρ(L_ω) ≥ |ω - 1| ≥ 1` (`Matrix.ofReal_abs_sub_one_le_spectralRadius_sorMatrix`) for the
other real `ω`. With `s = √(1 - β ^ 2)` and `q = 1 - ω + ω ^ 2 * β ^ 2 / 4`, Young's value for
`0 ≤ ω ≤ ω_opt` is the square `(ω * β / 2 + √q) ^ 2`, and `ω_opt - 1 = (ω_opt * β / 2) ^ 2`; the
identity `q - ((ω_opt - ω) * β / 2) ^ 2 = (ω_opt - ω) * s` then shows that the value exceeds
`ω_opt - 1` for `ω < ω_opt`. For `ω_opt < ω < 2` the value is `ω - 1 > ω_opt - 1`.

## Main declarations

* `Matrix.IsConsistentlyOrdered.spectralRadius_sorMatrix_omegaOpt`: `ρ(L_ω_opt) = ω_opt - 1`,
  every other real `ω` gives a strictly larger spectral radius, and `ρ(L_1) = β ^ 2`.

## References

* Richard S. Varga, *Matrix Iterative Analysis*, second edition, Springer, 2000: Theorem 4.7 and
  (4.35), p. 125.
* Wolfgang Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, second edition,
  Springer, 2016: Theorem 4.27(c), p. 81.
-/

public section

namespace Matrix

/-! ### The scalar comparison -/

section Scalar

variable {β s ωopt : ℝ}

/-- With `s ^ 2 = 1 - β ^ 2` and `ω_opt * (1 + s) = 2`: `ω_opt - 1 = (ω_opt * β / 2) ^ 2`. -/
private theorem omegaOpt_sub_one_eq (hs2 : s ^ 2 = 1 - β ^ 2) (hopt : ωopt * (1 + s) = 2) :
    ωopt - 1 = (ωopt * β / 2) ^ 2 := by
  linear_combination (-ωopt ^ 2 / 4) * hs2 + (1 / 2 - ωopt * (1 - s) / 4) * hopt

/-- At `ω = ω_opt`, Young's value is `ω_opt - 1`: the discriminant `q` vanishes there. -/
private theorem young_omegaOpt (hs2 : s ^ 2 = 1 - β ^ 2) (hopt : ωopt * (1 + s) = 2) :
    1 - ωopt + ωopt ^ 2 * β ^ 2 / 2 + ωopt * β * √(1 - ωopt + ωopt ^ 2 * β ^ 2 / 4) =
      ωopt - 1 := by
  have hq : 1 - ωopt + ωopt ^ 2 * β ^ 2 / 4 = 0 := by
    linear_combination (-1 : ℝ) * omegaOpt_sub_one_eq hs2 hopt
  rw [hq, Real.sqrt_zero, mul_zero]
  linear_combination 2 * hq

/-- For `ω < ω_opt`, Young's value exceeds `ω_opt - 1`. -/
private theorem omegaOpt_sub_one_lt_young {ω : ℝ} (hβ0 : 0 ≤ β) (hs0 : 0 < s)
    (hs2 : s ^ 2 = 1 - β ^ 2) (hopt : ωopt * (1 + s) = 2) (hω : ω < ωopt) :
    ωopt - 1 < 1 - ω + ω ^ 2 * β ^ 2 / 2 + ω * β * √(1 - ω + ω ^ 2 * β ^ 2 / 4) := by
  set q := 1 - ω + ω ^ 2 * β ^ 2 / 4
  have hd : 0 < ωopt - ω := sub_pos.2 hω
  have key : q - ((ωopt - ω) * β / 2) ^ 2 = (ωopt - ω) * s := by
    linear_combination ((2 * ω * ωopt - ωopt ^ 2) / 4) * hs2 +
      (-1 / 2 - (ωopt - 2 * ω) * (1 - s) / 4) * hopt
  have hq : ((ωopt - ω) * β / 2) ^ 2 < q := by nlinarith [mul_pos hd hs0]
  have hsq : (ωopt - ω) * β / 2 < √q := (Real.lt_sqrt (by positivity)).2 hq
  have hE : 1 - ω + ω ^ 2 * β ^ 2 / 2 + ω * β * √q = (ω * β / 2 + √q) ^ 2 := by
    linear_combination (-1 : ℝ) * Real.sq_sqrt ((sq_nonneg _).trans hq.le)
  rw [hE, omegaOpt_sub_one_eq hs2 hopt]
  exact pow_lt_pow_left₀ (by linarith) (by nlinarith) two_ne_zero

end Scalar

/-! ### The optimal parameter -/

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The optimal relaxation parameter.** Let `A` be a consistently ordered complex matrix of
order at least one with nonzero diagonal entries, whose Jacobi matrix has real spectrum and
spectral radius `β < 1`, and let `ω_opt = 2 / (1 + √(1 - β ^ 2))`. Then the SOR matrix has
spectral radius `ω_opt - 1` at `ω_opt`, every other real `ω` gives a strictly larger spectral
radius, and Gauss–Seidel has spectral radius `β ^ 2`. -/
theorem IsConsistentlyOrdered.spectralRadius_sorMatrix_omegaOpt [Nonempty ι] {A : Matrix ι ι ℂ}
    (hD : ∀ i, A i i ≠ 0) (hA : IsConsistentlyOrdered A)
    (hreal : ∀ μ ∈ spectrum ℂ (jacobiMatrix A), μ.im = 0)
    (hβ : spectralRadius ℂ (jacobiMatrix A) < 1) :
    let β := (spectralRadius ℂ (jacobiMatrix A)).toReal
    let ωopt := 2 / (1 + √(1 - β ^ 2))
    spectralRadius ℂ (sorMatrix A ωopt) = ENNReal.ofReal (ωopt - 1) ∧
      (∀ ω : ℝ, ω ≠ ωopt →
        spectralRadius ℂ (sorMatrix A ωopt) < spectralRadius ℂ (sorMatrix A ω)) ∧
      spectralRadius ℂ (sorMatrix A 1) = ENNReal.ofReal (β ^ 2) := by
  intro β ωopt
  have hβ0 : 0 ≤ β := ENNReal.toReal_nonneg
  have hβ1 : β < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hβ)
  have hs2 : √(1 - β ^ 2) ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 < √(1 - β ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hopt : ωopt * (1 + √(1 - β ^ 2)) = 2 := div_mul_cancel₀ _ (by positivity)
  have hopt1 : 1 ≤ ωopt := by nlinarith
  have hopt2 : ωopt < 2 := by nlinarith
  -- Young's formula, for `0 ≤ ω < 2`
  have hY (ω : ℝ) (h0 : 0 ≤ ω) (h2 : ω < 2) : spectralRadius ℂ (sorMatrix A ω) =
      ENNReal.ofReal (if ω ≤ ωopt then
        1 - ω + ω ^ 2 * β ^ 2 / 2 + ω * β * √(1 - ω + ω ^ 2 * β ^ 2 / 4) else ω - 1) :=
    hA.spectralRadius_sorMatrix_eq hD hreal hβ h0 h2
  have hρ : spectralRadius ℂ (sorMatrix A ωopt) = ENNReal.ofReal (ωopt - 1) := by
    rw [hY ωopt (by linarith) hopt2, ← young_omegaOpt hs2 hopt]
    simp only [le_refl, ↓reduceIte]
  refine ⟨hρ, fun ω hω ↦ ?_, ?_⟩
  · rw [hρ]
    rcases lt_or_ge ω 0 with hneg | h0
    · -- Kahan's bound `ρ(L_ω) ≥ |ω - 1| > 1`
      have h : 1 < |ω - 1| := by rw [abs_of_neg (by linarith)]; linarith
      exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)).trans_le
        (ofReal_abs_sub_one_le_spectralRadius_sorMatrix hD ω)
    rcases lt_or_ge ω 2 with h2 | h2
    · rw [hY ω h0 h2]
      split_ifs with hle
      · have h := omegaOpt_sub_one_lt_young hβ0 hs0 hs2 hopt (lt_of_le_of_ne hle hω)
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h
      · exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    · -- Kahan's bound `ρ(L_ω) ≥ |ω - 1| ≥ 1`
      have h : 1 ≤ |ω - 1| := by rw [abs_of_pos (by linarith)]; linarith
      exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)).trans_le
        (ofReal_abs_sub_one_le_spectralRadius_sorMatrix hD ω)
  · have h := hY 1 zero_le_one one_lt_two
    simp only [hopt1, ↓reduceIte, Complex.ofReal_one] at h
    have hsq : √(1 - 1 + 1 ^ 2 * β ^ 2 / 4) = β / 2 := by
      rw [show (1 : ℝ) - 1 + 1 ^ 2 * β ^ 2 / 4 = (β / 2) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rw [h, hsq]
    ring_nf

end Matrix
