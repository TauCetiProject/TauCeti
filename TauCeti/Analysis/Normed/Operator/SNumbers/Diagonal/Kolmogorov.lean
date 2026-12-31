/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.SNumbers.Duality
public import TauCeti.Analysis.Normed.Operator.SNumbers.PiLpDiagonal
import Mathlib.Data.Matrix.Diagonal
import TauCeti.Data.ENNReal.Holder

/-!
# Kolmogorov numbers of diagonal maps into a smaller exponent

Let `D_σ : ℓ^q(ι) → ℓ^p(ι)`, `(D_σ x)ᵢ = σᵢ xᵢ`, be the diagonal operator on a finite index type
`ι`, over `ℝ` or `ℂ`. When the target exponent is at most the source exponent, `p ≤ q`, the
Kolmogorov numbers of `D_σ` equal its approximation numbers: `dₙ(D_σ) = aₙ(D_σ)`. With
`1/p = 1/r + 1/q` this common value is the least `ℓ^r` norm of `σ` after the deletion of at most
`n` entries. If `|σ₀| ≥ |σ₁| ≥ ⋯`, it is the `ℓ^r` norm of the tail of `σ` from index `n` on.

The upper bound `dₙ ≤ aₙ` holds for every operator. For the matching lower bound, transpose
duality identifies `dₙ(D_σ)` with the Gelfand number `cₙ` of the same diagonal operator from
`ℓ^{p'}(ι)` to `ℓ^{q'}(ι)`, where `p'` and `q'` are the Hölder conjugates of `p` and `q`. The
inequality `p ≤ q` becomes `q' ≤ p'`, so those Gelfand numbers equal the approximation numbers of
the dual operator, and both approximation numbers are the same truncated `ℓ^r` norms: the
conjugate relation `1/q' − 1/p' = 1/p − 1/q` keeps the exponent `r`.

## Main results

* `TauCeti.kolmogorovNumber_matrixCLM_diagonal`: `dₙ(D_σ) = aₙ(D_σ)` for `p ≤ q`.
* `TauCeti.isLeast_kolmogorovNumber_matrixCLM_diagonal`: the common value as a least truncated
  `ℓ^r` norm, for coefficients in any order.
* `TauCeti.kolmogorovNumber_matrixCLM_diagonal_fin`,
  `TauCeti.kolmogorovNumber_matrixCLM_diagonal_fin_eq_sum`: the tail formulae for nonincreasing
  `|σ|`.

## References

* A. Pinkus, *n-Widths in Approximation Theory*, Springer (1985), Chapter VI, Theorem 2.2.
-/

public section

open Finset
open scoped ENNReal Matrix NNReal
open WithLp (toLp)

namespace TauCeti

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Kolmogorov numbers of a diagonal map into a smaller exponent.** Let the target and source
exponents satisfy `1 ≤ p ≤ q`, and let `σ` be the diagonal entries on a finite index type `ι`, over
`𝕜 = ℝ` or `ℂ`. For every zero-based index `n`, the Kolmogorov number of the diagonal operator
`D_σ : ℓ^q(ι) → ℓ^p(ι)`, `(D_σ x)ᵢ = σᵢ xᵢ`, equals its approximation number. The cases `p = q` and
`q = ∞` are included. -/
theorem kolmogorovNumber_matrixCLM_diagonal (hpq : p ≤ q) (σ : ι → 𝕜) (n : ℕ) :
    (matrixCLM q p (Matrix.diagonal σ)).kolmogorovNumber n =
      (matrixCLM q p (Matrix.diagonal σ)).singularValue n := by
  have := ENNReal.HolderTriple.of_le hpq
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  let _ : Fact (1 ≤ q.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ q⟩
  have hdual : q.conjExponent ≤ p.conjExponent := ENNReal.conjExponent_le_conjExponent hpq
  have : ((p⁻¹ - q⁻¹)⁻¹).HolderTriple q p := inferInstance
  have := ENNReal.holderTriple_conjExponent (p := p) (q := q) (r := (p⁻¹ - q⁻¹)⁻¹)
    Fact.out Fact.out
  rw [kolmogorovNumber_matrixCLM_eq_gelfandNumber_transpose (p := q) (q := p)
      (p' := q.conjExponent) (q' := p.conjExponent),
    Matrix.diagonal_transpose, gelfandNumber_matrixCLM_diagonal hdual]
  exact_mod_cast (isLeast_singularValue_matrixCLM_diagonal (p := q.conjExponent)
      (q := p.conjExponent) ((p⁻¹ - q⁻¹)⁻¹) σ n).unique
    (isLeast_singularValue_matrixCLM_diagonal (p := p) (q := q) ((p⁻¹ - q⁻¹)⁻¹) σ n)

section HolderTriple

variable (r : ℝ≥0∞) [r.HolderTriple q p]

/-- Let `p, q ≥ 1` and `1/p = 1/r + 1/q`, where `r` is the exponent measuring the diagonal entries
`σ` on a finite index type `ι` over `ℝ` or `ℂ`; this relation implies `p ≤ q`. The zero-based
Kolmogorov number `dₙ` of the diagonal operator `D_σ : ℓ^q(ι) → ℓ^p(ι)`, `(D_σ x)ᵢ = σᵢ xᵢ`, is the
least `ℓ^r` norm obtained by setting to zero the entries of `σ` on a set of at most `n` indices. -/
theorem isLeast_kolmogorovNumber_matrixCLM_diagonal (σ : ι → 𝕜) (n : ℕ) :
    IsLeast ((fun s : Finset ι ↦ ‖toLp r ((s : Set ι)ᶜ.indicator σ)‖) '' {s | #s ≤ n})
      ((matrixCLM q p (Matrix.diagonal σ)).kolmogorovNumber n) := by
  rw [kolmogorovNumber_matrixCLM_diagonal (ENNReal.HolderTriple.le q r p)]
  exact isLeast_singularValue_matrixCLM_diagonal r σ n

/-- **Kolmogorov numbers of a diagonal map into a smaller exponent.** Let `p, q ≥ 1` and
`1/p = 1/r + 1/q`, and let `σ` consist of `m` real or complex coefficients with nonincreasing
moduli. The diagonal operator `D_σ : ℓ^q → ℓ^p` on `Fin m` multiplies the `i`-th coordinate by
`σᵢ`. Its zero-based Kolmogorov number `dₙ` is the `ℓ^r` norm of the tail of `σ` at the indices
`k ≥ n`. If `n ≥ m`, this tail is empty and the Kolmogorov number is zero. -/
theorem kolmogorovNumber_matrixCLM_diagonal_fin {m : ℕ} {σ : Fin m → 𝕜}
    (hσ : Antitone fun k ↦ ‖σ k‖) (n : ℕ) :
    ((matrixCLM q p (Matrix.diagonal σ)).kolmogorovNumber n : ℝ) =
      ‖toLp r ({k : Fin m | n ≤ k}.indicator σ)‖ := by
  rw [kolmogorovNumber_matrixCLM_diagonal (ENNReal.HolderTriple.le q r p)]
  exact singularValue_matrixCLM_diagonal_fin r hσ n

/-- **Kolmogorov numbers of a diagonal map into a smaller exponent, as a sum.** Let `p, q ≥ 1` and
`1/p = 1/r + 1/q` with `r < ∞`, so that the `ℓ^r` norm is expressed as a sum. Let `σ` consist of
`m` real or complex coefficients with nonincreasing moduli. The zero-based Kolmogorov number `dₙ`
of the diagonal operator `D_σ : ℓ^q → ℓ^p` on `Fin m`, `(D_σ x)ᵢ = σᵢ xᵢ`, is
`(∑_{k ≥ n} |σₖ|^r)^(1/r)`. The sum includes the coefficient at index `n` and is empty when
`n ≥ m`. -/
theorem kolmogorovNumber_matrixCLM_diagonal_fin_eq_sum (hr : r ≠ ∞) {m : ℕ} {σ : Fin m → 𝕜}
    (hσ : Antitone fun k ↦ ‖σ k‖) (n : ℕ) :
    ((matrixCLM q p (Matrix.diagonal σ)).kolmogorovNumber n : ℝ) =
      (∑ k : Fin m with n ≤ k.val, ‖σ k‖ ^ r.toReal) ^ (1 / r.toReal) := by
  rw [kolmogorovNumber_matrixCLM_diagonal (ENNReal.HolderTriple.le q r p)]
  exact singularValue_matrixCLM_diagonal_fin_eq_sum r hr hσ n

end HolderTriple

end TauCeti
