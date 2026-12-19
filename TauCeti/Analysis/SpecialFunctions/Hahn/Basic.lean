/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating.Basic
import Mathlib.Tactic.Ring

/-!
# Hahn polynomials

The Hahn polynomial of degree `n` is the terminating hypergeometric sum (DLMF 18.20.5)

`Q_n(x; α, β, N) = ₃F₂(-n, n + α + β + 1, -x; α + 1, -N; 1)
  = Σ_{k ≤ n} (-n)ₖ (n + α + β + 1)ₖ (-x)ₖ / ((α + 1)ₖ (-N)ₖ k!)`,

a polynomial of degree at most `n` in the real variable `x`. The Hahn polynomials are the
`₃F₂` family of the discrete Askey scheme, orthogonal for a weight on the points `{0, …, N}`
(DLMF 18.19), and up to explicit factors they are the Clebsch–Gordan coefficients of `SU(2)`
read as functions of one magnetic quantum number [Vilenkin–Klimyk, §8.5.1]. They are the limit
of the Racah polynomials as one parameter tends to infinity
(`TauCeti.tendsto_racahPolynomial_hahn`).

The definition is total: it is `List.terminatingSum`, in which a term with a vanishing
denominator has the value `0`. It is the classical polynomial when `n ≤ N` and `(α + 1)ₙ ≠ 0`,
which keep every denominator nonzero.

## Main definitions

* `TauCeti.hahn N n α β x`: the Hahn polynomial `Q_n(x; α, β, N)`.

## Main results

* `TauCeti.hahn_eq_sum`: the terminating sum written with `ascPochhammer`.
* `TauCeti.hahn_degree_zero`, `TauCeti.hahn_degree_one`: `Q₀ = 1` and
  `Q₁(x) = 1 - (α + β + 2) x / ((α + 1) N)`.
* `TauCeti.hahn_zero_right`: `Q_n(0; α, β, N) = 1`.

## References

* NIST *Digital Library of Mathematical Functions*, 18.19 and 18.20.5,
  <https://dlmf.nist.gov/18.20>.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §8.5.1, (5), p. 547.

The name and the argument order follow the prior formalization lean-SFVK of B. J. Braams
(<https://github.com/bjbraams/lean-SFVK>, Apache-2.0), file
`SFVK/ClebschGordan/Basic/Polynomials.lean`.
-/

public section

noncomputable section

open Finset Polynomial

namespace TauCeti

/-- **The Hahn polynomial** `Q_n(x; α, β, N) = ₃F₂(-n, n + α + β + 1, -x; α + 1, -N; 1)`
(DLMF 18.20.5), as a function of the real variable `x`, by the terminating sum. A term whose
denominator `(α + 1)ₖ (-N)ₖ k!` vanishes has the value `0`; the classical polynomial is the case
`n ≤ N` and `(α + 1)ₙ ≠ 0`. -/
def hahn (N n : ℕ) (α β x : ℝ) : ℝ :=
  List.terminatingSum [-(n : ℝ), n + α + β + 1, -x] [α + 1, -(N : ℝ)] n

/-- The Hahn polynomial as a terminating hypergeometric sum. -/
theorem hahn_def (N n : ℕ) (α β x : ℝ) :
    hahn N n α β x = List.terminatingSum [-(n : ℝ), n + α + β + 1, -x] [α + 1, -(N : ℝ)] n :=
  (rfl)

/-- The Hahn polynomial written out with rising factorials:
`Q_n(x; α, β, N) = Σ_{k ≤ n} (-n)ₖ (n + α + β + 1)ₖ (-x)ₖ / ((α + 1)ₖ (-N)ₖ k!)`. -/
theorem hahn_eq_sum (N n : ℕ) (α β x : ℝ) :
    hahn N n α β x =
      ∑ k ∈ range (n + 1),
        (ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (n + α + β + 1) *
            (ascPochhammer ℝ k).eval (-x) /
          ((ascPochhammer ℝ k).eval (α + 1) * (ascPochhammer ℝ k).eval (-(N : ℝ)) *
            k.factorial) := by
  simp [hahn_def, List.terminatingSum_def, mul_assoc]

/-- The Hahn polynomial of degree zero is `1`. -/
@[simp]
theorem hahn_degree_zero (N : ℕ) (α β x : ℝ) : hahn N 0 α β x = 1 := by
  rw [hahn_def, Nat.cast_zero, List.terminatingSum_zero]

/-- The Hahn polynomial of degree one: `Q₁(x; α, β, N) = 1 - (α + β + 2) x / ((α + 1) N)`. -/
theorem hahn_degree_one (N : ℕ) (α β x : ℝ) :
    hahn N 1 α β x = 1 - (α + β + 2) * x / ((α + 1) * N) := by
  rw [hahn_eq_sum]
  simp [sum_range_succ]
  ring

/-- The Hahn polynomials take the value `1` at `x = 0`. -/
@[simp]
theorem hahn_zero_right (N n : ℕ) (α β : ℝ) : hahn N n α β 0 = 1 := by
  rw [hahn_eq_sum, sum_range_succ', sum_eq_zero fun k _ ↦ by simp]
  simp

end TauCeti
