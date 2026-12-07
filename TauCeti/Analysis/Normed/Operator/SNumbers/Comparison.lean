/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.SNumbers.Bernstein
public import TauCeti.Analysis.Normed.Operator.SNumbers.Entropy.Hilbert
public import TauCeti.Analysis.Normed.Operator.SNumbers.Kolmogorov
public import TauCeti.Analysis.Normed.Operator.SNumbers.MaxDifference
public import TauCeti.Analysis.Normed.Operator.SNumbers.Uniqueness

/-!
# Any two s-number sequences are equivalent up to `e (n + 1)`

Over `ℝ` or `ℂ` every s-number sequence lies between the Hilbert and the approximation numbers,
`hₙ(T) ≤ sₙ(T) ≤ aₙ(T)`, and the maximal difference theorem bounds the top of this sandwich by
its bottom: `aₙ(T) ≤ e (n + 1) hₙ(T)`. Chaining the three inequalities gives, for any two s-number
sequences `s` and `t` and every bounded operator `T` between normed spaces,
`sₙ(T) ≤ e (n + 1) tₙ(T)`. The entropy numbers satisfy `hₙ(T) ≤ 2 eₙ(T)`, so they bound every
s-number sequence: `sₙ(T) ≤ 2e (n + 1) eₙ(T)`.

Specialised to the Gelfand, Kolmogorov and Bernstein numbers, the comparison reads
`max (cₙ(T), dₙ(T)) ≤ e (n + 1) bₙ(T)`; the comparison of these three widths goes back to
Mityagin and Henkin. This file proves that bound, and the entropy bound for the approximation
numbers, for bounded operators between spaces in arbitrary universes with a seminormed codomain
(and a seminormed domain for the entropy bound). There s-number families, which are indexed by
the normed spaces of a single universe, do not apply directly. The only additional input is
`hₙ(T) ≤ bₙ(T)`, which holds because every compression of `T` through `ℓ₂` by contractions acts
between Hilbert spaces, where the Bernstein numbers are the approximation numbers.

## Main declarations

* `TauCeti.SNumbers.IsSNumberSequence.le_exp_mul`: any two s-number sequences satisfy
  `sₙ(T) ≤ e (n + 1) tₙ(T)`.
* `ContinuousLinearMap.hilbertNumber_le_bernsteinNumber`: `hₙ(T) ≤ bₙ(T)`.
* `ContinuousLinearMap.singularValue_le_exp_mul_bernsteinNumber`: `aₙ(T) ≤ e (n + 1) bₙ(T)`.
* `ContinuousLinearMap.max_gelfandNumber_kolmogorovNumber_le`:
  `max (cₙ(T), dₙ(T)) ≤ e (n + 1) bₙ(T)`.
* `ContinuousLinearMap.singularValue_le_two_exp_mul_entropyNumber`: `aₙ(T) ≤ 2e (n + 1) eₙ(T)`.
* `TauCeti.SNumbers.IsSNumberSequence.le_two_exp_mul_entropyNumber`: every s-number sequence
  satisfies `sₙ(T) ≤ 2e (n + 1) eₙ(T)`.

## References

* M. Ullrich, *On bounds between all s-numbers and widths of convex sets*, arXiv:2608.05024
  (2026), Theorem 1 and its corollaries.
* B. S. Mityagin and G. M. Henkin, *Inequalities between n-diameters*, Proc. Sem. Funct. Anal.
  Voronezh 7 (1963), 97–103, for the problem of comparing Gelfand and Kolmogorov numbers with
  Bernstein numbers.
* A. Pietsch, *Operator Ideals*, North-Holland (1980), Chapter 12, for entropy numbers as
  pseudo-s-numbers.
-/

public section

open scoped NNReal

universe u

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]

section Bernstein

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Hilbert numbers below Bernstein numbers.** `hₙ(T) ≤ bₙ(T)` for every bounded operator `T`
over `ℝ` or `ℂ`. This is `TauCeti.SNumbers.IsSNumberSequence.hilbertNumber_le` for the Bernstein
numbers, for spaces in arbitrary universes and a seminormed codomain. -/
theorem hilbertNumber_le_bernsteinNumber (T : E →L[𝕜] F) (n : ℕ) :
    T.hilbertNumber n ≤ T.bernsteinNumber n := by
  refine hilbertNumber_le_iff.mpr fun A B hA hB ↦ ?_
  -- On `ℓ₂` the Bernstein numbers are the approximation numbers.
  rw [← TauCeti.SNumbers.isStrictSNumberSequence_bernstein.eq_singularValue,
    TauCeti.SNumbers.bernstein_apply]
  calc (B ∘L T ∘L A).bernsteinNumber n ≤ ‖B‖₊ * T.bernsteinNumber n * ‖A‖₊ :=
        B.bernsteinNumber_comp_comp_le T A n
    _ ≤ 1 * T.bernsteinNumber n * 1 := by
        gcongr
        · exact_mod_cast hB
        · exact_mod_cast hA
    _ = T.bernsteinNumber n := by rw [one_mul, mul_one]

/-- **Approximation numbers against Bernstein numbers.** `aₙ(T) ≤ e (n + 1) bₙ(T)` for every
bounded operator `T` over `ℝ` or `ℂ`. -/
theorem singularValue_le_exp_mul_bernsteinNumber (T : E →L[𝕜] F) (n : ℕ) :
    (T.singularValue n : ℝ) ≤ Real.exp 1 * ((n : ℝ) + 1) * T.bernsteinNumber n := by
  refine (T.singularValue_le_exp_mul_hilbertNumber n).trans ?_
  gcongr
  exact_mod_cast T.hilbertNumber_le_bernsteinNumber n

/-- **Gelfand and Kolmogorov numbers against Bernstein numbers.**
`max (cₙ(T), dₙ(T)) ≤ e (n + 1) bₙ(T)` for every bounded operator `T` over `ℝ` or `ℂ`. -/
theorem max_gelfandNumber_kolmogorovNumber_le (T : E →L[𝕜] F) (n : ℕ) :
    max (T.gelfandNumber n : ℝ) (T.kolmogorovNumber n) ≤
      Real.exp 1 * ((n : ℝ) + 1) * T.bernsteinNumber n :=
  max_le
    ((NNReal.coe_le_coe.mpr (T.gelfandNumber_le_singularValue n)).trans
      (T.singularValue_le_exp_mul_bernsteinNumber n))
    ((NNReal.coe_le_coe.mpr (T.kolmogorovNumber_le_singularValue n)).trans
      (T.singularValue_le_exp_mul_bernsteinNumber n))

end Bernstein

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Approximation numbers against entropy numbers.** `aₙ(T) ≤ 2e (n + 1) eₙ(T)` for every
bounded operator `T` between seminormed spaces over `ℝ` or `ℂ`. -/
theorem singularValue_le_two_exp_mul_entropyNumber (T : E →L[𝕜] F) (n : ℕ) :
    (T.singularValue n : ℝ) ≤ 2 * Real.exp 1 * ((n : ℝ) + 1) * T.entropyNumber n := by
  calc (T.singularValue n : ℝ) ≤ Real.exp 1 * ((n : ℝ) + 1) * T.hilbertNumber n :=
        T.singularValue_le_exp_mul_hilbertNumber n
    _ ≤ Real.exp 1 * ((n : ℝ) + 1) * (2 * T.entropyNumber n) := by
        gcongr
        exact_mod_cast T.hilbertNumber_le_two_mul_entropyNumber n
    _ = 2 * Real.exp 1 * ((n : ℝ) + 1) * T.entropyNumber n := by ring

end ContinuousLinearMap

namespace TauCeti.SNumbers.IsSNumberSequence

variable {𝕜 : Type u} [RCLike 𝕜] {s t : SNumberFamily 𝕜} {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- **Any two s-number sequences are equivalent.** Over `ℝ` or `ℂ`, any two s-number sequences
`s` and `t` satisfy `sₙ(T) ≤ e (n + 1) tₙ(T)` for every bounded operator `T` and every `n`. -/
theorem le_exp_mul (hs : IsSNumberSequence s) (ht : IsSNumberSequence t) (T : X →L[𝕜] Y)
    (n : ℕ) : (s T n : ℝ) ≤ Real.exp 1 * ((n : ℝ) + 1) * t T n := by
  calc (s T n : ℝ) ≤ T.singularValue n := by exact_mod_cast hs.le_singularValue T n
    _ ≤ Real.exp 1 * ((n : ℝ) + 1) * T.hilbertNumber n :=
        T.singularValue_le_exp_mul_hilbertNumber n
    _ ≤ Real.exp 1 * ((n : ℝ) + 1) * t T n := by
        gcongr
        exact_mod_cast ht.hilbertNumber_le T n

/-- **Entropy numbers bound every s-number sequence.** Over `ℝ` or `ℂ`, every s-number sequence
`s` satisfies `sₙ(T) ≤ 2e (n + 1) eₙ(T)` for every bounded operator `T` and every `n`. -/
theorem le_two_exp_mul_entropyNumber (hs : IsSNumberSequence s) (T : X →L[𝕜] Y) (n : ℕ) :
    (s T n : ℝ) ≤ 2 * Real.exp 1 * ((n : ℝ) + 1) * T.entropyNumber n :=
  (NNReal.coe_le_coe.mpr (hs.le_singularValue T n)).trans
    (T.singularValue_le_two_exp_mul_entropyNumber n)

end TauCeti.SNumbers.IsSNumberSequence
