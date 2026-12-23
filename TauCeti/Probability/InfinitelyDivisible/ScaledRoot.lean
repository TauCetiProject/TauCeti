/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Convergence
import TauCeti.Probability.InfinitelyDivisible.Poisson
import TauCeti.Probability.InfinitelyDivisible.Root

/-!
# The Lévy measure as the limit of scaled roots

Let `μ` be a law on `ℝ` with Lévy–Khintchine triplet `T = (b, σ², Π)`, and for each `n ≥ 1` let
`ν n` be an `n`-th root of `μ`, so that `μ` is the law of the sum of `n` independent draws from
`ν n`. Then the scaled roots `n • ν n` converge to the Lévy measure `Π` away from the origin
(`TauCeti.TendstoAwayFromZero`): `n ∫ f dν n → ∫ f dΠ` for every bounded continuous `f`
vanishing on a neighbourhood of `0`. The Lévy measure thus describes the small-time jumps of the
law: `n • ν n` counts the jumps of the roots, at rate `n`.

The compound Poisson law with jump measure `n • ν n` has the triplet
`TauCeti.LevyTriplet.compoundPoisson (n • ν n)`, whose Lévy measure is `n • ν n` off the origin,
and these laws converge weakly to `μ`
(`TauCeti.IsInfinitelyDivisible.tendsto_compoundPoissonMeasure_root`), since their characteristic
functions `exp (n (φ_{ν n} - 1))` tend to `φ_μ`.
Weak convergence of laws with triplets makes their Lévy measures converge away from the origin
(`TauCeti.tendstoAwayFromZero_levyMeasure_of_tendsto`), and the mass at the origin is invisible
to that convergence.

## Main results

* `TauCeti.HasLevyTriplet.tendstoAwayFromZero_root`: if `μ` has triplet `T` and `ν n` is an
  `n`-th root of `μ` for every `n ≥ 1`, then `n • ν n → T.levyMeasure` away from the origin.

## References

* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer,
  2020, equation (16.19), p. 381.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Corollary 7.4,
  p. 150, and Theorem 7.7, p. 152.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

/-- **The Lévy measure from the roots.** If the law `μ` on `ℝ` has triplet `T` and the
probability law `ν n` is an `n`-th root of `μ` for every `n ≥ 1`, then the scaled roots `n • ν n`
converge to the Lévy measure of `T` away from the origin. -/
theorem HasLevyTriplet.tendstoAwayFromZero_root {μ : Measure ℝ} {T : LevyTriplet}
    (h : HasLevyTriplet μ T) {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, 0 < n → iidSumLaw (ν n) n = μ) :
    TendstoAwayFromZero (fun n ↦ (n : ℝ≥0∞) • ν n) T.levyMeasure := by
  have := h.isProbabilityMeasure
  -- The compound Poisson laws with rate `n` and jump law `ν n` converge weakly to `μ`.
  have hQ := IsInfinitelyDivisible.tendsto_compoundPoissonMeasure_root (μ := ⟨μ, inferInstance⟩)
    (ν := fun n ↦ ⟨ν n, inferInstance⟩) hν
  -- They have the compound Poisson triplets of the jump measures `n • ν n`.
  have hlim := tendstoAwayFromZero_levyMeasure_of_tendsto (μ₀ := ⟨μ, inferInstance⟩)
    (T := fun n : ℕ ↦ LevyTriplet.compoundPoisson ((n : ℝ≥0) • ν n))
    (hT := fun n ↦ hasLevyTriplet_iff.2 fun t ↦ by
      simp only [ProbabilityMeasure.coe_mk, Probability.charFun_compoundPoissonMeasure,
        LevyTriplet.exponent_compoundPoisson_smul])
    (hT₀ := h) (h := hQ)
  simp only [LevyTriplet.compoundPoisson_levyMeasure,
    tendstoAwayFromZero_restrict_compl_zero_iff] at hlim
  convert hlim using 2 with n
  rw [ENNReal.smul_def, ENNReal.coe_natCast]

end TauCeti
