/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Convergence
import TauCeti.Probability.InfinitelyDivisible.Existence
import TauCeti.Probability.InfinitelyDivisible.Poisson
import TauCeti.Probability.InfinitelyDivisible.Root
import TauCeti.Probability.InfinitelyDivisible.Uniqueness

/-!
# The Lévy measure as the limit of scaled roots

Let `T = (b, σ², Π)` be a Lévy–Khintchine triplet with exponent `ψ`, and let `m n` be probability
laws on `ℝ` and `c n ≥ 0` rates with `c n (φ_{m n}(u) - 1) → ψ(u)` for every `u`. Then the
scaled laws `c n • m n` converge to the Lévy measure `Π` away from the origin
(`TauCeti.TendstoAwayFromZero`): `c n ∫ f dm n → ∫ f dΠ` for every bounded continuous `f`
vanishing on a neighbourhood of `0`. Indeed, the compound Poisson law with rate `c n` and jump
law `m n` has characteristic function `exp (c n (φ_{m n} - 1))`, so these laws converge weakly to
a law with triplet `T` (`TauCeti.LevyTriplet.exists_hasLevyTriplet`). Their triplets are
`TauCeti.LevyTriplet.compoundPoisson (c n • m n)`, whose Lévy measures are `c n • m n` off the
origin, and weak convergence of laws with triplets makes their Lévy measures converge away from
the origin (`TauCeti.tendstoAwayFromZero_levyMeasure_of_tendsto`); the mass at the origin is
invisible to that convergence.

Two instances matter. If `μ` has triplet `T` and `ν n` is an `n`-th root of `μ`, so that `μ` is
the law of the sum of `n` independent draws from `ν n`, then `n (φ_{ν n} - 1) → ψ`
(`TauCeti.IsInfinitelyDivisible.tendsto_mul_charFun_root_sub_one`), and `n • ν n → Π`: the Lévy
measure describes the jumps of the roots, at rate `n`. For a Lévy process the laws `μ_t` of `X t`
have characteristic functions `exp (t ψ)`, so `t⁻¹ (φ_{μ_t} - 1) → ψ` as `t ↓ 0` and
`t⁻¹ μ_t → Π` (`TauCeti.IsLevyProcessInLaw.tendstoAwayFromZero_smul_map`).

## Main results

* `TauCeti.LevyTriplet.tendstoAwayFromZero_smul_of_tendsto`: if `c n (φ_{m n} - 1) → ψ`
  pointwise, then `c n • m n → T.levyMeasure` away from the origin.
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

/-- **The Lévy measure from compound Poisson approximations.** Let `ψ` be the exponent of the
triplet `T`, and let `m n` be probability laws on `ℝ` and `c n ≥ 0` rates such that
`c n (φ_{m n}(u) - 1) → ψ(u)` for every `u`. Then the measures `c n • m n` converge to the Lévy
measure of `T` away from the origin. -/
theorem LevyTriplet.tendstoAwayFromZero_smul_of_tendsto (T : LevyTriplet) {m : ℕ → Measure ℝ}
    [∀ n, IsProbabilityMeasure (m n)] {c : ℕ → ℝ≥0}
    (h : ∀ u, Tendsto (fun n ↦ (c n : ℝ) * (charFun (m n) u - 1)) atTop (𝓝 (T.exponent u))) :
    TendstoAwayFromZero (fun n ↦ c n • m n) T.levyMeasure := by
  obtain ⟨μ, -, hμ⟩ := T.exists_hasLevyTriplet
  have := hμ.isProbabilityMeasure
  -- The compound Poisson laws with rate `c n` and jump law `m n` converge weakly to `μ`.
  have hQ : Tendsto (β := ProbabilityMeasure ℝ)
      (fun n ↦ ⟨Probability.compoundPoissonMeasure (c n) (m n), inferInstance⟩) atTop
      (𝓝 ⟨μ, inferInstance⟩) :=
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun u ↦ by
      simpa only [ProbabilityMeasure.coe_mk, Probability.charFun_compoundPoissonMeasure,
        hμ.charFun_eq u] using (h u).cexp
  -- They have the compound Poisson triplets of the jump measures `c n • m n`.
  have hlim := tendstoAwayFromZero_levyMeasure_of_tendsto (μ₀ := ⟨μ, inferInstance⟩)
    (T := fun n ↦ LevyTriplet.compoundPoisson (c n • m n))
    (fun n ↦ hasLevyTriplet_iff.2 fun u ↦ by
      rw [ProbabilityMeasure.coe_mk, Probability.charFun_compoundPoissonMeasure,
        LevyTriplet.exponent_compoundPoisson_smul])
    hμ hQ
  simpa only [LevyTriplet.compoundPoisson_levyMeasure,
    tendstoAwayFromZero_restrict_compl_zero_iff] using hlim

/-- **The Lévy measure from the roots.** If the law `μ` on `ℝ` has triplet `T` and the
probability law `ν n` is an `n`-th root of `μ` for every `n ≥ 1`, then the scaled roots `n • ν n`
converge to the Lévy measure of `T` away from the origin. -/
theorem HasLevyTriplet.tendstoAwayFromZero_root {μ : Measure ℝ} {T : LevyTriplet}
    (h : HasLevyTriplet μ T) {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, 0 < n → iidSumLaw (ν n) n = μ) :
    TendstoAwayFromZero (fun n ↦ (n : ℝ≥0∞) • ν n) T.levyMeasure := by
  have hlim := T.tendstoAwayFromZero_smul_of_tendsto (c := fun n ↦ n) fun u ↦ by
    simpa only [NNReal.coe_natCast, ofReal_natCast, h.distLog_charFun] using
      IsInfinitelyDivisible.tendsto_mul_charFun_root_sub_one hν u
  convert hlim using 2 with n
  rw [ENNReal.smul_def, ENNReal.coe_natCast]

end TauCeti
