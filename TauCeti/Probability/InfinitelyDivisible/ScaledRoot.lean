/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Convergence
public import TauCeti.Probability.InfinitelyDivisible.Poisson
import TauCeti.Probability.InfinitelyDivisible.IidArray

/-!
# The Lévy measure as the limit of scaled roots

Let `T = (b, σ², Π)` be a Lévy–Khintchine triplet with exponent `ψ`, and let `l n` be finite
measures on `ℝ` such that the exponents `∫ (e^{iux} - 1) dl n(x)` of the compound Poisson
triplets `TauCeti.LevyTriplet.compoundPoisson (l n)` converge to `ψ(u)` for every `u`. Then
`l n` converges to the Lévy measure `Π` away from the origin (`TauCeti.TendstoAwayFromZero`):
`∫ f dl n → ∫ f dΠ` for every bounded continuous `f` vanishing on a neighbourhood of `0`.
Indeed, the compound Poisson laws with jump measures `l n` then have characteristic functions
converging to that of a law with triplet `T` (`TauCeti.LevyTriplet.exists_hasLevyTriplet`), so
they converge weakly to it. Their Lévy measures are `l n` off the origin, and weak convergence of
laws with triplets makes their Lévy measures converge away from the origin
(`TauCeti.tendstoAwayFromZero_levyMeasure_of_tendsto`); the mass at the origin is invisible to
that convergence.

For `l n = c n • m n`, with `m n` a probability law and `c n ≥ 0` a rate, the exponent is
`c n (φ_{m n} - 1)`, so `c n (φ_{m n}(u) - 1) → ψ(u)` for every `u` gives `c n • m n → Π`.

Three instances matter. If the sums of `k n → ∞` independent draws from `ρ n` converge in
distribution to a law with triplet `T`, then `k n (φ_{ρ n} - 1) → ψ`
(`TauCeti.tendsto_natCast_mul_sub_one_distLog`), and `k n • ρ n → Π`: the Lévy measure describes
the large terms of the rows of an array. If `μ` has triplet `T` and `ν n` is an `n`-th root of `μ`,
so that `μ` is the law of the sum of `n` independent draws from `ν n`, then this applies with
`k n = n`, and `n • ν n → Π`: the Lévy measure describes the jumps of the roots, at rate `n`. For a
Lévy process the laws `μ_t` of `X t` have characteristic functions `exp (t ψ)`, so
`t⁻¹ (φ_{μ_t} - 1) → ψ` as `t ↓ 0` and `t⁻¹ μ_t → Π`
(`TauCeti.IsLevyProcessInLaw.tendstoAwayFromZero_smul_map`).

## Main results

* `TauCeti.LevyTriplet.tendstoAwayFromZero_of_tendsto_exponent_compoundPoisson`: if the
  exponents of the compound Poisson triplets with jump measures `l n` converge to `ψ` pointwise,
  then `l n → T.levyMeasure` away from the origin.
* `TauCeti.LevyTriplet.tendstoAwayFromZero_smul_of_tendsto`: if `c n (φ_{m n} - 1) → ψ`
  pointwise, then `c n • m n → T.levyMeasure` away from the origin.
* `MeasureTheory.TendstoInDistribution.tendsto_exponent_compoundPoisson_of_iid`: if the sums of
  `k n → ∞` independent draws from `ρ n` converge in distribution to a law with triplet `T`, then
  `k n (φ_{ρ n} - 1) → ψ` pointwise.
* `MeasureTheory.TendstoInDistribution.tendstoAwayFromZero_of_iid`: if the sums of `k n → ∞`
  independent draws from `ρ n` converge in distribution to a law with triplet `T`, then
  `k n • ρ n → T.levyMeasure` away from the origin.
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
triplet `T`, and let `l n` be finite measures on `ℝ` such that the exponents of the compound
Poisson triplets with jump measures `l n` converge to `ψ` pointwise. Then `l n` converges to the
Lévy measure of `T` away from the origin. -/
theorem LevyTriplet.tendstoAwayFromZero_of_tendsto_exponent_compoundPoisson (T : LevyTriplet)
    {l : ℕ → Measure ℝ} [∀ n, IsFiniteMeasure (l n)]
    (h : ∀ u, Tendsto (fun n ↦ (compoundPoisson (l n)).exponent u) atTop (𝓝 (T.exponent u))) :
    TendstoAwayFromZero l T.levyMeasure := by
  simpa only [compoundPoisson_levyMeasure, tendstoAwayFromZero_restrict_compl_zero_iff] using
    tendstoAwayFromZero_of_tendsto_exponent h

/-- **The Lévy measure from scaled laws.** Let `ψ` be the exponent of the triplet `T`, and let
`m n` be probability laws on `ℝ` and `c n ≥ 0` rates such that `c n (φ_{m n}(u) - 1) → ψ(u)` for
every `u`. Then the measures `c n • m n` converge to the Lévy measure of `T` away from the
origin. -/
theorem LevyTriplet.tendstoAwayFromZero_smul_of_tendsto (T : LevyTriplet) {m : ℕ → Measure ℝ}
    [∀ n, IsProbabilityMeasure (m n)] {c : ℕ → ℝ≥0}
    (h : ∀ u, Tendsto (fun n ↦ (c n : ℝ) * (charFun (m n) u - 1)) atTop (𝓝 (T.exponent u))) :
    TendstoAwayFromZero (fun n ↦ c n • m n) T.levyMeasure :=
  T.tendstoAwayFromZero_of_tendsto_exponent_compoundPoisson fun u ↦ by
    simpa only [exponent_compoundPoisson_smul] using h u

/-- **Exponents of the rows.** Let the sums of `k n → ∞` independent draws from the laws `ρ n` on
`ℝ` converge in distribution to a law `ν` with triplet `T`. Then the exponents `k n (φ_{ρ n} - 1)`
of the compound Poisson triplets with jump measures `k n • ρ n` converge pointwise to the exponent
of `T`. -/
theorem _root_.MeasureTheory.TendstoInDistribution.tendsto_exponent_compoundPoisson_of_iid
    {ρ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ρ n)] {k : ℕ → ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {T : LevyTriplet}
    (hρ : TendstoInDistribution (fun n (x : Fin (k n) → ℝ) ↦ ∑ i, x i) atTop id
      (fun n ↦ Measure.pi fun _ ↦ ρ n) ν) (hk : Tendsto k atTop atTop) (hT : HasLevyTriplet ν T)
    (u : ℝ) :
    Tendsto (fun n ↦ (LevyTriplet.compoundPoisson ((k n : ℝ≥0) • ρ n)).exponent u) atTop
      (𝓝 (T.exponent u)) := by
  simpa only [LevyTriplet.exponent_compoundPoisson_smul, NNReal.coe_natCast, ofReal_natCast,
    hT.distLog_charFun] using
    tendsto_natCast_mul_sub_one_distLog (fun _ ↦ continuous_charFun_of_opensMeasurableSpace)
      (by simp) (hρ.charFun_ne_zero_of_iid hk) hρ.tendstoLocallyUniformly_charFun_pow_of_iid hk u

/-- **The Lévy measure from the rows.** Let the sums of `k n → ∞` independent draws from the laws
`ρ n` on `ℝ` converge in distribution to a law `ν` with triplet `T`. Then the measures `k n • ρ n`
converge to the Lévy measure of `T` away from the origin. For a measurable set `s` that stays away
from the origin and whose frontier is null for the Lévy measure, this gives that the expected number
of the `k n` draws that fall in `s` converges to the mass of `s`. -/
theorem _root_.MeasureTheory.TendstoInDistribution.tendstoAwayFromZero_of_iid {ρ : ℕ → Measure ℝ}
    [∀ n, IsProbabilityMeasure (ρ n)] {k : ℕ → ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {T : LevyTriplet}
    (hρ : TendstoInDistribution (fun n (x : Fin (k n) → ℝ) ↦ ∑ i, x i) atTop id
      (fun n ↦ Measure.pi fun _ ↦ ρ n) ν) (hk : Tendsto k atTop atTop) (hT : HasLevyTriplet ν T) :
    TendstoAwayFromZero (fun n ↦ (k n : ℝ≥0∞) • ρ n) T.levyMeasure := by
  have hlim := T.tendstoAwayFromZero_of_tendsto_exponent_compoundPoisson
    (hρ.tendsto_exponent_compoundPoisson_of_iid hk hT)
  simpa only [ENNReal.smul_def, ENNReal.coe_natCast] using hlim

/-- **The Lévy measure from the roots.** If the law `μ` on `ℝ` has triplet `T` and the
probability law `ν n` is an `n`-th root of `μ` for every `n ≥ 1`, then the scaled roots `n • ν n`
converge to the Lévy measure of `T` away from the origin. -/
theorem HasLevyTriplet.tendstoAwayFromZero_root {μ : Measure ℝ} {T : LevyTriplet}
    (h : HasLevyTriplet μ T) {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, 0 < n → iidSumLaw (ν n) n = μ) :
    TendstoAwayFromZero (fun n ↦ (n : ℝ≥0∞) • ν n) T.levyMeasure := by
  have := h.isProbabilityMeasure
  exact ((eventually_gt_atTop 0).mono hν).tendstoInDistribution_iid.tendstoAwayFromZero_of_iid
    tendsto_id h

end TauCeti
