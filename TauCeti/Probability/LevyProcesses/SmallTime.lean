/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Convergence
public import TauCeti.Probability.LevyProcesses.Triplet
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Slope
import TauCeti.Probability.InfinitelyDivisible.ScaledRoot

/-!
# Small-time behaviour of a Lévy process

Let `X` be a Lévy process in law whose law at time `1` has the Lévy–Khintchine triplet `T`, with
exponent `ψ` and Lévy measure `ν`. For small `t > 0` the law `μ_t` of `X t` is close to `δ₀`,
and what it puts away from the origin is, to first order in `t`, `t ν`: for every bounded
continuous `f` vanishing on a neighbourhood of `0`,

`t⁻¹ E f(X t) → ∫ f dν` as `t ↓ 0`.

So the Lévy measure is the limiting rate, per unit time, at which the increments of the process
land away from the origin: for a set `s` bounded away from the origin with `ν`-null frontier,
`t⁻¹ P(X t ∈ s) → ν s`. This is a statement about laws only; reading `ν` as the rate of the
jumps of the paths needs a càdlàg version of the process. It is the bridge from the triplet to
such path properties: estimates of the increments `X_{k/n} - X_{(k-1)/n}` over a grid of mesh
`1/n` go through `n P(X_{1/n} ∈ s) → ν s`.

The characteristic function of `μ_t` is `exp (t ψ)`, so `t⁻¹ (φ_{μ_t} - 1) → ψ`, the derivative
of `t ↦ exp (t ψ)` at `0`. The compound Poisson laws with rate `t⁻¹` and jump law `μ_t` therefore
converge to the law of `X 1`, and their Lévy measures `t⁻¹ μ_t` (off the origin) converge to `ν`
away from the origin (`TauCeti.LevyTriplet.tendstoAwayFromZero_smul_of_tendsto`). This is first
proved along sequences `t n ↓ 0`, as convergence of measures away from the origin
(`TauCeti.TendstoAwayFromZero`), and then along the filter `𝓝[>] 0`.

## Main results

* `TauCeti.IsLevyProcessInLaw.tendstoAwayFromZero_smul_map`: along every sequence `t n ↓ 0`,
  `t n⁻¹ μ_{t n} → ν` away from the origin.
* `TauCeti.IsLevyProcessInLaw.tendsto_integral_div`: `t⁻¹ E f(X t) → ∫ f dν` as `t ↓ 0`, for
  every bounded continuous `f` vanishing on a neighbourhood of `0`.
* `TauCeti.IsLevyProcessInLaw.tendsto_measureReal_preimage_div`: `t⁻¹ P(X t ∈ s) → ν s` as
  `t ↓ 0`, for every set `s` bounded away from the origin whose frontier is `ν`-null.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Corollary 8.9.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Corollary 7.4,
  p. 150, and Theorem 7.7, p. 152.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {T : LevyTriplet}

namespace TauCeti.IsLevyProcessInLaw

/-- **The Lévy measure as the small-time limit, along sequences.** If the law of `X 1` has the
triplet `T`, then for every sequence of times `t n ↓ 0`, `t n > 0`, the measures `t n⁻¹ μ_{t n}`,
with `μ_t` the law of `X t`, converge to the Lévy measure of `T` away from the origin. -/
theorem tendstoAwayFromZero_smul_map (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) {t : ℕ → ℝ≥0} (ht : Tendsto t atTop (𝓝[>] 0)) :
    TendstoAwayFromZero (fun n ↦ (t n)⁻¹ • P.map (X (t n))) T.levyMeasure := by
  have := hX.isProbabilityMeasure
  -- As reals, the times tend to `0` without taking the value `0`.
  have ht' : Tendsto (fun n ↦ (t n : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨NNReal.tendsto_coe.2 (tendsto_nhds_of_tendsto_nhdsWithin ht),
      (ht.eventually self_mem_nhdsWithin).mono fun n hn ↦ by simpa using hn.ne'⟩
  -- `t⁻¹ (exp (t ψ(u)) - 1) → ψ(u)`, the derivative of `t ↦ exp (t ψ(u))` at `0`.
  refine T.tendstoAwayFromZero_smul_of_tendsto fun u ↦
    ((tendsto_inv_smul_exp_mul_ofReal_sub_one (T.exponent u)).comp ht').congr fun n ↦ ?_
  simp only [Function.comp_apply, hX.charFun_map hT, NNReal.coe_inv, Complex.ofReal_inv,
    Complex.real_smul, mul_comm]

/-- **Small-time behaviour** (Sato, Corollary 8.9). If the law of `X 1` has the triplet `T`, then
for every bounded continuous `f` vanishing on a neighbourhood of `0`, `t⁻¹ E f(X t)` tends to the
integral of `f` against the Lévy measure of `T` as `t ↓ 0`. -/
theorem tendsto_integral_div (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (f : ℝ →ᵇ ℝ) (hf : ∃ ε > 0, ∀ x, |x| < ε → f x = 0) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, f (X t ω) ∂P) / t) (𝓝[>] 0)
      (𝓝 (∫ x, f x ∂T.levyMeasure)) := by
  refine tendsto_iff_seq_tendsto.2 fun t ht ↦
    (tendstoAwayFromZero_iff.1 (hX.tendstoAwayFromZero_smul_map hT ht) f hf).congr fun n ↦ ?_
  rw [integral_smul_nnreal_measure,
    integral_map (hX.measurable _).aemeasurable f.continuous.aestronglyMeasurable,
    NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, inv_mul_eq_div, Function.comp_apply]

/-- The small-time behaviour of the tails, for a measurable set. -/
private theorem tendsto_measureReal_preimage_div_of_measurableSet (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) {s : Set ℝ} (hs : MeasurableSet s) {ρ : ℝ} (hρ : 0 < ρ)
    (hsρ : s ⊆ {x | ρ ≤ |x|}) (hfr : T.levyMeasure (frontier s) = 0) :
    Tendsto (fun t : ℝ≥0 ↦ P.real (X t ⁻¹' s) / t) (𝓝[>] 0) (𝓝 (T.levyMeasure.real s)) := by
  have := hX.isProbabilityMeasure
  refine tendsto_iff_seq_tendsto.2 fun t ht ↦
    ((hX.tendstoAwayFromZero_smul_map hT ht).tendsto_measureReal_of_null_frontier
      (half_pos hρ) (half_lt_self hρ) (fun n ↦ measure_ne_top _ _)
      (T.measure_abs_ge_lt_top (half_pos hρ)).ne hs hsρ hfr).congr fun n ↦ ?_
  rw [measureReal_nnreal_smul_apply, map_measureReal_apply (hX.measurable _) hs, NNReal.coe_inv,
    inv_mul_eq_div, Function.comp_apply]

/-- **Small-time behaviour of the tails.** If the law of `X 1` has the triplet `T`, with Lévy
measure `ν`, then `t⁻¹ P(X t ∈ s) → ν s` as `t ↓ 0`, for every set `s` that stays away from the
origin and whose frontier is `ν`-null. -/
theorem tendsto_measureReal_preimage_div (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) {s : Set ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hsρ : s ⊆ {x | ρ ≤ |x|}) (hfr : T.levyMeasure (frontier s) = 0) :
    Tendsto (fun t : ℝ≥0 ↦ P.real (X t ⁻¹' s) / t) (𝓝[>] 0) (𝓝 (T.levyMeasure.real s)) := by
  have := hX.isProbabilityMeasure
  -- Squeeze `s` between its interior and its closure, which have the same `ν`-measure.
  have hint := hX.tendsto_measureReal_preimage_div_of_measurableSet hT
    isOpen_interior.measurableSet hρ (interior_subset.trans hsρ)
    (measure_mono_null frontier_interior_subset hfr)
  have hcl := hX.tendsto_measureReal_preimage_div_of_measurableSet hT
    isClosed_closure.measurableSet hρ
    (closure_minimal hsρ (isClosed_le continuous_const continuous_abs))
    (measure_mono_null frontier_closure_subset hfr)
  rw [measureReal_def, measure_interior_of_null_frontier hfr, ← measureReal_def] at hint
  rw [measureReal_def, measure_closure_of_null_frontier hfr, ← measureReal_def] at hcl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hint hcl (fun t ↦ ?_) fun t ↦ ?_
  · exact div_le_div_of_nonneg_right (measureReal_mono (preimage_mono interior_subset))
      t.coe_nonneg
  · exact div_le_div_of_nonneg_right (measureReal_mono (preimage_mono subset_closure))
      t.coe_nonneg

end TauCeti.IsLevyProcessInLaw
