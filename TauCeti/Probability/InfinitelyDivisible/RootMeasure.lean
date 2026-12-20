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
# The Lévy measure from the roots

Let `μ` be a law on `ℝ` with Lévy–Khintchine triplet `(b, σ², ν)`, and let `ν n` be its `n`-th root
for every `n ≥ 1`. Then the measures `n • ν n` converge to the Lévy measure `ν` away from the
origin (`TauCeti.HasLevyTriplet.tendstoAwayFromZero_root`): the integrals of every bounded
continuous function vanishing on a neighbourhood of `0` converge. So the Lévy measure is read off
the roots: `ν` records the expected number of jumps, and `n • ν n` the expected number of
increments, among `n` independent ones with sum `μ`, of a given size.

The finite measure `n • ν n` is the jump measure of a compound Poisson law, and these laws converge
weakly to `μ` (`TauCeti.IsInfinitelyDivisible.tendsto_compoundPoissonMeasure_root`). Weak
convergence of infinitely divisible laws gives convergence of their Lévy measures away from the
origin (`TauCeti.tendstoAwayFromZero_of_tendsto`). No condition on the Lévy mass of `{|x| = 1}` is
needed, since no truncation at level `1` enters.

## Main results

* `TauCeti.HasLevyTriplet.tendstoAwayFromZero_root`: `n • ν n → ν` away from the origin.

## References

* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer, 2020,
  (16.19), p. 381.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

/-- The compound Poisson law with rate `n` and jump law `ν` has the compound Poisson triplet with
jump measure `n • ν`. -/
private theorem hasLevyTriplet_compoundPoissonMeasure_natCast (n : ℕ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [IsFiniteMeasure ((n : ℝ≥0∞) • ν)] :
    HasLevyTriplet (Probability.compoundPoissonMeasure n ν)
      (LevyTriplet.compoundPoisson ((n : ℝ≥0∞) • ν)) := by
  refine hasLevyTriplet_iff.2 fun t ↦ ?_
  have hint : Integrable (fun x : ℝ ↦ Complex.exp (t * x * Complex.I)) ν :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  rw [LevyTriplet.exponent_compoundPoisson, integral_smul_measure,
    integral_sub hint (integrable_const _), Probability.charFun_compoundPoissonMeasure,
    charFun_apply_real]
  simp

/-- **The Lévy measure from the roots.** If `μ` has triplet `(b, σ², ν)` and `ν n` is an `n`-th
root of `μ` for every `n ≥ 1`, then `n • ν n → ν` away from the origin (Klenke, *Probability
Theory*, (16.19)). The roots are automatically probability laws
(`TauCeti.isProbabilityMeasure_of_iidSumLaw`). -/
theorem HasLevyTriplet.tendstoAwayFromZero_root {μ : Measure ℝ} {T : LevyTriplet}
    (h : HasLevyTriplet μ T) {ν : ℕ → Measure ℝ} (hν : ∀ n, 0 < n → iidSumLaw (ν n) n = μ) :
    TendstoAwayFromZero (fun n ↦ (n : ℝ≥0∞) • ν n) T.levyMeasure := by
  have := h.isProbabilityMeasure
  -- Replace the irrelevant measure `ν 0` by a probability law.
  wlog hprob : ∀ n, IsProbabilityMeasure (ν n) generalizing ν
  · have hne {n : ℕ} (hn : 0 < n) : Function.update ν 0 (.dirac 0) n = ν n :=
      Function.update_of_ne hn.ne' _ _
    have hsmul : (fun n : ℕ ↦ (n : ℝ≥0∞) • Function.update ν 0 (.dirac 0) n) =
        fun n : ℕ ↦ (n : ℝ≥0∞) • ν n := by
      funext n
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · rw [hne hn]
    rw [← hsmul]
    refine this (fun n hn ↦ by rw [hne hn, hν n hn]) fun n ↦ ?_
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [Function.update_self]
      infer_instance
    · rw [hne hn]
      exact isProbabilityMeasure_of_iidSumLaw hn (by rwa [hν n hn])
  have hfin (n : ℕ) : IsFiniteMeasure ((n : ℝ≥0∞) • ν n) :=
    Measure.smul_finite _ (ENNReal.natCast_ne_top n)
  have hlim := IsInfinitelyDivisible.tendsto_compoundPoissonMeasure_root (μ := ⟨μ, this⟩)
    (ν := fun n ↦ ⟨ν n, hprob n⟩) hν
  have hT := tendstoAwayFromZero_of_tendsto (μ₀ := ⟨μ, this⟩) (T₀ := T)
    (T := fun n ↦ LevyTriplet.compoundPoisson ((n : ℝ≥0∞) • ν n))
    (fun n ↦ by simpa using hasLevyTriplet_compoundPoissonMeasure_natCast n (ν n)) h hlim
  refine tendstoAwayFromZero_iff.2 fun f ⟨ε, hε, hf⟩ ↦ ?_
  -- The test function vanishes at `0`, so the mass of `n • ν n` there does not matter.
  simpa only [LevyTriplet.compoundPoisson_levyMeasure,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := {0}ᶜ) (f := f) fun x hx ↦ hf x (by
      rw [Set.mem_singleton_iff.1 (Set.notMem_compl_iff.1 hx), abs_zero]; exact hε)] using
    tendstoAwayFromZero_iff.1 hT f ⟨ε, hε, hf⟩

end TauCeti
