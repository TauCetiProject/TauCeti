/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Function.Lp.Komlos

/-!
# Komlós lemma and conditional expectations

On a finite measure space, the Komlós lemma gives, for a uniformly integrable sequence `f` with
values in a Hilbert space, forward convex combinations `∑ m, η n m • f m` that converge in `L¹` to
some `g`. When the weights are chosen so that the `L¹` distances to `g` are summable, the
conditional expectations of the combinations converge almost everywhere, and the same weights work
for every sub-σ-algebra: conditioning is a contraction of `L¹`, so the same summable bound on the
`L¹` errors holds for every sub-σ-algebra.

The weights being independent of the σ-algebra is what allows a passage to the limit in a sequence
of closed martingales `t ↦ P[f m | ℱ t]` at all times of a countable set at once. The construction
of the Doob–Meyer decomposition uses it for the compensators along finer and finer grids.

## Main results

* `MeasureTheory.ae_tendsto_condExp_of_tsum_eLpNorm_sub_ne_top`: almost everywhere convergence of
  conditional expectations from summable `Lᵖ` distances.
* `MeasureTheory.UniformIntegrable.exists_stdSimplex_forall_ae_tendsto_condExp`: on a finite
  measure space, forward convex weights for which `∑ m, η n m • f m → g` in `L¹` and
  `∑ m, η n m • P[f m | m₀] → P[g | m₀]` almost everywhere, for every σ-algebra `m₀`.

## References

* M. Beiglböck, W. Schachermayer, B. Veliyev, *A short proof of the Doob–Meyer theorem*,
  Stochastic Process. Appl. 122 (2012), 1204–1209.
-/

public section

open Convexity Filter MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

section Summable

variable {Ω E : Type*} {m₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

/-- If the `Lᵖ` distances from integrable functions `f n` to an integrable `g` are summable,
`1 ≤ p`, then the conditional expectations of the `f n` given any σ-algebra converge almost
everywhere to the conditional expectation of `g`. -/
theorem ae_tendsto_condExp_of_tsum_eLpNorm_sub_ne_top {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℕ → Ω → E} {g : Ω → E} (hf : ∀ n, Integrable (f n) P) (hg : Integrable g P)
    (h : ∑' n, eLpNorm (f n - g) p P ≠ ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (P[f n | m₀]) ω) atTop (𝓝 ((P[g | m₀]) ω)) :=
  TauCeti.ae_tendsto_of_tsum_eLpNorm_sub_ne_top hp
    (fun _ ↦ integrable_condExp.aestronglyMeasurable) integrable_condExp.aestronglyMeasurable
    (ne_top_of_le_ne_top h (tsum_le_tsum fun n ↦
      (eLpNorm_congr_ae (condExp_sub (hf n) hg m₀).symm).trans_le
        (eLpNorm_condExp_le_eLpNorm _ hp)))

end Summable

namespace UniformIntegrable

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Komlós lemma for conditional expectations.** For a uniformly integrable sequence `f` with
values in a real Hilbert space, on a finite measure space, there are forward convex weights `η`,
`η n` vanishing below `n`, and an integrable `g` such that `∑ m, η n m • f m` converges to `g` in
`L¹` and, for every σ-algebra `m₀`, `∑ m, η n m • P[f m | m₀]` converges to `P[g | m₀]` almost
everywhere. The weights do not depend on `m₀`. -/
theorem exists_stdSimplex_forall_ae_tendsto_condExp [IsFiniteMeasure P] {f : ℕ → Ω → E}
    (hf : UniformIntegrable f 1 P) :
    ∃ η : ℕ → StdSimplex ℝ ℕ, (∀ n, ∀ m < n, (η n).weights m = 0) ∧
      ∃ g : Ω → E, Integrable g P ∧
        Tendsto (fun n ↦ eLpNorm (((η n).weights.sum fun m c ↦ c • f m) - g) 1 P)
          atTop (𝓝 0) ∧
        ∀ m₀ : MeasurableSpace Ω, ∀ᵐ ω ∂P,
          Tendsto (fun n ↦ (η n).weights.sum fun m c ↦ c • (P[f m | m₀]) ω)
            atTop (𝓝 ((P[g | m₀]) ω)) := by
  obtain ⟨η, hη, g, hg, hlim⟩ := hf.komlos_convergence_L1
  have hfi (m : ℕ) : Integrable (f m) P := memLp_one_iff_integrable.1 (hf.memLp one_ne_zero m)
  replace hg : Integrable g P := memLp_one_iff_integrable.1 hg
  -- keep the combinations of index `φ n ≥ n`, which are `2⁻ⁿ`-close to `g`
  have hfast (n : ℕ) : ∃ k, n ≤ k ∧
      eLpNorm (((η k).weights.sum fun m c ↦ c • f m) - g) 1 P ≤ (2⁻¹ : ℝ≥0∞) ^ n :=
    ((eventually_ge_atTop n).and (hlim.eventually_le_const
      (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n))).exists
  choose φ hφ hφ_le using hfast
  have hsum : ∑' n, eLpNorm (((η (φ n)).weights.sum fun m c ↦ c • f m) - g) 1 P ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hφ_le)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  refine ⟨η ∘ φ, fun n m hm ↦ hη _ m (hm.trans_le (hφ n)), g, hg,
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum, fun m₀ ↦ ?_⟩
  have hGi (n : ℕ) : Integrable ((η (φ n)).weights.sum fun m c ↦ c • f m) P :=
    integrable_finsetSum' _ fun m _ ↦ (hfi m).smul _
  have hcond (n : ℕ) : P[(η (φ n)).weights.sum fun m c ↦ c • f m | m₀] =ᵐ[P]
      (η (φ n)).weights.sum fun m c ↦ c • P[f m | m₀] :=
    (condExp_finsetSum (fun m _ ↦ (hfi m).smul _) m₀).trans
      (eventuallyEq_sum fun m _ ↦ condExp_smul _ _ m₀)
  filter_upwards [ae_tendsto_condExp_of_tsum_eLpNorm_sub_ne_top (m₀ := m₀) le_rfl hGi hg hsum,
    ae_all_iff.2 hcond] with ω hω hcω
  refine hω.congr fun n ↦ ?_
  rw [hcω n]
  simp [Finsupp.sum]

end UniformIntegrable

end MeasureTheory
