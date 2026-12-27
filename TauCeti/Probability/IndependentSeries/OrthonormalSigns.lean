/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Orthonormal.UnitSum
public import TauCeti.Analysis.InnerProductSpace.Parseval
public import TauCeti.Probability.IndependentSeries.RandomSigns

/-!
# Random signs along an orthonormal sequence

Let `ε i` be independent random signs with the Rademacher law and let `v` be an orthonormal
sequence in a real inner product space `E`, for instance the standard basis of `ℓ²(ℕ, ℝ)`
(`HilbertBasis.orthonormal`). The random series `∑ ε i • v i` shows that the Itô–Nisio theorem
needs all scalar limits to come from one `E`-valued random vector.

* Every scalar test converges: for each continuous linear functional `L`, the values `L (v i)`
  are square summable by Bessel's inequality, so the scalar sign series `∑ ε i L (v i)` converges
  almost surely.
* At every outcome where all signs are `±1`, the `n`-th partial sum has norm `√n`
  (`Orthonormal.norm_sum_smul_eq_sqrt_card`) and the series diverges in norm
  (`Orthonormal.not_tendsto_sum_range_smul`).
* No function `S : Ω → E` has the property that `L (∑ i < n, ε i • v i) → L S` almost surely
  for every `L`, although each functional separately has an almost sure scalar limit. The
  coordinate tests already contradict Bessel's inequality. This obstruction needs neither
  independence of the signs nor measurability of `S`.

## Main results

* `TauCeti.Probability.ae_exists_tendsto_apply_sum_rademacher_smul`: every scalar test converges
  almost surely.
* `TauCeti.Probability.not_forall_ae_tendsto_apply_sum_rademacher_smul`: no random vector is a
  common almost sure limit of all scalar tests.

## References

* K. Itô and M. Nisio, *On the convergence of sums of independent Banach space valued
  random variables*, Osaka J. Math. **5** (1968), 35–48.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.4, Theorem 6.4.5.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Topology

namespace TauCeti.Probability

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Scalar tests of random signs along an orthonormal sequence converge.** For independent
random signs `ε i` with the Rademacher law, an orthonormal sequence `v` and a continuous linear
functional `L`, the scalar partial sums `L (∑ i < n, ε i • v i)` converge almost surely. -/
theorem ae_exists_tendsto_apply_sum_rademacher_smul [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ε : ℕ → Ω → ℝ) (hind : iIndepFun ε μ)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure μ) {v : ℕ → E} (hv : Orthonormal ℝ v)
    (L : StrongDual ℝ E) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ L (∑ i ∈ range n, ε i ω • v i)) atTop (𝓝 l) := by
  have hsum : Summable fun i ↦ L (v i) ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hv.summable_norm_apply_sq L
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm (ε _ _)] using
    (ae_exists_tendsto_sum_mul_rademacher_iff ε hind hε fun i ↦ L (v i)).2 hsum

/-- **No common limit for the scalar tests.** For random signs `ε i` with the Rademacher law
and an orthonormal sequence `v`, no function `S : Ω → E` is a common almost sure limit of all
continuous linear tests of the partial sums. Neither independence nor measurability of `S` is
needed. For independent signs every scalar test nevertheless converges almost surely
(`ae_exists_tendsto_apply_sum_rademacher_smul`), showing why the Itô–Nisio theorem requires the
scalar limits to be evaluations of one random vector. -/
theorem not_forall_ae_tendsto_apply_sum_rademacher_smul [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ε : ℕ → Ω → ℝ)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure μ) {v : ℕ → E} (hv : Orthonormal ℝ v)
    (S : Ω → E) :
    ¬∀ L : StrongDual ℝ E,
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ L (∑ i ∈ range n, ε i ω • v i)) atTop (𝓝 (L (S ω))) := by
  have := (hε 0).isProbabilityMeasure
  intro h
  have hcoord := ae_all_iff.2 fun k ↦ h (innerSL ℝ (v k))
  have hsign : ∀ᵐ ω ∂μ, ∀ i, ‖ε i ω‖ = 1 :=
    ae_all_iff.2 fun i ↦ (hε i).ae_norm_eq_one_of_rademacherMeasure
  obtain ⟨ω, hω, hω'⟩ := (hcoord.and hsign).exists
  apply hv.not_forall_tendsto_inner_sum_range_smul hω' (S ω)
  simpa only [innerSL_apply_apply] using hω

end TauCeti.Probability
