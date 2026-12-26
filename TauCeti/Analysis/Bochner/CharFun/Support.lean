/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The inversion density and the support of a law

The continuous density `MeasureTheory.Measure.charFunDensity μ` of a finite measure `μ` on `ℝ` with
integrable characteristic function vanishes outside the support of `μ`. Without integrability the
inversion density is zero, so this holds for every measure.

Convergence in distribution does not say that densities converge. It does say that the density of
the limit is small wherever the converging variables have no mass on one side: if `Z i ≥ z i` almost
surely and `Z i` converges in distribution, then the inversion density of the limit is uniformly
small on `(-∞, z i]`. The bounds `z i` need not converge.

## Main results

* `MeasureTheory.Measure.tsupport_charFunDensity`: for a finite measure with integrable
  characteristic function, the inversion density has the same support as the measure.
* `MeasureTheory.Measure.tsupport_charFunDensity_subset`: for every measure, the support of the
  inversion density is contained in that of the measure.
* `MeasureTheory.TendstoInDistribution.eventually_forall_le_charFunDensity_le`: the inversion
  density of a limit in distribution is uniformly small below almost sure lower bounds of the
  converging variables.
* `MeasureTheory.TendstoInDistribution.eventually_forall_le_sub_div_charFunDensity_le`: the case of
  normalized sums of variables with a common almost sure lower bound.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace MeasureTheory

namespace Measure

/-- The inversion density of a finite measure with integrable characteristic function has the same
topological support as the measure. -/
theorem tsupport_charFunDensity {μ : Measure ℝ} [IsFiniteMeasure μ] (h : Integrable (charFun μ)) :
    tsupport μ.charFunDensity = μ.support := by
  conv_rhs => rw [eq_withDensity_charFunDensity h]
  exact (support_withDensity_ofReal continuous_charFunDensity fun x ↦ charFunDensity_nonneg x).symm

/-- The topological support of the inversion density is contained in that of the measure. Equality
fails for a point mass, whose inversion density is zero. -/
theorem tsupport_charFunDensity_subset (μ : Measure ℝ) : tsupport μ.charFunDensity ⊆ μ.support := by
  by_cases hμ : IsFiniteMeasure μ
  · by_cases h : Integrable (charFun μ)
    · exact (tsupport_charFunDensity h).subset
    · simp [funext (charFunDensity_of_not_integrable h), tsupport]
  · simp [charFunDensity_of_not_isFiniteMeasure hμ, tsupport]

end Measure

/-- **The limit density below lower bounds.** Let `Z i` converge in distribution to `W`, and suppose
that eventually `Z i ≥ z i` almost surely. Then the inversion density of the law of `W` is
eventually at most `ε` at every `x ≤ z i`, for every `ε > 0`. If the characteristic function of `W`
is not integrable, the inversion density is zero and the statement is trivial. -/
theorem TendstoInDistribution.eventually_forall_le_charFunDensity_le {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : ∀ i, Ω i → ℝ} {W : Ω' → ℝ}
    (h : TendstoInDistribution Z l W P P') {z : ι → ℝ}
    (hz : ∀ᶠ i in l, ∀ᵐ ω ∂P i, z i ≤ Z i ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x ≤ z i, (P'.map W).charFunDensity x ≤ ε := by
  set g := (P'.map W).charFunDensity
  have hg : Continuous g := Measure.continuous_charFunDensity
  -- The set where `g ≥ ε` is compact. Let `x₀` be its least element.
  obtain ⟨K, hK, hKg⟩ := mem_cocompact.1
    (Measure.tendsto_charFunDensity_cocompact (μ := P'.map W) |>.eventually_lt_const hε)
  have hcomp : IsCompact {x | ε ≤ g x} := hK.of_isClosed_subset (isClosed_le continuous_const hg)
    fun x hx ↦ by_contra fun hxK ↦ (not_lt.2 hx) (hKg hxK)
  rcases {x | ε ≤ g x}.eq_empty_or_nonempty with hempty | hne
  · exact .of_forall fun i x _ ↦ le_of_lt (not_le.1 fun hx ↦ hempty.subset hx)
  obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isLeast hne
  -- The limit law charges `(-∞, x₀)`, since `g` is positive around `x₀`.
  obtain ⟨x₁, hlt, hx₁⟩ := (hg.continuousAt.eventually_const_lt (hε.trans_le hx₀)).exists_lt
  have hsupp := Measure.tsupport_charFunDensity_subset _ (subset_tsupport g hx₁.ne')
  filter_upwards [hz, ProbabilityMeasure.eventually_measure_pos_of_tendsto_of_mem_support h.tendsto
    hsupp (Iio_mem_nhds hlt)] with i hi hpos x hx
  -- So does `Z i` for large `i`, and `z i < x₀`.
  have hzi : z i < x₀ := by
    rw [Measure.coe_toProbabilityMeasure,
      Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i) measurableSet_Iio] at hpos
    obtain ⟨ω, hω, hle⟩ := ((frequently_ae_mem_iff.2 hpos.ne').and_eventually hi).exists
    exact hle.trans_lt hω
  exact le_of_lt (not_le.1 fun hgx ↦ (hmin hgx).not_gt (hx.trans_lt hzi))

/-- **The limit density of normalized sums below their lower bounds.** Suppose that every `X i` is
almost surely at least `c`, that `a n > 0` for large `n`, and that
`(X 0 + ⋯ + X (n - 1) - b n) / a n` converges in distribution to `μ`. The sum is at least `n c`, so
the inversion density of `μ` is at most `ε`, for large `n`, at every `x ≤ (n c - b n) / a n`. No
independence is assumed. -/
theorem TendstoInDistribution.eventually_forall_le_sub_div_charFunDensity_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {a b : ℕ → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) μ) {c : ℝ} (hX : ∀ i, ∀ᵐ ω ∂P, c ≤ X i ω) (ha : ∀ᶠ n in atTop, 0 < a n) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ≤ (n * c - b n) / a n, μ.charFunDensity x ≤ ε := by
  have hlow : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P,
      (n * c - b n) / a n ≤ (∑ i ∈ Finset.range n, X i ω - b n) / a n := by
    filter_upwards [ha] with n hn
    filter_upwards [ae_all_iff.2 hX] with ω hω
    gcongr
    simpa using Finset.card_nsmul_le_sum (Finset.range n) (X · ω) c fun i _ ↦ hω i
  simpa only [Measure.map_id] using hconv.eventually_forall_le_charFunDensity_le hlow hε

end MeasureTheory
