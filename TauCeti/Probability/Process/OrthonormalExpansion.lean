/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Cadlag
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Function.StronglyMeasurable.AEScalarTests
import TauCeti.Topology.EMetricSpace.BoundedVariation.Domination

/-!
# Finite variation processes in a Hilbert space from their coordinates

Let `b` be a countable orthonormal family in an inner product space `H` and `c i` scalar processes,
the candidate coordinates of an `H`-valued process `A = ∑ i, c i • b i`. This file builds `A` when
the increments of the `c i` are dominated by those of one increasing process `B`.

The domination can be checked on scalar processes. Suppose that for every fixed finite combination
`∑ i ∈ J, a i * c i` with `∑ i ∈ J, ‖a i‖ ^ 2 ≤ 1`, almost surely, all increments are
bounded by those of `B`. Then almost surely, for all finite `J` and all `s ≤ t` at once,
`‖∑ i ∈ J, (c i t - c i s) • b i‖ ≤ B t - B s`: the null set no longer depends on the combination.
There may be uncountably many times, since only the tests have to be reduced to countably many.

Under this domination the expansion converges almost surely at all times. If the filtration is
complete and `B` is right-continuous, the limit is an adapted process with right-continuous paths of
locally bounded variation. This is how the finite variation part of an `H`-valued process is
assembled from the finite variation parts of its coordinates.

## Main statements

* `Orthonormal.ae_forall_norm_sum_smul_le`: from bounds on fixed combinations of the coordinates to
  an almost sure bound on the norms of all the partial sums.
* `TauCeti.ae_norm_sum_le_of_dominated`: the case of the increments of processes.
* `TauCeti.exists_of_ae_norm_sum_le`: construction of the process from its coordinates.

## Provenance

`TauCeti.ae_norm_sum_le_of_dominated` and `TauCeti.exists_of_ae_norm_sum_le` are adapted from
`BrownianMotion/HilbertSemimartingale/Decomposition.lean` of the brownian-motion project
(<https://github.com/RemyDegenne/brownian-motion>, Rémy Degenne, Apache 2.0). There the former is
stated for the compensators of the coordinates of a stopped process, and the latter for a Hilbert
basis.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §10.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

variable {κ ι Ω 𝕜 H : Type*} [Countable κ] [RCLike 𝕜] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Domination

variable [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H] {b : κ → H}

/-- **From combinations of coordinates to the norm.** Let `b` be a countable orthonormal family and
`x i t`, for `t` in an arbitrary index type, random coefficients. If every fixed finite combination
`∑ i ∈ J, a i * x i t` with `∑ i ∈ J, ‖a i‖ ^ 2 ≤ 1` is almost surely bounded by `R t` for all `t`,
then almost surely all the partial sums `∑ i ∈ J, x i t • b i` have norm at most `R t`. -/
theorem Orthonormal.ae_forall_norm_sum_smul_le (hb : Orthonormal 𝕜 b) {T : Type*}
    {x : κ → T → Ω → 𝕜} {R : T → Ω → ℝ}
    (h : ∀ (J : Finset κ) (a : κ → 𝕜), ∑ i ∈ J, ‖a i‖ ^ 2 ≤ 1 →
      ∀ᵐ ω ∂P, ∀ t, ‖∑ i ∈ J, a i * x i t ω‖ ≤ R t ω) :
    ∀ᵐ ω ∂P, ∀ (J : Finset κ) (t : T), ‖∑ i ∈ J, x i t ω • b i‖ ≤ R t ω := by
  refine ae_all_iff.2 fun J ↦ ?_
  -- the partial sums over `J` lie in the span of the countable family `b`
  refine TauCeti.ae_forall_norm_le_of_forall_ae_abs_re_le (𝕜 := 𝕜)
    (countable_range b).isSeparable.span (.of_forall fun ω t ↦ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))) fun l hl ↦ ?_
  have ha : ∑ i ∈ J, ‖l (b i)‖ ^ 2 ≤ 1 :=
    (hb.sum_norm_apply_sq_le l J).trans (pow_le_one₀ (norm_nonneg l) hl)
  filter_upwards [h J (fun i ↦ l (b i)) ha] with ω hω t
  refine (RCLike.abs_re_le_norm _).trans (le_of_eq_of_le ?_ (hω t))
  simp [map_sum, mul_comm]

/-- **The increments of the coordinates are dominated in `ℓ²`.** Let `b` be a countable orthonormal
family and `c i` scalar processes. If, for every fixed finite combination of the `c i` whose
coefficients have square sum at most `1`, almost surely all the increments are bounded by those
of `B`, then almost surely `‖∑ i ∈ J, (c i t - c i s) • b i‖ ≤ B t - B s` for all finite `J` and all
`s ≤ t`. -/
theorem TauCeti.ae_norm_sum_le_of_dominated [Preorder ι] (hb : Orthonormal 𝕜 b) {c : κ → ι → Ω → 𝕜}
    {B : ι → Ω → ℝ}
    (h : ∀ (J : Finset κ) (a : κ → 𝕜), ∑ i ∈ J, ‖a i‖ ^ 2 ≤ 1 →
      ∀ᵐ ω ∂P, ∀ s t, s ≤ t → ‖∑ i ∈ J, a i * (c i t ω - c i s ω)‖ ≤ B t ω - B s ω) :
    ∀ᵐ ω ∂P, ∀ (J : Finset κ) (s t : ι), s ≤ t →
      ‖∑ i ∈ J, (c i t ω - c i s ω) • b i‖ ≤ B t ω - B s ω := by
  have := hb.ae_forall_norm_sum_smul_le (P := P) (T := {p : ι × ι // p.1 ≤ p.2})
    (x := fun i p ω ↦ c i p.val.2 ω - c i p.val.1 ω) (R := fun p ω ↦ B p.val.2 ω - B p.val.1 ω)
    fun J a ha ↦ (h J a ha).mono fun ω hω p ↦ hω _ _ p.property
  exact this.mono fun ω hω J s t hst ↦ hω J ⟨(s, t), hst⟩

end Domination

namespace TauCeti

/-- **A finite variation process from coordinates dominated in `ℓ²`.** Let the filtration be
complete, `b` a countable orthonormal family of a Hilbert space `H`, and `c i` adapted scalar
processes vanishing at `⊥`. Suppose that almost surely
`‖∑ i ∈ J, (c i t - c i s) • b i‖ ≤ B t - B s` for all finite `J` and `s ≤ t`, where `B` is an
increasing right-continuous process. Then there is an adapted `H`-valued process `A` vanishing at
`⊥`, with right-continuous paths of locally bounded variation, whose increments are bounded by those
of `B` and whose coordinates `⟪b i, A⟫` are almost surely the `c i` at all times.

Taking `s = ⊥` in the bound on the increments gives `‖A t‖ ≤ B t - B ⊥`. -/
theorem exists_of_ae_norm_sum_le [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {𝓕 : Filtration ι mΩ}
    [𝓕.IsComplete P] {b : κ → H} (hb : Orthonormal 𝕜 b)
    {c : κ → ι → Ω → 𝕜} {B : ι → Ω → ℝ} (hc : ∀ i, StronglyAdapted 𝓕 (c i))
    (hc_bot : ∀ i, c i ⊥ = 0) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (h : ∀ᵐ ω ∂P, ∀ (J : Finset κ) (s t : ι), s ≤ t →
      ‖∑ i ∈ J, (c i t ω - c i s ω) • b i‖ ≤ B t ω - B s ω) :
    ∃ A : ι → Ω → H, StronglyAdapted 𝓕 A ∧ A ⊥ = 0 ∧ (∀ ω, IsRightContinuous (A · ω)) ∧
      (∀ ω, LocallyBoundedVariationOn (A · ω) univ) ∧
      (∀ s t ω, s ≤ t → ‖A t ω - A s ω‖ ≤ B t ω - B s ω) ∧
      ∀ᵐ ω ∂P, ∀ t i, inner 𝕜 (b i) (A t ω) = c i t ω := by
  classical
  -- `A` is the sum of the expansion on the almost sure event `Ω₀`, and `0` elsewhere
  set Ω₀ : Set Ω := {ω | ∀ (J : Finset κ) (s t : ι), s ≤ t →
    ‖∑ i ∈ J, (c i t ω - c i s ω) • b i‖ ≤ B t ω - B s ω}
  set A : ι → Ω → H := fun t ω ↦ ∑' i, Ω₀.indicator (c i t) ω • b i
  have hA_off {ω : Ω} (hω : ω ∉ Ω₀) (t : ι) : A t ω = 0 := by simp [A, hω]
  have hsum (t : ι) (ω : Ω) : HasSum (fun i ↦ Ω₀.indicator (c i t) ω • b i) (A t ω) := by
    refine Summable.hasSum ?_
    by_cases hω : ω ∈ Ω₀
    · refine hb.summable_smul_of_norm_sum_le (R := B t ω - B ⊥ ω) fun J ↦ ?_
      simpa [hω, hc_bot] using hω J ⊥ t bot_le
    · simp [hω]
  have hinc (s t : ι) (ω : Ω) (hst : s ≤ t) : ‖A t ω - A s ω‖ ≤ B t ω - B s ω := by
    by_cases hω : ω ∈ Ω₀
    · refine le_of_tendsto ((hsum t ω).sub (hsum s ω)).norm (.of_forall fun J ↦ ?_)
      simpa [hω, sub_smul] using hω J s t hst
    · simpa [hA_off hω] using hB_mono ω hst
  have hdist (ω : Ω) (s t : ι) (hst : s ≤ t) : dist (A s ω) (A t ω) ≤ B t ω - B s ω := by
    rw [dist_comm, dist_eq_norm]
    exact hinc s t ω hst
  refine ⟨A, fun t ↦ ?_, ?_, fun ω ↦ (hB_rc ω).of_dist_le_sub (hdist ω),
    fun ω ↦ .of_dist_le_sub fun s _ t _ ↦ hdist ω s t, hinc, ?_⟩
  · -- the event `Ω₀` belongs to every `𝓕 t` by completeness
    have hΩ₀ : MeasurableSet[𝓕 t] Ω₀ :=
      .of_compl (Filtration.IsComplete.measurableSet_of_null (μ := P) h t)
    exact stronglyMeasurable_of_tendsto atTop
      (fun J ↦ Finset.stronglyMeasurable_fun_sum J fun i _ ↦
        ((hc i t).indicator hΩ₀).smul_const (b i))
      (tendsto_pi_nhds.2 fun ω ↦ hsum t ω)
  · ext ω
    simp [A, hc_bot]
  · filter_upwards [h] with ω hω t i
    rw [hb.inner_eq_of_hasSum (hsum t ω) i, indicator_of_mem hω]

end TauCeti
