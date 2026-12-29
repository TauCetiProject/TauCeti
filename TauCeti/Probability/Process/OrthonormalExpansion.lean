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
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Function.StronglyMeasurable.AEScalarTests
import TauCeti.Topology.EMetricSpace.BoundedVariation.Domination
import TauCeti.Topology.Order.Cadlag

/-!
# Finite variation processes in a Hilbert space from their coordinates

Let `b` be a countable orthonormal family in an inner product space `H` and `c i` scalar processes,
the candidate coordinates of an `H`-valued process `A = ∑ i, c i • b i`. When `H` is complete, this
file builds `A` from adapted `c i` vanishing at `⊥` whose increments are dominated by those of one
increasing process `B`.

The domination can be checked on scalar processes, and `H` need not be complete for this. Suppose
that for every fixed finite combination `∑ i ∈ J, a i * c i` with `∑ i ∈ J, ‖a i‖ ^ 2 ≤ 1`, almost
surely, all increments are bounded by those of `B`. Then almost surely, for all finite `J` and all
`s ≤ t` at once, `‖∑ i ∈ J, (c i t - c i s) • b i‖ ≤ B t - B s`: the null set no longer depends on
the combination. There may be uncountably many times, since only the tests have to be reduced to
countably many.

If `H` is complete and the `c i` vanish at `⊥`, then under this domination the expansion converges
almost surely at all times. If moreover the `c i` are strongly adapted, the filtration is complete
and `B` is right-continuous, the limit has an adapted version with right-continuous paths of locally
bounded variation. This is how the finite variation part of an `H`-valued process is assembled from
the finite variation parts of its coordinates.

## Main statements

* `Orthonormal.ae_norm_sum_le_of_dominated`: from bounds on the increments of fixed combinations of
  the coordinates to an almost sure bound on the increments of all the partial sums.
* `Orthonormal.exists_of_ae_norm_sum_le`: construction of the process from its coordinates.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/HilbertSemimartingale/Decomposition.lean` by Rémy Degenne, declarations
`ae_norm_sum_le_of_dominated` and `exists_of_ae_norm_sum_le`. There the former is stated for the
compensators of the coordinates of a stopped process, and the latter for a Hilbert basis.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §10.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

variable {κ ι Ω 𝕜 H : Type*} [Countable κ] [RCLike 𝕜] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Domination

variable [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H] {b : κ → H}

/-- **The increments of the coordinates are dominated in `ℓ²`.** Let `b` be a countable orthonormal
family and `c i` scalar processes. If, for every fixed finite combination of the `c i` whose
coefficients have square sum at most `1`, almost surely all the increments are bounded by those
of `B`, then almost surely `‖∑ i ∈ J, (c i t - c i s) • b i‖ ≤ B t - B s` for all finite `J` and all
`s ≤ t`. -/
theorem Orthonormal.ae_norm_sum_le_of_dominated [Preorder ι] (hb : Orthonormal 𝕜 b)
    {c : κ → ι → Ω → 𝕜} {B : ι → Ω → ℝ}
    (h : ∀ (J : Finset κ) (a : κ → 𝕜), ∑ i ∈ J, ‖a i‖ ^ 2 ≤ 1 →
      ∀ᵐ ω ∂P, ∀ s t, s ≤ t → ‖∑ i ∈ J, a i * (c i t ω - c i s ω)‖ ≤ B t ω - B s ω) :
    ∀ᵐ ω ∂P, ∀ (J : Finset κ) (s t : ι), s ≤ t →
      ‖∑ i ∈ J, (c i t ω - c i s ω) • b i‖ ≤ B t ω - B s ω := by
  have := hb.ae_forall_norm_sum_smul_le (P := P) (T := {p : ι × ι // p.1 ≤ p.2})
    (x := fun i p ω ↦ c i p.val.2 ω - c i p.val.1 ω) (R := fun p ω ↦ B p.val.2 ω - B p.val.1 ω)
    fun J a ha ↦ (h J a ha).mono fun ω hω p ↦ hω _ _ p.property
  exact this.mono fun ω hω J s t hst ↦ hω J ⟨(s, t), hst⟩

end Domination

/-- **A finite variation process from coordinates dominated in `ℓ²`.** Let the filtration be
complete, `b` a countable orthonormal family of a Hilbert space `H`, and `c i` adapted scalar
processes vanishing at `⊥`. Suppose that almost surely
`‖∑ i ∈ J, (c i t - c i s) • b i‖ ≤ B t - B s` for all finite `J` and `s ≤ t`, where `B` is an
increasing right-continuous process. Then there is an adapted `H`-valued process `A` vanishing at
`⊥`, with right-continuous paths of locally bounded variation, whose increments are bounded by those
of `B` and whose coordinates `⟪b i, A⟫` are almost surely the `c i` at all times.

Taking `s = ⊥` in the bound on the increments gives `‖A t‖ ≤ B t - B ⊥`. -/
theorem Orthonormal.exists_of_ae_norm_sum_le [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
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
    let : MeasurableSpace Ω := 𝓕 t
    exact StronglyMeasurable.hasSum (fun i ↦ ((hc i t).indicator hΩ₀).smul_const (b i)) (hsum t)
  · ext ω
    simp [A, hc_bot]
  · filter_upwards [h] with ω hω t i
    rw [hb.inner_eq_of_hasSum (hsum t ω) i, indicator_of_mem hω]
