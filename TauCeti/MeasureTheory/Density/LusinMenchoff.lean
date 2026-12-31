/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
import TauCeti.MeasureTheory.Covering.ClosedComplement
import TauCeti.MeasureTheory.Measure.Regular

/-!
# The Lusin–Menchoff theorem

Let `X ⊆ E` be sets of real numbers with `X` closed, such that every point of `X` is a density
point of `E`. The Lusin–Menchoff theorem gives a perfect set `P` with `X ⊆ P ⊆ E` such that every
point of `X` is still a density point of `P`. It is the main tool for constructing approximately
continuous functions with prescribed zero sets.

We assume `X` is σ-compact in a second-countable pseudometric space with measurable open sets.
The measure is outer regular, has no point masses and charges every nonempty open set, as Lebesgue
measure does on `ℝ`. Densities are taken with outer measure, and `E` need not be measurable.

## Main results

* `IsClosed.exists_perfect_isDensityPoint`: the Lusin–Menchoff theorem.

## Proof

The complement of `X` is exhausted by countably many sets `C n ∩ W n` with `C n` of finite measure
and `W n` open. For each `x ∈ X` and all sufficiently small `r > 0` (depending on `x` alone),
whenever `closedBall x r` meets `W n`, the product `r * μ (closedBall x r)` is bounded below by
a positive constant depending only on `n`. Hence a measurable hull of the complement of `E` can
be covered, away from `X`, by open subsets of the `W n` whose total excess takes at most the
proportion `r` of a small ball of radius `r` centred at a point of `X`. The complement of their
union is closed, and removing countably many points from it makes it perfect, by the
Cantor–Bendixson theorem.

## References

* A. M. Bruckner, *Differentiation of Real Functions*, Lecture Notes in Mathematics 659,
  Springer, 1978, Chapter II, Theorem 6.4, p. 27.
-/

public section

open Filter Metric MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [PseudoMetricSpace α] [SecondCountableTopology α] [MeasurableSpace α]
  {μ : Measure α} {E X : Set α}

/-- **The Lusin–Menchoff theorem.** If every point of a closed σ-compact set `X ⊆ E` is a
density point of `E`, then there is a perfect set `P` with `X ⊆ P ⊆ E` such that every point of
`X` is a density point of `P`. The set `E` need not be measurable. -/
theorem _root_.IsClosed.exists_perfect_isDensityPoint [OpensMeasurableSpace α]
    [μ.OuterRegular] [μ.IsOpenPosMeasure] [NullSingletonClass μ]
    (hX : IsClosed X) (hσ : IsSigmaCompact X) (hXE : X ⊆ E)
    (hd : ∀ x ∈ X, IsDensityPoint E x μ) :
    ∃ P, Perfect P ∧ X ⊆ P ∧ P ⊆ E ∧ ∀ x ∈ X, IsDensityPoint P x μ := by
  have : IsLocallyFiniteMeasure μ := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨U, hx, hU, hμU⟩ := Set.exists_isOpen_lt_of_lt (μ := μ) {x} ∞ (by simp)
    exact ⟨U, hU.mem_nhds (hx (mem_singleton x)), hμU⟩
  obtain ⟨C, W, e, hCW, hcover, hr⟩ :=
    hX.exists_cover_compl_le_mul_measure_closedBall hσ μ
  choose hC hW he using hCW
  -- an open set `U` that contains `Eᶜ` and has density zero at the points of `X`
  obtain ⟨U, hU, hEU, hUr⟩ :=
    Measure.OuterRegular.exists_isOpen_superset_forall_measure_sdiff_inter_le hC hW he Eᶜ
  have hUE : Uᶜ ⊆ E := fun y hy ↦ by
    by_contra hyE
    exact hy (hEU ⟨hyE, hcover fun hyX ↦ hyE (hXE hyX)⟩)
  have hexcess (x : α) (hx : x ∈ X) : HasDensityAt μ (U \ toMeasurable μ Eᶜ) x 0 :=
    hasDensityAt_iff.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((ENNReal.continuous_ofReal.tendsto' 0 0 ENNReal.ofReal_zero).mono_left nhdsWithin_le_nhds)
      (.of_forall fun _ ↦ zero_le)
      ((hr x hx).mono fun r h ↦ ENNReal.div_le_of_le_mul (hUr _ _ h)))
  have hUd (x : α) (hx : x ∈ X) : x ∈ essentialExterior μ U := by
    refine essentialExterior_anti (subset_sdiff_union U (toMeasurable μ Eᶜ)) ?_
    rw [essentialExterior_union]
    exact ⟨mem_essentialExterior.2 (hexcess x hx),
      mem_essentialExterior.2 (hasDensityAt_toMeasurable.2 (isDensityPoint_iff.1 (hd x hx)))⟩
  -- remove countably many points from the closed set `Uᶜ`
  obtain ⟨V, P, hV, hP, hVP⟩ := exists_countable_union_perfect_of_isClosed hU.isClosed_compl
  have hnull : μ (Uᶜ \ P) = 0 := by
    rw [hVP, union_sdiff_right]
    exact measure_mono_null sdiff_subset (hV.measure_zero μ)
  have hPd (x : α) (hx : x ∈ X) : IsDensityPoint P x μ := by
    refine IsDensityPoint.mono ?_ (ae_subset.2 hnull)
    rw [isDensityPoint_iff_mem_essentialExterior, compl_compl]
    exact hUd x hx
  refine ⟨P, hP, fun x hx ↦ ?_, (hVP ▸ subset_union_right).trans hUE, hPd⟩
  -- a density point of a closed set belongs to it
  have h := essentialExterior_subset_compl_interior
    (isDensityPoint_iff_mem_essentialExterior.1 (hPd x hx))
  rwa [interior_compl, compl_compl, hP.isClosed.closure_eq] at h

end TauCeti
