/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
import TauCeti.MeasureTheory.Measure.Ball.Semicontinuity
import TauCeti.MeasureTheory.Measure.Regular

/-!
# The Lusin–Menchoff theorem

Let `X ⊆ E` be sets of real numbers with `X` closed, such that every point of `X` is a density
point of `E`. The Lusin–Menchoff theorem gives a perfect set `P` with `X ⊆ P ⊆ E` such that every
point of `X` is still a density point of `P`. It is the main tool for constructing approximately
continuous functions with prescribed zero sets.

The theorem is proved for a locally finite measure without point masses that charges every nonempty
open set of a σ-compact pseudometric space, such as Lebesgue measure on `ℝ`. Densities are taken
with outer measure, and `E` need not be measurable.

## Main results

* `TauCeti.exists_perfect_isDensityPoint`: the Lusin–Menchoff theorem.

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

variable {α : Type*} [PseudoMetricSpace α] [SigmaCompactSpace α] [MeasurableSpace α]
  {μ : Measure α} {E X : Set α}

/-- The complement of a closed set `X` is exhausted by the sets `C n ∩ W n`, where `C n` has finite
measure and `W n` is open, such that for `x ∈ X` and small `r > 0`, if the ball `closedBall x r`
meets `W n`, then `e n ≤ r * μ (closedBall x r)`, with `e n > 0` depending only on `n`. -/
private theorem exists_isOpen_exhaustion (μ : Measure α) [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hX : IsClosed X) :
    ∃ (C W : ℕ → Set α) (e : ℕ → ℝ≥0∞), (∀ n, μ (C n) ≠ ∞ ∧ IsOpen (W n) ∧ e n ≠ 0) ∧
      Xᶜ ⊆ ⋃ n, C n ∩ W n ∧
      ∀ x ∈ X, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n, (W n ∩ closedBall x r).Nonempty →
        e n ≤ ENNReal.ofReal r * μ (closedBall x r) := by
  let K (n : ℕ) : Set α := closure (compactCovering α n)
  have hK (n : ℕ) : IsCompact (K n) := (isCompact_compactCovering α n).closure
  have hKmono : Monotone K := fun _ _ h ↦ closure_mono (compactCovering_subset α h)
  have hKmem (y : α) : ∃ n, y ∈ K n :=
    (exists_mem_compactCovering y).imp fun _ h ↦ subset_closure h
  obtain ⟨a, ha, ha₀, hlim⟩ := exists_seq_strictAnti_tendsto' (one_pos : (0 : ℝ≥0∞) < 1)
  -- positive lower bounds for the measures of the balls of radius `a (n + 1)` centred in `K n`
  choose m hm hmK using fun n ↦
    (hK n).exists_pos_forall_le_measure_eball μ (ha₀ (n + 1)).1.ne'
  refine ⟨K, fun n ↦ {y | a (n + 1) < infEDist y X}, fun n ↦ a (n + 1) * m n,
    fun n ↦ ⟨(hK n).measure_ne_top, isOpen_lt continuous_const continuous_infEDist,
      mul_ne_zero (ha₀ (n + 1)).1.ne' (hm n).ne'⟩, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have hpos : 0 < infEDist y X :=
      infEDist_pos_iff_notMem_closure.2 (by rwa [hX.closure_eq])
    obtain ⟨k, hk⟩ := hKmem y
    obtain ⟨n, hn, hkn⟩ := ((hlim.eventually_lt_const hpos).and (eventually_ge_atTop k)).exists
    exact mem_iUnion.2 ⟨n, hKmono hkn hk, (ha n.lt_succ_self).trans hn⟩
  obtain ⟨j, hj⟩ := hKmem x
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal r < a (j + 1) :=
    ((ENNReal.continuous_ofReal.tendsto' 0 0 ENNReal.ofReal_zero).mono_left
      nhdsWithin_le_nhds).eventually_lt_const (ha₀ (j + 1)).1
  filter_upwards [hsmall, self_mem_nhdsWithin] with r hr hr₀ n ⟨y, hyW, hyx⟩
  rw [← closedEBall_ofReal (mem_Ioi.1 hr₀).le] at hyx ⊢
  -- `closedBall x r` only meets `W n` if `r` is larger than `a (n + 1)`, so `n` is large
  have har : a (n + 1) < ENNReal.ofReal r :=
    (mem_ofPred_eq.mp hyW).trans_le ((infEDist_le_edist_of_mem hx).trans hyx)
  have hjn : j ≤ n := Nat.le_of_succ_le_succ (ha.lt_iff_gt.1 (har.trans hr)).le
  gcongr
  exact (hmK n x (hKmono hjn hj)).trans
    (measure_mono (eball_subset_closedEBall.trans (closedEBall_subset_closedEBall har.le)))

/-- **The Lusin–Menchoff theorem.** If every point of a closed set `X ⊆ E` is a density point of
`E`, then there is a perfect set `P` with `X ⊆ P ⊆ E` such that every point of `X` is a density
point of `P`. The set `E` need not be measurable. -/
theorem exists_perfect_isDensityPoint [BorelSpace α] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] [NullSingletonClass μ] (hX : IsClosed X) (hXE : X ⊆ E)
    (hd : ∀ x ∈ X, IsDensityPoint E x μ) :
    ∃ P, Perfect P ∧ X ⊆ P ∧ P ⊆ E ∧ ∀ x ∈ X, IsDensityPoint P x μ := by
  obtain ⟨C, W, e, hCW, hcover, hr⟩ := exists_isOpen_exhaustion μ hX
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
