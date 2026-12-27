/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import TauCeti.MeasureTheory.Measure.Continuity

/-!
# Frequent visits to compact families of translates

Let a space `H` act continuously on `X`. Assume a weak maximal inequality for
the sets `F n` in `H`. Let `C` be compact with `μ (Set.univ • C) < ∞`.
Remove a set of arbitrarily small measure from `C`. For each remaining point,
the measure of visits outside `V • C` is at most `r * m (F n)`. This bounds
the fraction of time outside by `r` when `0 < m (F n) < ∞`. The compact set
`V` can depend on `r`. The exceptional set is independent of `r`.
For an outer regular measure, the remaining points can form a compact set
on which a specified almost everywhere property holds everywhere.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Basic Lemma 7.5,
  pp. 372–376. The visit bound gives the uniform estimate for comparing pairs of returns.
-/

public section

open Filter MeasureTheory Set
open scoped Pointwise ENNReal Topology symmDiff

namespace MeasureTheory

variable {H X ι : Type*} [MeasurableSpace H] [MeasurableSpace X] [SMul H X]
  {m : Measure H} {F : ι → Set H} {D : ℝ≥0∞} {μ : Measure X}

/-- The weak maximal inequality for nonnegative functions gives the same bound for
the measure of visits to a measurable set. -/
theorem measure_maximal_ineq_of_lintegral
    (hsmul : ∀ x : X, Measurable (fun u : H ↦ u • x))
    (h : ∀ {f : X → ℝ≥0∞}, Measurable f → ∀ r : ℝ≥0∞,
      r * μ {x | ∃ n, r * m (F n) < ∫⁻ u in F n, f (u • x) ∂m} ≤ D * ∫⁻ x, f x ∂μ)
    {A : Set X} (ha : MeasurableSet A) (r : ℝ≥0∞) :
    r * μ {x | ∃ n, r * m (F n) < m (F n ∩ (· • x) ⁻¹' A)} ≤ D * μ A := by
  have hb := h (measurable_const.indicator ha :
    Measurable (A.indicator (fun _ ↦ (1 : ℝ≥0∞)))) r
  have hi (n : ι) (x : X) :
      (∫⁻ u in F n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u • x) ∂m) =
        m (F n ∩ (· • x) ⁻¹' A) := by
    rw [lintegral_indicator_const_comp (hsmul x) ha, one_mul,
      Measure.restrict_apply (ha.preimage (hsmul x)), inter_comm]
  simpa only [hi, lintegral_indicator_const ha, one_mul] using hb

variable [TopologicalSpace H] [SigmaCompactSpace H]
  [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
  [ContinuousSMul H X] {C : Set X}

variable (hfin : μ ((Set.univ : Set H) • C) ≠ ∞) (hD : D ≠ ∞)
  (hmax : ∀ {A : Set X}, MeasurableSet A → ∀ r : ℝ≥0∞,
    r * μ {x | ∃ n, r * m (F n) < m (F n ∩ (· • x) ⁻¹' A)} ≤ D * μ A)

include hD hmax hfin

private theorem exists_compact_translates (hc : IsCompact C) {r δ : ℝ≥0∞}
    (hr : 0 < r) (hd : 0 < δ) :
    ∃ (V : Set H) (S : Set X), IsCompact V ∧ μ S < δ ∧ ∀ x ∈ C, x ∉ S → ∀ n,
      m (F n ∩ (· • x) ⁻¹' (V • C)ᶜ) ≤ r * m (F n) := by
  let K := compactCovering H
  let A : ℕ → Set X := fun i ↦ (⋃ j, K j • C) \ K i • C
  have hm (i) : MeasurableSet (K i • C) :=
    ((isCompact_compactCovering H i).smul_set hc).measurableSet
  have hmono : Monotone (fun i ↦ K i • C) := fun _ _ hij ↦
    smul_subset_smul (compactCovering_subset H hij) Subset.rfl
  have hμ : μ (⋃ i, K i • C) ≠ ∞ :=
    measure_ne_top_of_subset (iUnion_subset fun i ↦
      smul_subset_smul (subset_univ (K i)) Subset.rfl) hfin
  have ht : Tendsto (fun i ↦ μ (A i)) atTop (𝓝 0) := by
    simpa only [symmDiff_of_le (Set.subset_iUnion (fun i ↦ K i • C) _)] using
      TauCeti.tendsto_measure_symmDiff_iUnion_of_monotone hm hmono hμ
  have hs := ENNReal.Tendsto.const_mul ht (.inr hD)
  rw [mul_zero] at hs
  obtain ⟨i, hi⟩ := (hs.eventually_lt_const (ENNReal.mul_pos hr.ne' hd.ne')).exists
  have hb := hmax ((MeasurableSet.iUnion hm).diff (hm i)) r
  let S := {x | ∃ n, r * m (F n) < m (F n ∩ (· • x) ⁻¹' A i)}
  have hS : μ S < δ := by
    by_contra! hle
    exact (hb.trans_lt hi).not_ge (mul_le_mul_right hle r)
  refine ⟨K i, S, isCompact_compactCovering H i, hS, ?_⟩
  intro x hx hs n
  refine le_of_not_gt fun hh ↦ hs ⟨n, hh.trans_le (measure_mono ?_)⟩
  rintro u ⟨hu, hg⟩
  obtain ⟨j, hj⟩ := exists_mem_compactCovering u
  exact ⟨hu, mem_iUnion.mpr ⟨j, smul_mem_smul hj hx⟩, hg⟩

/-- Assume a weak maximal inequality with finite constant for the windows `F n`.
For each `ε > 0`, choose `Q ⊆ C` with `μ (C \ Q) < ε`, independently
of `r`. For each `r > 0`, choose a compact `V` so that visits outside `V • C`
have measure at most `r * m (F n)` for each point of `Q`. This bounds the fraction
of visits outside by `r` when `0 < m (F n) < ∞`. -/
theorem exists_uniform_visits_of_maximal_ineq (hc : IsCompact C) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Q ⊆ C, μ (C \ Q) < ε ∧ ∀ r : ℝ≥0∞, 0 < r →
      ∃ V : Set H, IsCompact V ∧ ∀ x ∈ Q, ∀ n,
        m (F n ∩ (· • x) ⁻¹' (V • C)ᶜ) ≤ r * m (F n) := by
  obtain ⟨δ, hd, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  choose V S hv hs he using fun i : ℕ ↦ exists_compact_translates hfin hD hmax hc
    (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top i)) (hd i)
  refine ⟨C \ ⋃ i, S i, sdiff_subset, ?_, fun r hr ↦ ?_⟩
  · rw [Set.sdiff_sdiff_right_self]
    exact (measure_mono inter_subset_right).trans_lt
      ((measure_iUnion_le _).trans_lt ((tsum_le_tsum (fun i ↦ (hs i).le)).trans_lt hsum))
  obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt hr.ne'
  refine ⟨V i, hv i, fun x hx n ↦ ?_⟩
  exact (he i x hx.1 (fun hx' ↦ hx.2 (mem_iUnion.mpr ⟨i, hx'⟩)) n).trans
    (mul_le_mul_left hi.le _)

/-- For an outer regular measure, choose a compact set of points that satisfy `p`
and have uniform visit bounds for every positive threshold. The set omits less
than `ε` of the measure of `C`. -/
theorem exists_isCompact_uniform_visits_of_maximal_ineq [μ.OuterRegular]
    (hc : IsCompact C) {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Q ⊆ C, IsCompact Q ∧ μ (C \ Q) < ε ∧ (∀ x ∈ Q, p x) ∧
      ∀ r : ℝ≥0∞, 0 < r → ∃ V : Set H, IsCompact V ∧ ∀ x ∈ Q, ∀ n,
        m (F n ∩ (· • x) ⁻¹' (V • C)ᶜ) ≤ r * m (F n) := by
  obtain ⟨A, -, hA, hv⟩ := exists_uniform_visits_of_maximal_ineq hfin hD hmax hc hε
  let T := {x ∈ A | p x}
  have heq : C \ T =ᵐ[μ] C \ A := Filter.eventuallyEqSet_iff.2
    (hp.mono fun x hx ↦ by simp [T, hx])
  have ht : μ (C \ T) < ε := by rwa [measure_congr heq]
  obtain ⟨W, hw, ho, hm⟩ := (C \ T).exists_isOpen_lt_of_lt ε ht
  have hs : C \ W ⊆ T := fun x hx ↦ Classical.byContradiction fun h ↦ hx.2 (hw ⟨hx.1, h⟩)
  refine ⟨C \ W, sdiff_subset, hc.diff ho, ?_, fun _ hx ↦ (hs hx).2, fun r hr ↦ ?_⟩
  · rw [sdiff_sdiff_right_self]
    exact (measure_mono inter_subset_right).trans_lt hm
  obtain ⟨V, hV, h⟩ := hv r hr
  exact ⟨V, hV, fun x hx ↦ h x (hs hx).1⟩

end MeasureTheory
