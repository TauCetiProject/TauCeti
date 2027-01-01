/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Basic
import TauCeti.MeasureTheory.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact

/-!
# Real-valued Haar measures from Haar measures

A left-invariant measure `m` on a topological group `G` that is finite on compact sets restricts to
an `ℝ`-valued Haar measure on the compact open subsets of `G`, `K ↦ m.real K`
(`TauCeti.HaarMeasureWithValues.ofMeasure`). By uniqueness of ring-valued Haar measures, when `m`
is a Haar measure and `U₀` is a compact open subgroup, the `ℝ`-valued Haar measure normalised on
`U₀` is `K ↦ m(K) / m(U₀)` (`TauCeti.HaarMeasureWithValues.normalized_real_apply`). So the volumes
of compact open sets defined over an arbitrary coefficient ring agree over `ℝ` with the ones given
by Mathlib's Haar measure, for instance `MeasureTheory.Measure.haar`.

Compact open sets with the same volume for `m` have the same volume for every Haar measure with
values in any additive commutative monoid (`TauCeti.HaarMeasureWithValues.apply_eq_of_measure_eq`).
-/

public section

open MeasureTheory TopologicalSpace
open scoped Pointwise

namespace TauCeti.HaarMeasureWithValues

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G]

/-- The `ℝ`-valued Haar measure `K ↦ m.real K` on the compact open subsets of `G` defined by a
left-invariant measure `m` that is finite on compact sets. -/
noncomputable def ofMeasure (m : Measure G) [m.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts m] :
    HaarMeasureWithValues ℝ G where
  toFun K := m.real K
  map_bot' := by simp [Measure.real]
  map_sup' K L h := measureReal_union₀ L.isOpen.measurableSet.nullMeasurableSet h.aedisjoint
    K.isCompact.measure_lt_top.ne L.isCompact.measure_lt_top.ne
  map_smul' g K := by simp [Measure.real, measure_smul m g (K : Set G)]

@[simp]
theorem ofMeasure_apply (m : Measure G) [m.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts m]
    (K : CompactOpens G) : ofMeasure m K = m.real K :=
  (rfl)

/-- **Comparison with Mathlib's Haar measures.** For a Haar measure `m` on `G` and a compact open
subgroup `U₀`, the `ℝ`-valued Haar measure normalised on `U₀` gives a compact open set `K` the
volume `m(K) / m(U₀)`. -/
theorem normalized_real_apply {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (h : HasUnitProOrder ℝ U₀) (m : Measure G) [m.IsHaarMeasure] (K : CompactOpens G) :
    normalized ℝ U₀ hU₀ h K = m.real K / m.real (U₀ : Set G) := by
  rw [eq_div_iff (U₀.measureReal_ne_zero hU₀ m)]
  simpa using ((ofMeasure m).apply_eq_normalized_mul hU₀ h K).symm

/-- If two compact open sets have the same volume for a Haar measure `m` on `G`, then they have the
same volume for every Haar measure with values in an additive commutative monoid. -/
theorem apply_eq_of_measure_eq {A : Type*} [AddCommMonoid A] (m : Measure G) [m.IsHaarMeasure]
    (μ : HaarMeasureWithValues A G) {K L : CompactOpens G} (h : m K = m L) : μ K = μ L := by
  rcases (K : Set G).eq_empty_or_nonempty with hK | ⟨k, hk⟩
  · have hL : (L : Set G) = ∅ := (L.isOpen.measure_eq_zero_iff m).1 (by rw [← h, hK, measure_empty])
    rw [CompactOpens.ext (hK.trans hL.symm)]
  -- both sets are unions of left cosets of one compact open subgroup `W`, equally many
  obtain ⟨H, hH, -⟩ := (k⁻¹ • K).isCompact.exists_openSubgroup_subset (k⁻¹ • K).isOpen
    (by simpa [Set.mem_smul_set_iff_inv_smul_mem] using hk)
  obtain ⟨W₁, hWH, hW₁⟩ := K.exists_openSubgroup_le_forall_mul_mem H
  obtain ⟨W, hW, hLW⟩ := L.exists_openSubgroup_le_forall_mul_mem W₁
  have hKW : ∀ k ∈ K, ∀ w ∈ W, k * w ∈ K := fun k hk w hw ↦ hW₁ k hk w (hW hw)
  have hWc := hH.of_isClosed_subset W.isClosed (hW.trans hWH)
  have hcard : ofMeasure m K = ofMeasure m L := by simp [Measure.real, h]
  rw [apply_eq_ncard_smul _ K W hWc hKW, apply_eq_ncard_smul _ L W hWc hLW, ofMeasure_apply,
    OpenSubgroup.coe_toCompactOpens, nsmul_eq_mul, nsmul_eq_mul,
    mul_left_inj' (W.measureReal_ne_zero hWc m), Nat.cast_inj] at hcard
  rw [apply_eq_ncard_smul _ K W hWc hKW, apply_eq_ncard_smul _ L W hWc hLW, hcard]

end TauCeti.HaarMeasureWithValues
