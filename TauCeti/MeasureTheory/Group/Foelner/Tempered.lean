/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Tempered Følner sequences

This definition adapts Mathlib's `IsFoelner` in
`Mathlib.MeasureTheory.Group.FoelnerFilter`. It adds compact windows,
compact thickenings and the tempering bound.

The tempering bound compares the union of all earlier inverse products with the
current window. The Følner condition tests left thickenings by compact sets that
contain the identity. We use actual compact windows, since thickening can change
the measure of a set when the set changes on a null set.

See E. Lindenstrauss, *Pointwise theorems for amenable groups*, Definition 1.1.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Pointwise Topology symmDiff

open MeasureTheory

namespace TauCeti.MeasureTheory

variable {H : Type*} [TopologicalSpace H] [MeasurableSpace H] [Inv H]

/-- Compact Følner windows with tempering constant `C`. For a locally compact group
one takes `m` to be a left Haar measure. The stability results need no invariance. -/
structure IsTemperedFoelner [Mul H] [One H] (m : Measure H) (F : ℕ → Set H)
    (C : ℝ≥0∞) : Prop where
  isCompact : ∀ j, IsCompact (F j)
  measurableSet : ∀ j, MeasurableSet (F j)
  measure_pos : ∀ j, 0 < m (F j)
  measure_lt_top : ∀ j, m (F j) < ∞
  const_ne_top : C ≠ ∞
  measure_biUnion_inv_mul_le : ∀ j, m (⋃ k < j, (F k)⁻¹ * F j) ≤ C * m (F j)
  tendsto_measure_mul_symmDiff : ∀ K : Set H, IsCompact K → 1 ∈ K →
    Tendsto (fun j ↦ m ((K * F j) ∆ F j) / m (F j)) atTop (𝓝 0)

namespace IsTemperedFoelner

section

variable [Mul H] [One H] {m : Measure H} {F : ℕ → Set H} {C c : ℝ≥0∞}

/-- A subsequence has the same tempering constant. -/
theorem comp_strictMono (h : IsTemperedFoelner m F C) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsTemperedFoelner m (F ∘ φ) C where
  isCompact j := h.isCompact (φ j)
  measurableSet j := h.measurableSet (φ j)
  measure_pos j := h.measure_pos (φ j)
  measure_lt_top j := h.measure_lt_top (φ j)
  const_ne_top := h.const_ne_top
  measure_biUnion_inv_mul_le j := by
    refine (measure_mono ?_).trans (h.measure_biUnion_inv_mul_le (φ j))
    refine iUnion₂_subset fun k hk ↦ ?_
    exact subset_iUnion_of_subset (φ k) (subset_iUnion_of_subset (hφ hk) Subset.rfl)
  tendsto_measure_mul_symmDiff K hK h1 :=
    (h.tendsto_measure_mul_symmDiff K hK h1).comp hφ.tendsto_atTop

/-- Removing any finite initial segment preserves the tempering constant. -/
theorem tail (h : IsTemperedFoelner m F C) (n : ℕ) :
    IsTemperedFoelner m (fun j ↦ F (j + n)) C :=
  h.comp_strictMono (φ := fun j ↦ j + n) (fun _ _ hlt ↦ Nat.add_lt_add_right hlt n)

/-- A positive finite change of scale preserves the bound and the Følner ratios. -/
theorem smul_measure (h : IsTemperedFoelner m F C) (hc : c ≠ 0) (ht : c ≠ ∞) :
    IsTemperedFoelner (c • m) F C where
  isCompact := h.isCompact
  measurableSet := h.measurableSet
  measure_pos j := by
    rw [smul_apply, smul_eq_mul]
    exact pos_iff_ne_zero.mpr (mul_ne_zero hc (h.measure_pos j).ne')
  measure_lt_top j := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ht.lt_top (h.measure_lt_top j)
  const_ne_top := h.const_ne_top
  measure_biUnion_inv_mul_le j := by
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm C]
    exact mul_le_mul_right (h.measure_biUnion_inv_mul_le j) c
  tendsto_measure_mul_symmDiff K hK h1 := by
    simp only [smul_apply, smul_eq_mul, ENNReal.mul_div_mul_left _ _ hc ht]
    exact h.tendsto_measure_mul_symmDiff K hK h1

/-- The choice of normalization of Haar measure does not affect this property. -/
theorem smul_measure_iff (hc : c ≠ 0) (ht : c ≠ ∞) :
    IsTemperedFoelner (c • m) F C ↔ IsTemperedFoelner m F C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul_measure hc ht⟩
  simpa only [smul_smul, ENNReal.inv_mul_cancel hc ht, one_smul] using
    h.smul_measure (ENNReal.inv_ne_zero.mpr ht) (ENNReal.inv_ne_top.mpr hc)

end

/-- The whole space works on every compact group with a nonzero finite measure.
This is the analogue of Mathlib's `IsFoelner.univ_of_isFiniteMeasure`.
In particular this applies to the counting measure of a finite group. -/
theorem univ_of_isFiniteMeasure [Monoid H] [CompactSpace H] (m : Measure H) [NeZero m]
    [IsFiniteMeasure m] :
    IsTemperedFoelner m (fun _ ↦ Set.univ) 1 where
  isCompact _ := isCompact_univ
  measurableSet _ := MeasurableSet.univ
  measure_pos _ := pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr (NeZero.ne m))
  measure_lt_top _ := MeasureTheory.measure_lt_top _ _
  const_ne_top := ENNReal.one_ne_top
  measure_biUnion_inv_mul_le _ := by rw [one_mul]; exact measure_mono (subset_univ _)
  tendsto_measure_mul_symmDiff K _ h1 := by
    simp only [mul_univ_of_one_mem h1, symmDiff_self, bot_eq_empty, measure_empty, ENNReal.zero_div]
    exact tendsto_const_nhds

end IsTemperedFoelner

/-- If the relative volume of the symmetric difference tends to zero, thickening
some window by `K` increases its volume by a factor of at most `c` for any `c > 1`. -/
theorem exists_measure_mul_le_of_tendsto {H : Type*} [MeasurableSpace H] [Mul H]
    {m : Measure H} {F : ℕ → Set H} {K : Set H}
    (h : Tendsto (fun j ↦ m ((K * F j) ∆ F j) / m (F j)) atTop (𝓝 0))
    (c : ℝ≥0∞) (hc : 1 < c) :
    ∃ j, m (K * F j) ≤ c * m (F j) := by
  let δ := min (c - 1) 1
  have hd : 0 < δ := lt_min (tsub_pos_of_lt hc) zero_lt_one
  have hfin : δ ≠ ∞ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  obtain ⟨j, hj⟩ := (h.eventually_lt_const hd).exists
  have hle := (ENNReal.div_le_iff_le_mul (Or.inr hfin) (Or.inr hd.ne')).mp hj.le
  have hsub : K * F j ⊆ F j ∪ ((K * F j) ∆ F j) := by
    intro x hx
    by_cases hx' : x ∈ F j
    · exact Or.inl hx'
    · exact Or.inr (Or.inl ⟨hx, hx'⟩)
  refine ⟨j, ?_⟩
  calc
    _ ≤ m (F j) + m ((K * F j) ∆ F j) := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ m (F j) + (c - 1) * m (F j) :=
      add_le_add_right (hle.trans (mul_le_mul_left (min_le_left _ _) _)) _
    _ = c * m (F j) := by
      simpa only [add_tsub_cancel_of_le hc.le, one_mul] using
        (add_mul (1 : ℝ≥0∞) (c - 1) (m (F j))).symm

namespace IsTemperedFoelner

/-- For each `c > 1`, thickening by a compact set that contains the identity
increases the measure of some window by a factor of at most `c`. -/
theorem exists_measure_mul_le [Monoid H] {m : Measure H} {F : ℕ → Set H} {C : ℝ≥0∞}
    (h : IsTemperedFoelner m F C)
    {K : Set H} (hk : IsCompact K) (h1 : 1 ∈ K) (c : ℝ≥0∞) (hc : 1 < c) :
    ∃ j, m (K * F j) ≤ c * m (F j) :=
  exists_measure_mul_le_of_tendsto
    (h.tendsto_measure_mul_symmDiff K hk h1) c hc

end IsTemperedFoelner

end TauCeti.MeasureTheory
