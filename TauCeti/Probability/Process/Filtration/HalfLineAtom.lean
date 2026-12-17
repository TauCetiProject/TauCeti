/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Collapse

/-!
# The half-line atom filtration

For a step `δ`, level `-k ≤ 0` of `TauCeti.halfLineAtomFiltration δ` treats the interval
`(0, k δ]` as a single atom and keeps all Borel sets of its complement, and the levels `n ≥ 0`
are Borel, so the filtration generates the Borel σ-algebra. For `δ > 0` the atoms grow to the
whole half-line `(0, ∞)` as `k → ∞`, so the tail σ-algebra only sees `(0, ∞)` as a whole and
every tail event has Lebesgue measure `0` or `∞` on the half-line.

## Main declarations

* `TauCeti.halfLineAtomFiltration`: the filtration of the real line collapsing `(0, -n δ]` at
  level `n`.
* `TauCeti.iSup_halfLineAtomFiltration`: it generates the Borel σ-algebra.
* `TauCeti.iInf_halfLineAtomFiltration`: for `δ > 0` its tail σ-algebra collapses `(0, ∞)`.
* `TauCeti.measure_eq_zero_or_top_of_measurableSet_iInf_halfLineAtomFiltration`: for `δ > 0`
  every tail event has Lebesgue measure `0` or `∞` on `(0, ∞)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

/-- The filtration of the real line, indexed by `ℤ`, whose level `n` collapses the interval
`(0, -n δ]` to an atom and keeps every Borel set of its complement. Levels `n ≥ 0` are the Borel
σ-algebra. For `δ > 0`, as `n → -∞` the atom grows to the whole half-line; for `δ = 0` every
atom is empty and every level is the Borel σ-algebra. -/
noncomputable def halfLineAtomFiltration (δ : ℝ≥0) :
    Filtration ℤ (inferInstance : MeasurableSpace ℝ) where
  seq n := MeasurableSpace.collapse (inferInstance : MeasurableSpace ℝ) (Ioc (0 : ℝ) (-n * δ))
  mono' _ _ hnm := MeasurableSpace.collapse_anti _ <| Ioc_subset_Ioc_right <| by gcongr
  le' _ := MeasurableSpace.collapse_le _ _

/-- Level `n` of the half-line atom filtration collapses `(0, -n δ]`. -/
theorem halfLineAtomFiltration_apply (δ : ℝ≥0) (n : ℤ) :
    halfLineAtomFiltration δ n =
      MeasurableSpace.collapse (inferInstance : MeasurableSpace ℝ) (Ioc (0 : ℝ) (-n * δ)) :=
  (rfl)

/-- Levels `n ≥ 0` of the half-line atom filtration are the Borel σ-algebra. -/
@[simp]
theorem halfLineAtomFiltration_of_nonneg (δ : ℝ≥0) {n : ℤ} (hn : 0 ≤ n) :
    halfLineAtomFiltration δ n = (inferInstance : MeasurableSpace ℝ) := by
  rw [halfLineAtomFiltration_apply, Ioc_eq_empty (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 (by exact_mod_cast hn)) δ.coe_nonneg)), MeasurableSpace.collapse_empty]

/-- The half-line atom filtration generates the Borel σ-algebra. -/
@[simp]
theorem iSup_halfLineAtomFiltration (δ : ℝ≥0) :
    ⨆ n, halfLineAtomFiltration δ n = (inferInstance : MeasurableSpace ℝ) :=
  le_antisymm (iSup_le (halfLineAtomFiltration δ).le)
    (le_iSup_of_le 0 (halfLineAtomFiltration_of_nonneg δ le_rfl).ge)

/-- For `δ > 0` the tail σ-algebra of the half-line atom filtration collapses the whole
half-line `(0, ∞)`: its sets are the Borel sets that contain `(0, ∞)` or are disjoint from it. -/
@[simp]
theorem iInf_halfLineAtomFiltration {δ : ℝ≥0} (hδ : 0 < δ) :
    ⨅ n, halfLineAtomFiltration δ n =
      MeasurableSpace.collapse (inferInstance : MeasurableSpace ℝ) (Ioi 0) := by
  simp_rw [halfLineAtomFiltration_apply]
  rw [MeasurableSpace.iInf_collapse fun i j => ⟨min i j, Ioc_subset_Ioc_right (by gcongr; simp),
    Ioc_subset_Ioc_right (by gcongr; simp)⟩]
  congr 1
  refine iUnion_Ioc_eq_Ioi_self_iff.2 fun x _ => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (x / δ)
  refine ⟨-k, ?_⟩
  rw [div_lt_iff₀ (by exact_mod_cast hδ)] at hk
  push_cast
  linarith

/-- **The half-line is purely infinite for the tail.** For `δ > 0`, every event of the tail
σ-algebra of the half-line atom filtration has Lebesgue measure `0` or `∞` on `(0, ∞)`. -/
theorem measure_eq_zero_or_top_of_measurableSet_iInf_halfLineAtomFiltration {δ : ℝ≥0}
    (hδ : 0 < δ) {A : Set ℝ} (hA : MeasurableSet[⨅ n, halfLineAtomFiltration δ n] A) :
    volume.restrict (Ioi 0) A = 0 ∨ volume.restrict (Ioi 0) A = ∞ := by
  rw [iInf_halfLineAtomFiltration hδ, MeasurableSpace.measurableSet_collapse_iff] at hA
  rw [Measure.restrict_apply' measurableSet_Ioi]
  rcases hA.2 with h | h
  · rw [inter_eq_right.2 h, Real.volume_Ioi]
    exact Or.inr rfl
  · rw [h.inter_eq, measure_empty]
    exact Or.inl rfl

/-- The half-line atom filtration is σ-finite for every measure that is finite on compact sets. -/
instance (δ : ℝ≥0) (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    SigmaFiniteFiltration μ (halfLineAtomFiltration δ) :=
  ⟨fun _ => sigmaFinite_trim_collapse measure_Ioc_lt_top.ne⟩

end TauCeti
