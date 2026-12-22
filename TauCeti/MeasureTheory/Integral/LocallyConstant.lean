/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import TauCeti.Topology.LocallyConstant.CompactSupport.Filtration
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.Spectral.Prespectral

/-!
# Integrals of locally constant functions with compact support

On a locally compact, zero-dimensional Hausdorff space, every nonempty open set `U` contains a
nonempty compact open set `K`. For a measure that is positive on nonempty open sets and finite on
compact sets, the indicator of `K` times a nonzero vector `v` is a locally constant function with
compact support, vanishing off `U`, whose integral `μ(K) • v` is nonzero.

## Main results

* `LocallyConstant.exists_mem_compactlySupportedIn_integral_ne_zero`: some function in
  `C_c^∞(X, E)_U` has nonzero integral, for `U` open and nonempty.
-/

public section

open MeasureTheory TopologicalSpace

namespace LocallyConstant

variable {R X E : Type*} [Semiring R] [TopologicalSpace X] [LocallyCompactSpace X]
  [ZeroDimensionalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] [Module R E]

variable (R E) in
/-- On a locally compact, zero-dimensional Hausdorff space, a nonempty open set `U` supports a
locally constant function with compact support whose integral is nonzero, for a measure that is
positive on nonempty open sets and finite on compact sets. -/
theorem exists_mem_compactlySupportedIn_integral_ne_zero (μ : Measure X) [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ Ψ ∈ compactlySupportedIn R E U, ∫ x, Ψ x ∂μ ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  -- `U` contains a compact open neighbourhood `K` of `x₀`.
  have := PrespectralSpace.of_locallyCompactSpace_of_zeroDimensionalSpace (X := X)
  obtain ⟨_, ⟨K, rfl⟩, hx₀K, hKU⟩ :=
    CompactOpens.isTopologicalBasis_range_coe.mem_nhds_iff.1 (hU.mem_nhds hx₀)
  refine ⟨compactOpenIndicator K v, compactOpenIndicator_mem_compactlySupportedIn hKU v, ?_⟩
  -- The integral is `μ(K) • v`, and `μ(K)` is positive and finite.
  rw [coe_compactOpenIndicator, integral_indicator K.isOpen.measurableSet, setIntegral_const,
    smul_ne_zero_iff]
  exact ⟨(ENNReal.toReal_pos (K.isOpen.measure_pos μ ⟨x₀, hx₀K⟩).ne'
    K.isCompact.measure_ne_top).ne', hv⟩

end LocallyConstant
