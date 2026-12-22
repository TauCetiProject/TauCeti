/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
public import TauCeti.Topology.LocallyConstant.CompactSupport
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Topology
import TauCeti.Topology.Spectral.Prespectral

/-!
# A test function on the frames with nonzero Haar integral

Let `R` be a locally compact, zero-dimensional topological ring whose units form an open set, such
as a finite product of nonarchimedean local fields. If `#b ≤ #m`, the left invertible `m × b`
matrices over `R` form a nonempty open set, so the indicator of a compact open subset of it is a
locally constant function with compact support, supported on the frames, whose integral against an
additive Haar measure is nonzero.

## Main results

* `TauCeti.exists_support_mem_unimodularFrames_and_integral_ne_zero`: for `#b ≤ #m`, some function
  supported on the left invertible matrices has nonzero integral.
-/

public section

open Matrix MeasureTheory TopologicalSpace

namespace TauCeti

variable {R m b : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R] [ZeroDimensionalSpace R] [T2Space R]
  [Fintype m] [Fintype b] [DecidableEq b]

/-- If `#b ≤ #m` and the units of `R` form an open set, some locally constant function with compact
support on the `m × b` matrices over `R`, supported on the left invertible matrices, has nonzero
integral for an additive Haar measure. -/
theorem exists_support_mem_unimodularFrames_and_integral_ne_zero
    (hunits : IsOpen {u : R | IsUnit u}) (hbm : Fintype.card b ≤ Fintype.card m)
    [MeasurableSpace (m × b → R)] [BorelSpace (m × b → R)] (μ : Measure (m × b → R))
    [μ.IsAddHaarMeasure] :
    ∃ Ψ : LocallyConstant.compactlySupported ℂ (m × b → R) ℂ,
      (∀ y, Ψ.val y ≠ 0 → of (Function.curry y) ∈ unimodularFrames R m b) ∧
      ∫ y, Ψ.val y ∂μ ≠ 0 := by
  classical
  -- The frames form an open set, which therefore contains a nonempty compact open set.
  let U : Set (m × b → R) := {y | of (Function.curry y) ∈ unimodularFrames R m b}
  have hU : IsOpen U := (isOpen_unimodularFrames hunits).preimage
    (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j))
  obtain ⟨f⟩ : Nonempty (b ↪ m) := Function.Embedding.nonempty_of_card_le hbm
  let y₀ : m × b → R := fun p ↦ (1 : Matrix m m R).submatrix id f p.1 p.2
  have hy₀ : y₀ ∈ U := submatrix_one_mem_unimodularFrames f.injective
  have := PrespectralSpace.of_locallyCompactSpace_of_zeroDimensionalSpace (X := m × b → R)
  obtain ⟨_, ⟨K, rfl⟩, hyK, hKU⟩ :=
    CompactOpens.isTopologicalBasis_range_coe.mem_nhds_iff.1 (hU.mem_nhds hy₀)
  refine ⟨⟨LocallyConstant.compactOpenIndicator K 1,
    LocallyConstant.compactOpenIndicator_mem_compactlySupported K 1⟩, fun y hy ↦ ?_, ?_⟩
  · by_contra h
    exact hy (LocallyConstant.compactOpenIndicator_of_notMem (fun hyK ↦ h (hKU hyK)) 1)
  · -- The integral of the indicator of `K` is its measure, positive as `K` is open and nonempty.
    dsimp only
    rw [LocallyConstant.coe_compactOpenIndicator, integral_indicator K.isOpen.measurableSet]
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
      Complex.real_smul, mul_one, ne_eq, Complex.ofReal_eq_zero]
    exact (ENNReal.toReal_pos (K.isOpen.measure_pos μ ⟨y₀, hyK⟩).ne'
      K.isCompact.measure_ne_top).ne'

end TauCeti
