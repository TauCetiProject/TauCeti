/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Topology.Instances.Matrix.LocallyConstant
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.LinearAlgebra.Matrix.Defs

/-!
# Integrals over compact open matrix slices

Pulling nonzero data back along a locally constant surjection on matrix entries and extending
by zero from a compact open slice gives strictly positive squared mass for measures that are
finite on compact sets and positive on nonempty open sets.
-/

public section

namespace TauCeti

open MeasureTheory Topology

/-- Pulling nonzero matrix data back entrywise and extending by zero from a compact open
slice gives strictly positive squared mass, in particular for additive Haar measure on local
matrices. -/
theorem integral_norm_sq_extend_matrix_map_pos
    {m n R K S : Type*} [Finite m] [Finite n] [TopologicalSpace R] [CompactSpace R]
    [TopologicalSpace K] [T2Space K] [MeasurableSpace (Matrix m n K)]
    [OpensMeasurableSpace (Matrix m n K)] (i : R → K) (hi : IsOpenEmbedding i)
    (q : R → S) (hq : IsLocallyConstant q) (hs : Function.Surjective q)
    {F : Matrix m n S → ℂ} (hF : F ≠ 0)
    (μ : Measure (Matrix m n K)) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ] :
    let Φ := Function.extend (fun x : Matrix m n R ↦ x.map i) (fun x ↦ F (x.map q)) 0
    0 < ∫ x, ‖Φ x‖ ^ 2 ∂μ := by
  intro Φ
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hF
  obtain ⟨x, hx⟩ := (Matrix.map_surjective hs :
    Function.Surjective (fun z : Matrix m n R ↦ z.map q)) y
  obtain ⟨hcont, hcompact⟩ := isLocallyConstant_hasCompactSupport_extend_matrix_map i hi q hq F
  have hC : Continuous (fun z ↦ ‖Φ z‖ ^ 2) := hcont.continuous.norm.pow 2
  have hK : HasCompactSupport (fun z ↦ ‖Φ z‖ ^ 2) := by
    apply hcompact.mono
    intro z hz hzero
    have hz' : Φ z = 0 := hzero
    exact hz (by simp [hz'])
  have hΦ : Φ (x.map i) = F y :=
    ((Matrix.map_injective hi.injective).extend_apply _ _ x).trans (congrArg F hx)
  exact integral_pos_of_integrable_nonneg_ne_zero hC (hC.integrable_of_hasCompactSupport hK)
    (fun _ ↦ sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr (hΦ ▸ hy)))

end TauCeti
