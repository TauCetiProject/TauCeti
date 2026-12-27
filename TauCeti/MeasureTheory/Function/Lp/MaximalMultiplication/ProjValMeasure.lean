/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Multiplication
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralSubspace

/-!
# The spectral types of a multiplication operator

Let `μ` be a measure on `α` and `F` a complex Hilbert space. For a real measurable function `h` on
`α`, the spectral measure of the maximal operator of multiplication by `h` on `L²(μ; F)` is the
image under `h` of the projection-valued measure `TauCeti.ProjValMeasure.indicatorMultiplication`
of multiplication by indicators (`MeasureTheory.Lp.spectralPVM_maximalMultiplication`), so its
diagonal measure at `u` is the image under `h` of `‖u‖² μ`.

So the spectral types of the operator are determined by the image measure `μ.map h`. If it is
absolutely continuous with respect to `ν`, then every vector is of absolutely continuous type
relative to `ν`; if it is singular to `ν` without point masses, then every vector is of singular
continuous type. The measure `μ` need not be `σ`-finite.

## Main results

* `MeasureTheory.Lp.spectralPVM_maximalMultiplication_diag_absolutelyContinuous`: the diagonal
  measures of multiplication by `h` are absolutely continuous with respect to `μ.map h`.
* `MeasureTheory.Lp.acSubspace_spectralPVM_maximalMultiplication_eq_top`,
  `MeasureTheory.Lp.scSubspace_spectralPVM_maximalMultiplication_eq_top`: multiplication operators
  of absolutely continuous and of singular continuous type.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, (2.72), (3.7) and Section 3.3.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Set TauCeti
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F]

variable {h : α → ℝ} (hh : Measurable h)
variable (hA : IsSelfAdjoint (maximalMultiplication (E := F) 2 μ fun x ↦ (h x : ℂ)))

include hh in
/-- The diagonal measures of multiplication by `h` are absolutely continuous with respect to the
image of `μ` under `h`. -/
theorem spectralPVM_maximalMultiplication_diag_absolutelyContinuous (u : Lp F 2 μ) :
    ((maximalMultiplication (E := F) 2 μ fun x ↦ (h x : ℂ)).spectralPVM hA).diag u ≪ μ.map h := by
  rw [spectralPVM_maximalMultiplication_diag hh]
  exact (withDensity_absolutelyContinuous _ _).map hh

variable {ν : Measure ℝ}

include hh in
/-- If the image of `μ` under `h` is absolutely continuous with respect to `ν`, then every vector is
of absolutely continuous type for multiplication by `h`. -/
theorem acSubspace_spectralPVM_maximalMultiplication_eq_top (hν : μ.map h ≪ ν) :
    ((maximalMultiplication (E := F) 2 μ fun x ↦ (h x : ℂ)).spectralPVM hA).acSubspace ν = ⊤ :=
  Submodule.eq_top_iff'.2 fun u ↦ ProjValMeasure.mem_acSubspace_iff.2
    ((spectralPVM_maximalMultiplication_diag_absolutelyContinuous hh hA u).trans hν)

include hh in
/-- If the image of `μ` under `h` is singular to `ν` and has no point masses, then every vector is
of singular continuous type for multiplication by `h`. -/
theorem scSubspace_spectralPVM_maximalMultiplication_eq_top (hν : μ.map h ⟂ₘ ν)
    [NullSingletonClass (μ.map h)] :
    ((maximalMultiplication (E := F) 2 μ fun x ↦ (h x : ℂ)).spectralPVM hA).scSubspace ν = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun u ↦ ProjValMeasure.mem_scSubspace_iff.2 ?_
  have hac := spectralPVM_maximalMultiplication_diag_absolutelyContinuous hh hA u
  exact ⟨hν.mono_ac hac .rfl, ⟨fun t ↦ hac (measure_singleton t)⟩⟩

end MeasureTheory.Lp
