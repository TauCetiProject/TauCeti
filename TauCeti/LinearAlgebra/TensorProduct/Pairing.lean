/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Coevaluation
public import TauCeti.LinearAlgebra.Dual.Lattice

/-!
# Evaluation and coevaluation on integral lattices

The evaluation pairing of a submodule with its integral dual takes integral values.
For a free full lattice the coevaluation tensor is integral as well. Thus both maps
of the duality of vector spaces respect the corresponding tensor lattices.
-/

public section

open Module TensorProduct

namespace Submodule

variable {R K V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Evaluation takes the tensor image of the integral dual and the original submodule into
the image of the coefficient ring. -/
theorem contractLeft_mem_one [CommRing K] [Algebra R K] [Module K V] [IsScalarTower R K V]
    (L : Submodule R V) {z : Dual K V ⊗[K] V}
    (hz : z ∈ map₂ ((TensorProduct.mk K (Dual K V) V).restrictScalars₁₂ R R)
      (L.dualLattice K) L) : contractLeft K V z ∈ (1 : Submodule R K) := by
  refine mem_comap.mp ((map₂_le (r := (1 : Submodule R K).comap
    ((contractLeft K V).restrictScalars R))).mpr (fun φ hφ x hx ↦ ?_) hz)
  simpa using (mem_dualLattice L φ).mp hφ x hx

/-- The canonical coevaluation tensor belongs to the tensor image of any free full lattice
and its integral dual. -/
theorem coevaluation_one_mem_map₂_dualLattice [Field K] [Algebra R K] [Module K V]
    [IsScalarTower R K V] [FiniteDimensional K V] (L : Submodule R V) [L.IsFullLattice K]
    [Module.Free R L] :
    coevaluation K V 1 ∈ map₂ ((TensorProduct.mk K V (Dual K V)).restrictScalars₁₂ R R)
      L (L.dualLattice K) := by
  classical
  have := IsLattice.finite K L
  let b := Module.Free.chooseBasis R L
  rw [TauCeti.coevaluation_apply_one_eq_coevaluationTensor,
    (b.extendOfIsFullLattice K).coevaluationTensor_eq_sum]
  refine sum_mem fun i _ ↦ apply_mem_map₂ _ ?_ ?_
  · rw [Basis.extendOfIsFullLattice_apply]
    exact (b i).property
  · rw [b.dualLattice_eq_span_range_dualBasis, Basis.coe_dualBasis]
    exact subset_span (Set.mem_range_self i)

end Submodule
