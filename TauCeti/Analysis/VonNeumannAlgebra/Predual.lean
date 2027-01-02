/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.Analysis.Normed.Module.Predual.ContinuousMap

/-!
# Preduals of W⋆-algebras

A C⋆-algebra is a `WStarAlgebra` exactly when it has a predual, as a closed subspace of its dual
(`WStarAlgebra.exists_isPredual`, `Submodule.IsPredual.wStarAlgebra`).
Hence, if `K` is compact Hausdorff and `C(K, ℂ)` is a W⋆-algebra, then `K` is extremally
disconnected (`WStarAlgebra.extremallyDisconnected`), and `C([0, 1], ℂ)` is not a W⋆-algebra
(`TauCeti.not_wStarAlgebra_continuousMap_unitInterval`).

## References

* S. Sakai, *C*-algebras and W*-algebras*, Springer, 1971.
-/

public section

/-- A W⋆-algebra has a predual, as a closed subspace of its dual. Mathlib's definition gives a
conjugate-linear identification with a dual space, which the star makes linear. -/
theorem WStarAlgebra.exists_isPredual (M : Type*) [CStarAlgebra M] [WStarAlgebra M] :
    ∃ P : Submodule ℂ (StrongDual ℂ M), P.IsPredual := by
  obtain ⟨X, _, _, _, ⟨e⟩⟩ := WStarAlgebra.exists_predual (M := M)
  exact ⟨_, (e.trans (starₗᵢ ℂ)).isPredual_topologicalClosure_range_functionalOfDual⟩

/-- A C⋆-algebra with a predual, as a closed subspace of its dual, is a W⋆-algebra. -/
theorem Submodule.IsPredual.wStarAlgebra {M : Type*} [CStarAlgebra M]
    {P : Submodule ℂ (StrongDual ℂ M)} (hP : P.IsPredual) : WStarAlgebra M :=
  ⟨⟨P, inferInstance, inferInstance, hP.isClosed.completeSpace_coe,
    ⟨hP.linearIsometryEquiv.symm.trans (starₗᵢ ℂ)⟩⟩⟩

/-- If `K` is compact Hausdorff and `C(K, ℂ)` is a W⋆-algebra, then `K` is extremally
disconnected. -/
theorem WStarAlgebra.extremallyDisconnected (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [WStarAlgebra C(K, ℂ)] : ExtremallyDisconnected K :=
  let ⟨_, hP⟩ := WStarAlgebra.exists_isPredual C(K, ℂ)
  hP.extremallyDisconnected

/-- The C⋆-algebra of continuous complex functions on `[0, 1]` is not a W⋆-algebra. -/
theorem TauCeti.not_wStarAlgebra_continuousMap_unitInterval :
    ¬ WStarAlgebra C(unitInterval, ℂ) := fun _ ↦
  not_exists_isPredual_continuousMap_unitInterval (WStarAlgebra.exists_isPredual _)
