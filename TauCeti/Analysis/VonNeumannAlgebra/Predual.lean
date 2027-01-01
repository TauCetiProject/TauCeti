/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.Analysis.Normed.Module.Predual.ContinuousMap
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Dual

/-!
# Preduals of W⋆-algebras

A `WStarAlgebra` has a predual, as a closed subspace of its dual (`WStarAlgebra.exists_isPredual`).
Hence, if `K` is compact Hausdorff and `C(K, ℂ)` is a W⋆-algebra, then `K` is extremally
disconnected (`WStarAlgebra.extremallyDisconnected`), and `C([0, 1], ℂ)` is not a W⋆-algebra
(`TauCeti.not_wStarAlgebra_continuousMap_unitInterval`).

The bounded operators on a complex Hilbert space form a W⋆-algebra, since they are the dual of the
trace class (`TauCeti.traceClassDualEquiv`).

## References

* M. Reed, B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised
  edition, Academic Press, 1980, §VI.6, for the dual of the trace class.
* S. Sakai, *C*-algebras and W*-algebras*, Springer, 1971.
-/

public section

/-- A W⋆-algebra has a predual, as a closed subspace of its dual. Mathlib's definition gives a
conjugate-linear identification with a dual space, which the star makes linear. -/
theorem WStarAlgebra.exists_isPredual (M : Type*) [CStarAlgebra M] [WStarAlgebra M] :
    ∃ P : Submodule ℂ (StrongDual ℂ M), P.IsPredual := by
  obtain ⟨X, _, _, _, ⟨e⟩⟩ := WStarAlgebra.exists_predual (M := M)
  exact ⟨_, (e.trans (starₗᵢ ℂ)).isPredual_topologicalClosure_range_functionalOfDual⟩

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

/-- The bounded operators on a complex Hilbert space form a W⋆-algebra. Their predual is the
trace class: a functional on it is `T ↦ Tr (X T)` for a unique bounded operator `X`, and `X⋆`
depends conjugate-linearly on the functional, as Mathlib's definition requires. -/
instance (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : WStarAlgebra (H →L[ℂ] H) :=
  ⟨_, inferInstance, inferInstance, inferInstance,
    ⟨(TauCeti.traceClassDualEquiv ℂ H H).symm.trans (starₗᵢ ℂ)⟩⟩
