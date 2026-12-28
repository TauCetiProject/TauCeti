/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.InnerProductSpace.Operator.VectorFunctional
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.State.Norming
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Vector states of `B(H)`

The vector states `T ↦ ⟪ξ, T ξ⟫` of unit vectors `ξ` norm the self-adjoint operators on a Hilbert
space `H`, by the Rayleigh quotient formula for the norm. So by
`TauCeti.closedConvexHull_eq_stateSpace_iff` their weak-* closed convex hull is the state space of
`B(H)`. The same holds for the vector states of any faithful unital representation of a unital
C⋆-algebra.

## Main declarations

* `TauCeti.vectorStates H`: the vector states of `B(H)`.
* `TauCeti.norm_eq_iSup_vectorStates`: the vector states norm the self-adjoint operators.
* `TauCeti.closedConvexHull_image_pullbackFunctional_vectorStates`: the vector states of a faithful
  representation of `A` have weak-* closed convex hull the state space of `A`; the case of `B(H)`
  is `TauCeti.closedConvexHull_vectorStates`.

## References

* N. P. Brown, *Invariant means and finite representation theory of C⋆-algebras*,
  Mem. Amer. Math. Soc. 184 (2006), no. 865, Lemma 2.8.
-/

public section

noncomputable section

open Set WeakDual InnerProductSpace
open scoped ComplexOrder InnerProductSpace

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (H) in
/-- The **vector states** of `B(H)`: the functionals `T ↦ ⟪ξ, T ξ⟫` for unit vectors `ξ`. -/
def vectorStates : Set (WeakDual ℂ (H →L[ℂ] H)) :=
  (fun ξ ↦ StrongDual.toWeakDual (vectorFunctional ξ ξ)) '' Metric.sphere (0 : H) 1

/-- A functional is a vector state exactly when it is `T ↦ ⟪ξ, T ξ⟫` for some unit vector `ξ`. -/
theorem mem_vectorStates_iff {φ : WeakDual ℂ (H →L[ℂ] H)} :
    φ ∈ vectorStates H ↔ ∃ ξ : H, ‖ξ‖ = 1 ∧ ∀ T : H →L[ℂ] H, φ T = ⟪ξ, T ξ⟫_ℂ := by
  refine ⟨?_, fun ⟨ξ, hξ, h⟩ ↦ ⟨ξ, by simpa using hξ, DFunLike.ext _ _ fun T ↦ by simp [h]⟩⟩
  rintro ⟨ξ, hξ, rfl⟩
  exact ⟨ξ, by simpa using hξ, fun T ↦ by simp⟩

/-- The functional `T ↦ ⟪ξ, T ξ⟫` of a unit vector `ξ` is a vector state. -/
theorem toWeakDual_vectorFunctional_mem_vectorStates {ξ : H} (hξ : ‖ξ‖ = 1) :
    StrongDual.toWeakDual (vectorFunctional ξ ξ) ∈ vectorStates H :=
  mem_image_of_mem _ (by simpa using hξ)

variable [CompleteSpace H]

/-- Vector states are states. -/
theorem vectorStates_subset_stateSpace : vectorStates H ⊆ stateSpace (H →L[ℂ] H) := by
  intro φ hφ
  obtain ⟨ξ, hξ, h⟩ := mem_vectorStates_iff.1 hφ
  refine mem_stateSpace_iff_map_one.2 ⟨fun T hT ↦ ?_, by simp [h, hξ]⟩
  rw [h]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.1 hT).inner_nonneg_right ξ

/-- **The vector states norm the self-adjoint operators**: `‖T‖ = ⨆ σ, ‖σ T‖` over the vector
states `σ`, for `T` self-adjoint. -/
theorem norm_eq_iSup_vectorStates {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ‖T‖ = ⨆ σ : vectorStates H, ‖(σ : WeakDual ℂ (H →L[ℂ] H)) T‖ := by
  have hle (σ : vectorStates H) : ‖(σ : WeakDual ℂ (H →L[ℂ] H)) T‖ ≤ ‖T‖ :=
    norm_apply_le_of_mem_stateSpace (vectorStates_subset_stateSpace σ.property) T
  refine le_antisymm (T.norm_le_of_forall_norm_eq_one_abs_re_inner_map_self_le hT.isSymmetric
    (Real.iSup_nonneg fun _ ↦ norm_nonneg _) fun x hx ↦ ?_) (Real.iSup_le hle (norm_nonneg T))
  refine le_ciSup_of_le ⟨‖T‖, forall_mem_range.2 hle⟩
    ⟨_, toWeakDual_vectorFunctional_mem_vectorStates hx⟩ ?_
  rw [StrongDual.coe_toWeakDual, vectorFunctional_apply, ← inner_re_symm]
  exact RCLike.abs_re_le_norm _

/-- **Vector states of a faithful representation.** For an injective unital star homomorphism
`π : A → B(H)`, the weak-* closed convex hull of the states `a ↦ ⟪ξ, π a ξ⟫`, with `ξ` a unit
vector, is the whole state space of `A`. -/
theorem closedConvexHull_image_pullbackFunctional_vectorStates {A F : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [FunLike F A (H →L[ℂ] H)] [AlgHomClass F ℂ A (H →L[ℂ] H)]
    [StarHomClass F A (H →L[ℂ] H)] (π : F) (hπ : Function.Injective π) :
    closedConvexHull ℝ (pullbackFunctional A π '' vectorStates H) = stateSpace A := by
  refine (closedConvexHull_eq_stateSpace_iff <| image_subset_iff.2 fun σ hσ ↦
    mapsTo_pullbackFunctional_stateSpace π (vectorStates_subset_stateSpace hσ)).2 fun a ha ↦ ?_
  rw [← NonUnitalStarAlgHom.norm_map π hπ a, norm_eq_iSup_vectorStates (ha.map π),
    ← (imageFactorization_surjective (f := pullbackFunctional A π)).iSup_comp]
  simp [imageFactorization]

variable (H) in
/-- **The vector states generate the state space of `B(H)`**: their weak-* closed convex hull is
the whole state space. -/
theorem closedConvexHull_vectorStates :
    closedConvexHull ℝ (vectorStates H) = stateSpace (H →L[ℂ] H) :=
  (closedConvexHull_eq_stateSpace_iff vectorStates_subset_stateSpace).2 fun _ ↦
    norm_eq_iSup_vectorStates

end TauCeti
