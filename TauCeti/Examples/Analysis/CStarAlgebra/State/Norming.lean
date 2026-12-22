/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.VectorState
public import TauCeti.Analysis.CStarAlgebra.State.VectorState
public import TauCeti.Examples.Analysis.CStarAlgebra.TracialState
import TauCeti.Analysis.CStarAlgebra.Matrix.EuclideanCLM
import TauCeti.Analysis.CStarAlgebra.State.Norming
import TauCeti.Analysis.Convex.Topology
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Examples of norming sets of states

* On `ℂ ⊕ ℂ`, realized as `Fin 2 → ℂ`, the two coordinate evaluations norm every element, and
  their closed convex hull, which is the segment joining them, is the state space. One coordinate
  evaluation alone does not norm: it vanishes at `(0, 1)`, and its closed convex hull is not the
  state space.
* On `M_n` the vector states norm the self-adjoint matrices and generate the state space. The
  normalized trace of `M_2` is the average of the vector states at the two standard basis vectors.
-/

public section

noncomputable section

open Set WeakDual
open scoped ComplexOrder Matrix

namespace TauCeti.NormingExample

open TracialStateExample

/-! ### The two-point algebra -/

/-- The evaluation of `Fin 2 → ℂ` at `i`, in the weak-* dual. -/
abbrev ev (i : Fin 2) : WeakDual ℂ (Fin 2 → ℂ) :=
  StrongDual.toWeakDual (evalState i : (Fin 2 → ℂ) →L[ℂ] ℂ)

theorem ev_mem_stateSpace (i : Fin 2) : ev i ∈ stateSpace (Fin 2 → ℂ) :=
  tracialStates_subset_stateSpace (toWeakDual_mem_tracialStates_iff.2 (isTracialState_evalState i))

/-- The two coordinate evaluations norm `ℂ ⊕ ℂ`: `‖a‖ = max ‖a 0‖ ‖a 1‖`. -/
theorem norm_eq_iSup_range_ev (a : Fin 2 → ℂ) :
    ‖a‖ = ⨆ σ : range ev, ‖(σ : WeakDual ℂ (Fin 2 → ℂ)) a‖ := by
  rw [← (rangeFactorization_surjective (f := ev)).iSup_comp]
  simp only [subtypeVal_rangeFactorization, StrongDual.coe_toWeakDual,
    PositiveContinuousLinearMap.coe_toContinuousLinearMap, evalState_apply]
  exact le_antisymm ((pi_norm_le_iff_of_nonempty _).2 fun i ↦
    le_ciSup (f := fun i ↦ ‖a i‖) (finite_range _).bddAbove i) (ciSup_le (norm_le_pi_norm a))

/-- The state space of `ℂ ⊕ ℂ` is the closed convex hull of the two evaluations. -/
theorem closedConvexHull_range_ev : closedConvexHull ℝ (range ev) = stateSpace (Fin 2 → ℂ) :=
  (closedConvexHull_eq_stateSpace_iff (range_subset_iff.2 ev_mem_stateSpace)).2 fun a _ ↦
    norm_eq_iSup_range_ev a

/-- The state space of `ℂ ⊕ ℂ` is the segment joining the two evaluations. -/
theorem stateSpace_eq_segment : stateSpace (Fin 2 → ℂ) = segment ℝ (ev 0) (ev 1) := by
  have h : range ev = {ev 0, ev 1} := by
    ext φ
    simp [eq_comm]
  rw [← closedConvexHull_range_ev, closedConvexHull_eq_closure_convexHull, h, convexHull_pair]
  exact (isCompact_segment ℝ (ev 0) (ev 1)).isClosed.closure_eq

/-- One coordinate evaluation does not norm: `(0, 1)` has norm `1` and value `0`. -/
theorem norm_ne_iSup_singleton_ev :
    ‖(![0, 1] : Fin 2 → ℂ)‖ ≠
      ⨆ σ : ({ev 0} : Set (WeakDual ℂ (Fin 2 → ℂ))), ‖(σ : WeakDual ℂ (Fin 2 → ℂ)) ![0, 1]‖ := by
  simp [Pi.norm_def, ev]

/-- The closed convex hull of one coordinate evaluation is not the state space. -/
theorem closedConvexHull_singleton_ev_ne :
    closedConvexHull ℝ {ev 0} ≠ stateSpace (Fin 2 → ℂ) := fun h ↦
  norm_ne_iSup_singleton_ev <|
    (closedConvexHull_eq_stateSpace_iff (singleton_subset_iff.2 (ev_mem_stateSpace 0))).1 h _ <| by
      rw [isSelfAdjoint_iff]
      ext i
      fin_cases i <;> simp

/-! ### Matrix algebras -/

variable {n : Type*} [Fintype n]

/-- The vector states of `M_n` are the vector states of its representation on
`EuclideanSpace ℂ n`. -/
theorem image_pullbackFunctional_vectorStates [DecidableEq n] :
    pullbackFunctional (CStarMatrix n n ℂ) CStarMatrix.toEuclideanCLM ''
        vectorStates (EuclideanSpace ℂ n) =
      CStarMatrix.vectorFunctional '' {ξ : n → ℂ | star ξ ⬝ᵥ ξ = 1} := by
  have key (ξ : EuclideanSpace ℂ n) :
      pullbackFunctional (CStarMatrix n n ℂ) CStarMatrix.toEuclideanCLM
        (StrongDual.toWeakDual (vectorFunctional ξ ξ)) = CStarMatrix.vectorFunctional ξ.ofLp :=
    DFunLike.ext _ _ fun a ↦ by
      simp [CStarMatrix.toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm]
  have hnorm (ξ : EuclideanSpace ℂ n) : ‖ξ‖ = 1 ↔ star ξ.ofLp ⬝ᵥ ξ.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_one (K := ℂ), RCLike.ofReal_inj]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ξ) two_ne_zero).symm
  ext φ
  constructor
  · rintro ⟨_, hσ, rfl⟩
    obtain ⟨ξ, hξ, h⟩ := mem_vectorStates_iff.1 hσ
    exact ⟨ξ.ofLp, (hnorm ξ).1 hξ, (key ξ).symm.trans <| congrArg _ <|
      DFunLike.ext _ _ fun T ↦ by simp [h]⟩
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨_, toWeakDual_vectorFunctional_mem_vectorStates ((hnorm (WithLp.toLp 2 ξ)).2 hξ),
      key (WithLp.toLp 2 ξ)⟩

/-- The vector states of `M_n` generate its state space. -/
theorem closedConvexHull_vectorFunctional :
    closedConvexHull ℝ (CStarMatrix.vectorFunctional '' {ξ : n → ℂ | star ξ ⬝ᵥ ξ = 1}) =
      stateSpace (CStarMatrix n n ℂ) := by
  classical
  rw [← image_pullbackFunctional_vectorStates]
  exact closedConvexHull_image_pullbackFunctional_vectorStates _
    CStarMatrix.toEuclideanCLM.injective

/-- `‖a‖ = ⨆ ξ, ‖⟪ξ, a ξ⟫‖` over unit vectors `ξ`, for a self-adjoint matrix `a`. -/
theorem norm_eq_iSup_vectorFunctional {a : CStarMatrix n n ℂ} (ha : IsSelfAdjoint a) :
    ‖a‖ = ⨆ σ : CStarMatrix.vectorFunctional '' {ξ : n → ℂ | star ξ ⬝ᵥ ξ = 1},
      ‖(σ : WeakDual ℂ (CStarMatrix n n ℂ)) a‖ := by
  classical
  refine (closedConvexHull_eq_stateSpace_iff ?_).1 closedConvexHull_vectorFunctional a ha
  rintro _ ⟨ξ, hξ, rfl⟩
  exact CStarMatrix.vectorFunctional_mem_stateSpace hξ

/-- The normalized trace of `M_2` is the average of the vector states at `e₁` and `e₂`. -/
theorem normalizedTraceFunctional_fin_two :
    CStarMatrix.normalizedTraceFunctional (Fin 2) =
      (2 : ℝ)⁻¹ • CStarMatrix.vectorFunctional (Pi.single 0 1) +
        (2 : ℝ)⁻¹ • CStarMatrix.vectorFunctional (Pi.single 1 1) := by
  simp [CStarMatrix.normalizedTraceFunctional_eq_sum_smul_vectorFunctional]

end TauCeti.NormingExample
