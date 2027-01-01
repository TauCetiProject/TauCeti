/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Complex.Basic
public import TauCeti.Analysis.Normed.Operator.Compact.Calkin
public import TauCeti.Analysis.Normed.Operator.Compact.RankOne
import TauCeti.Analysis.Normed.Operator.Compact.OrthogonalProjection
import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Frame

/-!
# Module-compact operators on complex Hilbert spaces

For complex inner product spaces `H` and `F`, viewed as Hilbert C⋆-modules over `ℂ` via
`WithCStarModule.instCStarModuleComplex`, the rank-one operators of Hilbert module theory are the
rank-one operators `InnerProductSpace.rankOne` of Hilbert space theory. Adjointable compact
operators are module-compact, and when `F` is complete the module-compact operators `K_ℂ(H, F)` are
exactly the adjointable compact operators. On a single Hilbert space this is an isomorphism
`K_ℂ(H) ≃⋆ₐ[ℂ] K(H)` of non-unital C⋆-algebras.

## Main declarations

* `TauCeti.AdjointableMap.toContinuousLinearMap_rankOne_complex`: the module rank-one operator
  `θ_{x,y}` is the Hilbert-space rank-one operator.
* `TauCeti.AdjointableMap.mem_compactOperator_of_isCompactOperator`: an adjointable compact
  operator belongs to `K_ℂ(H, F)`.
* `TauCeti.AdjointableMap.mem_compactOperator_iff_isCompactOperator`: for complete `F`,
  `T ∈ K_ℂ(H, F)` if and only if `T` is a compact operator.
* `TauCeti.AdjointableMap.compactOperatorStarAlgEquivComplex`: `K_ℂ(H) ≃⋆ₐ[ℂ] K(H)`,
  preserving operator norms by `norm_compactOperatorStarAlgEquivComplex`.
* `TauCeti.AdjointableMap.compactOperator_eq_top_iff_finiteDimensional`: `K_ℂ(H) = L_ℂ(H)` if and
  only if `H` is finite-dimensional.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

namespace TauCeti

namespace AdjointableMap

open ComplexOrder Filter InnerProductSpace Topology
open scoped WithCStarModule

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Over `ℂ`, the module rank-one operator `θ_{x,y}` is the Hilbert-space rank-one operator
`z ↦ ⟪y, z⟫ • x`. -/
@[simp]
theorem toContinuousLinearMap_rankOne_complex (x : F) (y : H) :
    (rankOne ℂ x y).toContinuousLinearMap = InnerProductSpace.rankOne ℂ x y := by
  ext z
  rw [toContinuousLinearMap_apply, rankOne_apply, InnerProductSpace.rankOne_apply]

/-- The inverse of `equivContinuousLinearMapComplex` sends a Hilbert-space rank-one operator to the
module rank-one operator. -/
@[simp]
theorem equivContinuousLinearMapComplex_symm_rankOne [CompleteSpace H] [CompleteSpace F] (x : F)
    (y : H) :
    equivContinuousLinearMapComplex.symm (InnerProductSpace.rankOne ℂ x y) = rankOne ℂ x y := by
  rw [← toContinuousLinearMap_rankOne_complex, ← equivContinuousLinearMapComplex_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- An adjointable compact operator between complex inner product spaces is module-compact. -/
theorem mem_compactOperator_of_isCompactOperator {T : AdjointableMap ℂ H F}
    (hT : IsCompactOperator T) : T ∈ compactOperator ℂ H F := by
  refine mem_compactOperator_iff_forall_exists_sum.mpr fun ε hε ↦ ?_
  obtain ⟨n, e, -, -, he⟩ := IsCompactOperator.exists_orthonormal_norm_sub_sum_inner_smul_le
    (K := T.toContinuousLinearMap) (by rwa [coe_toContinuousLinearMap]) (D := ⊤) dense_univ
    (half_pos hε)
  refine ⟨n, e, fun i ↦ T.adjoint (e i),
    (opNorm_le_bound _ (half_pos hε).le fun x ↦ ?_).trans_lt (half_lt_self hε)⟩
  simpa only [sub_apply, sum_apply, rankOne_apply, adjoint_inner_left,
    toContinuousLinearMap_apply] using he x

/-- An adjointable operator from a complex inner product space to a complex Hilbert space is
module-compact if and only if it is a compact operator. -/
theorem mem_compactOperator_iff_isCompactOperator [CompleteSpace F] {T : AdjointableMap ℂ H F} :
    T ∈ compactOperator ℂ H F ↔ IsCompactOperator T := by
  refine ⟨fun hT ↦ ?_, mem_compactOperator_of_isCompactOperator⟩
  let L : AdjointableMap ℂ H F →L[ℂ] (H →L[ℂ] F) :=
    toContinuousLinearMapₗᵢ.toContinuousLinearMap
  have hL (S : AdjointableMap ℂ H F) : L.toLinearMap S = S.toContinuousLinearMap :=
    toContinuousLinearMapₗᵢ_apply S
  have hle : compactOperator ℂ H F ≤
      (_root_.compactOperator (RingHom.id ℂ) H F).comap L.toLinearMap := by
    refine (compactOperator_le_iff
      (isClosed_setOfPred_isCompactOperator.preimage L.continuous)).mpr fun x y ↦ ?_
    rw [Submodule.mem_comap, hL, TauCeti.mem_compactOperator,
      toContinuousLinearMap_rankOne_complex]
    exact InnerProductSpace.isCompactOperator_rankOne x y
  have h := hle hT
  rwa [Submodule.mem_comap, hL, TauCeti.mem_compactOperator, coe_toContinuousLinearMap] at h

section CompleteSpace

variable [CompleteSpace H]

/-- The `⋆`-isomorphism `K_ℂ(H) ≃⋆ₐ[ℂ] K(H)` between the module-compact operators of a complex
Hilbert space and its compact operators. It is the restriction of
`starAlgEquivContinuousLinearMapComplex`. -/
noncomputable def compactOperatorStarAlgEquivComplex :
    compactOperatorIdeal ℂ H ≃⋆ₐ[ℂ] TauCeti.compactOperatorIdeal ℂ H where
  toEquiv := (starAlgEquivContinuousLinearMapComplex (H := H) :
    AdjointableMap ℂ H H ≃ (H →L[ℂ] H)).subtypeEquiv fun T ↦ by
    rw [mem_compactOperatorIdeal, mem_compactOperator_iff_isCompactOperator,
      TauCeti.mem_compactOperatorIdeal, EquivLike.coe_coe,
      starAlgEquivContinuousLinearMapComplex_apply, coe_toContinuousLinearMap]
  map_mul' _ _ := Subtype.ext (map_mul starAlgEquivContinuousLinearMapComplex _ _)
  map_add' _ _ := Subtype.ext (map_add starAlgEquivContinuousLinearMapComplex _ _)
  map_smul' _ _ := Subtype.ext (map_smul starAlgEquivContinuousLinearMapComplex _ _)
  map_star' _ := Subtype.ext (map_star starAlgEquivContinuousLinearMapComplex _)

@[simp]
theorem coe_compactOperatorStarAlgEquivComplex_apply (k : compactOperatorIdeal ℂ H) :
    (compactOperatorStarAlgEquivComplex k : H →L[ℂ] H) =
      starAlgEquivContinuousLinearMapComplex (k : AdjointableMap ℂ H H) :=
  (rfl)

@[simp]
theorem coe_compactOperatorStarAlgEquivComplex_symm_apply
    (K : TauCeti.compactOperatorIdeal ℂ H) :
    (compactOperatorStarAlgEquivComplex.symm K : AdjointableMap ℂ H H) =
      starAlgEquivContinuousLinearMapComplex.symm (K : H →L[ℂ] H) :=
  (rfl)

/-- The identification of the two compact-operator algebras preserves operator norms. -/
theorem norm_compactOperatorStarAlgEquivComplex (k : compactOperatorIdeal ℂ H) :
    ‖compactOperatorStarAlgEquivComplex k‖ = ‖k‖ :=
  (congrArg norm (coe_compactOperatorStarAlgEquivComplex_apply k)).trans
    (norm_starAlgEquivContinuousLinearMapComplex _)

/-- The compact-operator isomorphism identifies the two bundled rank-one operators. -/
@[simp]
theorem compactOperatorStarAlgEquivComplex_rankOneIdeal (x y : H) :
    compactOperatorStarAlgEquivComplex (rankOneIdeal ℂ x y) = TauCeti.compactRankOne ℂ x y := by
  apply Subtype.ext
  rw [coe_compactOperatorStarAlgEquivComplex_apply, coe_rankOneIdeal,
    starAlgEquivContinuousLinearMapComplex_apply, toContinuousLinearMap_rankOne_complex,
    TauCeti.coe_compactRankOne]

/-- The inverse isomorphism sends a bundled rank-one operator to its module counterpart. -/
@[simp]
theorem compactOperatorStarAlgEquivComplex_symm_compactRankOne (x y : H) :
    compactOperatorStarAlgEquivComplex.symm (TauCeti.compactRankOne ℂ x y) =
      rankOneIdeal ℂ x y := by
  rw [← compactOperatorStarAlgEquivComplex_rankOneIdeal, StarAlgEquiv.symm_apply_apply]

end CompleteSpace

/-- Every adjointable operator on a complex inner product space `H` is module-compact if and only
if `H` is finite-dimensional. -/
theorem compactOperator_eq_top_iff_finiteDimensional :
    compactOperator ℂ H H = ⊤ ↔ FiniteDimensional ℂ H := by
  constructor
  · intro h
    have : CompleteSpace H := completeSpace_of_one_mem_compactOperator (A := ℂ) (E := H)
      (h ▸ Submodule.mem_top)
    exact compactOperator_eq_top_iff_finite.mp h
  · intro h
    have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
    exact compactOperator_eq_top_iff_finite.mpr h

end AdjointableMap

end TauCeti
