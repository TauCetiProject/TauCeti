/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Complex.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.Complex

/-!
# Adjointable operators of a complex Hilbert space as a right module over `ℂ`

`TauCeti.Analysis.CStarAlgebra.Module.Complex` makes a complex inner product space a right Hilbert
C⋆-module over `ℂ`, that is a `CStarModule ℂᵐᵒᵖ E`. This file shows that this structure and
`WithCStarModule.instCStarModuleComplex` have the same module theory: they have the same
adjointable operators, with the same adjoints, norms, rank-one operators and module-compact
operators. Hence an adjointable compact operator for the right structure is module-compact, and
an adjointable operator into a complete space is module-compact if and only if it is compact.

## Main declarations

* `TauCeti.AdjointableMap.complexMulOppositeEquiv`: `L_{ℂᵐᵒᵖ}(H, F) ≃ₗᵢ[ℂ] L_ℂ(H, F)`.
* `TauCeti.AdjointableMap.complexMulOppositeStarAlgEquiv`: `L_{ℂᵐᵒᵖ}(H) ≃⋆ₐ[ℂ] L_ℂ(H)`.
* `TauCeti.AdjointableMap.mem_compactOperator_complexMulOpposite_of_isCompactOperator`: an
  adjointable compact operator is module-compact for the right module structure.
* `TauCeti.AdjointableMap.mem_compactOperator_complexMulOpposite_iff`: into a complete space, the
  module-compact operators of the right module structure are the adjointable compact operators.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open MulOpposite
open scoped ComplexOrder InnerProductSpace

namespace TauCeti

namespace AdjointableMap

open scoped ComplexRightModule WithCStarModule

section InnerProductSpace

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The adjointable operators of the right module structure over `ℂ` are those of
`WithCStarModule.instCStarModuleComplex`, with the same underlying bounded operators. -/
noncomputable def complexMulOppositeEquiv :
    AdjointableMap ℂᵐᵒᵖ H F ≃ₗᵢ[ℂ] AdjointableMap ℂ H F where
  toFun T := ⟨T.toContinuousLinearMap, T.adjoint.toContinuousLinearMap, fun x y ↦ by
    simpa only [ComplexRightModule.unop_inner, toContinuousLinearMap_apply] using
      congrArg unop (T.adjoint_inner_right x y).symm⟩
  invFun T := ⟨T.toContinuousLinearMap, T.adjoint.toContinuousLinearMap, fun x y ↦ by
    simpa only [ComplexRightModule.inner_eq_op, toContinuousLinearMap_apply] using
      congrArg op (T.adjoint_inner_right x y).symm⟩
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl
  norm_map' _ := (rfl)

@[simp]
theorem complexMulOppositeEquiv_apply_apply (T : AdjointableMap ℂᵐᵒᵖ H F) (x : H) :
    complexMulOppositeEquiv T x = T x :=
  (rfl)

@[simp]
theorem complexMulOppositeEquiv_symm_apply_apply (T : AdjointableMap ℂ H F) (x : H) :
    complexMulOppositeEquiv.symm T x = T x :=
  (rfl)

/-- The identification of the right and left module structures preserves adjoints. -/
@[simp]
theorem adjoint_complexMulOppositeEquiv (T : AdjointableMap ℂᵐᵒᵖ H F) :
    (complexMulOppositeEquiv T).adjoint = complexMulOppositeEquiv T.adjoint :=
  ext fun y ↦ ext_inner_left ℂ fun x ↦ by
    rw [complexMulOppositeEquiv_apply_apply, ← ComplexRightModule.unop_inner x (T.adjoint y),
      T.adjoint_inner_right, ComplexRightModule.unop_inner,
      ← complexMulOppositeEquiv_apply_apply T]
    exact (complexMulOppositeEquiv T).adjoint_inner_right x y

/-- The inverse identification of the right and left module structures preserves adjoints. -/
@[simp]
theorem adjoint_complexMulOppositeEquiv_symm (T : AdjointableMap ℂ H F) :
    (complexMulOppositeEquiv.symm T).adjoint = complexMulOppositeEquiv.symm T.adjoint := by
  apply complexMulOppositeEquiv.injective
  rw [← adjoint_complexMulOppositeEquiv, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- The identification of the right and left module structures preserves rank-one operators. -/
@[simp]
theorem complexMulOppositeEquiv_rankOne (x : F) (y : H) :
    complexMulOppositeEquiv (rankOne ℂᵐᵒᵖ x y) = rankOne ℂ x y :=
  ext fun z ↦ by
    rw [complexMulOppositeEquiv_apply_apply, rankOne_apply, rankOne_apply,
      ← unop_smul_eq_smul, ComplexRightModule.unop_inner]

/-- The inverse identification of the right and left module structures preserves rank-one
operators. -/
@[simp]
theorem complexMulOppositeEquiv_symm_rankOne (x : F) (y : H) :
    complexMulOppositeEquiv.symm (rankOne ℂ x y) = rankOne ℂᵐᵒᵖ x y := by
  rw [← complexMulOppositeEquiv_rankOne, LinearIsometryEquiv.symm_apply_apply]

/-- The identification of the right and left module structures preserves module-compactness. -/
@[simp]
theorem complexMulOppositeEquiv_mem_compactOperator_iff {T : AdjointableMap ℂᵐᵒᵖ H F} :
    complexMulOppositeEquiv T ∈ compactOperator ℂ H F ↔ T ∈ compactOperator ℂᵐᵒᵖ H F := by
  let e := (complexMulOppositeEquiv (H := H) (F := F)).toContinuousLinearEquiv
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : complexMulOppositeEquiv.symm (complexMulOppositeEquiv T) ∈
        compactOperator ℂᵐᵒᵖ H F :=
      map_mem_compactOperator e.symm.toContinuousLinearMap.toLinearMap e.symm.continuous
        (fun x y ↦ by simp [e, rankOne_mem_compactOperator]) h
    rwa [LinearIsometryEquiv.symm_apply_apply] at h'
  · exact map_mem_compactOperator e.toContinuousLinearMap.toLinearMap e.continuous
      (fun x y ↦ by simp [e, rankOne_mem_compactOperator]) h

/-- The inverse identification also preserves module-compactness. -/
@[simp]
theorem complexMulOppositeEquiv_symm_mem_compactOperator_iff {T : AdjointableMap ℂ H F} :
    complexMulOppositeEquiv.symm T ∈ compactOperator ℂᵐᵒᵖ H F ↔ T ∈ compactOperator ℂ H F := by
  rw [← complexMulOppositeEquiv_mem_compactOperator_iff, LinearIsometryEquiv.apply_symm_apply]

/-- The `⋆`-isomorphism between the adjointable endomorphisms of the right and left module
structures on a complex Hilbert space. Composing it with `starAlgEquivContinuousLinearMapComplex`
gives `L_ℂ(H) ≃⋆ₐ[ℂ] B(H)` for the right module convention. -/
noncomputable def complexMulOppositeStarAlgEquiv :
    AdjointableMap ℂᵐᵒᵖ H H ≃⋆ₐ[ℂ] AdjointableMap ℂ H H :=
  StarAlgEquiv.ofAlgEquiv
    (AlgEquiv.ofLinearEquiv complexMulOppositeEquiv.toLinearEquiv fun _ _ ↦ ext fun _ ↦ by simp)
    fun T ↦ by
      simp only [AlgEquiv.ofLinearEquiv_apply, LinearIsometryEquiv.coe_toLinearEquiv,
        star_eq_adjoint, adjoint_complexMulOppositeEquiv]

@[simp]
theorem complexMulOppositeStarAlgEquiv_apply (T : AdjointableMap ℂᵐᵒᵖ H H) :
    complexMulOppositeStarAlgEquiv T = complexMulOppositeEquiv T :=
  (rfl)

@[simp]
theorem complexMulOppositeStarAlgEquiv_symm_apply (T : AdjointableMap ℂ H H) :
    complexMulOppositeStarAlgEquiv.symm T = complexMulOppositeEquiv.symm T :=
  (rfl)

/-- An adjointable compact operator between complex inner product spaces is module-compact for the
right module structures. -/
theorem mem_compactOperator_complexMulOpposite_of_isCompactOperator
    {T : AdjointableMap ℂᵐᵒᵖ H F} (hT : IsCompactOperator T) :
    T ∈ compactOperator ℂᵐᵒᵖ H F := by
  refine complexMulOppositeEquiv_mem_compactOperator_iff.mp
    (mem_compactOperator_of_isCompactOperator ?_)
  rwa [funext (complexMulOppositeEquiv_apply_apply T)]

end InnerProductSpace

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- For the right Hilbert `ℂ`-module structures, an adjointable operator into a complex Hilbert
space is module-compact if and only if it is a compact operator. -/
theorem mem_compactOperator_complexMulOpposite_iff {T : AdjointableMap ℂᵐᵒᵖ H F} :
    T ∈ compactOperator ℂᵐᵒᵖ H F ↔ IsCompactOperator T := by
  rw [← complexMulOppositeEquiv_mem_compactOperator_iff, mem_compactOperator_iff_isCompactOperator,
    funext (complexMulOppositeEquiv_apply_apply T)]

end AdjointableMap

end TauCeti
