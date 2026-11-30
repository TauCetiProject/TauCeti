/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact.Basic
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Matrix

/-!
# Exactness of full matrix algebras

Under the isomorphism `M_n(ℂ) ⊗min B ≃ M_n(B)`, the quotient map for a closed ideal
`J` applies the quotient to each entry. A matrix in its kernel has entries in `J`, so
it comes from `M_n(ℂ) ⊗min J`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder

universe w

namespace TauCeti.CStarAlgebra

open MinTensorProduct TwoSidedIdeal.Quotient

/-- Tensoring a closed-ideal sequence with a full matrix algebra preserves exactness. -/
instance isExact_cstarMatrix_complex (n : Type*) [Fintype n] :
    IsExact.{w} (CStarMatrix n n ℂ) := by
  classical
  refine isExact_iff.2 fun B _ J _ x hx ↦ ?_
  let := _root_.CStarAlgebra.spectralOrder B
  let := _root_.CStarAlgebra.spectralOrderedRing B
  let := _root_.CStarAlgebra.spectralOrder (B ⧸ J)
  let := _root_.CStarAlgebra.spectralOrderedRing (B ⧸ J)
  let y := cstarMatrixEquiv n B x
  have hy : CStarMatrix.mapₙₐ (mkStarAlgHom J) y = 0 := by
    rw [← cstarMatrixEquiv_map, hx, map_zero]
  have hmem (i j : n) : y i j ∈ J := by
    apply (TwoSidedIdeal.Quotient.eq_zero_iff_mem).1
    have hentry := congrArg (fun z : CStarMatrix n n (B ⧸ J) ↦ z i j) hy
    simpa only [CStarMatrix.mapₙₐ_apply, CStarMatrix.mapₗ_apply, CStarMatrix.map_apply,
      LinearMap.coe_ofClass, mkStarAlgHom_apply, CStarMatrix.zero_apply] using hentry
  let z : CStarMatrix n n J := CStarMatrix.ofMatrix fun i j ↦ ⟨y i j, hmem i j⟩
  have hinj : Function.Injective (cstarMatrixEquiv n B : MinTensorProduct (CStarMatrix n n ℂ) B →
      CStarMatrix n n B) := (cstarMatrixEquiv n B).injective
  refine ⟨(cstarMatrixEquiv n J).symm z, hinj ?_⟩
  rw [cstarMatrixEquiv_map, StarAlgEquiv.apply_symm_apply]
  refine CStarMatrix.ext fun i j ↦ ?_
  simp only [CStarMatrix.mapₙₐ_apply, CStarMatrix.mapₗ_apply, CStarMatrix.map_apply,
    LinearMap.coe_ofClass, TwoSidedIdeal.starAlgHom_apply, z]
  rfl

end TauCeti.CStarAlgebra
