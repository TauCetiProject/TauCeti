/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.TmulLeft

/-!
# Module-compact operators on interior tensor products

Let `E` be a right Hilbert `B`-module and `(F, φ)` a Hilbert `A`-module with a left action
`φ : B →⋆ₙₐ[ℂ] L_A(F)`. Through the adjointable maps `x ⊗ · : F → E ⊗_B F` of
`TauCeti.InteriorTensorProduct.tmulLeft`, a rank-one operator of `E` factors as
`θ_{x b, y} ⊗ 1 = (x ⊗ ·) φ(b) (y ⊗ ·)*`. So if `B` acts on `F` by module-compact operators,
`T ⊗ 1` is module-compact for every module-compact `T`. For the action of `B` on a C⋆-algebra `C`
through a `⋆`-homomorphism `B → C` this makes the change of coefficients of Kasparov cycles
possible.

## Main declarations

* `TauCeti.InteriorTensorProduct.rTensor_rankOne_op_smul`: the factorization of
  `θ_{x b, y} ⊗ 1`.
* `TauCeti.InteriorTensorProduct.rTensor_mem_compactOperator`: `T ⊗ 1` is module-compact when `T`
  is and `B` acts by module-compact operators.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open Filter MulOpposite TensorProduct Topology CStarModule

namespace TauCeti

variable {A B E E' F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [CompleteSpace F]
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F}

open InteriorTensor

namespace InteriorTensorProduct

/-- The factorization `θ_{x b, x'} ⊗ 1 = (x ⊗ ·) φ(b) (x' ⊗ ·)*`. -/
theorem rTensor_rankOne_op_smul (b : B) (x : E') (x' : E) :
    rTensor φ (AdjointableMap.rankOne Bᵐᵒᵖ (op b • x) x') =
      (tmulLeft φ x).comp ((φ b).comp (tmulLeft φ x').adjoint) :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun z y ↦ by
    have h : tmul E' φ (inner Bᵐᵒᵖ x' z • op b • x) y =
        tmul E' φ x (φ b (φ (unop (inner Bᵐᵒᵖ x' z)) y)) := by
      rw [← mul_apply_eq_comp, ← map_mul, ← op_smul_tmul, op_mul, op_unop,
        (semigroupAction Bᵐᵒᵖ E').mul_smul]
    simp [AdjointableMap.rankOne_apply, h]

/-- **Compactness of `T ⊗ 1`.** If `B` acts on `F` by module-compact operators, `T ⊗ 1` is
module-compact for every module-compact operator `T : E → E'`. -/
theorem rTensor_mem_compactOperator
    (hφ : ∀ b, φ b ∈ AdjointableMap.compactOperator A F F)
    {T : AdjointableMap Bᵐᵒᵖ E E'} (hT : T ∈ AdjointableMap.compactOperator Bᵐᵒᵖ E E') :
    rTensor φ T ∈ AdjointableMap.compactOperator A (InteriorTensorProduct E φ)
      (InteriorTensorProduct E' φ) := by
  refine AdjointableMap.map_mem_compactOperator (σ := .id ℂ)
    { toFun := rTensor φ
      map_add' := rTensor_add
      map_smul' := rTensor_smul } continuous_rTensor (fun x y ↦ ?_) hT
  -- `θ_{x e, y} ⊗ 1` is module-compact, and converges to `θ_{x, y} ⊗ 1` along the approximate unit.
  have hl := CStarAlgebra.increasingApproximateUnit B
  have := hl.neBot
  have hlim := ((continuous_rTensor (φ := φ)).comp (AdjointableMap.continuous_rankOne
    (A := Bᵐᵒᵖ))).tendsto (x, y) |>.comp
      ((CStarModule.tendsto_op_smul hl.tendsto_mul_left x).prodMk_nhds tendsto_const_nhds)
  refine AdjointableMap.isClosed_compactOperator.mem_of_tendsto hlim (.of_forall fun e ↦ ?_)
  simp only [Function.comp_apply, rTensor_rankOne_op_smul]
  exact AdjointableMap.comp_mem_compactOperator_left _
    (AdjointableMap.comp_mem_compactOperator_right (hφ _) _)

end InteriorTensorProduct

end TauCeti
