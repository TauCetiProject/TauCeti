/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.TmulLeft
import TauCeti.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.Module.Factorization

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

* `TauCeti.InteriorTensorProduct.rTensor_rankOne`: the factorization
  `θ_{x, y} ⊗ 1 = (x ⊗ ·) (y ⊗ ·)*`, and `rTensor_rankOne_op_smul` for `θ_{x b, y} ⊗ 1`.
* `TauCeti.InteriorTensorProduct.hasSum_rTensor_rankOne_apply`: `∑ i, θ_{ξ i, ξ i} ⊗ 1` converges
  strongly to the identity when `∑ i, θ_{ξ i, ξ i}` does.
* `TauCeti.InteriorTensorProduct.tmulLeft_comp_mem_compactOperator`: `(x ⊗ ·) K` is
  module-compact when every `φ(b) K` is.
* `TauCeti.InteriorTensorProduct.forall_comp_tmulLeft_mem_compactOperator_iff`: `H (x ⊗ ·)` is
  module-compact for every `x` if and only if `H (k ⊗ 1)` is for every module-compact `k`.
* `TauCeti.InteriorTensorProduct.rTensor_mem_compactOperator`: `T ⊗ 1` is module-compact when `T`
  is and `B` acts by module-compact operators.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open MulOpposite TensorProduct CStarModule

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

variable [CompleteSpace E] [CompleteSpace E']

/-- The factorization `θ_{x, y} ⊗ 1 = (x ⊗ ·) (y ⊗ ·)*`. -/
theorem rTensor_rankOne (x : E') (y : E) :
    rTensor φ (AdjointableMap.rankOne Bᵐᵒᵖ x y) = (tmulLeft φ x).comp (tmulLeft φ y).adjoint := by
  refine AdjointableMap.toContinuousLinearMap_injective (ext fun w z ↦ ?_)
  simp only [AdjointableMap.toContinuousLinearMap_apply, rTensor_tmul,
    AdjointableMap.rankOne_apply, AdjointableMap.comp_apply, adjoint_tmulLeft_tmul,
    tmulLeft_apply]
  rw [← op_smul_tmul, op_unop]

/-- The factorization `θ_{x b, x'} ⊗ 1 = (x ⊗ ·) φ(b) (x' ⊗ ·)*`. -/
theorem rTensor_rankOne_op_smul (b : B) (x : E') (x' : E) :
    rTensor φ (AdjointableMap.rankOne Bᵐᵒᵖ (op b • x) x') =
      (tmulLeft φ x).comp ((φ b).comp (tmulLeft φ x').adjoint) := by
  rw [rTensor_rankOne, tmulLeft_op_smul, AdjointableMap.comp_assoc]

omit [CompleteSpace E'] [CompleteSpace F] in
open Filter Topology in
/-- If `∑ i, θ_{ξ i, ξ i}` converges strongly to the identity of `E`, then
`∑ i, θ_{ξ i, ξ i} ⊗ 1` converges strongly to the identity of `E ⊗_B F`. -/
theorem hasSum_rTensor_rankOne_apply {ι : Type*} {ξ : ι → E}
    (hsum : ∀ x, HasSum (fun i ↦ AdjointableMap.rankOne Bᵐᵒᵖ (ξ i) (ξ i) x) x)
    (z : InteriorTensorProduct E φ) :
    HasSum (fun i ↦ rTensor φ (AdjointableMap.rankOne Bᵐᵒᵖ (ξ i) (ξ i)) z) z := by
  have h := tendsto_rTensor_apply_of_eventually_norm_le (φ := φ) (l := atTop)
    (f := fun s : Finset ι ↦ ∑ i ∈ s, AdjointableMap.rankOne Bᵐᵒᵖ (ξ i) (ξ i)) (T := 1)
    (Eventually.of_forall (AdjointableMap.norm_sum_rankOne_le_one_of_hasSum hsum))
    (fun x ↦ by
      simpa only [HasSum, SummationFilter.unconditional_filter, sum_apply,
        one_apply_eq_self] using hsum x) z
  rw [HasSum, SummationFilter.unconditional_filter]
  simpa only [← rTensorStarAlgHom_apply, map_sum, map_one, sum_apply,
    one_apply_eq_self] using h

omit [CompleteSpace E] [CompleteSpace E'] in
open Filter Topology in
/-- `(x ⊗ ·) K` is module-compact when `φ(b) K` is for every `b`. -/
theorem tmulLeft_comp_mem_compactOperator {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [SMul A G] [CStarModule A G] (x : E) (K : AdjointableMap A G F)
    (h : ∀ b, (φ b).comp K ∈ AdjointableMap.compactOperator A G F) :
    (tmulLeft φ x).comp K ∈ AdjointableMap.compactOperator A G (InteriorTensorProduct E φ) := by
  have hu := CStarAlgebra.increasingApproximateUnit Bᵐᵒᵖ
  have := hu.neBot
  have hlim : Tendsto (fun a : Bᵐᵒᵖ ↦ (tmulLeft φ (a • x)).comp K)
      (CStarAlgebra.approximateUnit Bᵐᵒᵖ) (𝓝 ((tmulLeft φ x).comp K)) :=
    (((continuous_tmulLeft φ).adjointableMap_comp continuous_const).tendsto x).comp
      (CStarModule.tendsto_smul hu.tendsto_mul_right x)
  refine AdjointableMap.isClosed_compactOperator.mem_of_tendsto hlim
    (Eventually.of_forall fun a ↦ ?_)
  rw [← op_unop a, tmulLeft_op_smul, AdjointableMap.comp_assoc]
  exact AdjointableMap.comp_mem_compactOperator_left _ (h _)

omit [CompleteSpace E'] in
/-- `H (x ⊗ ·)` is module-compact for every `x` if and only if `H (k ⊗ 1)` is module-compact for
every module-compact `k`. -/
theorem forall_comp_tmulLeft_mem_compactOperator_iff {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [SMul A G] [CStarModule A G]
    {H : AdjointableMap A (InteriorTensorProduct E φ) G} :
    (∀ x : E, H.comp (tmulLeft φ x) ∈ AdjointableMap.compactOperator A F G) ↔
      ∀ k ∈ AdjointableMap.compactOperator Bᵐᵒᵖ E E,
        H.comp (rTensor φ k) ∈ AdjointableMap.compactOperator A (InteriorTensorProduct E φ) G := by
  refine ⟨fun h k hk ↦ ?_, fun h x ↦ ?_⟩
  · let R := (rTensorStarAlgHom E φ).toNonUnitalStarAlgHom.toContinuousLinearMap
    simpa [R] using AdjointableMap.map_mem_compactOperator
      ((AdjointableMap.compL H).comp R).toLinearMap ((AdjointableMap.compL H).comp R).continuous
      (fun x y ↦ by
        simpa [R, rTensor_rankOne, ← AdjointableMap.comp_assoc] using
          AdjointableMap.comp_mem_compactOperator_right (h x) _) hk
  obtain ⟨u, hu, -⟩ := CStarModule.existsUnique_inner_self_smul_eq (A := Bᵐᵒᵖ) x
  have e : AdjointableMap.rankOne Bᵐᵒᵖ u u u = x := by
    rw [AdjointableMap.rankOne_apply, hu]
  rw [← e, ← rTensor_comp_tmulLeft (AdjointableMap.rankOne Bᵐᵒᵖ u u) u,
    ← AdjointableMap.comp_assoc]
  exact AdjointableMap.comp_mem_compactOperator_right
    (h _ (AdjointableMap.rankOne_mem_compactOperator u u)) _

/-- **Compactness of `T ⊗ 1`.** If `B` acts on `F` by module-compact operators, `T ⊗ 1` is
module-compact for every module-compact operator `T : E → E'`. -/
theorem rTensor_mem_compactOperator (hφ : ∀ b, φ b ∈ AdjointableMap.compactOperator A F F)
    {T : AdjointableMap Bᵐᵒᵖ E E'} (hT : T ∈ AdjointableMap.compactOperator Bᵐᵒᵖ E E') :
    rTensor φ T ∈ AdjointableMap.compactOperator A (InteriorTensorProduct E φ)
      (InteriorTensorProduct E' φ) := by
  refine AdjointableMap.map_mem_compactOperator (σ := .id ℂ)
    { toFun := rTensor φ
      map_add' := rTensor_add
      map_smul' := rTensor_smul } continuous_rTensor (fun x y ↦ ?_) hT
  obtain ⟨z, hz, -⟩ := CStarModule.existsUnique_inner_self_smul_eq (A := Bᵐᵒᵖ) x
  rw [LinearMap.coe_mk, AddHom.coe_mk, ← hz, ← op_unop (inner Bᵐᵒᵖ z z), rTensor_rankOne_op_smul]
  exact AdjointableMap.comp_mem_compactOperator_left _
    (AdjointableMap.comp_mem_compactOperator_right (hφ _) _)

end InteriorTensorProduct

end TauCeti
