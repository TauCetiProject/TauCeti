/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.TmulLeft
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.Module.Factorization

/-!
# Module-compact operators on interior tensor products

Let `E` be a right Hilbert `B`-module and `(F, φ)` a Hilbert `A`-module with a left action
`φ : B →⋆ₙₐ[ℂ] L_A(F)`. Through the adjointable maps `x ⊗ · : F → E ⊗_B F` of
`TauCeti.InteriorTensorProduct.tmulLeft`, a rank-one operator of `E` factors as
`θ_{x b, y} ⊗ 1 = (x ⊗ ·) φ(b) (y ⊗ ·)*`. So if `B` acts on `F` by module-compact operators,
`T ⊗ 1` is module-compact for every module-compact `T`. For the action of `B` on a C⋆-algebra `C`
through a `⋆`-homomorphism `B → C` this makes the change of coefficients of Kasparov cycles
possible. If `φ` is an isomorphism of `B` onto `K_A(F)`, then `T ↦ T ⊗ 1` is a `⋆`-isomorphism
`K_B(E) ≅ K_A(E ⊗_B F)` (Lance, Proposition 4.7).

## Main declarations

* `TauCeti.InteriorTensorProduct.rTensor_rankOne_op_smul`: the factorization of
  `θ_{x b, y} ⊗ 1`.
* `TauCeti.InteriorTensorProduct.rTensor_mem_compactOperator`: `T ⊗ 1` is module-compact when `T`
  is and `B` acts by module-compact operators.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 4.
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

open AdjointableMap

/-- `T ↦ T ⊗ 1` is injective when `φ` is. -/
theorem rTensor_injective (hφ : Function.Injective φ) :
    Function.Injective (rTensor (E := E) (E' := E') φ) := fun S T h ↦ by
  refine AdjointableMap.ext fun x ↦ ?_
  have h0 : φ (unop (inner Bᵐᵒᵖ (S x - T x) (S x - T x))) = 0 := by
    refine AdjointableMap.ext fun y ↦ ?_
    rw [← adjoint_tmulLeft_tmul (φ := φ), sub_tmul, ← rTensor_tmul (φ := φ) S,
      ← rTensor_tmul (φ := φ) T, h, sub_self, map_zero, zero_apply]
  rw [← map_zero φ] at h0
  exact sub_eq_zero.mp <| CStarModule.inner_self.mp <|
    unop_injective ((hφ h0).trans unop_zero.symm)

private theorem compactOperator_subset_of_surjective
    (hφ : ∀ T ∈ compactOperator A F F, ∃ b, φ b = T)
    (R : Submodule ℂ
      (AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ)))
    (hR : IsClosed (R : Set (AdjointableMap A (InteriorTensorProduct E φ)
      (InteriorTensorProduct E φ))))
    (hstar : ∀ T ∈ R, T.adjoint ∈ R)
    (hmem : ∀ (x x' : E) (b : B), rTensor φ (rankOne Bᵐᵒᵖ (op b • x) x') ∈ R) :
    compactOperator A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) ≤ R := by
  have helem (x x' : E) (y y' : F) :
      rankOne A (tmul E φ x y) (tmul E φ x' y') ∈ R := by
    obtain ⟨b, hb⟩ := hφ _ (rankOne_mem_compactOperator (A := A) y y')
    have h : rankOne A (tmul E φ x y) (tmul E φ x' y') =
        rTensor φ (rankOne Bᵐᵒᵖ (op b • x) x') := by
      rw [rTensor_rankOne_op_smul, hb, rankOne_comp, adjoint_adjoint, comp_rankOne, tmulLeft_apply,
        tmulLeft_apply]
    rw [h]
    exact hmem x x' b
  have hleft (y : InteriorTensorProduct E φ)
      (hy : ∀ (x : E) (z : F), rankOne A (tmul E φ x z) y ∈ R)
      (x : InteriorTensorProduct E φ) : rankOne A x y ∈ R := by
    have hcont : Continuous fun x : InteriorTensorProduct E φ ↦ rankOne A x y :=
      (continuous_subtypeVal.comp (rankOneIdealLeft A y).continuous).congr fun x ↦ by
        rw [Function.comp_apply, rankOneIdealLeft_apply, coe_rankOneIdeal]
    let p : Submodule ℂ (InteriorTensorProduct E φ) :=
      { carrier := {x | rankOne A x y ∈ R}
        add_mem' h₁ h₂ := by
          change rankOne A (_ + _) y ∈ R
          rw [rankOne_add_left]
          exact add_mem h₁ h₂
        zero_mem' := by
          change rankOne A 0 y ∈ R
          rw [rankOne_zero_left]
          exact zero_mem R
        smul_mem' c x h := by
          change rankOne A (c • x) y ∈ R
          rw [rankOne_smul_left]
          exact R.smul_mem c h }
    have hle : (⊤ : Submodule ℂ (InteriorTensorProduct E φ)) ≤ p := by
      rw [← topologicalClosure_span_range_tmul E φ]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (hR.preimage hcont)
      rintro _ ⟨⟨x, z⟩, rfl⟩
      exact hy x z
    exact hle Submodule.mem_top
  refine (compactOperator_le_iff hR).mpr fun z w ↦ hleft w (fun x y ↦ ?_) z
  rw [← adjoint_rankOne]
  exact hstar _ (hleft _ (fun x' y' ↦ helem x' x y' y) w)

private noncomputable def rTensorCompact (hφ : ∀ b, φ b ∈ compactOperator A F F) :
    (compactOperatorIdeal Bᵐᵒᵖ E).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ]
      (compactOperatorIdeal A (InteriorTensorProduct E φ)).toNonUnitalStarSubalgebra where
  toFun T := ⟨rTensor φ (T : AdjointableMap Bᵐᵒᵖ E E),
    (TwoSidedIdeal.mem_toNonUnitalStarSubalgebra _).mpr <| mem_compactOperatorIdeal.mpr <|
      rTensor_mem_compactOperator hφ <| mem_compactOperatorIdeal.mp <|
        (TwoSidedIdeal.mem_toNonUnitalStarSubalgebra _).mp T.property⟩
  map_smul' c T := Subtype.ext (rTensor_smul c (T : AdjointableMap Bᵐᵒᵖ E E))
  map_zero' := Subtype.ext rTensor_zero
  map_add' S T := Subtype.ext
    (rTensor_add (S : AdjointableMap Bᵐᵒᵖ E E) (T : AdjointableMap Bᵐᵒᵖ E E))
  map_mul' S T := Subtype.ext
    (rTensor_comp (S : AdjointableMap Bᵐᵒᵖ E E) (T : AdjointableMap Bᵐᵒᵖ E E))
  map_star' T := Subtype.ext (adjoint_rTensor (T : AdjointableMap Bᵐᵒᵖ E E)).symm

private theorem rTensorCompact_bijective (hφ : Function.Injective φ)
    (hrange : Set.range φ = compactOperator A F F) :
    Function.Bijective
      (rTensorCompact (E := E) fun b ↦ hrange.subset (Set.mem_range_self b)) := by
  set ρ := rTensorCompact (E := E) fun b ↦ hrange.subset (Set.mem_range_self b)
  have hcoe (S : (compactOperatorIdeal Bᵐᵒᵖ E).toNonUnitalStarSubalgebra) :
      (ρ S : AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ)) =
        rTensor φ (S : AdjointableMap Bᵐᵒᵖ E E) := (rfl)
  have hinj : Function.Injective ρ := fun S S' h ↦ Subtype.ext <| rTensor_injective hφ <| by
    rw [← hcoe, ← hcoe, h]
  refine ⟨hinj, fun T ↦ ?_⟩
  let g : (compactOperatorIdeal Bᵐᵒᵖ E).toNonUnitalStarSubalgebra →ₗ[ℂ]
      AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) :=
    { toFun S := rTensor φ (S : AdjointableMap Bᵐᵒᵖ E E)
      map_add' S S' := rTensor_add (S : AdjointableMap Bᵐᵒᵖ E E) (S' : AdjointableMap Bᵐᵒᵖ E E)
      map_smul' c S := rTensor_smul c (S : AdjointableMap Bᵐᵒᵖ E E) }
  have hg : Isometry g :=
    isometry_subtypeVal.comp (NonUnitalStarAlgHom.isometry ρ hinj)
  have hle := compactOperator_subset_of_surjective (fun S hS ↦ hrange.superset hS)
    (LinearMap.range g) hg.isClosedEmbedding.isClosed_range
    (fun _ ⟨S, hS⟩ ↦ ⟨star S, by
      rw [← hS]
      exact (adjoint_rTensor (S : AdjointableMap Bᵐᵒᵖ E E)).symm⟩)
    fun x x' b ↦ ⟨⟨rankOne Bᵐᵒᵖ (op b • x) x',
      (TwoSidedIdeal.mem_toNonUnitalStarSubalgebra _).mpr <| mem_compactOperatorIdeal.mpr
        (rankOne_mem_compactOperator (op b • x) x')⟩, rfl⟩
  obtain ⟨S, hS⟩ := hle <| mem_compactOperatorIdeal.mp <|
    (TwoSidedIdeal.mem_toNonUnitalStarSubalgebra _).mp T.property
  exact ⟨S, Subtype.ext ((hcoe S).trans hS)⟩

variable (φ) in
/-- **Module-compact operators on an interior tensor product.** If the left action `φ` is injective
with image `K_A(F)`, then `T ↦ T ⊗ 1` is a `⋆`-isomorphism `K_B(E) ≅ K_A(E ⊗_B F)`. -/
noncomputable def compactOperatorStarAlgEquiv (hφ : Function.Injective φ)
    (hrange : Set.range φ = compactOperator A F F) :
    compactOperatorIdeal Bᵐᵒᵖ E ≃⋆ₐ[ℂ] compactOperatorIdeal A (InteriorTensorProduct E φ) :=
  ((compactOperatorIdeal Bᵐᵒᵖ E).toNonUnitalStarSubalgebraEquiv.trans
      (StarAlgEquiv.ofBijective _ (rTensorCompact_bijective hφ hrange))).trans
    (compactOperatorIdeal A (InteriorTensorProduct E φ)).toNonUnitalStarSubalgebraEquiv.symm

variable (φ) in
@[simp]
theorem coe_compactOperatorStarAlgEquiv_apply (hφ : Function.Injective φ)
    (hrange : Set.range φ = compactOperator A F F) (T : compactOperatorIdeal Bᵐᵒᵖ E) :
    (compactOperatorStarAlgEquiv φ hφ hrange T :
        AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ)) =
      rTensor φ (T : AdjointableMap Bᵐᵒᵖ E E) := by
  refine (TwoSidedIdeal.coe_toNonUnitalStarSubalgebraEquiv_symm_apply _ _).trans ?_
  exact congrArg (rTensor φ) (TwoSidedIdeal.coe_toNonUnitalStarSubalgebraEquiv_apply _ T)

end InteriorTensorProduct

end TauCeti
