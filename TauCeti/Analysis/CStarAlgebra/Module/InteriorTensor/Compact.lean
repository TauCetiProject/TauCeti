/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact.Range
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.TmulLeft
import TauCeti.Analysis.CStarAlgebra.Module.Factorization
import TauCeti.Analysis.CStarAlgebra.Quotient
import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Prod

/-!
# Module-compact operators on interior tensor products

Let `E` be a right Hilbert `B`-module and `(F, φ)` a Hilbert `A`-module with a left action
`φ : B →⋆ₙₐ[ℂ] L_A(F)`. Through the adjointable maps `x ⊗ · : F → E ⊗_B F` of
`TauCeti.InteriorTensorProduct.tmulLeft`, a rank-one operator of `E` factors as
`θ_{x b, y} ⊗ 1 = (x ⊗ ·) φ(b) (y ⊗ ·)*`. So if `B` acts on `F` by module-compact operators,
`T ⊗ 1` is module-compact for every module-compact `T`. For the action of `B` on a C⋆-algebra `C`
through a `⋆`-homomorphism `B → C` this makes the change of coefficients of Kasparov cycles
possible. If the image of `φ` contains `K_A(F)`, every module-compact operator
`E ⊗_B F → E' ⊗_B F` is of the form `T ⊗ 1`: on `E ⊕ E'` this follows from the closed range of the
`⋆`-homomorphism `T ↦ T ⊗ 1`, and a corner of the lift gives `T`. If `φ` is an isomorphism of `B`
onto `K_A(F)`, then `T ↦ T ⊗ 1` is a `⋆`-isomorphism `K_B(E) ≅ K_A(E ⊗_B F)` (Lance,
Proposition 4.7), also when `F` is not complete.

## Main declarations

* `TauCeti.InteriorTensorProduct.rTensor_rankOne_op_smul`: the factorization of
  `θ_{x b, y} ⊗ 1`.
* `TauCeti.InteriorTensorProduct.rTensor_mem_compactOperator`: `T ⊗ 1` is module-compact when `T`
  is and `B` acts by module-compact operators.
* `NonUnitalStarAlgHom.compactOperatorStarAlgEquiv`: the `⋆`-isomorphism
  `K_B(E) ≅ K_A(E ⊗_B F)`, `T ↦ T ⊗ 1`, when `φ` is an isomorphism of `B` onto `K_A(F)`.
* `TauCeti.InteriorTensorProduct.rTensor_rankOne_op_smul_of_eq_rankOne`:
  `θ_{x b, x'} ⊗ 1 = θ_{x ⊗ y, x' ⊗ y'}` when `φ b = θ_{y, y'}`.
* `TauCeti.InteriorTensorProduct.exists_rTensor_eq_of_mem_compactOperator`: every module-compact
  operator `E ⊗_B F → E' ⊗_B F` is `T ⊗ 1` with `T` module-compact when the image of `φ` contains
  `K_A(F)`.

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

omit [CompleteSpace F] in
/-- `θ_{x b, x'} ⊗ 1` on an elementary tensor: `u ⊗ v ↦ x ⊗ φ(b) φ(⟨x', u⟩) v`. -/
theorem rTensor_rankOne_op_smul_tmul (b : B) (x : E') (x' u : E) (v : F) :
    rTensor φ (AdjointableMap.rankOne Bᵐᵒᵖ (op b • x) x') (tmul E φ u v) =
      tmul E' φ x (φ b (φ (unop (inner Bᵐᵒᵖ x' u)) v)) := by
  rw [rTensor_tmul, rankOne_apply, ← op_smul_tmul, ← op_smul_tmul, op_unop]

omit [CompleteSpace F] in
/-- `θ_{x b, x'} ⊗ 1 = θ_{x ⊗ y, x' ⊗ y'}` when `φ b = θ_{y, y'}`. -/
theorem rTensor_rankOne_op_smul_of_eq_rankOne {b : B} {y y' : F} (hb : φ b = rankOne A y y')
    (x : E') (x' : E) :
    rTensor φ (rankOne Bᵐᵒᵖ (op b • x) x') = rankOne A (tmul E' φ x y) (tmul E φ x' y') :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun u v ↦ by
    simp only [AdjointableMap.toContinuousLinearMap_apply]
    rw [rTensor_rankOne_op_smul_tmul]
    simp [AdjointableMap.rankOne_apply, hb]

omit [CompleteSpace F] in
/-- A closed submodule of operators on `E ⊗_B F` that contains every `θ_{x b, x'} ⊗ 1` contains
all module-compact operators when the image of `φ` contains `K_A(F)`. -/
private theorem compactOperator_le_of_compactOperator_subset_range
    (hφ : ∀ T ∈ compactOperator A F F, ∃ b, φ b = T)
    (R : Submodule ℂ
      (AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ)))
    (hR : IsClosed (R : Set (AdjointableMap A (InteriorTensorProduct E φ)
      (InteriorTensorProduct E φ))))
    (hmem : ∀ (x x' : E) (b : B), rTensor φ (rankOne Bᵐᵒᵖ (op b • x) x') ∈ R) :
    compactOperator A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) ≤ R := by
  have hdense : Dense (Submodule.span ℂ (Set.range fun p : E × F ↦ tmul E φ p.1 p.2) :
      Set (InteriorTensorProduct E φ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 (topologicalClosure_span_range_tmul E φ)
  -- Elementary tensors span a dense subspace, and `θ_{x ⊗ y, x' ⊗ y'} = θ_{x b, x'} ⊗ 1` for any
  -- `b` with `φ b = θ_{y, y'}`.
  refine compactOperator_le_of_dense_span hR hdense hdense ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩ _ ⟨⟨x', y'⟩, rfl⟩
  obtain ⟨b, hb⟩ := hφ _ (rankOne_mem_compactOperator (A := A) y y')
  rw [← rTensor_rankOne_op_smul_of_eq_rankOne hb]
  exact hmem x x' b

/-- A shortcut instance, which keeps instance search on compact operator ideals fast. -/
noncomputable local instance : NonUnitalCStarAlgebra (compactOperatorIdeal Bᵐᵒᵖ E) :=
  TwoSidedIdeal.nonUnitalCStarAlgebra _

omit [CompleteSpace F] in
/-- The diagonal case of `exists_rTensor_eq_of_mem_compactOperator`: the image of the
`⋆`-homomorphism `K_B(E) → L_A(E ⊗_B F)`, `T ↦ T ⊗ 1`, is closed. -/
private theorem exists_rTensor_eq_of_mem_compactOperator_self
    (hφ : ∀ T ∈ compactOperator A F F, ∃ b, φ b = T)
    {T : AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ)}
    (hT : T ∈ compactOperator A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ)) :
    ∃ S ∈ compactOperator Bᵐᵒᵖ E E, rTensor φ S = T := by
  have hf (S : compactOperatorIdeal Bᵐᵒᵖ E) :
      (compactOperatorIdeal Bᵐᵒᵖ E).starAlgHom.rTensorAction φ S =
        rTensor φ (S : AdjointableMap Bᵐᵒᵖ E E) := by
    rw [NonUnitalStarAlgHom.rTensorAction_apply, TwoSidedIdeal.starAlgHom_apply]
  have hle := compactOperator_le_of_compactOperator_subset_range hφ
    (LinearMap.ofClass ((compactOperatorIdeal Bᵐᵒᵖ E).starAlgHom.rTensorAction φ)).range
    (by
      rw [LinearMap.coe_range, LinearMap.coe_ofClass]
      exact ((compactOperatorIdeal Bᵐᵒᵖ E).starAlgHom.rTensorAction φ).isClosed_setRange)
    fun x x' b ↦ by
      rw [LinearMap.mem_range', LinearMap.coe_ofClass]
      exact ⟨rankOneIdeal Bᵐᵒᵖ (op b • x) x', by rw [hf, coe_rankOneIdeal]⟩
  have h := hle hT
  rw [LinearMap.mem_range', LinearMap.coe_ofClass] at h
  obtain ⟨S, hS⟩ := h
  refine ⟨S, mem_compactOperatorIdeal.mp S.property, ?_⟩
  rw [← hf]
  exact hS

omit [CompleteSpace F] in
/-- **Module-compact operators between interior tensor products are of the form `T ⊗ 1`.** If the
image of `φ` contains `K_A(F)`, every module-compact operator `E ⊗_B F → E' ⊗_B F` is `T ⊗ 1` for
a module-compact operator `T : E → E'`. -/
theorem exists_rTensor_eq_of_mem_compactOperator
    (hφ : ∀ T ∈ compactOperator A F F, ∃ b, φ b = T)
    {T : AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ)}
    (hT : T ∈ compactOperator A (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ)) :
    ∃ S ∈ compactOperator Bᵐᵒᵖ E E', rTensor φ S = T := by
  -- Lift the operator `(x, x') ↦ (0, T x)` of `(E ⊕ E') ⊗_B F` and compress the lift.
  obtain ⟨S, hS, h⟩ := exists_rTensor_eq_of_mem_compactOperator_self hφ
    (T := (rTensor φ (inr Bᵐᵒᵖ E E')).comp (T.comp (rTensor φ (inl Bᵐᵒᵖ E E')).adjoint))
    (comp_mem_compactOperator_left _ (comp_mem_compactOperator_right hT _))
  refine ⟨(inr Bᵐᵒᵖ E E').adjoint.comp (S.comp (inl Bᵐᵒᵖ E E')),
    comp_mem_compactOperator_left _ (comp_mem_compactOperator_right hS _), ?_⟩
  rw [rTensor_comp, rTensor_comp, h, adjoint_rTensor, AdjointableMap.comp_assoc,
    AdjointableMap.comp_assoc, ← rTensor_comp, adjoint_inl_comp_inl, rTensor_id,
    AdjointableMap.comp_id, ← AdjointableMap.comp_assoc, ← rTensor_comp, adjoint_inr_comp_inr,
    rTensor_id, AdjointableMap.id_comp]

end InteriorTensorProduct

open AdjointableMap InteriorTensorProduct

omit [CompleteSpace F] in
/-- If `φ` is injective with image `K_A(F)`, `T ⊗ 1` is module-compact for every module-compact
`T`, also when `F` is not complete. The `b` for which `θ_{x b, x'} ⊗ 1` is module-compact form a
closed subspace of `B`. Its image under the isometry `φ` is closed and contains every rank-one
operator, since `θ_{x b, x'} ⊗ 1 = θ_{x ⊗ y, x' ⊗ y'}` when `φ b = θ_{y, y'}`. So it contains
`K_A(F) = φ(B)`. -/
private theorem rTensor_mem_compactOperator_of_range_eq [CompleteSpace E] [CompleteSpace E']
    (hφ : Function.Injective φ) (hrange : Set.range φ = compactOperator A F F)
    {T : AdjointableMap Bᵐᵒᵖ E E'} (hT : T ∈ compactOperator Bᵐᵒᵖ E E') :
    rTensor φ T ∈ compactOperator A (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ) := by
  have hV (x : E') (x' : E) (b : B) : rTensor φ (rankOne Bᵐᵒᵖ (op b • x) x') ∈
      compactOperator A (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ) := by
    let L : B →ₗ[ℂ] AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ) :=
      { toFun := fun b ↦ rTensor φ (rankOne Bᵐᵒᵖ (op b • x) x')
        map_add' := fun b b' ↦ by
          rw [op_add, CStarModule.add_smul, rankOne_add_left, rTensor_add]
        map_smul' := fun c b ↦ by
          rw [op_smul, (CStarModule.isScalarTower Bᵐᵒᵖ E').smul_assoc, rankOne_smul_left,
            InteriorTensorProduct.rTensor_smul, RingHom.id_apply] }
    have hL (b : B) : L b = rTensor φ (rankOne Bᵐᵒᵖ (op b • x) x') := rfl
    have hLc : Continuous L :=
      AddMonoidHomClass.continuous_of_bound L (‖x‖ * ‖x'‖) fun b ↦ by
        rw [hL]
        calc ‖rTensor φ (rankOne Bᵐᵒᵖ (op b • x) x')‖ ≤ ‖op b • x‖ * ‖x'‖ :=
              (norm_rTensor_le _).trans (norm_rankOne_le _ _)
          _ ≤ ‖b‖ * ‖x‖ * ‖x'‖ := by
              gcongr
              simpa only [MulOpposite.norm_op] using CStarModule.norm_smul_le (op b) x
          _ = ‖x‖ * ‖x'‖ * ‖b‖ := by ring
    set V := (compactOperator A (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ)).comap L
    have hW : IsClosed ((V.map (LinearMap.ofClass φ) : Submodule ℂ (AdjointableMap A F F)) :
        Set (AdjointableMap A F F)) := by
      rw [Submodule.map_coe, LinearMap.coe_ofClass]
      exact (φ.isometry_adjointableMap hφ).isClosedEmbedding.isClosedMap _
        (isClosed_compactOperator.preimage hLc)
    have hle := (compactOperator_le_iff hW).2 fun y y' ↦ by
      obtain ⟨b, hb⟩ := hrange.superset (rankOne_mem_compactOperator y y')
      refine Submodule.mem_map.mpr ⟨b, Submodule.mem_comap.mpr ?_, by
        rw [LinearMap.coe_ofClass]
        exact hb⟩
      rw [hL, rTensor_rankOne_op_smul_of_eq_rankOne hb]
      exact rankOne_mem_compactOperator _ _
    obtain ⟨b', hb', hbb'⟩ := Submodule.mem_map.mp (hle (hrange.subset (Set.mem_range_self b)))
    rw [LinearMap.coe_ofClass] at hbb'
    rw [← hφ hbb', ← hL]
    exact Submodule.mem_comap.mp hb'
  refine AdjointableMap.map_mem_compactOperator (σ := .id ℂ)
    { toFun := rTensor φ
      map_add' := rTensor_add
      map_smul' := rTensor_smul } continuous_rTensor (fun x y ↦ ?_) hT
  obtain ⟨z, hz, -⟩ := CStarModule.existsUnique_inner_self_smul_eq (A := Bᵐᵒᵖ) x
  rw [LinearMap.coe_mk, AddHom.coe_mk, ← hz, ← op_unop (inner Bᵐᵒᵖ z z)]
  exact hV z y _

variable [CompleteSpace E]

/-- A shortcut instance, which keeps instance search on compact operator ideals fast. -/
noncomputable local instance : NonUnitalCStarAlgebra (compactOperatorIdeal Bᵐᵒᵖ E) :=
  TwoSidedIdeal.nonUnitalCStarAlgebra _

omit [CompleteSpace F] in
variable (φ) in
/-- **Module-compact operators on an interior tensor product.** If the left action `φ` is injective
with image `K_A(F)`, then `T ↦ T ⊗ 1` is a `⋆`-isomorphism `K_B(E) ≅ K_A(E ⊗_B F)`. -/
noncomputable def _root_.NonUnitalStarAlgHom.compactOperatorStarAlgEquiv
    (hφ : Function.Injective φ) (hrange : Set.range φ = compactOperator A F F) :
    compactOperatorIdeal Bᵐᵒᵖ E ≃⋆ₐ[ℂ] compactOperatorIdeal A (InteriorTensorProduct E φ) :=
  ((compactOperatorIdeal Bᵐᵒᵖ E).starAlgHom.rTensorAction φ).compactOperatorIdealEquivOfInjective
    (fun S S' h ↦ Subtype.ext <| rTensor_injective hφ <| by
      simpa only [NonUnitalStarAlgHom.rTensorAction_apply, TwoSidedIdeal.starAlgHom_apply] using h)
    (fun S ↦ by
      rw [NonUnitalStarAlgHom.rTensorAction_apply, TwoSidedIdeal.starAlgHom_apply]
      exact rTensor_mem_compactOperator_of_range_eq hφ hrange
        (mem_compactOperatorIdeal.mp S.property))
    fun T hT ↦ by
      obtain ⟨S, hS, h⟩ := exists_rTensor_eq_of_mem_compactOperator
        (fun T hT ↦ hrange.superset hT) hT
      refine ⟨⟨S, mem_compactOperatorIdeal.mpr hS⟩, ?_⟩
      rw [NonUnitalStarAlgHom.rTensorAction_apply, TwoSidedIdeal.starAlgHom_apply]
      exact h

omit [CompleteSpace F] in
variable (φ) in
@[simp]
theorem _root_.NonUnitalStarAlgHom.coe_compactOperatorStarAlgEquiv_apply
    (hφ : Function.Injective φ) (hrange : Set.range φ = compactOperator A F F)
    (T : compactOperatorIdeal Bᵐᵒᵖ E) :
    (φ.compactOperatorStarAlgEquiv hφ hrange T :
        AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ)) =
      rTensor φ (T : AdjointableMap Bᵐᵒᵖ E E) :=
  (NonUnitalStarAlgHom.coe_compactOperatorIdealEquivOfInjective_apply _ _ _ _ T).trans <| by
    rw [NonUnitalStarAlgHom.rTensorAction_apply, TwoSidedIdeal.starAlgHom_apply]

end TauCeti
