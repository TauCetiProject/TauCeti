/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.TmulLeft
import TauCeti.Analysis.CStarAlgebra.Module.Factorization
import TauCeti.Analysis.CStarAlgebra.Quotient
import TauCeti.Topology.Algebra.Module.Span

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
* `NonUnitalStarAlgHom.compactOperatorStarAlgEquiv`: the `⋆`-isomorphism
  `K_B(E) ≅ K_A(E ⊗_B F)`, `T ↦ T ⊗ 1`, when `φ` is an isomorphism of `B` onto `K_A(F)`.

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

/-- A closed submodule of operators on `E ⊗_B F` that contains every `θ_{x b, x'} ⊗ 1` contains
all module-compact operators when the image of `φ` contains `K_A(F)`. -/
private theorem compactOperator_subset_of_surjective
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
  have helem (x x' : E) (y y' : F) :
      rankOne A (tmul E φ x y) (tmul E φ x' y') ∈ R := by
    obtain ⟨b, hb⟩ := hφ _ (rankOne_mem_compactOperator (A := A) y y')
    have h : rankOne A (tmul E φ x y) (tmul E φ x' y') =
        rTensor φ (rankOne Bᵐᵒᵖ (op b • x) x') := by
      rw [rTensor_rankOne_op_smul, hb, rankOne_comp, adjoint_adjoint, comp_rankOne, tmulLeft_apply,
        tmulLeft_apply]
    rw [h]
    exact hmem x x' b
  -- Both arguments of `θ_{z, w}` are reached from elementary tensors by continuity.
  refine (compactOperator_le_iff hR).mpr fun z w ↦ ?_
  have hz (z : InteriorTensorProduct E φ) (x' : E) (y' : F) :
      rankOne A z (tmul E φ x' y') ∈ R := by
    have h := ((rankOneSL A _ _).flip (tmul E φ x' y')).continuous.apply_mem_of_dense_span
      hdense hR (by
        rintro _ ⟨⟨x, y⟩, rfl⟩
        rw [ContinuousLinearMap.flip_apply, rankOneSL_apply]
        exact helem x x' y y') z
    rwa [ContinuousLinearMap.flip_apply, rankOneSL_apply] at h
  have h := (rankOneSL A _ _ z).continuous.apply_mem_of_dense_span hdense hR (by
    rintro _ ⟨⟨x', y'⟩, rfl⟩
    rw [rankOneSL_apply]
    exact hz z x' y') w
  rwa [rankOneSL_apply] at h

/-- `T ↦ T ⊗ 1` on the module-compact operators of `E`, as a map to the adjointable operators of
`E ⊗_B F`. -/
private noncomputable def rTensorCompactAux :
    (compactOperatorIdeal Bᵐᵒᵖ E).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ]
      AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) :=
  (NonUnitalStarAlgHom.ofClass (rTensorStarAlgHom E φ)).comp
    (NonUnitalStarSubalgebraClass.subtype _)

omit [CompleteSpace F] in
private theorem rTensorCompactAux_apply
    (S : (compactOperatorIdeal Bᵐᵒᵖ E).toNonUnitalStarSubalgebra) :
    rTensorCompactAux (φ := φ) S = rTensor φ (S : AdjointableMap Bᵐᵒᵖ E E) :=
  rTensorStarAlgHom_apply _

/-- `T ↦ T ⊗ 1` between the module-compact operators, when `B` acts by module-compact
operators. -/
private noncomputable def rTensorCompact (hφ : ∀ b, φ b ∈ compactOperator A F F) :
    (compactOperatorIdeal Bᵐᵒᵖ E).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ]
      (compactOperatorIdeal A (InteriorTensorProduct E φ)).toNonUnitalStarSubalgebra :=
  rTensorCompactAux.codRestrict _ fun S ↦ by
    rw [TwoSidedIdeal.mem_toNonUnitalStarSubalgebra, mem_compactOperatorIdeal,
      rTensorCompactAux_apply]
    exact rTensor_mem_compactOperator hφ <| mem_compactOperatorIdeal.mp <|
      (TwoSidedIdeal.mem_toNonUnitalStarSubalgebra _).mp S.property

private theorem coe_rTensorCompact_apply (hφ : ∀ b, φ b ∈ compactOperator A F F)
    (S : (compactOperatorIdeal Bᵐᵒᵖ E).toNonUnitalStarSubalgebra) :
    (rTensorCompact hφ S : AdjointableMap A (InteriorTensorProduct E φ)
      (InteriorTensorProduct E φ)) = rTensor φ (S : AdjointableMap Bᵐᵒᵖ E E) :=
  (NonUnitalStarAlgHom.coe_codRestrict _ _ _ _).trans (rTensorCompactAux_apply S)

private theorem rTensorCompact_bijective (hφ : Function.Injective φ)
    (hrange : Set.range φ = compactOperator A F F) :
    Function.Bijective
      (rTensorCompact (E := E) fun b ↦ hrange.subset (Set.mem_range_self b)) := by
  have hg : Function.Injective (rTensorCompactAux (E := E) (φ := φ)) := fun S S' h ↦
    Subtype.ext <| rTensor_injective hφ <| by
      rw [← rTensorCompactAux_apply, ← rTensorCompactAux_apply, h]
  refine ⟨(NonUnitalStarAlgHom.injective_codRestrict _ _ _).2 hg, fun T ↦ ?_⟩
  have hle := compactOperator_subset_of_surjective (fun S hS ↦ hrange.superset hS)
    (rTensorCompactAux (E := E) (φ := φ)).range.toSubmodule
    (by simpa using (rTensorCompactAux (E := E) (φ := φ)).isClosed_setRange) fun x x' b ↦
      (NonUnitalStarAlgHom.mem_range _).2 ⟨⟨rankOne Bᵐᵒᵖ (op b • x) x',
        (TwoSidedIdeal.mem_toNonUnitalStarSubalgebra _).mpr <| mem_compactOperatorIdeal.mpr
          (rankOne_mem_compactOperator (op b • x) x')⟩, rTensorCompactAux_apply _⟩
  obtain ⟨S, hS⟩ := (NonUnitalStarAlgHom.mem_range _).1 <| hle <| mem_compactOperatorIdeal.mp <|
    (TwoSidedIdeal.mem_toNonUnitalStarSubalgebra _).mp T.property
  refine ⟨S, Subtype.ext ?_⟩
  rw [coe_rTensorCompact_apply, ← rTensorCompactAux_apply]
  exact hS

end InteriorTensorProduct

open AdjointableMap InteriorTensorProduct

variable [CompleteSpace E]

variable (φ) in
/-- **Module-compact operators on an interior tensor product.** If the left action `φ` is injective
with image `K_A(F)`, then `T ↦ T ⊗ 1` is a `⋆`-isomorphism `K_B(E) ≅ K_A(E ⊗_B F)`. -/
noncomputable def _root_.NonUnitalStarAlgHom.compactOperatorStarAlgEquiv
    (hφ : Function.Injective φ) (hrange : Set.range φ = compactOperator A F F) :
    compactOperatorIdeal Bᵐᵒᵖ E ≃⋆ₐ[ℂ] compactOperatorIdeal A (InteriorTensorProduct E φ) :=
  ((compactOperatorIdeal Bᵐᵒᵖ E).toNonUnitalStarSubalgebraEquiv.trans
      (StarAlgEquiv.ofBijective _ (rTensorCompact_bijective hφ hrange))).trans
    (compactOperatorIdeal A (InteriorTensorProduct E φ)).toNonUnitalStarSubalgebraEquiv.symm

variable (φ) in
@[simp]
theorem _root_.NonUnitalStarAlgHom.coe_compactOperatorStarAlgEquiv_apply
    (hφ : Function.Injective φ) (hrange : Set.range φ = compactOperator A F F)
    (T : compactOperatorIdeal Bᵐᵒᵖ E) :
    (φ.compactOperatorStarAlgEquiv hφ hrange T :
        AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ)) =
      rTensor φ (T : AdjointableMap Bᵐᵒᵖ E E) := by
  rw [NonUnitalStarAlgHom.compactOperatorStarAlgEquiv, StarAlgEquiv.trans_apply,
    StarAlgEquiv.trans_apply, TwoSidedIdeal.coe_toNonUnitalStarSubalgebraEquiv_symm_apply,
    StarAlgEquiv.ofBijective_apply, coe_rTensorCompact_apply,
    TwoSidedIdeal.coe_toNonUnitalStarSubalgebraEquiv_apply]

end TauCeti
