/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Induced
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Lift
import TauCeti.Analysis.CStarAlgebra.Module.Factorization
import TauCeti.Topology.Algebra.Module.Span

/-!
# Module-compact operators and countable generation of interior tensor products

Let `E` be a right Hilbert `B`-module and `(F, φ)` a Hilbert `A`-module with a left action
`φ : B →⋆ₙₐ[ℂ] L_A(F)`. A vector `x : E` gives the adjointable map `y ↦ x ⊗ y` from `F` to
`E ⊗_B F`, whose adjoint is `x' ⊗ y ↦ φ ⟨x, x'⟩ y`. Through these maps a rank-one operator of `E`
factors as `θ_{x b, y} ⊗ 1 = (x ⊗ ·) φ(b) (y ⊗ ·)*`. So if `B` acts on `F` by module-compact
operators, `T ⊗ 1` is module-compact for every module-compact `T`. For the action of `B` on a
C⋆-algebra `C` through a `⋆`-homomorphism `B → C` this makes the change of coefficients of
Kasparov cycles possible.

The interior tensor product of two countably generated modules is countably generated.

## Main declarations

* `TauCeti.InteriorTensorProduct.tmulLeft φ x`: the adjointable map `y ↦ x ⊗ y`, with
  `adjoint_tmulLeft_tmul` and `adjoint_tmulLeft_comp_tmulLeft`.
* `TauCeti.InteriorTensorProduct.rTensor_rankOne_op_smul`: the factorization of
  `θ_{x b, y} ⊗ 1`.
* `TauCeti.InteriorTensorProduct.rTensor_mem_compactOperator`: `T ⊗ 1` is module-compact when `T`
  is and `B` acts by module-compact operators.
* `TauCeti.InteriorTensorProduct.isCountablyGenerated`: countable generation of `E ⊗_B F`.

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

variable (φ) in
/-- The bilinear map `(x', y) ↦ φ ⟨x, x'⟩ y`. -/
private noncomputable def contract (x : E) : E →ₗ[ℂ] F →ₗ[ℂ] F :=
  LinearMap.mk₂ ℂ (fun x' y ↦ φ (unop (inner Bᵐᵒᵖ x x')) y)
    (fun x₁ x₂ y ↦ by simp) (fun c x' y ↦ by simp)
    (fun x' y₁ y₂ ↦ map_add _ _ _) (fun c x' y ↦ map_smul _ _ _)

omit [StarOrderedRing A] [StarOrderedRing B] [CompleteSpace F] in
private theorem contract_apply (x x' : E) (y : F) :
    contract φ x x' y = φ (unop (inner Bᵐᵒᵖ x x')) y := by
  simp [contract]

omit [CompleteSpace F] in
private theorem inner_contract (x : E) (y : F) (t : E ⊗[ℂ] F) :
    inner A y (TensorProduct.lift (contract φ x) t) = inner A (tmul E φ x y) (ofTensor E φ t) := by
  rw [← ofTensor_tmul, inner_ofTensor_ofTensor]
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, CStarModule.inner_add_right, h₁, h₂]
  | tmul x' y' => rw [TensorProduct.lift.tmul, contract_apply, innerForm_tmul_tmul]

private theorem norm_lift_contract_le (x : E) (t : E ⊗[ℂ] F) :
    ‖TensorProduct.lift (contract φ x) t‖ ≤ ‖x‖ * ‖ofTensor E φ t‖ := by
  set w := TensorProduct.lift (contract φ x) t with hw
  obtain h | h := (norm_nonneg w).eq_or_lt'
  · rw [h]; positivity
  refine le_of_mul_le_mul_left ?_ h
  calc ‖w‖ * ‖w‖ = ‖inner A (tmul E φ x w) (ofTensor E φ t)‖ := by
        rw [← inner_contract, ← hw, ← CStarModule.norm_sq_eq A (x := w), sq]
    _ ≤ ‖x‖ * ‖w‖ * ‖ofTensor E φ t‖ :=
        (CStarModule.norm_inner_le (A := A) (InteriorTensorProduct E φ)).trans <|
          mul_le_mul_of_nonneg_right (norm_tmul_le _ _) (norm_nonneg _)
    _ = ‖w‖ * (‖x‖ * ‖ofTensor E φ t‖) := by ring

variable (φ) in
/-- The adjointable map `y ↦ x ⊗ y` from `F` to `E ⊗_B F` given by a vector `x : E`. Its adjoint is
`x' ⊗ y ↦ φ ⟨x, x'⟩ y` (`adjoint_tmulLeft_tmul`). -/
noncomputable def tmulLeft (x : E) : AdjointableMap A F (InteriorTensorProduct E φ) where
  toContinuousLinearMap := LinearMap.mkContinuous
    { toFun := tmul E φ x
      map_add' := tmul_add x
      map_smul' c y := tmul_smul c x y } ‖x‖ (norm_tmul_le x)
  adjoint' := lift (contract φ x) ‖x‖ (norm_lift_contract_le x)
  inner_map_eq' y z := by
    refine induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) fun t ↦ ?_
    rw [lift_ofTensor, inner_contract, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]

@[simp]
theorem tmulLeft_apply (x : E) (y : F) : tmulLeft φ x y = tmul E φ x y := (rfl)

@[simp]
theorem adjoint_tmulLeft_tmul (x x' : E) (y : F) :
    (tmulLeft φ x).adjoint (tmul E φ x' y) = φ (unop (inner Bᵐᵒᵖ x x')) y := by
  refine (AdjointableMap.adjoint_mk_apply ..).trans ?_
  rw [lift_tmul, contract_apply]

theorem norm_tmulLeft_le (x : E) : ‖tmulLeft φ x‖ ≤ ‖x‖ :=
  AdjointableMap.opNorm_le_bound _ (norm_nonneg x) (norm_tmul_le x)

theorem tmulLeft_add (x x' : E) : tmulLeft φ (x + x') = tmulLeft φ x + tmulLeft φ x' :=
  AdjointableMap.ext fun y ↦ by simp [add_tmul]

theorem tmulLeft_smul (c : ℂ) (x : E) : tmulLeft φ (c • x) = c • tmulLeft φ x :=
  AdjointableMap.ext fun y ↦ by simp [smul_tmul']

/-- The inner product in terms of the maps `y ↦ x ⊗ y`: `(x ⊗ ·)* (x' ⊗ ·) = φ ⟨x, x'⟩`. -/
@[simp]
theorem adjoint_tmulLeft_comp_tmulLeft (x x' : E) :
    (tmulLeft φ x).adjoint.comp (tmulLeft φ x') = φ (unop (inner Bᵐᵒᵖ x x')) :=
  AdjointableMap.ext fun y ↦ by simp

/-- `(T ⊗ 1) (x ⊗ ·) = T x ⊗ ·`. -/
@[simp]
theorem rTensor_comp_tmulLeft [CompleteSpace E] [CompleteSpace E'] (T : AdjointableMap Bᵐᵒᵖ E E')
    (x : E) : (rTensor φ T).comp (tmulLeft φ x) = tmulLeft φ (T x) :=
  AdjointableMap.ext fun y ↦ by simp

/-! ### Module-compact operators -/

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
  let L : AdjointableMap Bᵐᵒᵖ E E' →ₗ[ℂ]
      AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ) :=
    { toFun := rTensor φ
      map_add' := rTensor_add
      map_smul' := rTensor_smul }
  refine (AdjointableMap.compactOperator_le_iff (p := (AdjointableMap.compactOperator A
    (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ)).comap L)
      (AdjointableMap.isClosed_compactOperator.preimage continuous_rTensor)).2 (fun x y ↦ ?_) hT
  obtain ⟨z, hz, -⟩ := CStarModule.existsUnique_inner_self_smul_eq (A := Bᵐᵒᵖ) x
  simp only [Submodule.mem_comap, L, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← hz, ← op_unop (inner Bᵐᵒᵖ z z), rTensor_rankOne_op_smul]
  exact AdjointableMap.comp_mem_compactOperator_left _
    (AdjointableMap.comp_mem_compactOperator_right (hφ _) _)

/-! ### Countable generation -/

omit [CompleteSpace E] [CompleteSpace E'] in
/-- The interior tensor product of two countably generated modules is countably generated, by the
tensors of the generators. -/
theorem isCountablyGenerated (hE : IsCountablyGenerated Bᵐᵒᵖ E)
    (hF : IsCountablyGenerated A F) : IsCountablyGenerated A (InteriorTensorProduct E φ) := by
  obtain ⟨s, hs, hsd⟩ := isCountablyGenerated_iff.1 hE
  obtain ⟨t, ht, htd⟩ := isCountablyGenerated_iff.1 hF
  refine isCountablyGenerated_of_topologicalClosure_eq_top
    (hs.image2 ht (tmul E φ)) (eq_top_iff.2 ?_)
  set P := (Submodule.span ℂ {z | ∃ a : A, ∃ x ∈ Set.image2 (tmul E φ) s t,
    a • x = z}).topologicalClosure
  have hPc : IsClosed (P : Set (InteriorTensorProduct E φ)) :=
    Submodule.isClosed_topologicalClosure _
  -- first `x ⊗ y ∈ P` for a generator `x` and every `y`, then for every `x`
  have h₁ (x : E) (hx : x ∈ s) (y : F) : tmul E φ x y ∈ P := by
    refine (map_continuous (tmulLeft φ x)).apply_mem_of_dense_span htd hPc ?_ y
    rintro _ ⟨a, y, hy, rfl⟩
    exact Submodule.le_topologicalClosure _ <| Submodule.subset_span
      ⟨a, _, Set.mem_image2_of_mem hx hy, coeff_smul_tmul a x y⟩
  have h₂ (x : E) (y : F) : tmul E φ x y ∈ P := by
    rw [← tmulRight_apply]
    refine (tmulRight E φ y).continuous.apply_mem_of_dense_span hsd hPc ?_ x
    rintro _ ⟨b, x, hx, rfl⟩
    rw [tmulRight_apply, ← op_unop b, op_smul_tmul]
    exact h₁ x hx _
  rw [← topologicalClosure_span_range_tmul E φ]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hPc
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact h₂ x y

end InteriorTensorProduct

end TauCeti
