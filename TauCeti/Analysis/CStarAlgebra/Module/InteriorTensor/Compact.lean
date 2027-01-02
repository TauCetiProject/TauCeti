/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact.Range
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.TmulLeft
import TauCeti.Analysis.CStarAlgebra.Module.Factorization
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
  `K_B(E) ≅ K_A(E ⊗_B F)`, `T ↦ T ⊗ 1`, when `φ` is an isomorphism of `B` onto `K_A(F)`, with
  `coe_compactOperatorStarAlgEquiv_apply` and, for its inverse,
  `rTensor_compactOperatorStarAlgEquiv_symm`.
* `TauCeti.InteriorTensorProduct.rTensor_rankOne_tmul`,
  `TauCeti.InteriorTensorProduct.rTensor_rankOne_ofTensor`: `θ_{x, x'} ⊗ 1` on elementary and
  algebraic tensors, `t ↦ x ⊗ c(t)` for the contraction `c` with `x'`, also when `F` is not
  complete.
* `TauCeti.InteriorTensorProduct.rTensor_rankOne_op_smul_mem_compactOperator`: `θ_{x b, x'} ⊗ 1`
  is module-compact when `φ b` is, also when `F` is not complete, by approximating `φ b` with
  finite sums of rank-one operators. So `rTensor_mem_compactOperator` needs no completeness of `F`.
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

omit [CompleteSpace F] in
/-- `θ_{x, x'} ⊗ 1` on an elementary tensor: `u ⊗ v ↦ x ⊗ φ(⟨x', u⟩) v`. -/
theorem rTensor_rankOne_tmul (x : E') (x' u : E) (v : F) :
    rTensor φ (AdjointableMap.rankOne Bᵐᵒᵖ x x') (tmul E φ u v) =
      tmul E' φ x (φ (unop (inner Bᵐᵒᵖ x' u)) v) := by
  rw [rTensor_tmul, AdjointableMap.rankOne_apply, ← op_smul_tmul, op_unop]

omit [CompleteSpace F] in
/-- `θ_{x, x'} ⊗ 1` on the image of an algebraic tensor `t`: `x ⊗ c(t)`, for the contraction `c` of
`t` with `x'`. -/
theorem rTensor_rankOne_ofTensor (x : E') (x' : E) (t : E ⊗[ℂ] F) :
    rTensor φ (AdjointableMap.rankOne Bᵐᵒᵖ x x') (ofTensor E φ t) =
      tmul E' φ x (TensorProduct.lift (contract φ x') t) := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => rw [ofTensor_tmul, rTensor_rankOne_tmul, TensorProduct.lift.tmul, contract_apply]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, tmul_add]

omit [CompleteSpace F] in
/-- `θ_{x b, x'} ⊗ 1` on an elementary tensor: `u ⊗ v ↦ x ⊗ φ(b) φ(⟨x', u⟩) v`. -/
theorem rTensor_rankOne_op_smul_tmul (b : B) (x : E') (x' u : E) (v : F) :
    rTensor φ (AdjointableMap.rankOne Bᵐᵒᵖ (op b • x) x') (tmul E φ u v) =
      tmul E' φ x (φ b (φ (unop (inner Bᵐᵒᵖ x' u)) v)) := by
  rw [rTensor_rankOne_tmul, op_smul_tmul]

omit [CompleteSpace F] in
/-- `θ_{x b, x'} ⊗ 1` on the image of an algebraic tensor `t`: `x ⊗ φ(b) c(t)`, for the contraction
`c` of `t` with `x'`. -/
theorem rTensor_rankOne_op_smul_ofTensor (b : B) (x : E') (x' : E) (t : E ⊗[ℂ] F) :
    rTensor φ (AdjointableMap.rankOne Bᵐᵒᵖ (op b • x) x') (ofTensor E φ t) =
      tmul E' φ x (φ b (TensorProduct.lift (contract φ x') t)) := by
  rw [rTensor_rankOne_ofTensor, op_smul_tmul]

omit [CompleteSpace E] [CompleteSpace E'] [CompleteSpace F] in
/-- `θ_{x ⊗ y, x' ⊗ y'}` on the image of an algebraic tensor `t`: `x ⊗ θ_{y, y'} c(t)`, for the
contraction `c` of `t` with `x'`. -/
theorem rankOne_tmul_tmul_ofTensor (x : E') (x' : E) (y y' : F) (t : E ⊗[ℂ] F) :
    AdjointableMap.rankOne A (tmul E' φ x y) (tmul E φ x' y') (ofTensor E φ t) =
      tmul E' φ x (AdjointableMap.rankOne A y y' (TensorProduct.lift (contract φ x') t)) := by
  simp only [AdjointableMap.rankOne_apply]
  rw [← inner_lift_contract, coeff_smul_tmul]

omit [CompleteSpace F] in
/-- **Compactness of `θ_{x b, x'} ⊗ 1`.** If `φ b` is module-compact, so is `θ_{x b, x'} ⊗ 1`, also
when `F` is not complete: if `φ b` is approximated by `∑ θ_{y_i, y_i'}`, then `θ_{x b, x'} ⊗ 1` is
approximated by `∑ θ_{x ⊗ y_i, x' ⊗ y_i'}` within `‖x‖ ‖x'‖ ‖φ b - ∑ θ_{y_i, y_i'}‖`. -/
theorem rTensor_rankOne_op_smul_mem_compactOperator {b : B}
    (hb : φ b ∈ AdjointableMap.compactOperator A F F) (x : E') (x' : E) :
    rTensor φ (AdjointableMap.rankOne Bᵐᵒᵖ (op b • x) x') ∈ AdjointableMap.compactOperator A
      (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ) := by
  refine AdjointableMap.mem_compactOperator_iff_forall_exists_sum.2 fun δ hδ ↦ ?_
  have hpos : 0 < ‖x‖ * ‖x'‖ + 1 := by positivity
  obtain ⟨n, y, y', hS⟩ :=
    AdjointableMap.mem_compactOperator_iff_forall_exists_sum.1 hb _ (div_pos hδ hpos)
  refine ⟨n, fun i ↦ tmul E' φ x (y i), fun i ↦ tmul E φ x' (y' i), ?_⟩
  set S := φ b - ∑ i, AdjointableMap.rankOne A (y i) (y' i)
  have hle : ‖rTensor φ (AdjointableMap.rankOne Bᵐᵒᵖ (op b • x) x') -
      ∑ i, AdjointableMap.rankOne A (tmul E' φ x (y i)) (tmul E φ x' (y' i))‖ ≤
        ‖x‖ * ‖x'‖ * ‖S‖ := by
    refine AdjointableMap.opNorm_le_bound _ (by positivity) fun z ↦
      induction_on z (isClosed_le (by fun_prop) (by fun_prop)) fun t ↦ ?_
    have hsum (v : Fin n → F) : tmul E' φ x (∑ i, v i) = ∑ i, tmul E' φ x (v i) := by
      simp only [← ofTensor_tmul, TensorProduct.tmul_sum, map_sum]
    have hS' : S (TensorProduct.lift (contract φ x') t) =
        φ b (TensorProduct.lift (contract φ x') t) -
          ∑ i, AdjointableMap.rankOne A (y i) (y' i) (TensorProduct.lift (contract φ x') t) := by
      simp only [S, sub_apply, sum_apply]
    rw [sub_apply, sum_apply, rTensor_rankOne_op_smul_ofTensor]
    simp only [rankOne_tmul_tmul_ofTensor]
    rw [← hsum, ← tmul_sub, ← hS']
    calc ‖tmul E' φ x (S (TensorProduct.lift (contract φ x') t))‖
        ≤ ‖x‖ * ‖S (TensorProduct.lift (contract φ x') t)‖ := norm_tmul_le _ _
      _ ≤ ‖x‖ * (‖S‖ * (‖x'‖ * ‖ofTensor E φ t‖)) := by
        gcongr
        exact (S.le_opNorm _).trans (by gcongr; exact norm_lift_contract_le x' t)
      _ = ‖x‖ * ‖x'‖ * ‖S‖ * ‖ofTensor E φ t‖ := by ring
  calc _ ≤ ‖x‖ * ‖x'‖ * ‖S‖ := hle
    _ ≤ (‖x‖ * ‖x'‖ + 1) * ‖S‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < δ := (lt_div_iff₀' hpos).1 hS

omit [CompleteSpace F] in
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
  rw [LinearMap.coe_mk, AddHom.coe_mk, ← hz, ← op_unop (inner Bᵐᵒᵖ z z)]
  exact rTensor_rankOne_op_smul_mem_compactOperator (hφ _) _ _

open AdjointableMap

omit [CompleteSpace F] in
/-- `θ_{x b, x'} ⊗ 1 = θ_{x ⊗ y, x' ⊗ y'}` when `φ b = θ_{y, y'}`. -/
theorem rTensor_rankOne_op_smul_of_eq_rankOne {b : B} {y y' : F} (hb : φ b = rankOne A y y')
    (x : E') (x' : E) :
    rTensor φ (rankOne Bᵐᵒᵖ (op b • x) x') = rankOne A (tmul E' φ x y) (tmul E φ x' y') :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun u v ↦ by
    simp only [AdjointableMap.toContinuousLinearMap_apply]
    rw [rTensor_rankOne_op_smul_tmul]
    simp [AdjointableMap.rankOne_apply, hb]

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
  have hdense : Dense (Submodule.span ℂ (Set.range fun p : E × F ↦ tmul E φ p.1 p.2) :
      Set (InteriorTensorProduct E φ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 (topologicalClosure_span_range_tmul E φ)
  -- Elementary tensors span a dense subspace, and `θ_{x ⊗ y, x' ⊗ y'} = θ_{x b, x'} ⊗ 1` for any
  -- `b` with `φ b = θ_{y, y'}`.
  obtain ⟨S, hS⟩ := ((compactOperatorIdeal Bᵐᵒᵖ E).starAlgHom.rTensorAction
    φ).exists_apply_eq_of_mem_compactOperator_of_dense_span hdense hdense (by
      rintro _ ⟨⟨x, y⟩, rfl⟩ _ ⟨⟨x', y'⟩, rfl⟩
      obtain ⟨b, hb⟩ := hφ _ (rankOne_mem_compactOperator (A := A) y y')
      exact ⟨rankOneIdeal Bᵐᵒᵖ (op b • x) x', by
        rw [hf, coe_rankOneIdeal, rTensor_rankOne_op_smul_of_eq_rankOne hb]⟩) hT
  exact ⟨S, mem_compactOperatorIdeal.mp S.property, (hf S).symm.trans hS⟩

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
      exact rTensor_mem_compactOperator (fun b ↦ hrange.subset (Set.mem_range_self b))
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

omit [CompleteSpace F] in
/-- The inverse of `compactOperatorStarAlgEquiv` lifts `T ∈ K_A(E ⊗_B F)` to `K_B(E)`: `T` is the
`rTensor φ` of its preimage. -/
@[simp]
theorem _root_.NonUnitalStarAlgHom.rTensor_compactOperatorStarAlgEquiv_symm
    (hφ : Function.Injective φ) (hrange : Set.range φ = compactOperator A F F)
    (T : compactOperatorIdeal A (InteriorTensorProduct E φ)) :
    rTensor φ ((φ.compactOperatorStarAlgEquiv hφ hrange).symm T : AdjointableMap Bᵐᵒᵖ E E) =
      T := by
  rw [← φ.coe_compactOperatorStarAlgEquiv_apply hφ hrange,
    StarAlgEquiv.apply_symm_apply]

end TauCeti
