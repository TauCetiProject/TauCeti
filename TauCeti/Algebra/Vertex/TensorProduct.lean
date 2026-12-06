/-
Copyright (c) 2026 Leonardo Rastelli and jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Axioms
public import TauCeti.Algebra.Vertex.NormalOrder
public import Mathlib.LinearAlgebra.TensorProduct.Map
import TauCeti.Algebra.Vertex.Reconstruction

/-!
# Tensor factors and the tensor product of formal vertex algebras

Fields on either tensor factor retain lower truncation, same-factor locality and translation
covariance; fields on opposite factors commute. The two factor families generate the tensor
product from the tensor vacuum, so the existing reconstruction theorem supplies a unique
formal vertex algebra.

The field proofs follow Leonardo Rastelli's {lit}`VOA/Core/TensorFieldLift.lean` in
Fedor Popov's {lit}`Lean_VOA`, revision {lit}`faedf8eb9e3fe275d3ac09e645aac694e496e965`.
The source complex specialization is retained. Field lifts use any commutative ring;
reconstruction requires only unique division on the tensor space, as in the native theorem.
Natural high-mode cutoffs replace
the source's lower raw-coefficient bounds. The reconstruction consumer is the ordinary
ungraded theory; no super signs, signed grading, conformal vector or tensor-category claim
is included. Tensor-factor fields supply the target of Wakimoto homomorphisms in
{lit}`AffineLieAlgebras/README.md`, A7.1.
-/

public section

noncomputable section

open scoped VertexOperator TensorProduct

namespace VertexOperator

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

private theorem tensorRight_bddBelow (F : VertexOperator R V) (x : V ⊗[R] W) :
    BddBelow (Function.support fun k : ℤ ↦ LinearMap.rTensor W (F[[-k - 1]]) x) := by
  have h : ∃ K : ℕ, ∀ n : ℤ, K ≤ n → LinearMap.rTensor W (F[[n]]) x = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
      obtain ⟨K, hK⟩ := F.exists_forall_ncoeff_apply_eq_zero v
      exact ⟨K, fun n hn ↦ by rw [LinearMap.rTensor_tmul, hK n hn, TensorProduct.zero_tmul]⟩
    | add x y hx hy =>
      obtain ⟨K, hK⟩ := hx
      obtain ⟨L, hL⟩ := hy
      exact ⟨max K L, fun n hn ↦ by
        rw [map_add, hK n (by omega), hL n (by omega), add_zero]⟩
  obtain ⟨K, hK⟩ := h
  exact ⟨-(K : ℤ) - 1, fun k hk ↦ not_lt.1 fun h ↦ hk (hK (-k - 1) (by omega))⟩

/-- A field on the first tensor factor, with the identity on the second factor. -/
def tensorRight (F : VertexOperator R V) : VertexOperator R (V ⊗[R] W) :=
  VertexOperator.of_coeff (fun k ↦ LinearMap.rTensor W (F[[-k - 1]]))
    (tensorRight_bddBelow F)

/-- The modes of the lifted field are the canonical right-tensor maps. -/
@[simp]
theorem ncoeff_tensorRight (F : VertexOperator R V) (n : ℤ) :
    (F.tensorRight (W := W))[[n]] = LinearMap.rTensor W (F[[n]]) := by
  rw [tensorRight, ncoeff_of_coeff, show -(-n - 1) - 1 = n by omega]

private theorem tensorLeft_bddBelow (G : VertexOperator R W) (x : V ⊗[R] W) :
    BddBelow (Function.support fun k : ℤ ↦ LinearMap.lTensor V (G[[-k - 1]]) x) := by
  have h : ∃ K : ℕ, ∀ n : ℤ, K ≤ n → LinearMap.lTensor V (G[[n]]) x = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
      obtain ⟨K, hK⟩ := G.exists_forall_ncoeff_apply_eq_zero w
      exact ⟨K, fun n hn ↦ by rw [LinearMap.lTensor_tmul, hK n hn, TensorProduct.tmul_zero]⟩
    | add x y hx hy =>
      obtain ⟨K, hK⟩ := hx
      obtain ⟨L, hL⟩ := hy
      exact ⟨max K L, fun n hn ↦ by
        rw [map_add, hK n (by omega), hL n (by omega), add_zero]⟩
  obtain ⟨K, hK⟩ := h
  exact ⟨-(K : ℤ) - 1, fun k hk ↦ not_lt.1 fun h ↦ hk (hK (-k - 1) (by omega))⟩

/-- A field on the second tensor factor, with the identity on the first factor. -/
def tensorLeft (G : VertexOperator R W) : VertexOperator R (V ⊗[R] W) :=
  VertexOperator.of_coeff (fun k ↦ LinearMap.lTensor V (G[[-k - 1]]))
    (tensorLeft_bddBelow G)

/-- The modes of the lifted field are the canonical left-tensor maps. -/
@[simp]
theorem ncoeff_tensorLeft (G : VertexOperator R W) (n : ℤ) :
    (G.tensorLeft (V := V))[[n]] = LinearMap.lTensor V (G[[n]]) := by
  rw [tensorLeft, ncoeff_of_coeff, show -(-n - 1) - 1 = n by omega]

/-- Locality of fields on the first factor retains its order. -/
theorem IsLocalOfOrder.tensorRight {F G : VertexOperator R V} {N : ℕ}
    (h : F.IsLocalOfOrder G N) :
    (F.tensorRight (W := W)).IsLocalOfOrder G.tensorRight N := by
  rw [isLocalOfOrder_iff] at h ⊢
  intro m n
  have h' := congrArg (LinearMap.rTensorHom W) (h m n)
  simp only [map_sum, map_nsmul, map_zsmul, map_zero] at h'
  simpa only [ncoeff_tensorRight, LinearMap.coe_rTensorHom,
    LinearMap.rTensor_sub, Module.End.mul_eq_comp,
    LinearMap.rTensor_comp] using h'

/-- Locality of fields on the second factor retains its order. -/
theorem IsLocalOfOrder.tensorLeft {F G : VertexOperator R W} {N : ℕ}
    (h : F.IsLocalOfOrder G N) :
    (F.tensorLeft (V := V)).IsLocalOfOrder G.tensorLeft N := by
  rw [isLocalOfOrder_iff] at h ⊢
  intro m n
  have h' := congrArg (LinearMap.lTensorHom V) (h m n)
  simp only [map_sum, map_nsmul, map_zsmul, map_zero] at h'
  simpa only [ncoeff_tensorLeft, LinearMap.coe_lTensorHom,
    LinearMap.lTensor_sub, Module.End.mul_eq_comp,
    LinearMap.lTensor_comp] using h'

/-- Fields on opposite tensor factors are local of order zero. -/
theorem isLocalOfOrder_tensorRight_tensorLeft (F : VertexOperator R V)
    (G : VertexOperator R W) : F.tensorRight.IsLocalOfOrder G.tensorLeft 0 := by
  apply isLocalOfOrder_zero_iff.2
  intro m n
  simp only [ncoeff_tensorRight, ncoeff_tensorLeft, commute_iff_eq,
    Module.End.mul_eq_comp, LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

/-- Derivatives commute with the first-factor lift. -/
@[simp]
theorem derivative_tensorRight (F : VertexOperator R V) :
    derivative (F.tensorRight (W := W)) = (derivative F).tensorRight := by
  apply ext_ncoeff
  intro n
  simp only [ncoeff_derivative, ncoeff_tensorRight, ← LinearMap.coe_rTensorHom,
    map_zsmul]

/-- Derivatives commute with the second-factor lift. -/
@[simp]
theorem derivative_tensorLeft (G : VertexOperator R W) :
    derivative (G.tensorLeft (V := V)) = (derivative G).tensorLeft := by
  apply ext_ncoeff
  intro n
  simp only [ncoeff_derivative, ncoeff_tensorLeft, ← LinearMap.coe_lTensorHom,
    map_zsmul]

private theorem tensorRight_translation {T : Module.End R V} {S : Module.End R W}
    {F : VertexOperator R V}
    (h : ∀ n : ℤ, ⁅T, F[[n]]⁆ = (derivative F)[[n]]) (n : ℤ) :
    ⁅LinearMap.rTensor W T + LinearMap.lTensor V S, (F.tensorRight (W := W))[[n]]⁆ =
      (derivative F.tensorRight)[[n]] := by
  have hc : LinearMap.lTensor V S * LinearMap.rTensor W (F[[n]]) =
      LinearMap.rTensor W (F[[n]]) * LinearMap.lTensor V S := by
    simp only [Module.End.mul_eq_comp, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  rw [ncoeff_tensorRight, Ring.lie_def, add_mul, mul_add, hc]
  calc
    _ = LinearMap.rTensor W T * LinearMap.rTensor W (F[[n]]) -
        LinearMap.rTensor W (F[[n]]) * LinearMap.rTensor W T := by abel
    _ = LinearMap.rTensor W ⁅T, F[[n]]⁆ := by
      simp only [Ring.lie_def, LinearMap.rTensor_sub, Module.End.mul_eq_comp,
        LinearMap.rTensor_comp]
    _ = (derivative F.tensorRight)[[n]] := by
      rw [h n, derivative_tensorRight, ncoeff_tensorRight]

private theorem tensorLeft_translation {T : Module.End R V} {S : Module.End R W}
    {G : VertexOperator R W}
    (h : ∀ n : ℤ, ⁅S, G[[n]]⁆ = (derivative G)[[n]]) (n : ℤ) :
    ⁅LinearMap.rTensor W T + LinearMap.lTensor V S, (G.tensorLeft (V := V))[[n]]⁆ =
      (derivative G.tensorLeft)[[n]] := by
  have hc : LinearMap.rTensor W T * LinearMap.lTensor V (G[[n]]) =
      LinearMap.lTensor V (G[[n]]) * LinearMap.rTensor W T := by
    simp only [Module.End.mul_eq_comp, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  rw [ncoeff_tensorLeft, Ring.lie_def, add_mul, mul_add, hc]
  calc
    _ = LinearMap.lTensor V S * LinearMap.lTensor V (G[[n]]) -
        LinearMap.lTensor V (G[[n]]) * LinearMap.lTensor V S := by abel
    _ = LinearMap.lTensor V ⁅S, G[[n]]⁆ := by
      simp only [Ring.lie_def, LinearMap.lTensor_sub, Module.End.mul_eq_comp,
        LinearMap.lTensor_comp]
    _ = (derivative G.tensorLeft)[[n]] := by
      rw [h n, derivative_tensorLeft, ncoeff_tensorLeft]

end VertexOperator

namespace TauCeti.FormalVertexAxioms

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]
  (A : FormalVertexAxioms R V) (B : FormalVertexAxioms R W)

private def tensorFields : V ⊕ W → VertexOperator R (V ⊗[R] W) :=
  Sum.elim (fun a ↦ (A.field a).tensorRight) (fun b ↦ (B.field b).tensorLeft)

private theorem tensor_vacuum_translation :
    (LinearMap.rTensor W A.translation + LinearMap.lTensor V B.translation)
      (A.vacuum ⊗ₜ[R] B.vacuum) = 0 := by
  simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]

private theorem tensorFields_translation (i : V ⊕ W) (n : ℤ) :
    ⁅LinearMap.rTensor W A.translation + LinearMap.lTensor V B.translation,
      (tensorFields A B i)[[n]]⁆ = (VertexOperator.derivative (tensorFields A B i))[[n]] := by
  cases i with
  | inl a => exact VertexOperator.tensorRight_translation (A.lie_translation_ncoeff a) n
  | inr b => exact VertexOperator.tensorLeft_translation (B.lie_translation_ncoeff b) n

private theorem tensorFields_local (i j : V ⊕ W) :
    ∃ N, (tensorFields A B i).IsLocalOfOrder (tensorFields A B j) N := by
  cases i <;> cases j
  · obtain ⟨N, hN⟩ := A.exists_isLocalOfOrder _ _
    exact ⟨N, hN.tensorRight⟩
  · exact ⟨0, VertexOperator.isLocalOfOrder_tensorRight_tensorLeft _ _⟩
  · exact ⟨0, (VertexOperator.isLocalOfOrder_tensorRight_tensorLeft _ _).symm⟩
  · obtain ⟨N, hN⟩ := B.exists_isLocalOfOrder _ _
    exact ⟨N, hN.tensorLeft⟩

private theorem tensorFields_generate (U : Submodule R (V ⊗[R] W))
    (hvac : A.vacuum ⊗ₜ[R] B.vacuum ∈ U)
    (hstable : ∀ i (n : ℤ), ∀ x ∈ U, ((tensorFields A B i)[[n]]) x ∈ U) : U = ⊤ := by
  apply top_unique
  intro x _
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    have ha := hstable (Sum.inl a) (-1) _ hvac
    have hab := hstable (Sum.inr b) (-1) _ ha
    simpa [tensorFields, VertexOperator.ncoeff_tensorRight, VertexOperator.ncoeff_tensorLeft,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul] using hab
  | add x y hx hy => exact U.add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)

variable [HasUniqueDiv (V ⊗[R] W)]

/-- The ordinary tensor-product vertex algebra, reconstructed from its two factor families. -/
def tensorProduct : FormalVertexAxioms R (V ⊗[R] W) :=
  ofGeneratingFields (tensor_vacuum_translation A B) (tensorFields_translation A B)
    (tensorFields_local A B) (tensorFields_generate A B)

/-- The vacuum is the pure tensor of the two vacua. -/
@[simp]
theorem tensorProduct_vacuum : (A.tensorProduct B).vacuum = A.vacuum ⊗ₜ[R] B.vacuum := by
  exact ofGeneratingFields_vacuum (tensor_vacuum_translation A B) (tensorFields_translation A B)
    (tensorFields_local A B) (tensorFields_generate A B)

/-- Translation is the sum of the translations on the two tensor factors. -/
@[simp]
theorem tensorProduct_translation : (A.tensorProduct B).translation =
    LinearMap.rTensor W A.translation + LinearMap.lTensor V B.translation := by
  exact ofGeneratingFields_translation (tensor_vacuum_translation A B)
    (tensorFields_translation A B) (tensorFields_local A B) (tensorFields_generate A B)

/-- The first factor's states have precisely its lifted fields. -/
@[simp]
theorem tensorProduct_field_left (a : V) :
    (A.tensorProduct B).field (a ⊗ₜ[R] B.vacuum) = (A.field a).tensorRight := by
  have h := ofGeneratingFields_field_ncoeff_neg_one_apply_vacuum
    (tensor_vacuum_translation A B) (tensorFields_translation A B)
    (tensorFields_local A B) (tensorFields_generate A B) (Sum.inl a)
  simpa [tensorProduct, tensorFields, VertexOperator.ncoeff_tensorRight,
    LinearMap.rTensor_tmul] using h

/-- The second factor's states have precisely its lifted fields. -/
@[simp]
theorem tensorProduct_field_right (b : W) :
    (A.tensorProduct B).field (A.vacuum ⊗ₜ[R] b) = (B.field b).tensorLeft := by
  have h := ofGeneratingFields_field_ncoeff_neg_one_apply_vacuum
    (tensor_vacuum_translation A B) (tensorFields_translation A B)
    (tensorFields_local A B) (tensorFields_generate A B) (Sum.inr b)
  simpa [tensorProduct, tensorFields, VertexOperator.ncoeff_tensorLeft,
    LinearMap.lTensor_tmul] using h

/-- A pure tensor's field is the normal product of its two commuting factor fields. -/
theorem tensorProduct_field_tmul (a : V) (b : W) :
    (A.tensorProduct B).field (a ⊗ₜ[R] b) =
      VertexOperator.normalOrder (A.field a).tensorRight (B.field b).tensorLeft := by
  have h : (A.tensorProduct B).field
      ((((A.field a).tensorRight (W := W))[[-1]]) (A.vacuum ⊗ₜ[R] b)) =
      VertexOperator.nthProduct (-1) (A.field a).tensorRight
        ((A.tensorProduct B).field (A.vacuum ⊗ₜ[R] b)) :=
    ofGeneratingFields_field_ncoeff_apply (tensor_vacuum_translation A B)
      (tensorFields_translation A B) (tensorFields_local A B)
      (tensorFields_generate A B) (Sum.inl a) (-1) (A.vacuum ⊗ₜ[R] b)
  simpa only [VertexOperator.ncoeff_tensorRight, LinearMap.rTensor_tmul,
    A.ncoeff_neg_one_field_apply_vacuum, tensorProduct_field_right,
    VertexOperator.nthProduct_neg_one, VertexOperator.normalOrderₗ_apply] using h

omit [HasUniqueDiv (V ⊗[R] W)] in
/-- Agreement on factor fields determines both the vacuum and translation. -/
private theorem tensorFields_vacuum_translation {C : FormalVertexAxioms R (V ⊗[R] W)}
    (hleft : ∀ a : V, C.field (a ⊗ₜ[R] B.vacuum) = (A.field a).tensorRight)
    (hright : ∀ b : W, C.field (A.vacuum ⊗ₜ[R] b) = (B.field b).tensorLeft) :
    C.vacuum = A.vacuum ⊗ₜ[R] B.vacuum ∧
      C.translation = LinearMap.rTensor W A.translation + LinearMap.lTensor V B.translation := by
  have hvac : C.vacuum = A.vacuum ⊗ₜ[R] B.vacuum := by
    apply C.field_injective
    rw [C.field_vacuum, hleft, A.field_vacuum]
    apply VertexOperator.ext_ncoeff
    intro n
    by_cases hn : n = -1
    · simp only [VertexOperator.ncoeff_tensorRight, VertexOperator.ncoeff_idField, hn, ite_true]
      change (LinearMap.id : Module.End R (V ⊗[R] W)) =
        LinearMap.rTensor W (LinearMap.id : Module.End R V)
      exact (LinearMap.rTensor_id W V).symm
    · simp [VertexOperator.ncoeff_tensorRight, VertexOperator.ncoeff_idField, hn]
  have hTl (a : V) : C.translation (a ⊗ₜ[R] B.vacuum) =
      A.translation a ⊗ₜ[R] B.vacuum := by
    rw [C.translation_apply, hleft, hvac, VertexOperator.ncoeff_tensorRight,
      LinearMap.rTensor_tmul, ← A.translation_apply]
  have hTr (b : W) : C.translation (A.vacuum ⊗ₜ[R] b) =
      A.vacuum ⊗ₜ[R] B.translation b := by
    rw [C.translation_apply, hright, hvac, VertexOperator.ncoeff_tensorLeft,
      LinearMap.lTensor_tmul, ← B.translation_apply]
  refine ⟨hvac, LinearMap.ext fun x ↦ ?_⟩
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    have h := C.translation_ncoeff_apply (a ⊗ₜ[R] B.vacuum) (A.vacuum ⊗ₜ[R] b) (-1)
    simpa only [hleft, hTl, hTr, VertexOperator.ncoeff_tensorRight,
      LinearMap.rTensor_tmul, A.ncoeff_neg_one_field_apply_vacuum,
      LinearMap.add_apply, LinearMap.lTensor_tmul] using h
  | add x y hx hy =>
    simp only [map_add, hx, hy, LinearMap.add_apply]

/-- Agreement on the two factor families characterizes the ordinary tensor-product algebra. -/
theorem eq_tensorProduct {C : FormalVertexAxioms R (V ⊗[R] W)}
    (hleft : ∀ a : V, C.field (a ⊗ₜ[R] B.vacuum) = (A.field a).tensorRight)
    (hright : ∀ b : W, C.field (A.vacuum ⊗ₜ[R] b) = (B.field b).tensorLeft) :
    C = A.tensorProduct B := by
  obtain ⟨hvac, hT⟩ := tensorFields_vacuum_translation A B hleft hright
  apply eq_ofGeneratingFields (tensor_vacuum_translation A B) (tensorFields_translation A B)
    (tensorFields_local A B) (tensorFields_generate A B) hvac hT
  intro i
  cases i with
  | inl a => simpa [tensorFields, VertexOperator.ncoeff_tensorRight, LinearMap.rTensor_tmul]
      using hleft a
  | inr b => simpa [tensorFields, VertexOperator.ncoeff_tensorLeft, LinearMap.lTensor_tmul]
      using hright b

end TauCeti.FormalVertexAxioms
