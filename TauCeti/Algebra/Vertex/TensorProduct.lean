/-
Copyright (c) 2026 Leonardo Rastelli and jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Axioms
public import TauCeti.Algebra.Vertex.NormalOrder
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TauCeti.Algebra.Vertex.Subalgebra
import TauCeti.Algebra.Vertex.Reconstruction

/-!
# Tensor factors and the tensor product of formal vertex algebras

Fields on either tensor factor retain lower truncation, same-factor locality and translation
covariance; fields on opposite factors commute. The two factor families generate the tensor
product from the tensor vacuum, so the existing reconstruction theorem supplies a unique
formal vertex algebra.

The field proofs follow Leonardo Rastelli's {lit}`VOA/Core/TensorFieldLift.lean` in
Fedor Popov's {lit}`Lean_VOA`, revision {lit}`faedf8eb9e3fe275d3ac09e645aac694e496e965`.
The field lifts are defined modewise using Mathlib’s right- and left-tensor linear maps.
They work over any commutative ring. Reconstruction uses the native additive
torsion-freeness assumption on the tensor space and gives the ordinary, ungraded theory.

-/

public section

noncomputable section

open scoped VertexOperator TensorProduct

namespace VertexOperator

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

private theorem tensorModes_bddBelow (f : ℤ → Module.End R (V ⊗[R] W))
    (hpure : ∀ v w, ∃ K : ℕ, ∀ n : ℤ, K ≤ n → f n (v ⊗ₜ[R] w) = 0)
    (x : V ⊗[R] W) : BddBelow (Function.support fun k : ℤ ↦ f (-k - 1) x) := by
  have h : ∃ K : ℕ, ∀ n : ℤ, K ≤ n → f n x = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul v w => exact hpure v w
    | add x y hx hy =>
      obtain ⟨K, hK⟩ := hx
      obtain ⟨L, hL⟩ := hy
      exact ⟨max K L, fun n hn ↦ by
        rw [map_add, hK n (by omega), hL n (by omega), add_zero]⟩
  obtain ⟨K, hK⟩ := h
  exact ⟨-(K : ℤ) - 1, fun k hk ↦ not_lt.1 fun h ↦ hk (hK (-k - 1) (by omega))⟩

private theorem rTensor_bddBelow (F : VertexOperator R V) (x : V ⊗[R] W) :
    BddBelow (Function.support fun k : ℤ ↦ LinearMap.rTensor W (F[[-k - 1]]) x) := by
  refine tensorModes_bddBelow (fun n ↦ LinearMap.rTensor W (F[[n]])) ?_ x
  intro v w
  obtain ⟨K, hK⟩ := F.exists_forall_ncoeff_apply_eq_zero v
  exact ⟨K, fun n hn ↦ by rw [LinearMap.rTensor_tmul, hK n hn, TensorProduct.zero_tmul]⟩

/-- A field on the first tensor factor, with the identity on the second factor. -/
def rTensor (F : VertexOperator R V) (W : Type*) [AddCommGroup W] [Module R W] :
    VertexOperator R (V ⊗[R] W) :=
  VertexOperator.of_coeff (fun k ↦ LinearMap.rTensor W (F[[-k - 1]]))
    (rTensor_bddBelow F)

/-- The modes of the lifted field are the canonical right-tensor maps. -/
@[simp]
theorem ncoeff_rTensor (F : VertexOperator R V) (n : ℤ) :
    (F.rTensor W)[[n]] = LinearMap.rTensor W (F[[n]]) := by
  rw [rTensor, ncoeff_of_coeff, show -(-n - 1) - 1 = n by omega]

private theorem lTensor_bddBelow (G : VertexOperator R W) (x : V ⊗[R] W) :
    BddBelow (Function.support fun k : ℤ ↦ LinearMap.lTensor V (G[[-k - 1]]) x) := by
  refine tensorModes_bddBelow (fun n ↦ LinearMap.lTensor V (G[[n]])) ?_ x
  intro v w
  obtain ⟨K, hK⟩ := G.exists_forall_ncoeff_apply_eq_zero w
  exact ⟨K, fun n hn ↦ by rw [LinearMap.lTensor_tmul, hK n hn, TensorProduct.tmul_zero]⟩

/-- A field on the second tensor factor, with the identity on the first factor. -/
def lTensor (G : VertexOperator R W) (V : Type*) [AddCommGroup V] [Module R V] :
    VertexOperator R (V ⊗[R] W) :=
  VertexOperator.of_coeff (fun k ↦ LinearMap.lTensor V (G[[-k - 1]]))
    (lTensor_bddBelow G)

/-- The modes of the lifted field are the canonical left-tensor maps. -/
@[simp]
theorem ncoeff_lTensor (G : VertexOperator R W) (n : ℤ) :
    (G.lTensor V)[[n]] = LinearMap.lTensor V (G[[n]]) := by
  rw [lTensor, ncoeff_of_coeff, show -(-n - 1) - 1 = n by omega]

/-- Locality of fields on the first factor retains its order. -/
theorem IsLocalOfOrder.rTensor {F G : VertexOperator R V} {N : ℕ}
    (h : F.IsLocalOfOrder G N) :
    (F.rTensor W).IsLocalOfOrder (G.rTensor W) N := by
  rw [isLocalOfOrder_iff] at h ⊢
  intro m n
  have h' := congrArg (LinearMap.rTensorHom W) (h m n)
  simp only [map_sum, map_nsmul, map_zsmul, map_zero] at h'
  simpa only [ncoeff_rTensor, LinearMap.coe_rTensorHom,
    LinearMap.rTensor_sub, Module.End.mul_eq_comp,
    LinearMap.rTensor_comp] using h'

/-- Locality of fields on the second factor retains its order. -/
theorem IsLocalOfOrder.lTensor {F G : VertexOperator R W} {N : ℕ}
    (h : F.IsLocalOfOrder G N) :
    (F.lTensor V).IsLocalOfOrder (G.lTensor V) N := by
  rw [isLocalOfOrder_iff] at h ⊢
  intro m n
  have h' := congrArg (LinearMap.lTensorHom V) (h m n)
  simp only [map_sum, map_nsmul, map_zsmul, map_zero] at h'
  simpa only [ncoeff_lTensor, LinearMap.coe_lTensorHom,
    LinearMap.lTensor_sub, Module.End.mul_eq_comp,
    LinearMap.lTensor_comp] using h'

/-- Fields on opposite tensor factors are local of order zero. -/
theorem isLocalOfOrder_rTensor_lTensor (F : VertexOperator R V)
    (G : VertexOperator R W) : (F.rTensor W).IsLocalOfOrder (G.lTensor V) 0 := by
  apply isLocalOfOrder_zero_iff.2
  intro m n
  simp only [ncoeff_rTensor, ncoeff_lTensor, commute_iff_eq,
    Module.End.mul_eq_comp, LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

/-- Derivatives commute with the first-factor lift. -/
@[simp]
theorem derivative_rTensor (F : VertexOperator R V) :
    derivative (F.rTensor W) = (derivative F).rTensor W := by
  apply ext_ncoeff
  intro n
  simp only [ncoeff_derivative, ncoeff_rTensor, ← LinearMap.coe_rTensorHom,
    map_zsmul]

/-- Derivatives commute with the second-factor lift. -/
@[simp]
theorem derivative_lTensor (G : VertexOperator R W) :
    derivative (G.lTensor V) = (derivative G).lTensor V := by
  apply ext_ncoeff
  intro n
  simp only [ncoeff_derivative, ncoeff_lTensor, ← LinearMap.coe_lTensorHom,
    map_zsmul]

/-- Lifting the identity field on the first factor gives the tensor identity field. -/
@[simp]
theorem rTensor_idField : (idField : VertexOperator R V).rTensor W = idField := by
  apply ext_ncoeff
  intro n
  by_cases hn : n = -1
  · simp only [ncoeff_rTensor, ncoeff_idField, hn, ite_true, Module.End.one_eq_id,
      LinearMap.rTensor_id]
  · simp only [ncoeff_rTensor, ncoeff_idField, hn, ite_false, LinearMap.rTensor_zero]

/-- Lifting the identity field on the second factor gives the tensor identity field. -/
@[simp]
theorem lTensor_idField : (idField : VertexOperator R W).lTensor V = idField := by
  apply ext_ncoeff
  intro n
  by_cases hn : n = -1
  · simp only [ncoeff_lTensor, ncoeff_idField, hn, ite_true, Module.End.one_eq_id,
      LinearMap.lTensor_id]
  · simp only [ncoeff_lTensor, ncoeff_idField, hn, ite_false, LinearMap.lTensor_zero]

private theorem rTensor_translation {T : Module.End R V} {S : Module.End R W}
    {F : VertexOperator R V}
    (h : ∀ n : ℤ, ⁅T, F[[n]]⁆ = (derivative F)[[n]]) (n : ℤ) :
    ⁅LinearMap.rTensor W T + LinearMap.lTensor V S, (F.rTensor W)[[n]]⁆ =
      (derivative (F.rTensor W))[[n]] := by
  let : LieRing (Module.End R (V ⊗[R] W)) := LieRing.ofAssociativeRing
  have hc : Commute (LinearMap.lTensor V S) (LinearMap.rTensor W (F[[n]])) := by
    simp only [commute_iff_eq, Module.End.mul_eq_comp, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  rw [ncoeff_rTensor, add_lie, hc.lie_eq, add_zero, derivative_rTensor,
    ncoeff_rTensor, ← h n]
  simp only [Ring.lie_def, LinearMap.rTensor_sub, Module.End.mul_eq_comp,
    LinearMap.rTensor_comp]

private theorem lTensor_translation {T : Module.End R V} {S : Module.End R W}
    {G : VertexOperator R W}
    (h : ∀ n : ℤ, ⁅S, G[[n]]⁆ = (derivative G)[[n]]) (n : ℤ) :
    ⁅LinearMap.rTensor W T + LinearMap.lTensor V S, (G.lTensor V)[[n]]⁆ =
      (derivative (G.lTensor V))[[n]] := by
  let : LieRing (Module.End R (V ⊗[R] W)) := LieRing.ofAssociativeRing
  have hc : Commute (LinearMap.rTensor W T) (LinearMap.lTensor V (G[[n]])) := by
    simp only [commute_iff_eq, Module.End.mul_eq_comp, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  rw [ncoeff_lTensor, add_comm (LinearMap.rTensor W T), add_lie, hc.lie_eq, add_zero,
    derivative_lTensor, ncoeff_lTensor, ← h n]
  simp only [Ring.lie_def, LinearMap.lTensor_sub, Module.End.mul_eq_comp,
    LinearMap.lTensor_comp]

end VertexOperator

namespace TauCeti.FormalVertexAxioms

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]
  (A : FormalVertexAxioms R V) (B : FormalVertexAxioms R W)

private def tensorFields : V ⊕ W → VertexOperator R (V ⊗[R] W) :=
  Sum.elim (fun a ↦ (A.field a).rTensor W) (fun b ↦ (B.field b).lTensor V)

@[simp]
private theorem tensorFields_inl (a : V) :
    tensorFields A B (Sum.inl a) = (A.field a).rTensor W := rfl

@[simp]
private theorem tensorFields_inr (b : W) :
    tensorFields A B (Sum.inr b) = (B.field b).lTensor V := rfl

private theorem tensor_vacuum_translation :
    (LinearMap.rTensor W A.translation + LinearMap.lTensor V B.translation)
      (A.vacuum ⊗ₜ[R] B.vacuum) = 0 := by
  simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]

private theorem tensorFields_translation (i : V ⊕ W) (n : ℤ) :
    ⁅LinearMap.rTensor W A.translation + LinearMap.lTensor V B.translation,
      (tensorFields A B i)[[n]]⁆ = (VertexOperator.derivative (tensorFields A B i))[[n]] := by
  cases i with
  | inl a => exact VertexOperator.rTensor_translation (A.lie_translation_ncoeff a) n
  | inr b => exact VertexOperator.lTensor_translation (B.lie_translation_ncoeff b) n

private theorem tensorFields_local (i j : V ⊕ W) :
    ∃ N, (tensorFields A B i).IsLocalOfOrder (tensorFields A B j) N := by
  cases i <;> cases j
  · obtain ⟨N, hN⟩ := A.exists_isLocalOfOrder _ _
    exact ⟨N, hN.rTensor⟩
  · exact ⟨0, VertexOperator.isLocalOfOrder_rTensor_lTensor _ _⟩
  · exact ⟨0, (VertexOperator.isLocalOfOrder_rTensor_lTensor _ _).symm⟩
  · obtain ⟨N, hN⟩ := B.exists_isLocalOfOrder _ _
    exact ⟨N, hN.lTensor⟩

private theorem tensorFields_generate (U : Submodule R (V ⊗[R] W))
    (hvac : A.vacuum ⊗ₜ[R] B.vacuum ∈ U)
    (hstable : ∀ i (n : ℤ), ∀ x ∈ U, ((tensorFields A B i)[[n]]) x ∈ U) : U = ⊤ := by
  apply top_unique
  intro x _
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    have ha := hstable (Sum.inl a) (-1) _ hvac
    have hab := hstable (Sum.inr b) (-1) _ ha
    simpa only [tensorFields_inl, tensorFields_inr, VertexOperator.ncoeff_rTensor,
      VertexOperator.ncoeff_lTensor, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      A.ncoeff_neg_one_field_apply_vacuum, B.ncoeff_neg_one_field_apply_vacuum] using hab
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
    (A.tensorProduct B).field (a ⊗ₜ[R] B.vacuum) = (A.field a).rTensor W := by
  have h := ofGeneratingFields_field_ncoeff_neg_one_apply_vacuum
    (tensor_vacuum_translation A B) (tensorFields_translation A B)
    (tensorFields_local A B) (tensorFields_generate A B) (Sum.inl a)
  rw [tensorFields_inl, VertexOperator.ncoeff_rTensor,
    LinearMap.rTensor_tmul, A.ncoeff_neg_one_field_apply_vacuum] at h
  exact h

/-- The second factor's states have precisely its lifted fields. -/
@[simp]
theorem tensorProduct_field_right (b : W) :
    (A.tensorProduct B).field (A.vacuum ⊗ₜ[R] b) = (B.field b).lTensor V := by
  have h := ofGeneratingFields_field_ncoeff_neg_one_apply_vacuum
    (tensor_vacuum_translation A B) (tensorFields_translation A B)
    (tensorFields_local A B) (tensorFields_generate A B) (Sum.inr b)
  rw [tensorFields_inr, VertexOperator.ncoeff_lTensor,
    LinearMap.lTensor_tmul, B.ncoeff_neg_one_field_apply_vacuum] at h
  exact h

/-- A pure tensor's field is the normal product of its two commuting factor fields. -/
theorem tensorProduct_field_tmul (a : V) (b : W) :
    (A.tensorProduct B).field (a ⊗ₜ[R] b) =
      VertexOperator.normalOrder ((A.field a).rTensor W) ((B.field b).lTensor V) := by
  have h : (A.tensorProduct B).field
      ((((A.field a).rTensor W)[[-1]]) (A.vacuum ⊗ₜ[R] b)) =
      VertexOperator.nthProduct (-1) ((A.field a).rTensor W)
        ((A.tensorProduct B).field (A.vacuum ⊗ₜ[R] b)) :=
    ofGeneratingFields_field_ncoeff_apply (tensor_vacuum_translation A B)
      (tensorFields_translation A B) (tensorFields_local A B)
      (tensorFields_generate A B) (Sum.inl a) (-1) (A.vacuum ⊗ₜ[R] b)
  simpa only [VertexOperator.ncoeff_rTensor, LinearMap.rTensor_tmul,
    A.ncoeff_neg_one_field_apply_vacuum, tensorProduct_field_right,
    VertexOperator.nthProduct_neg_one, VertexOperator.normalOrderₗ_apply] using h

omit [HasUniqueDiv (V ⊗[R] W)] in
/-- Agreement on factor fields determines both the vacuum and translation. -/
private theorem tensorFields_vacuum_translation {C : FormalVertexAxioms R (V ⊗[R] W)}
    (hleft : ∀ a : V, C.field (a ⊗ₜ[R] B.vacuum) = (A.field a).rTensor W)
    (hright : ∀ b : W, C.field (A.vacuum ⊗ₜ[R] b) = (B.field b).lTensor V) :
    C.vacuum = A.vacuum ⊗ₜ[R] B.vacuum ∧
      C.translation = LinearMap.rTensor W A.translation + LinearMap.lTensor V B.translation := by
  have hvac : C.vacuum = A.vacuum ⊗ₜ[R] B.vacuum := by
    apply C.field_injective
    rw [C.field_vacuum, hleft, A.field_vacuum, VertexOperator.rTensor_idField]
  have hTl (a : V) : C.translation (a ⊗ₜ[R] B.vacuum) =
      A.translation a ⊗ₜ[R] B.vacuum := by
    rw [C.translation_apply, hleft, hvac, VertexOperator.ncoeff_rTensor,
      LinearMap.rTensor_tmul, ← A.translation_apply]
  have hTr (b : W) : C.translation (A.vacuum ⊗ₜ[R] b) =
      A.vacuum ⊗ₜ[R] B.translation b := by
    rw [C.translation_apply, hright, hvac, VertexOperator.ncoeff_lTensor,
      LinearMap.lTensor_tmul, ← B.translation_apply]
  refine ⟨hvac, LinearMap.ext fun x ↦ ?_⟩
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    have h := C.translation_ncoeff_apply (a ⊗ₜ[R] B.vacuum) (A.vacuum ⊗ₜ[R] b) (-1)
    simpa only [hleft, hTl, hTr, VertexOperator.ncoeff_rTensor,
      LinearMap.rTensor_tmul, A.ncoeff_neg_one_field_apply_vacuum,
      LinearMap.add_apply, LinearMap.lTensor_tmul] using h
  | add x y hx hy =>
    simp only [map_add, hx, hy, LinearMap.add_apply]

/-- Agreement on the two factor families characterizes the ordinary tensor-product algebra. -/
theorem eq_tensorProduct {C : FormalVertexAxioms R (V ⊗[R] W)}
    (hleft : ∀ a : V, C.field (a ⊗ₜ[R] B.vacuum) = (A.field a).rTensor W)
    (hright : ∀ b : W, C.field (A.vacuum ⊗ₜ[R] b) = (B.field b).lTensor V) :
    C = A.tensorProduct B := by
  obtain ⟨hvac, hT⟩ := tensorFields_vacuum_translation A B hleft hright
  apply eq_ofGeneratingFields (tensor_vacuum_translation A B) (tensorFields_translation A B)
    (tensorFields_local A B) (tensorFields_generate A B) hvac hT
  intro i
  cases i with
  | inl a => simpa only [tensorFields_inl, VertexOperator.ncoeff_rTensor,
      LinearMap.rTensor_tmul, A.ncoeff_neg_one_field_apply_vacuum]
      using hleft a
  | inr b => simpa only [tensorFields_inr, VertexOperator.ncoeff_lTensor,
      LinearMap.lTensor_tmul, B.ncoeff_neg_one_field_apply_vacuum]
      using hright b

end TauCeti.FormalVertexAxioms

namespace TauCeti.FormalVertexAxioms

variable {R V W V' W' : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup V'] [Module R V'] [AddCommGroup W'] [Module R W']
  {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W}
  {A' : FormalVertexAxioms R V'} {B' : FormalVertexAxioms R W'}

variable (A B) [HasUniqueDiv (V ⊗[R] W)] in
/-- The two factor-state families generate the full tensor-product vertex algebra. -/
theorem adjoin_tensorProduct_factors_eq_top :
    VertexSubalgebra.adjoin (A.tensorProduct B)
      (Set.range (fun a : V ↦ a ⊗ₜ[R] B.vacuum) ∪
        Set.range (fun b : W ↦ A.vacuum ⊗ₜ[R] b)) = ⊤ := by
  set S := VertexSubalgebra.adjoin (A.tensorProduct B)
    (Set.range (fun a : V ↦ a ⊗ₜ[R] B.vacuum) ∪
      Set.range (fun b : W ↦ A.vacuum ⊗ₜ[R] b))
  refine (VertexSubalgebra.eq_top_iff' S).2 ?_
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    have ha : a ⊗ₜ[R] B.vacuum ∈ S :=
      VertexSubalgebra.subset_adjoin _ (Set.mem_union_left _ ⟨a, rfl⟩)
    have hb : A.vacuum ⊗ₜ[R] b ∈ S :=
      VertexSubalgebra.subset_adjoin _ (Set.mem_union_right _ ⟨b, rfl⟩)
    simpa only [tensorProduct_field_left, VertexOperator.ncoeff_rTensor,
      LinearMap.rTensor_tmul, A.ncoeff_neg_one_field_apply_vacuum] using
      S.ncoeff_field_apply_mem (-1) ha hb
  | add x y hx hy => exact S.add_mem hx hy

namespace Hom

variable [HasUniqueDiv (V ⊗[R] W)] [HasUniqueDiv (V' ⊗[R] W')]

/-- The tensor product of two full vertex-algebra morphisms. -/
def tensorProduct (f : A.Hom A') (g : B.Hom B') :
    (A.tensorProduct B).Hom (A'.tensorProduct B') :=
  ofAdjoinEqTop (TensorProduct.map f.toLinearMap g.toLinearMap)
    (adjoin_tensorProduct_factors_eq_top A B)
    (by simp only [tensorProduct_vacuum, TensorProduct.map_tmul,
      coe_toLinearMap, map_vacuum]) (by
      rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩) n x
      · simp only [TensorProduct.map_tmul, coe_toLinearMap, map_vacuum,
          tensorProduct_field_left, VertexOperator.ncoeff_rTensor,
          LinearMap.map_rTensor, LinearMap.rTensor_map, f.comp_ncoeff_field]
      · simp only [TensorProduct.map_tmul, coe_toLinearMap, map_vacuum,
          tensorProduct_field_right, VertexOperator.ncoeff_lTensor,
          LinearMap.map_lTensor, LinearMap.lTensor_map, g.comp_ncoeff_field])

/-- The tensor morphism acts factorwise on pure tensors. -/
@[simp]
theorem tensorProduct_apply_tmul (f : A.Hom A') (g : B.Hom B') (a : V) (b : W) :
    f.tensorProduct g (a ⊗ₜ[R] b) = f a ⊗ₜ[R] g b := by
  simp only [tensorProduct, coe_ofAdjoinEqTop, TensorProduct.map_tmul, coe_toLinearMap]

end Hom

namespace Hom

variable (A B) [HasUniqueDiv (V ⊗[R] W)] in
/-- Tensoring identity vertex morphisms gives the identity vertex morphism. -/
@[simp]
theorem tensorProduct_id :
    (Hom.id A).tensorProduct (Hom.id B) = Hom.id (A.tensorProduct B) := by
  apply Hom.ext
  intro x
  simp only [tensorProduct, coe_ofAdjoinEqTop, toLinearMap_id, TensorProduct.map_id,
    LinearMap.id_apply, id_apply]

variable {U U' : Type*} [AddCommGroup U] [Module R U]
  [AddCommGroup U'] [Module R U']
  {C : FormalVertexAxioms R U} {C' : FormalVertexAxioms R U'}
  [HasUniqueDiv (V ⊗[R] W)] [HasUniqueDiv (V' ⊗[R] W')]
  [HasUniqueDiv (U ⊗[R] U')]

/-- Tensoring vertex morphisms respects composition. -/
@[simp]
theorem tensorProduct_comp (f : A.Hom A') (g : B.Hom B')
    (f' : A'.Hom C) (g' : B'.Hom C') :
    (f'.tensorProduct g').comp (f.tensorProduct g) = (f'.comp f).tensorProduct (g'.comp g) := by
  apply Hom.ext
  intro x
  simp only [comp_apply, tensorProduct, coe_ofAdjoinEqTop, toLinearMap_comp]
  exact TensorProduct.map_map _ _ _ _ x

end Hom

end TauCeti.FormalVertexAxioms
