/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.Submodule
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.RelationBlocks
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Coefficients of the pure relation blocks

The enveloping algebra span of the relations from either factor is the image of tensoring
the relation inclusion with the other algebra. When that algebra is projective over the
ground ring, its linear functionals detect membership in the block. This works without
choosing a basis or assuming the coefficient algebra is finite.

## Source

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation
by The Tau Ceti contributors, stage 28 (final Git tree
`6d0dc7a24351c35a40022ed385c50c9c9c1e0fd0`).
-/

public section

open MulOpposite
open scoped TensorProduct TauCeti.Algebra.TensorProduct.External TauCeti.RelativeQuadraticAlgebra

namespace TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation

open BalancedTensorProduct

variable {k A B V W : Type*} [CommRing k]

attribute [local instance 100] leftModule rightModule leftIsScalarTower rightIsScalarTower
  outerSMulCommClass TensorProduct.Algebra.module

section Left

variable [Ring A] [Algebra k A] [Semiring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
  [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V] [SMulCommClass A Aᵐᵒᵖ V]
  (R : Relations k A V)

/-- The left block is the image of tensoring the inclusion of `R` with `B`. -/
theorem mem_leftRelationBlock_iff_range (z : BalancedTensorProduct k A V V ⊗[k] B) :
    z ∈ leftRelationBlock (B := B) R ↔
      z ∈ LinearMap.range (((Subbimodule.toSubmodule R).restrictScalars k).subtype.rTensor B) := by
  rw [leftRelationBlock_eq_span]
  constructor
  · intro hz
    refine Submodule.span_induction_on_tensorProduct_enveloping hz ?_ (Submodule.zero_mem _)
      (fun _ _ ↦ Submodule.add_mem _)
    rintro _ ⟨x, hx, rfl⟩ a b c d
    have h := Subbimodule.smul_mem R a (Subbimodule.smul_mem' R (op c) hx)
    refine ⟨⟨_, (Subbimodule.mem_restrictScalars_toSubmodule k).2 h⟩ ⊗ₜ[k] (b * d), ?_⟩
    simp [TensorProduct.Algebra.smul_def, smul_eq_mul_unop]
  · rintro ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | tmul x b =>
      have hx := (Subbimodule.mem_restrictScalars_toSubmodule k).1 x.property
      simpa [leftRelationBlock_eq_span] using
        Subbimodule.smul_mem (leftRelationBlock (B := B) R) ((1 : A) ⊗ₜ[k] b)
          (tmul_one_mem_leftRelationBlock R hx)

/-- The coefficients in the right factor of a left block tensor all belong to `R`,
and under projectivity this characterises the block. -/
theorem mem_leftRelationBlock_iff_tensorComponent [Module.Projective k B]
    (z : BalancedTensorProduct k A V V ⊗[k] B) :
    z ∈ leftRelationBlock (B := B) R ↔
      ∀ f : Module.Dual k B, LinearMap.tensorComponent f z ∈ R := by
  let : AddCommGroup B := Module.addCommMonoidToAddCommGroup k
  rw [mem_leftRelationBlock_iff_range, LinearMap.rTensor_def,
    Submodule.tensor_mem_range_iff_forall_tensorComponent_mem]
  exact forall_congr' fun _ ↦ Subbimodule.mem_restrictScalars_toSubmodule k

end Left

section Right

variable [Semiring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W] [SMulCommClass B Bᵐᵒᵖ W]
  (P : Relations k B W)

/-- The right block is the image of tensoring `A` with the inclusion of `P`. -/
theorem mem_rightRelationBlock_iff_range (z : A ⊗[k] BalancedTensorProduct k B W W) :
    z ∈ rightRelationBlock (A := A) P ↔
      z ∈ LinearMap.range (((Subbimodule.toSubmodule P).restrictScalars k).subtype.lTensor A) := by
  rw [rightRelationBlock_eq_span]
  constructor
  · intro hz
    refine Submodule.span_induction_on_tensorProduct_enveloping hz ?_ (Submodule.zero_mem _)
      (fun _ _ ↦ Submodule.add_mem _)
    rintro _ ⟨x, hx, rfl⟩ a b c d
    have h := Subbimodule.smul_mem P b (Subbimodule.smul_mem' P (op d) hx)
    refine ⟨(a * c) ⊗ₜ[k] ⟨_, (Subbimodule.mem_restrictScalars_toSubmodule k).2 h⟩, ?_⟩
    simp [TensorProduct.Algebra.smul_def, smul_eq_mul_unop]
  · rintro ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | tmul a x =>
      have hx := (Subbimodule.mem_restrictScalars_toSubmodule k).1 x.property
      simpa [rightRelationBlock_eq_span] using
        Subbimodule.smul_mem (rightRelationBlock (A := A) P) (a ⊗ₜ[k] (1 : B))
          (one_tmul_mem_rightRelationBlock P hx)

/-- The coefficients in the left factor of a right block tensor all belong to `P`,
and under projectivity this characterises the block. -/
theorem mem_rightRelationBlock_iff_tensorComponent [Module.Projective k A]
    (z : A ⊗[k] BalancedTensorProduct k B W W) :
    z ∈ rightRelationBlock (A := A) P ↔
      ∀ f : Module.Dual k A, LinearMap.tensorComponent f (TensorProduct.comm k _ _ z) ∈ P := by
  let : AddCommGroup A := Module.addCommMonoidToAddCommGroup k
  rw [mem_rightRelationBlock_iff_range, ← LinearMap.comm_comp_rTensor_comp_comm_eq,
    LinearMap.range_comp, Submodule.mem_map_equiv, LinearEquiv.range_comp, TensorProduct.comm_symm,
    LinearMap.rTensor_def, Submodule.tensor_mem_range_iff_forall_tensorComponent_mem]
  exact forall_congr' fun _ ↦ Subbimodule.mem_restrictScalars_toSubmodule k

end Right

end TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation
