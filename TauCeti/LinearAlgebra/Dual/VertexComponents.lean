/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.Algebra.Group.Pi.Lemmas

/-
Adapted from stage 08 of the unpublished DGAInfinity-11.1-remaining-milestones formalisation by
The Tau Ceti contributors.
-/

/-!
# Vertex components of a bimodule dual over a power of a commutative semiring

For the coordinate idempotents of the vertex algebra, the component of the right
dual from one vertex to another is the scalar dual of the reversed component of the
original bimodule. The identification evaluates a right form at the original right
vertex; its inverse extends by the two endpoint projections.

Open the scope `TauCeti.PiBimodule` to infer commutation with ground scalars from the
right scalar tower and the commuting vertex actions. The left action may be twisted.
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti

open scoped TauCeti.BimoduleRightDual

variable (k I : Type*)
local notation "S" => I → k
local notation "ε" => (fun i : I ↦ (Pi.single i (1 : k) : I → k))

/-- Classical equality for the vertex coordinates. -/
local instance vertexComponentsDecidableEq : DecidableEq I := Classical.decEq I

namespace PiBimodule

/-- Ground scalars act through the right vertex action, so they commute with the left action. -/
scoped instance (priority := 100) leftSMulCommClass [Monoid k] (M : Type*) [SMul k M]
    [SMul (I → k) M] [MulAction (I → k)ᵐᵒᵖ M] [IsScalarTower k (I → k)ᵐᵒᵖ M]
    [SMulCommClass (I → k) (I → k)ᵐᵒᵖ M] : SMulCommClass S k M :=
  smulCommClass_of_isScalarTower Sᵐᵒᵖ

/-- For the opposite vertex algebra, left multiplication by a ground scalar on
coefficients commutes with the right vertex action. -/
scoped instance (priority := 100) rightSMulCommClass [Monoid k] (M : Type*) [SMul k M]
    [MulAction (I → k)ᵐᵒᵖ M] [IsScalarTower k (I → k)ᵐᵒᵖ M] : SMulCommClass Sᵐᵒᵖ k M where
  smul_comm s c x := by
    rw [← smul_one_smul Sᵐᵒᵖ c x, ← mul_smul, mul_smul_one, smul_assoc]

section Components

variable [Semiring k] (M : Type*) [AddCommMonoid M] [Module k M]
  [Module (I → k) M] [Module (I → k)ᵐᵒᵖ M]
  [SMulCommClass (I → k) k M] [SMulCommClass (I → k)ᵐᵒᵖ k M]

/-- Vectors fixed by the left idempotent at the target and the right idempotent at the source. -/
def vertexComponent (i j : I) : Submodule k M where
  carrier := {x | ε i • x = x ∧ op (ε j) • x = x}
  zero_mem' := by simp
  add_mem' hx hy := ⟨by rw [smul_add, hx.1, hy.1], by rw [smul_add, hx.2, hy.2]⟩
  smul_mem' c x hx :=
    ⟨(smul_comm _ c x).trans (congrArg (c • ·) hx.1),
     (smul_comm _ c x).trans (congrArg (c • ·) hx.2)⟩

/-- A vector belongs to the component when both endpoint idempotents fix it. -/
theorem mem_vertexComponent_iff [decEq : DecidableEq I] (i j : I) (x : M) :
    x ∈ vertexComponent k I M i j ↔
      @Pi.single I (fun _ ↦ k) _ decEq i 1 • x = x ∧
        op (@Pi.single I (fun _ ↦ k) _ decEq j 1) • x = x := by
  simp only [Pi.single_decidableEq]
  rfl

variable [SMulCommClass (I → k) (I → k)ᵐᵒᵖ M]

/-- Compress a vector to its two chosen endpoints. -/
def projectVertex (i j : I) : M →ₗ[k] vertexComponent k I M i j where
  toFun x := ⟨ε i • (op (ε j) • x), by
    constructor
    · rw [← mul_smul, (IsIdempotentElem.piSingle_one (α := fun _ : I ↦ k) i).eq]
    · rw [← smul_comm (ε i) (op (ε j)), ← mul_smul, ← op_mul,
        (IsIdempotentElem.piSingle_one (α := fun _ : I ↦ k) j).eq]⟩
  map_add' x y := Subtype.ext (by simp [smul_add])
  map_smul' c x := Subtype.ext (by
    simp only [Submodule.coe_smul, RingHom.id_apply]
    rw [smul_comm (op (ε j)) c, smul_comm (ε i) c])

/-- Compression acts by the right and left endpoint idempotents on the underlying vector. -/
@[simp] theorem coe_projectVertex [decEq : DecidableEq I] (i j : I) (x : M) :
    (projectVertex k I M i j x : M) =
      @Pi.single I (fun _ ↦ k) _ decEq i 1 • (op (@Pi.single I (fun _ ↦ k) _ decEq j 1) • x) := by
  simp only [Pi.single_decidableEq]
  rfl

/-- Compression fixes vectors already in the selected component. -/
@[simp] theorem projectVertex_coe (i j : I) (x : vertexComponent k I M i j) :
    projectVertex k I M i j x = x := by
  apply Subtype.ext
  rw [coe_projectVertex, x.property.2, x.property.1]

end Components

variable [Semiring k] (M : Type*) [AddCommMonoid M] [Module k M]
  [Module (I → k) M] [Module (I → k)ᵐᵒᵖ M] [SMulCommClass (I → k) (I → k)ᵐᵒᵖ M]

/-- The right action on the compressed vector uses only its source coordinate. -/
theorem projectVertex_op_smul [IsScalarTower k (I → k)ᵐᵒᵖ M] (i j : I) (s : Sᵐᵒᵖ) (x : M) :
    projectVertex k I M i j (s • x) = s.unop j • projectVertex k I M i j x := by
  apply Subtype.ext
  rw [Submodule.coe_smul, coe_projectVertex, coe_projectVertex]
  rw [← mul_smul, ← smul_comm (ε i) (s.unop j), ← smul_assoc (s.unop j) (op (ε j)) x]
  congr 1
  apply congrArg (· • x)
  apply unop_injective
  rw [unop_mul, unop_smul, unop_op, Pi.smul_single_one, ← Pi.single_mul_right, mul_one]

end PiBimodule

section Dual

variable [CommSemiring k] (M : Type*) [AddCommMonoid M] [Module k M]
  [Module (I → k) M] [Module (I → k)ᵐᵒᵖ M]
  [IsScalarTower k (I → k)ᵐᵒᵖ M]

namespace BimoduleRightDual

open PiBimodule

variable [SMulCommClass (I → k) (I → k)ᵐᵒᵖ M]

local notation "D" => BimoduleRightDual S M

private def fromVertexDual (i j : I) (h : Module.Dual k (vertexComponent k I M i j)) : D where
  toFun x := Pi.single (M := fun _ : I ↦ k) j (h (projectVertex k I M i j x))
  map_add' x y := by ext l; by_cases hl : l = j <;> simp [hl]
  map_smul' a x := by
    ext l
    simp only [projectVertex_op_smul, map_smul, RingHom.id_apply, MulOpposite.smul_eq_mul_unop,
      Pi.mul_apply, smul_eq_mul]
    by_cases hl : l = j <;> simp [hl, mul_comm]

private theorem fromVertexDual_mem (i j : I) (h : Module.Dual k (vertexComponent k I M i j)) :
    fromVertexDual k I M i j h ∈ vertexComponent k I D j i := by
  constructor
  · apply LinearMap.ext
    intro x
    ext l
    by_cases hl : l = j <;> simp [fromVertexDual, LinearMap.smul_apply, hl]
  · apply LinearMap.ext
    intro x
    rw [OppositeDual.rightDualModule_smul_apply]
    have hp : projectVertex k I M i j (ε i • x) = projectVertex k I M i j x := by
      apply Subtype.ext
      rw [coe_projectVertex, coe_projectVertex, ← smul_comm (ε i) (op (ε j)), ← mul_smul,
        (IsIdempotentElem.piSingle_one (α := fun _ : I ↦ k) i).eq]
    simp [fromVertexDual, hp]

/-- The vertex component of a right bimodule dual is the ordinary dual of the reversed
component. In quiver notation an arrow from the source to the target changes direction. -/
def vertexDualEquiv (i j : I) :
    vertexComponent k I D j i ≃ₗ[k] Module.Dual k (vertexComponent k I M i j) where
  toFun f := (LinearMap.proj j).comp
    ((f.val.restrictScalars k).comp (vertexComponent k I M i j).subtype)
  invFun h := ⟨fromVertexDual k I M i j h, fromVertexDual_mem k I M i j h⟩
  left_inv f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have hval := LinearMap.congr_fun f.property.1 x
    have harg (y : M) : f.val (ε i • y) = f.val y :=
      (OppositeDual.rightDualModule_smul_apply S S M (ε i) f.val y).symm.trans
        (LinearMap.congr_fun f.property.2 y)
    ext l
    simp only [fromVertexDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.restrictScalars_apply, Submodule.coe_subtype,
      coe_projectVertex]
    rw [harg, map_smul]
    have hh := congrFun hval l
    simp only [LinearMap.smul_apply, smul_eq_mul, Pi.mul_apply] at hh
    by_cases hl : l = j
    · subst l
      simp [MulOpposite.smul_eq_mul_unop]
    · simpa [hl] using hh
  right_inv h := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.restrictScalars_apply,
      Submodule.coe_subtype, fromVertexDual, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
      projectVertex_coe]
  map_add' _ _ := by apply LinearMap.ext; intro x; rfl
  map_smul' _ _ := by apply LinearMap.ext; intro x; rfl

/-- The component equivalence evaluates a right form at the original source coordinate. -/
@[simp]
theorem vertexDualEquiv_apply (i j : I) (f : vertexComponent k I D j i)
    (x : vertexComponent k I M i j) : vertexDualEquiv k I M i j f x = f.val x j := (rfl)

/-- The inverse component equivalence extends a scalar form by endpoint compression,
with its value supported at the original source vertex. -/
@[simp] theorem vertexDualEquiv_symm_apply [decEq : DecidableEq I] (i j : I)
    (h : Module.Dual k (vertexComponent k I M i j)) (x : M) :
    ((vertexDualEquiv k I M i j).symm h).val x =
      @Pi.single I (fun _ ↦ k) _ decEq j (h (projectVertex k I M i j x)) := by
  simp only [Pi.single_decidableEq]
  rfl

end BimoduleRightDual

end Dual

end TauCeti
