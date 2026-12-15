/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.Module
public import Mathlib.LinearAlgebra.TensorProduct.Opposite
import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# External tensor products of bimodules

The tensor product of two modules over separate algebras has the external action of the tensor
product algebra. If both factors act through all endomorphisms of nonzero finite-dimensional
vector spaces over a field, their external tensor product is simple. For bimodules, transporting
the tensor of the right actions along the opposite algebra equivalence gives commuting left
and right actions on the external product.
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct

namespace TauCeti.Algebra.TensorProduct.External

section Actions

variable (k A B : Type*) [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
variable (M L N P : Type*)
  [AddCommMonoid M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  [AddCommMonoid L] [Module k L] [Module Bᵐᵒᵖ L] [IsScalarTower k Bᵐᵒᵖ L]
  [AddCommMonoid N] [Module k N] [Module A N] [IsScalarTower k A N]
  [AddCommMonoid P] [Module k P] [Module B P] [IsScalarTower k B P]

local notation "C" => A ⊗[k] B

/-- The external left action is the tensor of the two given left actions. Within this scope it
takes precedence over the regular module instance when the two carriers coincide. -/
scoped instance (priority := 1200) leftAction : Module C (N ⊗[k] P) :=
  Module.compHom _ (BialgebraModule.tensorPairAction (A := A) (B := B) k N P).toRingHom

/-- The external right action transports the tensor of the opposite actions. Within this scope
it takes precedence over the regular right action when the two carriers coincide. -/
scoped instance (priority := 1200) rightAction : Module Cᵐᵒᵖ (M ⊗[k] L) :=
  Module.compHom _ ((BialgebraModule.tensorPairAction (A := Aᵐᵒᵖ) (B := Bᵐᵒᵖ) k M L).comp
    (_root_.Algebra.TensorProduct.opAlgEquiv k k A B).symm.toAlgHom).toRingHom

/-- Scalar notation in this scope uses the scalar multiplication of the external left module.
This also selects the external operation for an external product of regular modules. -/
scoped instance (priority := 1200) leftSMul : SMul C (N ⊗[k] P) :=
  (leftAction k A B N P).toDistribMulAction.toDistribSMul.toSMul

/-- Scalar notation in this scope uses the scalar multiplication of the external
right module. -/
scoped instance (priority := 1200) rightSMul : SMul Cᵐᵒᵖ (M ⊗[k] L) :=
  (rightAction k A B M L).toDistribMulAction.toDistribSMul.toSMul

/-- The external scalar action of this scope is evaluation of the tensor-product
representation `TauCeti.BialgebraModule.tensorPairAction`. -/
theorem _root_.TauCeti.BialgebraModule.smul_eq_tensorPairAction (c : C) (v : N ⊗[k] P) :
    c • v = BialgebraModule.tensorPairAction k N P c v := rfl

/-- An elementary tensor in the product algebra acts on the two left factors separately. -/
@[simp] theorem tmul_smul_tmul (a : A) (b : B) (n : N) (p : P) :
    (a ⊗ₜ[k] b) • (n ⊗ₜ[k] p) = (a • n) ⊗ₜ[k] (b • p) :=
  BialgebraModule.tensorPairAction_tmul k N P a b n p

/-- An elementary tensor in the product algebra acts on the two right factors separately. -/
@[simp] theorem op_tmul_smul_tmul (a : A) (b : B) (m : M) (l : L) :
    op (a ⊗ₜ[k] b) • (m ⊗ₜ[k] l) = (op a • m) ⊗ₜ[k] (op b • l) := by
  -- Expose the transported action to calculate the opposite algebra equivalence.
  change BialgebraModule.tensorPairAction k M L
    ((_root_.Algebra.TensorProduct.opAlgEquiv k k A B).symm (op (a ⊗ₜ[k] b))) _ = _
  simp

end Actions

section Bimodule

variable (k A B M L : Type*) [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
  [AddCommMonoid M] [Module k M] [AddCommMonoid L] [Module k L]

local notation "C" => A ⊗[k] B
local notation "X" => M ⊗[k] L

section Left

variable [Module A M] [Module B L] [IsScalarTower k A M] [IsScalarTower k B L]

/-- Ground scalars commute with the external left action. -/
scoped instance leftTower : IsScalarTower k C X where
  smul_assoc c b x := by
    -- The endomorphism-valued action is linear in the external algebra element.
    change BialgebraModule.tensorPairAction k M L (c • b) x =
      c • BialgebraModule.tensorPairAction k M L b x
    rw [map_smul, LinearMap.smul_apply]

end Left

section Right

variable [Module Aᵐᵒᵖ M] [Module Bᵐᵒᵖ L] [IsScalarTower k Aᵐᵒᵖ M] [IsScalarTower k Bᵐᵒᵖ L]

/-- Ground scalars commute with the external right action. -/
scoped instance rightTower : IsScalarTower k Cᵐᵒᵖ X where
  smul_assoc c b x := by
    let e := (_root_.Algebra.TensorProduct.opAlgEquiv k k A B).symm
    -- Expose the transport along the opposite equivalence before using linearity.
    change BialgebraModule.tensorPairAction k M L (e (c • b)) x =
      c • BialgebraModule.tensorPairAction k M L (e b) x
    rw [map_smul, map_smul, LinearMap.smul_apply]

end Right

variable [Module A M] [Module B L] [IsScalarTower k A M] [IsScalarTower k B L]
  [Module Aᵐᵒᵖ M] [Module Bᵐᵒᵖ L] [IsScalarTower k Aᵐᵒᵖ M] [IsScalarTower k Bᵐᵒᵖ L]
  [SMulCommClass A Aᵐᵒᵖ M] [SMulCommClass B Bᵐᵒᵖ L]

/-- External products of bimodules carry commuting left and right actions. -/
scoped instance bimoduleComm : SMulCommClass C Cᵐᵒᵖ X where
  smul_comm c d x := by
    obtain ⟨d, rfl⟩ := op_surjective d
    induction c using TensorProduct.inductionOn with
    | add a b ha hb => simp only [add_smul, smul_add, ha, hb]
    | tmul a b =>
      induction d using TensorProduct.inductionOn with
      | add c d hc hd => simp only [op_add, add_smul, smul_add, hc, hd]
      | tmul c d =>
        induction x using TensorProduct.inductionOn with
        | add x y hx hy => simp only [smul_add, hx, hy]
        | tmul m l => simp [smul_comm a (op c), smul_comm b (op d)]

end Bimodule

section Simple

variable {K A B M N : Type*} [Field K] [Ring A] [Algebra K A]
  [Ring B] [Algebra K B] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Module A M] [Module B N]
  [IsScalarTower K A M] [IsScalarTower K B N]
  [Nontrivial M] [Nontrivial N] [FiniteDimensional K M] [FiniteDimensional K N]

/-- If both factors act through all linear endomorphisms of nonzero finite-dimensional
vector spaces, their external tensor product is simple. -/
theorem isSimpleModule_of_lsmul_surjective
    (hM : Function.Surjective (Algebra.lsmul K K M : A →ₐ[K] Module.End K M))
    (hN : Function.Surjective (Algebra.lsmul K K N : B →ₐ[K] Module.End K N)) :
    IsSimpleModule (A ⊗[K] B) (M ⊗[K] N) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : N)
  have : Nontrivial (M ⊗[K] N) :=
    TensorProduct.nontrivial_of_linearMap_injective_of_flat_left K M N
      (LinearMap.toSpanSingleton K N v) (smul_left_injective K hv)
  have hs : IsSimpleModule (Module.End K (M ⊗[K] N)) (M ⊗[K] N) := inferInstance
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨this, fun v hv w ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.1 hs).2 v hv w
  obtain ⟨z, rfl⟩ := BialgebraModule.tensorPairAction_surjective K M N hM hN φ
  exact ⟨z, by
    simpa only [LinearMap.toSpanSingleton_apply, BialgebraModule.smul_eq_tensorPairAction,
      Module.End.smul_def] using hφ⟩

end Simple

end TauCeti.Algebra.TensorProduct.External

namespace LinearMap

open scoped TauCeti.Algebra.TensorProduct.External

variable {k A B M N H : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [Semiring B] [Algebra k B] [AddCommMonoid M] [Module k M]
  [AddCommMonoid N] [Module k N] [Semiring H] [Algebra k H]

section Left

variable [Module A M] [Module B N] [IsScalarTower k A M] [IsScalarTower k B N]

/-- To intertwine an external left action with multiplication through an algebra map,
it suffices to check the formula on elementary tensors in the algebra and the module. -/
theorem map_external_smul_of_tmul (f : (M ⊗[k] N) →ₗ[k] H) (j : (A ⊗[k] B) →ₐ[k] H)
    (h : ∀ a b m n, f ((a • m) ⊗ₜ[k] (b • n)) = j (a ⊗ₜ[k] b) * f (m ⊗ₜ[k] n))
    (c : A ⊗[k] B) (x : M ⊗[k] N) : f (c • x) = j c * f x := by
  induction c using TensorProduct.inductionOn with
  | add a b ha hb => simp only [add_smul, map_add, add_mul, ha, hb]
  | tmul a b =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [smul_add, map_add, mul_add, hx, hy]
    | tmul m n =>
      simpa only [TauCeti.Algebra.TensorProduct.External.tmul_smul_tmul] using h a b m n

end Left

section Right

variable [Module Aᵐᵒᵖ M] [Module Bᵐᵒᵖ N] [IsScalarTower k Aᵐᵒᵖ M]
  [IsScalarTower k Bᵐᵒᵖ N]

/-- To intertwine an external right action with multiplication through an algebra map,
it suffices to check the formula on elementary tensors in the algebra and the module. -/
theorem map_external_op_smul_of_tmul (f : (M ⊗[k] N) →ₗ[k] H) (j : (A ⊗[k] B) →ₐ[k] H)
    (h : ∀ a b m n,
      f ((op a • m) ⊗ₜ[k] (op b • n)) = f (m ⊗ₜ[k] n) * j (a ⊗ₜ[k] b))
    (c : A ⊗[k] B) (x : M ⊗[k] N) : f (op c • x) = f x * j c := by
  induction c using TensorProduct.inductionOn with
  | add a b ha hb => simp only [op_add, add_smul, map_add, mul_add, ha, hb]
  | tmul a b =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [smul_add, map_add, add_mul, hx, hy]
    | tmul m n =>
      simpa only [TauCeti.Algebra.TensorProduct.External.op_tmul_smul_tmul] using h a b m n

end Right

end LinearMap
