/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.External
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual

/-!
# The base-valued right dual of an external tensor product

The external product of two right-linear functionals sends an elementary tensor to the tensor
of their values. Finite right dual bases give the inverse comparison when the right modules
are finite projective. For bimodules, the comparison also intertwines the right actions by
precomposition.

## Source provenance

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation by
The Tau Ceti contributors, stages 22 and 26 (`22-external-right-dual.patch` and
`26-dual-mixed-coordinates.patch`, final Git tree `6d0dc7a24351c35a40022ed385c50c9c9c1e0fd0`).
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct

namespace TauCeti.BimoduleRightDual

variable (k A B M N : Type*) [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
  [AddCommMonoid M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  [AddCommMonoid N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N]

local notation "C" => A ⊗[k] B
local notation "X" => M ⊗[k] N
local notation "F" => BimoduleRightDual A M
local notation "G" => BimoduleRightDual B N
local notation "D" => F ⊗[k] G

/-- The right action on the external tensor of the original modules. -/
local instance (priority := 100) : Module Cᵐᵒᵖ X :=
  Algebra.TensorProduct.External.rightAction k A B M N

/-- The left action on the external tensor of the two value duals. -/
local instance (priority := 100) : Module C D :=
  Algebra.TensorProduct.External.leftAction k A B F G

private def pairValues : D →ₗ[k] X →ₗ[k] C :=
  TensorProduct.map₂ (LinearMap.restrictScalarsₗ k Aᵐᵒᵖ M A k)
    (LinearMap.restrictScalarsₗ k Bᵐᵒᵖ N B k)

private theorem pairValues_tmul (f : F) (g : G) (m : M) (n : N) :
    pairValues k A B M N (f ⊗ₜ[k] g) (m ⊗ₜ[k] n) = f m ⊗ₜ[k] g n := by
  simp [pairValues]

private theorem pairValues_right (z : D) (c : C) (x : X) :
    pairValues k A B M N z (op c • x) = pairValues k A B M N z x * c := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, add_mul, ha, hb]
  | tmul f g =>
    simpa only [AlgHom.id_apply] using
      (pairValues k A B M N (f ⊗ₜ[k] g)).map_external_op_smul_of_tmul (AlgHom.id k C)
        (by
          intro a b m n
          simp only [pairValues_tmul, map_smul, AlgHom.id_apply, smul_eq_mul_unop, unop_op,
            _root_.Algebra.TensorProduct.tmul_mul_tmul]) c x

/-- The external product of right-linear functionals is right-linear over the product base. -/
def external : D →ₗ[k] BimoduleRightDual C X where
  toFun z := {
    toFun := pairValues k A B M N z
    map_add' := map_add _
    map_smul' := fun c x ↦ by
      obtain ⟨c, rfl⟩ := op_surjective c
      simpa only [RingHom.id_apply, smul_eq_mul_unop, unop_op] using
        pairValues_right k A B M N z c x }
  map_add' z z' := LinearMap.ext fun x ↦ by simp
  map_smul' c z := LinearMap.ext fun x ↦ by simp

/-- The external functional on elementary tensors takes the tensor of its two values. -/
@[simp] theorem external_tmul (f : F) (g : G) (m : M) (n : N) :
    external k A B M N (f ⊗ₜ[k] g) (m ⊗ₜ[k] n) = f m ⊗ₜ[k] g n :=
  pairValues_tmul k A B M N f g m n

/-- The external dual map intertwines the left action on functional values. -/
theorem external_smul (c : C) (z : D) (x : X) :
    external k A B M N (c • z) x = c * external k A B M N z x := by
  change pairValues k A B M N (c • z) x = c * pairValues k A B M N z x
  simpa only [LinearMap.flip_apply, AlgHom.id_apply] using
    ((pairValues k A B M N).flip x).map_external_smul_of_tmul (AlgHom.id k C)
      (by
        intro a b f g
        simp only [LinearMap.flip_apply, AlgHom.id_apply]
        induction x using TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add, mul_add, hx, hy]
        | tmul m n =>
          simp only [pairValues_tmul, _root_.Algebra.TensorProduct.tmul_mul_tmul,
            LinearMap.smul_apply, smul_eq_mul]) c z

private theorem value_dual_basis {S V : Type*} [Semiring S] [AddCommMonoid V] [Module Sᵐᵒᵖ V]
    [Module.Finite Sᵐᵒᵖ V] [Module.Projective Sᵐᵒᵖ V] :
    ∃ (n : ℕ) (v : Fin n → V) (f : Fin n → BimoduleRightDual S V),
      ∀ x : V, ∑ i, op (f i x) • v i = x := by
  obtain ⟨n, v, f, h⟩ := exists_sum_dual_smul_eq (R := Sᵐᵒᵖ) (M := V)
  exact ⟨n, v, fun i ↦ (opDualCodomainEquiv S V).symm (f i), fun x ↦ by simpa using h x⟩

private theorem expand_dual {S V : Type*} [Semiring S] [AddCommMonoid V] [Module Sᵐᵒᵖ V]
    {n : ℕ} (v : Fin n → V) (f : Fin n → BimoduleRightDual S V)
    (h : ∀ x : V, ∑ i, op (f i x) • v i = x) (g : BimoduleRightDual S V) :
    ∑ i, g (v i) • f i = g := by
  ext x
  simpa only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_smul,
    smul_eq_mul_unop, unop_op, smul_eq_mul] using congrArg g (h x)

/-- The external right-dual map is bijective for finite projective right modules. -/
theorem external_bijective [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M]
    [Module.Finite Bᵐᵒᵖ N] [Module.Projective Bᵐᵒᵖ N] :
    Function.Bijective (external k A B M N) := by
  obtain ⟨_, v, f, hv⟩ := value_dual_basis (S := A) (V := M)
  obtain ⟨_, w, g, hw⟩ := value_dual_basis (S := B) (V := N)
  let inv (h : BimoduleRightDual C X) : D :=
    ∑ a, ∑ b, h (v a ⊗ₜ[k] w b) • (f a ⊗ₜ[k] g b)
  have rightInverse (h : BimoduleRightDual C X) : external k A B M N (inv h) = h := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m n =>
      calc
        _ = ∑ a, ∑ b, h (op ((f a m) ⊗ₜ[k] (g b n)) • (v a ⊗ₜ[k] w b)) := by
          simp only [inv, map_sum, LinearMap.sum_apply, external_smul, external_tmul,
            map_smul, smul_eq_mul_unop, unop_op]
        _ = h (m ⊗ₜ[k] n) := by
          simp only [Algebra.TensorProduct.External.op_tmul_smul_tmul, ← map_sum,
            ← TensorProduct.tmul_sum, hw, ← TensorProduct.sum_tmul, hv]
  have leftInverse (z : D) : inv (external k A B M N z) = z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      simpa only [inv, map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib] using
        congrArg₂ (· + ·) hx hy
    | tmul a b =>
      calc
        _ = (∑ l, a (v l) • f l) ⊗ₜ[k] (∑ r, b (w r) • g r) := by
          rw [TensorProduct.sum_tmul]
          simp only [inv, external_tmul, Algebra.TensorProduct.External.tmul_smul_tmul,
            TensorProduct.tmul_sum]
        _ = a ⊗ₜ[k] b := by rw [expand_dual v f hv a, expand_dual w g hw b]
  exact ⟨Function.LeftInverse.injective leftInverse,
    Function.RightInverse.surjective rightInverse⟩

/-- The external product of the two right duals identifies with the right dual over the product
base when both original modules are finite projective on the right. -/
def externalEquiv [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M]
    [Module.Finite Bᵐᵒᵖ N] [Module.Projective Bᵐᵒᵖ N] :
    D ≃ₗ[k] BimoduleRightDual C X :=
  LinearEquiv.ofBijective _ (external_bijective k A B M N)

/-- The external comparison tensors the values of elementary functionals on elementary inputs. -/
@[simp] theorem externalEquiv_tmul [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M]
    [Module.Finite Bᵐᵒᵖ N] [Module.Projective Bᵐᵒᵖ N] (f : F) (g : G) (m : M) (n : N) :
    externalEquiv k A B M N (f ⊗ₜ[k] g) (m ⊗ₜ[k] n) = f m ⊗ₜ[k] g n :=
  external_tmul k A B M N f g m n

section Actions

variable [Module A M] [Module B N] [IsScalarTower k A M] [IsScalarTower k B N]
  [SMulCommClass A Aᵐᵒᵖ M] [SMulCommClass B Bᵐᵒᵖ N]

attribute [local instance] rightModule rightIsScalarTower

/-- The left action on the external tensor of the original bimodules. -/
local instance (priority := 100) : Module C X :=
  Algebra.TensorProduct.External.leftAction k A B M N

/-- The right action by precomposition in the two external dual factors. -/
local instance (priority := 100) : Module Cᵐᵒᵖ D :=
  Algebra.TensorProduct.External.rightAction k A B F G

/-- Right scalars on the external dual act by the left action on its arguments. -/
theorem external_op_smul (c : C) (z : D) (x : X) :
    external k A B M N (op c • z) x = external k A B M N z (c • x) := by
  induction c using TensorProduct.inductionOn with
  | add a b ha hb => simp only [op_add, add_smul, map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [smul_add, map_add, LinearMap.add_apply, hz, hw]
    | tmul f g =>
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
      | tmul m n =>
        simp only [Algebra.TensorProduct.External.op_tmul_smul_tmul,
          Algebra.TensorProduct.External.tmul_smul_tmul, external_tmul, op_smul_apply]

end Actions

end TauCeti.BimoduleRightDual
