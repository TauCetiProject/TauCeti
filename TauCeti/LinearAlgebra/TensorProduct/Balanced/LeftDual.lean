/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.BimoduleBidual
import TauCeti.Algebra.TensorProduct.Module

/-!
# The ordered tensor pairing for left bimodule duals

The pairing sends `f ⊗ g` to the functional `v ⊗ w ↦ g (f w •ᵣ v)`, where the scalar
`f w` acts on the right of `v`. This reverses the order of the dual factors. The comparison
is an equivalence if the second original factor is finite projective on the left.

Mixed bidual evaluation on both factors of a balanced tensor identifies this left pairing
with the original right pairing, with the two arguments interchanged.

## Source

The left pairing and mixed tensor comparison are adapted from the unpublished
`DGAInfinity-11.1-remaining-milestones` formalisation by The Tau Ceti contributors,
stage 06 (`06-direct-left-quadratic-dual.patch`, Git tree
`d66d6bb4e5d6d32f0975552067654e80128a4989`).
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct

namespace TauCeti.BimoduleLeftDual

open scoped TauCeti.BimoduleLeftDual

variable (k : Type*) (S : Type*) (V : Type*) (W : Type*) [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module S W] [IsScalarTower k S W]

attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule
  BalancedTensorProduct.leftIsScalarTower BalancedTensorProduct.rightIsScalarTower
  BalancedTensorProduct.outerSMulCommClass

local notation "L" => Module.Dual S
local notation "T" => BalancedTensorProduct k S V W
local notation "U" => BalancedTensorProduct k S (L W) (L V)
local notation "tm" => BalancedTensorProduct.tmul k S
local notation "E" => S ⊗[k] Sᵐᵒᵖ

private def uncurry (F : W →ₗ[S] L V) : L T := by
  let B := ((LinearMap.restrictScalarsₗ k S V S k).comp (F.restrictScalars k)).flip
  have hb (s : S) (v : V) (w : W) : B (op s • v) w = B v (s • w) := by
    simp only [B, LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.restrictScalarsₗ_apply,
      LinearMap.restrictScalars_apply, F.map_smul, smul_apply]
  exact
    { __ := (BalancedTensorProduct.lift B hb).toAddHom
      map_smul' := fun s z ↦ BalancedTensorProduct.lift_smul_left S B hb
        (fun a v w ↦ (F w).map_smul a v) s z }

private theorem uncurry_tmul (F : W →ₗ[S] L V) (v : V) (w : W) :
    uncurry k S V W F (tm v w) = F w v := by
  unfold uncurry
  exact BalancedTensorProduct.lift_tmul ..

omit [IsScalarTower k Sᵐᵒᵖ V] [IsScalarTower k S W] in
private theorem dual_ext {F G : L T} (h : ∀ v w, F (tm v w) = G (tm v w)) : F = G :=
  (LinearMap.restrictScalars_injective k) (BalancedTensorProduct.hom_ext h)

private def curry (F : L T) : W →ₗ[S] L V where
  toFun w :=
    { toFun := fun v ↦ F (tm v w)
      map_add' := fun x y ↦ by rw [BalancedTensorProduct.add_tmul, map_add]
      map_smul' := fun s v ↦ by
        rw [← BalancedTensorProduct.smul_tmul_left, map_smul, RingHom.id_apply] }
  map_add' x y := LinearMap.ext fun v ↦ by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      BalancedTensorProduct.tmul_add, map_add]
  map_smul' s w := LinearMap.ext fun v ↦ by
    simpa only [RingHom.id_apply, smul_apply, LinearMap.coe_mk, AddHom.coe_mk] using
      congrArg F (BalancedTensorProduct.balance k S s v w).symm

private def uncurryEquiv : (W →ₗ[S] L V) ≃ₗ[k] L T where
  toFun := uncurry k S V W
  invFun := curry k S V W
  left_inv F := LinearMap.ext fun w ↦ LinearMap.ext fun v ↦ uncurry_tmul k S V W F v w
  right_inv F := dual_ext k S V W fun v w ↦ uncurry_tmul k S V W _ v w
  map_add' F G := dual_ext k S V W fun v w ↦ by simp [uncurry_tmul]
  map_smul' r F := dual_ext k S V W fun v w ↦ by simp [uncurry_tmul, LinearMap.smul_apply]

/-- The ordered evaluation pairing on the two left-dual factors. -/
def tensorMap : U →ₗ[k] L T :=
  (uncurryEquiv k S V W).toLinearMap ∘ₗ balancedDualTensorHom k S W (L V)

/-- Ordered evaluation contracts the left form on the second original factor first. -/
@[simp]
theorem tensorMap_tmul_tmul (f : L W) (g : L V) (v : V) (w : W) :
    tensorMap k S V W (tm f g) (tm v w) = g (op (f w) • v) :=
  (uncurry_tmul k S V W (balancedDualTensorHom k S W (L V) (tm f g)) v w).trans
    (by rw [balancedDualTensorHom_tmul, smul_apply])

private theorem tensorMap_op_smul (b : Sᵐᵒᵖ) (z : U) :
    tensorMap k S V W (b • z) = b • tensorMap k S V W z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht f g =>
    apply dual_ext k S V W
    intro v w
    simp [LinearMap.smul_apply]
  | ha x y hx hy => simp [smul_add, hx, hy]

variable [Module Sᵐᵒᵖ W] [IsScalarTower k Sᵐᵒᵖ W] [SMulCommClass S Sᵐᵒᵖ W]

private theorem tensorMap_smul (s : S) (z : U) :
    tensorMap k S V W (s • z) = s • tensorMap k S V W z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht f g =>
    apply dual_ext k S V W
    intro v w
    simp
  | ha x y hx hy => simp [smul_add, hx, hy]

/-- The enveloping action on the two left-dual factors. -/
local instance : Module E U := TensorProduct.Algebra.module
/-- The enveloping action on left forms on the balanced tensor product. -/
local instance : Module E (L T) := TensorProduct.Algebra.module

/-- The ordered pairing as a map over the enveloping algebra. -/
def tensorBimoduleMap : U →ₗ[E] L T :=
  Algebra.TensorProduct.linearMapOfFactors U (tensorMap k S V W)
    (fun s z ↦ by
      simpa only [TensorProduct.Algebra.smul_def, one_smul] using tensorMap_smul k S V W s z)
    (fun b z ↦ by
      simpa only [TensorProduct.Algebra.smul_def, one_smul] using tensorMap_op_smul k S V W b z)

/-- The enveloping-algebra map has the same values as the ordered pairing over the ground ring. -/
theorem tensorBimoduleMap_apply (z : U) : tensorBimoduleMap k S V W z = tensorMap k S V W z :=
  Algebra.TensorProduct.linearMapOfFactors_apply ..

/-- The enveloping-algebra map computes by ordered evaluation on pure tensors. -/
@[simp]
theorem tensorBimoduleMap_tmul_tmul (f : L W) (g : L V) (v : V) (w : W) :
    tensorBimoduleMap k S V W (tm f g) (tm v w) = g (op (f w) • v) := by
  rw [tensorBimoduleMap_apply, tensorMap_tmul_tmul]

/-- Evaluating the enveloping action scales the argument on the right and multiplies
values on the right. -/
theorem tensorBimoduleMap_smul_tmul_apply (s b : S) (z : U) (x : T) :
    tensorBimoduleMap k S V W ((s ⊗ₜ[k] op b) • z) x =
      tensorBimoduleMap k S V W z (op s • x) * b := by
  rw [map_smul, TensorProduct.Algebra.smul_def, smul_apply, LinearMap.smul_apply,
    MulOpposite.smul_eq_mul_unop, unop_op]

variable [Module.Finite S W] [Module.Projective S W]

/-- Duality reverses the factors of a balanced tensor. Only its second original factor needs
finiteness and projectivity on the left. -/
def tensorBimoduleEquiv : U ≃ₗ[E] L T := by
  apply LinearEquiv.ofBijective (tensorBimoduleMap k S V W)
  rw [funext (tensorBimoduleMap_apply k S V W)]
  exact (uncurryEquiv k S V W).bijective.comp
    (balancedDualTensorHom_bijective (P := W) (N := L V) k S)

/-- Forgetting the inverse gives the ordered pairing over the enveloping algebra. -/
theorem tensorBimoduleEquiv_toLinearMap :
    (tensorBimoduleEquiv k S V W).toLinearMap = tensorBimoduleMap k S V W :=
  LinearMap.ext fun _ ↦ rfl

/-- The enveloping-algebra equivalence computes by ordered evaluation on pure tensors. -/
@[simp]
theorem tensorBimoduleEquiv_tmul_tmul (f : L W) (g : L V) (v : V) (w : W) :
    tensorBimoduleEquiv k S V W (tm f g) (tm v w) = g (op (f w) • v) := by
  rw [← LinearEquiv.coe_toLinearMap, tensorBimoduleEquiv_toLinearMap, tensorBimoduleMap_tmul_tmul]

end TauCeti.BimoduleLeftDual

namespace TauCeti.BimoduleRightDual

open scoped TauCeti.BimoduleLeftDual TauCeti.BimoduleRightDual

variable (k : Type*) (S : Type*) (V : Type*) (W : Type*) [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module Sᵐᵒᵖ V] [IsScalarTower k Sᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module S W] [Module Sᵐᵒᵖ W]
  [IsScalarTower k Sᵐᵒᵖ W] [SMulCommClass S Sᵐᵒᵖ W]
  [Module.Finite Sᵐᵒᵖ V] [Module.Projective Sᵐᵒᵖ V]
  [Module.Finite Sᵐᵒᵖ W] [Module.Projective Sᵐᵒᵖ W]

local notation "D" => BimoduleRightDual S
local notation "L" => Module.Dual S
local notation "T" => BalancedTensorProduct k S V W
local notation "U" => BalancedTensorProduct k S (D W) (D V)
local notation "tm" => BalancedTensorProduct.tmul k S
local notation "eV" => LinearEquiv.restrictScalars k (unopDualEvalEquiv S V)
local notation "eW" => LinearEquiv.restrictScalars k (unopDualEvalEquiv S W)

/-- Tensoring evaluation on both factors identifies the balanced product with the product
of the mixed biduals. -/
def mixedBidualTensorEquiv : T ≃ₗ[k] BalancedTensorProduct k S (L (D V)) (L (D W)) :=
  BalancedTensorProduct.congr eV eW
    (fun s v ↦ (unopDualEvalEquiv S V).map_smul (op s) v)
    (unopDualEvalEquiv_smul_left S W)

/-- The tensor comparison applies the balanced tensor congruence of the two evaluations. -/
theorem mixedBidualTensorEquiv_apply (p : T) :
    mixedBidualTensorEquiv k S V W p = BalancedTensorProduct.congr eV eW
      (fun s v ↦ (unopDualEvalEquiv S V).map_smul (op s) v) (unopDualEvalEquiv_smul_left S W) p :=
  (rfl)

/-- On a pure tensor, the comparison evaluates each factor separately. -/
@[simp]
theorem mixedBidualTensorEquiv_tmul (v : V) (w : W) :
    mixedBidualTensorEquiv k S V W (tm v w) = tm (eV v) (eW w) :=
  BalancedTensorProduct.congr_tmul ..

variable [Module S V] [IsScalarTower k S V] [SMulCommClass S Sᵐᵒᵖ V] [IsScalarTower k S W]

/-- The pairings agree on all balanced tensors, with the arguments interchanged. -/
theorem leftPair_mixed (p : T) (z : U) :
    BimoduleLeftDual.tensorBimoduleMap k S (D W) (D V) (mixedBidualTensorEquiv k S V W p) z =
      tensorBimoduleMap k S V W z p := by
  induction p using BalancedTensorProduct.induction_on with
  | ht v w =>
    induction z using BalancedTensorProduct.induction_on with
    | ht f g =>
      rw [mixedBidualTensorEquiv_tmul, BimoduleLeftDual.tensorBimoduleMap_tmul_tmul,
        LinearEquiv.restrictScalars_apply, LinearEquiv.restrictScalars_apply,
        unopDualEvalEquiv_apply, unopDualEvalEquiv_apply, op_smul_apply,
        tensorBimoduleMap_tmul_tmul]
    | ha z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  | ha x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

end TauCeti.BimoduleRightDual
