/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.LinearAlgebra.Dual.Opposite.Actions
public import TauCeti.LinearAlgebra.Dual.Opposite.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Associator
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.DualHom
import TauCeti.Algebra.TensorProduct.Module
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Opposite.Basic

/-!
# Right duals of ordinary bimodules

The right dual consists of right-linear functionals with values in the base ring.
The left action multiplies their values, and the right action precomposes with the
left action on the input. Open the scope `TauCeti.BimoduleRightDual` to use the
argument action of the opposite ring on these functionals.

For a finite projective right module, coevaluation is the preimage of the identity under
the tensor–Hom equivalence. The two triangle identities use the balanced associator and
unit isomorphisms. For bimodules `V` and `W`, the comparison `tensorBimoduleEquiv` sends
`f ⊗ g` to the functional `v ⊗ w ↦ f (g v • w)`. Its two factors need not coincide,
and only `V` needs to be finite projective on the right.

## Source

The lemma `tensorBimoduleMap_op_smul_apply` is adapted from the unpublished
`DGAInfinity-11.1-remaining-milestones` formalisation by The Tau Ceti contributors,
stage 05 (`05-mixed-double-orthogonality.patch`, Git tree
`7ccad13929f67629b4b46b1d4aab9584addd5a91`).

The right-dual reconstruction lemmas are adapted from stages 22 and 26 of the same
formalisation (`22-external-right-dual.patch` and `26-dual-mixed-coordinates.patch`, final
Git tree `6d0dc7a24351c35a40022ed385c50c9c9c1e0fd0`).
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti

/-- The base-valued dual of a right module. -/
abbrev BimoduleRightDual (S V : Type*) [Semiring S] [AddCommMonoid V] [Module Sᵐᵒᵖ V] :=
  V →ₗ[Sᵐᵒᵖ] S

namespace BimoduleRightDual

/-- A finite projective right module admits vectors and base-valued functionals that reconstruct
every vector by right scalar multiplication. -/
theorem exists_sum_op_dual_smul_eq {S V : Type*} [Semiring S] [AddCommMonoid V] [Module Sᵐᵒᵖ V]
    [Module.Finite Sᵐᵒᵖ V] [Module.Projective Sᵐᵒᵖ V] :
    ∃ (n : ℕ) (v : Fin n → V) (f : Fin n → BimoduleRightDual S V),
      ∀ x : V, ∑ i, op (f i x) • v i = x := by
  obtain ⟨n, v, f, h⟩ := exists_sum_dual_smul_eq (R := Sᵐᵒᵖ) (M := V)
  exact ⟨n, v, fun i ↦ (opDualCodomainEquiv S V).symm (f i), fun x ↦ by
    simpa only [opDualCodomainEquiv_symm_apply, op_unop] using h x⟩

/-- A right-dual family that reconstructs vectors also reconstructs each right-linear functional
by left multiplication with its values on the given vectors. -/
theorem sum_apply_smul_eq_of_sum_op_smul_eq {S V : Type*} [Semiring S] [AddCommMonoid V]
    [Module Sᵐᵒᵖ V] {ι : Type*} [Fintype ι] (v : ι → V) (f : ι → BimoduleRightDual S V)
    (h : ∀ x : V, ∑ i, op (f i x) • v i = x) (g : BimoduleRightDual S V) :
    ∑ i, g (v i) • f i = g := by
  ext x
  simpa only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_smul,
    smul_eq_mul_unop, unop_op, smul_eq_mul] using congrArg g (h x)

section Actions

variable (S V : Type*) [Semiring S] [AddCommMonoid V] [Module Sᵐᵒᵖ V]
  [Module S V] [SMulCommClass S Sᵐᵒᵖ V]

/-- The right action on the dual acts on arguments through the left action on the bimodule. -/
@[instance_reducible]
def rightModule : Module Sᵐᵒᵖ (BimoduleRightDual S V) :=
  OppositeDual.rightDualModule S S V

/-- Precomposition as a scalar action, also when a commutative base allows a separate
codomain action on the same space of linear maps. -/
abbrev rightSMul : SMul Sᵐᵒᵖ (BimoduleRightDual S V) :=
  (rightModule S V).toDistribMulAction.toSMul

attribute [local instance] rightModule

/-- Right scalar multiplication of a functional precomposes by the left action. -/
@[simp high]
theorem op_smul_apply (s : S) (f : BimoduleRightDual S V) (v : V) :
    (op s • f) v = f (s • v) :=
  OppositeDual.rightDualModule_op_smul_apply S S V s f v

/-- The left action on values commutes with the right action on arguments. -/
theorem smulCommClass : SMulCommClass S Sᵐᵒᵖ (BimoduleRightDual S V) :=
  OppositeDual.rightDualModule_smulCommClass S S V

/-- Precomposition commutes with every pointwise scalar action on right-linear forms. -/
theorem rightSMulCommClass (R : Type*) [DistribSMul R S] [SMulCommClass Sᵐᵒᵖ R S] :
    SMulCommClass Sᵐᵒᵖ R (BimoduleRightDual S V) := by
  let := OppositeDual.rightDualModule_smulCommClass S S V (R := R)
  exact SMulCommClass.symm ..

end Actions

section ScalarTower

variable (k S V : Type*) [Semiring S] [AddCommMonoid V] [Module Sᵐᵒᵖ V] [Module S V]
  [SMulCommClass S Sᵐᵒᵖ V] [SMul k V] [DistribSMul k S] [SMulCommClass Sᵐᵒᵖ k S]
  [IsScalarTower k S V] [LinearMap.CompatibleSMul V S k Sᵐᵒᵖ]

attribute [local instance] rightModule

/-- The right action induces the ground scalar action on functionals. -/
theorem rightIsScalarTower : IsScalarTower k Sᵐᵒᵖ (BimoduleRightDual S V) :=
  OppositeDual.rightDualModule_isScalarTower S S V k

end ScalarTower

variable (k S V : Type*) [CommRing k] [Ring S] [Algebra k S]

local notation "D" => BimoduleRightDual S

section TensorHom

variable [AddCommMonoid V] [Module Sᵐᵒᵖ V]
  (N : Type*) [AddCommGroup N] [Module k N] [Module Sᵐᵒᵖ N] [IsScalarTower k Sᵐᵒᵖ N]

private def codomainEquiv : OppositeBimodule k S (D V) ≃ₗ[k] Module.Dual Sᵐᵒᵖ V :=
  (OppositeBimodule.of k S (D V)).symm.trans
    { __ := (opDualCodomainEquiv S V).toAddEquiv
      map_smul' r f := LinearMap.ext fun v ↦ by
        simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap, opDualCodomainEquiv_apply,
          LinearMap.smul_apply, RingHom.id_apply]
          using MulOpposite.op_smul r (f v) }

private theorem codomainEquiv_apply (f : OppositeBimodule k S (D V)) :
    codomainEquiv k S V f = opDualCodomainEquiv S V ((OppositeBimodule.of k S (D V)).symm f) := by
  simp only [codomainEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap]

private def flipEquiv :
    BalancedTensorProduct k S N (D V) ≃ₗ[k] BalancedTensorProduct k Sᵐᵒᵖ (Module.Dual Sᵐᵒᵖ V) N :=
  (OppositeBimodule.tensorEquiv k S N (D V)).trans
    (BalancedTensorProduct.congr (codomainEquiv k S V) (OppositeBimodule.of k S N).symm
      (MulOpposite.rec' fun s f ↦ by
        simpa only [codomainEquiv_apply, OppositeBimodule.of_symm_apply,
          OppositeBimodule.carrierAddEquiv_opOp_smul, unop_op, RingHom.coe_coe,
          RingEquiv.opOp_apply] using
          (opDualCodomainEquiv S V).map_smulₛₗ s ((OppositeBimodule.of k S (D V)).symm f))
      (fun s n ↦ by
        simpa only [OppositeBimodule.of_symm_apply] using
          OppositeBimodule.carrierAddEquiv_op_smul k S N s n))

private def tensorHomMap : BalancedTensorProduct k S N (D V) →ₗ[k] (V →ₗ[Sᵐᵒᵖ] N) :=
  (balancedDualTensorHom k Sᵐᵒᵖ V N).comp (flipEquiv k S V N).toLinearMap

private theorem tensorHomMap_tmul (n : N) (g : D V) (v : V) :
    tensorHomMap k S V N (BalancedTensorProduct.tmul k S n g) v = op (g v) • n := by
  simp [tensorHomMap, flipEquiv, codomainEquiv_apply]

variable [Module.Finite Sᵐᵒᵖ V] [Module.Projective Sᵐᵒᵖ V]

/-- Right-module tensor–Hom equivalence. It contracts a vector of `N` and a right-linear
functional on `V` using the right action on `N`. -/
def tensorHomEquiv : BalancedTensorProduct k S N (D V) ≃ₗ[k] (V →ₗ[Sᵐᵒᵖ] N) :=
  (flipEquiv k S V N).trans (balancedDualTensorHomEquiv k Sᵐᵒᵖ V N)

private theorem tensorHomEquiv_apply (z : BalancedTensorProduct k S N (D V)) :
    tensorHomEquiv k S V N z = tensorHomMap k S V N z := by
  simp only [tensorHomEquiv, tensorHomMap, LinearEquiv.trans_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, balancedDualTensorHomEquiv_apply]

/-- The tensor–Hom map applies the functional as a right scalar to the output vector. -/
@[simp]
theorem tensorHomEquiv_tmul (n : N) (g : D V) (v : V) :
    tensorHomEquiv k S V N (BalancedTensorProduct.tmul k S n g) v = op (g v) • n := by
  rw [tensorHomEquiv_apply, tensorHomMap_tmul]

end TensorHom

variable [AddCommGroup V] [Module Sᵐᵒᵖ V]

section Contraction

variable [Module k V] [IsScalarTower k Sᵐᵒᵖ V]

/-- Contract a tensor with a right-linear functional by precomposing with its endomorphism. -/
def dualContract (z : BalancedTensorProduct k S V (D V)) (f : D V) : D V :=
  f.comp (tensorHomMap k S V V z)

/-- Contracting a pure tensor with a functional multiplies its dual factor on the left. -/
@[simp]
theorem dualContract_tmul (v : V) (g f : D V) :
    dualContract k S V (BalancedTensorProduct.tmul k S v g) f = f v • g := by
  ext x
  simp [dualContract, tensorHomMap_tmul, LinearMap.smul_apply, MulOpposite.smul_eq_mul_unop]

end Contraction

section Evaluation

variable [Module S V] [SMulCommClass S Sᵐᵒᵖ V]
attribute [local instance] rightModule

variable [Module k V] [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V]

/-- Evaluation of a right-linear functional on its input, balanced over the base. -/
def evaluation : BalancedTensorProduct k S (D V) V →ₗ[k] S :=
  BalancedTensorProduct.lift (LinearMap.restrictScalarsₗ k Sᵐᵒᵖ V S k)
    (op_smul_apply S V)

omit [IsScalarTower k S V] in
/-- Evaluation of a pure tensor applies its functional to its vector. -/
@[simp]
theorem evaluation_tmul (f : D V) (v : V) :
    evaluation k S V (BalancedTensorProduct.tmul k S f v) = f v := by
  exact BalancedTensorProduct.lift_tmul (LinearMap.restrictScalarsₗ k Sᵐᵒᵖ V S k)
    (op_smul_apply S V) f v

attribute [local instance] smulCommClass rightIsScalarTower
attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule
  BalancedTensorProduct.leftIsScalarTower BalancedTensorProduct.rightIsScalarTower
  BalancedTensorProduct.outerSMulCommClass

omit [IsScalarTower k S V] in
/-- Evaluation intertwines the outer left action with multiplication on the left. -/
theorem evaluation_smul (s : S) (z : BalancedTensorProduct k S (D V) V) :
    evaluation k S V (s • z) = s * evaluation k S V z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht f v => simp [LinearMap.smul_apply]
  | ha x y hx hy => simp [smul_add, hx, hy, mul_add]

omit [IsScalarTower k S V] in
/-- Evaluation intertwines the outer right action with multiplication on the right. -/
theorem evaluation_op_smul (s : S) (z : BalancedTensorProduct k S (D V) V) :
    evaluation k S V (op s • z) = evaluation k S V z * s := by
  induction z using BalancedTensorProduct.induction_on with
  | ht f v => simp [MulOpposite.smul_eq_mul_unop]
  | ha x y hx hy => simp [smul_add, hx, hy, add_mul]

section Coevaluation

variable [Module.Finite Sᵐᵒᵖ V] [Module.Projective Sᵐᵒᵖ V]

local notation "T" => BalancedTensorProduct k S V (D V)
local notation "C" => tensorHomEquiv k S V V

/-- The coevaluation tensor is the inverse image of the identity endomorphism. -/
def coevaluationTensor : T := (C).symm LinearMap.id

omit [Module S V] [SMulCommClass S Sᵐᵒᵖ V] [IsScalarTower k S V] in
/-- The first triangle contracts the coevaluation tensor with a vector. -/
@[simp]
theorem tensorHomEquiv_coevaluationTensor (v : V) : C (coevaluationTensor k S V) v = v := by
  rw [coevaluationTensor, LinearEquiv.apply_symm_apply, LinearMap.id_apply]

omit [Module S V] [SMulCommClass S Sᵐᵒᵖ V] [IsScalarTower k S V] in
/-- The second triangle contracts a functional with the coevaluation tensor. -/
@[simp]
theorem dualContract_coevaluationTensor (f : D V) :
    dualContract k S V (coevaluationTensor k S V) f = f := by
  rw [dualContract, ← tensorHomEquiv_apply, coevaluationTensor, LinearEquiv.apply_symm_apply,
    LinearMap.comp_id]

private theorem contract_left (s : S) (z : T) (v : V) : C (s • z) v = s • C z v := by
  induction z using BalancedTensorProduct.induction_on with
  | ht b g => simp [smul_comm s (op (g v))]
  | ha x y hx hy => simp [smul_add, hx, hy]

private theorem contract_right (s : S) (z : T) (v : V) : C (op s • z) v = C z (s • v) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht b g => simp
  | ha x y hx hy => simp [smul_add, hx, hy]

/-- The coevaluation tensor commutes with the two base actions. -/
theorem coevaluationTensor_central (s : S) :
    s • coevaluationTensor k S V = op s • coevaluationTensor k S V := by
  apply (C).injective
  ext v
  simp only [contract_left, contract_right, tensorHomEquiv_coevaluationTensor]

/-- The coevaluation bimodule map from the regular bimodule. -/
def coevaluation : S →ₗ[k] T :=
  LinearMap.id.smulRight (coevaluationTensor k S V)

/-- The coevaluation sends the unit to its defining tensor. -/
@[simp]
theorem coevaluation_one : coevaluation k S V 1 = coevaluationTensor k S V := by
  simp only [coevaluation, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]

/-- The coevaluation intertwines multiplication on the left with the outer left action. -/
theorem coevaluation_mul_left (a b : S) :
    coevaluation k S V (a * b) = a • coevaluation k S V b := by
  simp only [coevaluation, LinearMap.smulRight_apply, LinearMap.id_apply, mul_smul]

/-- The coevaluation intertwines multiplication on the right with the outer right action. -/
theorem coevaluation_mul_right (a b : S) :
    coevaluation k S V (a * b) = op b • coevaluation k S V a := by
  rw [coevaluation_mul_left]
  simp only [coevaluation, LinearMap.smulRight_apply, LinearMap.id_apply]
  rw [coevaluationTensor_central k S V b, smul_comm]

open BalancedTensorProduct in
/-- The vector triangle contracts the coevaluation through the balanced associator
and the right unit isomorphism. -/
theorem triangle (v : V) :
    rid k S V (map LinearMap.id (evaluation k S V) (fun _ _ ↦ rfl) (evaluation_smul k S V)
      (assoc (tmul k S (coevaluation k S V 1) v))) = v := by
  have h (z : T) : rid k S V (map LinearMap.id (evaluation k S V) (fun _ _ ↦ rfl)
      (evaluation_smul k S V) (assoc (tmul k S z v))) = C z v := by
    induction z using induction_on with
    | ht b f => simp
    | ha x y hx hy => simp [add_tmul, hx, hy]
  rw [h, coevaluation_one, tensorHomEquiv_coevaluationTensor]

open BalancedTensorProduct in
/-- The functional triangle contracts the coevaluation through the inverse balanced
associator and the left unit isomorphism. -/
theorem dual_triangle (f : D V) :
    lid k S (D V) (map (evaluation k S V) LinearMap.id (evaluation_op_smul k S V) (fun _ _ ↦ rfl)
      (assoc.symm (tmul k S f (coevaluation k S V 1)))) = f := by
  have h (z : T) : lid k S (D V) (map (evaluation k S V) LinearMap.id
      (evaluation_op_smul k S V) (fun _ _ ↦ rfl) (assoc.symm (tmul k S f z))) =
      dualContract k S V z f := by
    induction z using induction_on with
    | ht b g => simp
    | ha x y hx hy =>
      simp only [tmul_add, map_add, hx, hy]
      ext v
      simp [dualContract]
  rw [h, coevaluation_one, dualContract_coevaluationTensor]

end Coevaluation

end Evaluation

section Tensor

variable [Module k V] [IsScalarTower k Sᵐᵒᵖ V]
  (W : Type*) [AddCommGroup W] [Module k W] [Module S W] [Module Sᵐᵒᵖ W]
  [IsScalarTower k S W] [IsScalarTower k Sᵐᵒᵖ W] [SMulCommClass S Sᵐᵒᵖ W]

attribute [local instance] rightModule smulCommClass rightIsScalarTower
attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule
  BalancedTensorProduct.leftIsScalarTower BalancedTensorProduct.rightIsScalarTower
  BalancedTensorProduct.outerSMulCommClass

local notation "T" => BalancedTensorProduct k S V W
local notation "U" => BalancedTensorProduct k S (D W) (D V)
local notation "tm" => BalancedTensorProduct.tmul k S

private def uncurry (F : V →ₗ[Sᵐᵒᵖ] D W) : D T := by
  let B := (LinearMap.restrictScalarsₗ k Sᵐᵒᵖ W S k).comp (F.restrictScalars k)
  have hb (s : S) (v : V) (w : W) : B (op s • v) w = B v (s • w) :=
    (LinearMap.congr_fun (F.map_smul (op s) v) w).trans
      (op_smul_apply S W s (F v) w)
  exact
    { __ := (BalancedTensorProduct.lift B hb).toAddHom
      map_smul' := fun s z ↦ BalancedTensorProduct.lift_smul_right Sᵐᵒᵖ B hb
        (fun a v w ↦ (F v).map_smul a w) s z }

private theorem uncurry_tmul (F : V →ₗ[Sᵐᵒᵖ] D W) (v : V) (w : W) :
    uncurry k S V W F (tm v w) = F v w := by
  unfold uncurry
  exact BalancedTensorProduct.lift_tmul ..

omit [IsScalarTower k Sᵐᵒᵖ V] [IsScalarTower k S W] in
private theorem dual_ext {F G : D T} (h : ∀ v w, F (tm v w) = G (tm v w)) : F = G := by
  exact (LinearMap.restrictScalars_injective k) (BalancedTensorProduct.hom_ext h)

private def curry (F : D T) : V →ₗ[Sᵐᵒᵖ] D W where
  toFun v :=
    { toFun := fun w ↦ F (tm v w)
      map_add' := fun x y ↦ by rw [BalancedTensorProduct.tmul_add, map_add]
      map_smul' := fun s w ↦ by
        rw [← BalancedTensorProduct.smul_tmul_right, map_smul, RingHom.id_apply] }
  map_add' x y := LinearMap.ext fun w ↦ by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      BalancedTensorProduct.add_tmul, map_add]
  map_smul' := MulOpposite.rec' fun s v ↦ LinearMap.ext fun w ↦ by
    simpa only [RingHom.id_apply, op_smul_apply, LinearMap.coe_mk, AddHom.coe_mk] using
      congrArg F (BalancedTensorProduct.balance k S s v w)

private def uncurryEquiv : (V →ₗ[Sᵐᵒᵖ] D W) ≃ₗ[k] D T where
  toFun := uncurry k S V W
  invFun := curry k S V W
  left_inv F := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ uncurry_tmul k S V W F v w
  right_inv F := dual_ext k S V W fun v w ↦ uncurry_tmul k S V W _ v w
  map_add' F G := dual_ext k S V W fun v w ↦ by simp [uncurry_tmul]
  map_smul' r F := dual_ext k S V W fun v w ↦ by simp [uncurry_tmul, LinearMap.smul_apply]

/-- The ordered evaluation pairing on two dual factors, before imposing finite projectivity. -/
def tensorMap : U →ₗ[k] D T :=
  (uncurryEquiv k S V W).toLinearMap ∘ₗ tensorHomMap k S V (D W)

/-- Ordered evaluation applies the dual factors in reverse order to the original factors. -/
@[simp]
theorem tensorMap_tmul_tmul (f : D W) (g : D V) (v : V) (w : W) :
    tensorMap k S V W (tm f g) (tm v w) = f (g v • w) := by
  exact (uncurry_tmul k S V W (tensorHomMap k S V (D W) (tm f g)) v w).trans
    (by rw [tensorHomMap_tmul, op_smul_apply])

open BalancedTensorProduct in
/-- Contracting an arbitrary first factor and then evaluating the second is the ordered
right-dual pairing. Only the second factor needs a bimodule structure. -/
theorem apply_lid_rTensor_eq_tensorMap (g : D V) (f : D W) (x : T) :
    f (lid k S W (rTensor k W g x)) = tensorMap k S V W (tm f g) x := by
  induction x using BalancedTensorProduct.induction_on with
  | ht v w => rw [rTensor_tmul, lid_tmul, tensorMap_tmul_tmul]
  | ha x y hx hy => simp only [map_add, hx, hy]

/-- The comparison preserves the outer left action. -/
theorem tensorMap_smul (s : S) (z : U) :
    tensorMap k S V W (s • z) = s • tensorMap k S V W z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht f g =>
    apply dual_ext k S V W
    intro v w
    simp [LinearMap.smul_apply]
  | ha x y hx hy => simp [smul_add, hx, hy]

section FiniteProjective

variable [Module.Finite Sᵐᵒᵖ V] [Module.Projective Sᵐᵒᵖ V]

/-- Duality reverses the factors of a balanced tensor. Only its first factor needs to be
finite projective on the right for this comparison. -/
def tensorEquiv : U ≃ₗ[k] D T :=
  (tensorHomEquiv k S V (D W)).trans (uncurryEquiv k S V W)

/-- The ordered pairing is the forward map of the finite projective comparison. -/
theorem tensorEquiv_apply (z : U) : tensorEquiv k S V W z = tensorMap k S V W z :=
  congrArg (uncurryEquiv k S V W) (tensorHomEquiv_apply k S V (D W) z)

/-- The finite-projective comparison computes by ordered evaluation on pure tensors. -/
@[simp]
theorem tensorEquiv_tmul_tmul (f : D W) (g : D V) (v : V) (w : W) :
    tensorEquiv k S V W (tm f g) (tm v w) = f (g v • w) := by
  rw [tensorEquiv_apply, tensorMap_tmul_tmul]

/-- The comparison preserves the outer left action. -/
theorem tensorEquiv_smul (s : S) (z : U) :
    tensorEquiv k S V W (s • z) = s • tensorEquiv k S V W z := by
  simp only [tensorEquiv_apply, tensorMap_smul]

end FiniteProjective

variable [Module S V] [IsScalarTower k S V] [SMulCommClass S Sᵐᵒᵖ V]

/-- The comparison preserves the outer right action. -/
theorem tensorMap_op_smul (s : S) (z : U) :
    tensorMap k S V W (op s • z) = op s • tensorMap k S V W z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht f g =>
    apply dual_ext k S V W
    intro v w
    simp
  | ha x y hx hy => simp [smul_add, hx, hy]

open scoped TensorProduct

local notation "E" => S ⊗[k] Sᵐᵒᵖ

/-- The enveloping action on the reversed tensor product uses its two outer actions. -/
local instance : Module E U := TensorProduct.Algebra.module
/-- The enveloping action on the dual scales values on the left and arguments on the right. -/
local instance : Module E (D T) := TensorProduct.Algebra.module

/-- The ordered pairing as a map over the enveloping algebra. -/
def tensorBimoduleMap : U →ₗ[E] D T :=
  Algebra.TensorProduct.linearMapOfFactors U (tensorMap k S V W)
    (fun s z ↦ by
      simpa only [TensorProduct.Algebra.smul_def, one_smul] using tensorMap_smul k S V W s z)
    (fun b z ↦ by
      simpa only [TensorProduct.Algebra.smul_def, one_smul, op_unop] using
        tensorMap_op_smul k S V W b.unop z)

/-- The enveloping-algebra map has the same values as the ordered pairing over the ground ring. -/
theorem tensorBimoduleMap_apply (z : U) :
    tensorBimoduleMap k S V W z = tensorMap k S V W z :=
  Algebra.TensorProduct.linearMapOfFactors_apply ..

/-- The right action on a dual tensor evaluates by left scaling the original tensor. -/
theorem tensorBimoduleMap_op_smul_apply (s : S) (z : U) (x : T) :
    tensorBimoduleMap k S V W (op s • z) x = tensorBimoduleMap k S V W z (s • x) := by
  rw [tensorBimoduleMap_apply, tensorBimoduleMap_apply, tensorMap_op_smul, op_smul_apply]

/-- The enveloping-algebra map computes by ordered evaluation on pure tensors. -/
@[simp]
theorem tensorBimoduleMap_tmul_tmul (f : D W) (g : D V) (v : V) (w : W) :
    tensorBimoduleMap k S V W (tm f g) (tm v w) = f (g v • w) := by
  rw [tensorBimoduleMap_apply, tensorMap_tmul_tmul]

variable [Module.Finite Sᵐᵒᵖ V] [Module.Projective Sᵐᵒᵖ V]

/-- The comparison preserves the outer right action. -/
theorem tensorEquiv_op_smul (s : S) (z : U) :
    tensorEquiv k S V W (op s • z) = op s • tensorEquiv k S V W z := by
  simp only [tensorEquiv_apply, tensorMap_op_smul]

/-- The reversed comparison bundled as a linear equivalence over the enveloping algebra. -/
def tensorBimoduleEquiv : U ≃ₗ[E] D T where
  __ := tensorBimoduleMap k S V W
  invFun := (tensorEquiv k S V W).symm
  left_inv z := by
    rw [LinearMap.toFun_eq_coe, tensorBimoduleMap_apply, ← tensorEquiv_apply,
      LinearEquiv.symm_apply_apply]
  right_inv f := by
    rw [LinearMap.toFun_eq_coe, tensorBimoduleMap_apply, ← tensorEquiv_apply,
      LinearEquiv.apply_symm_apply]

/-- Forgetting the inverse gives the ordered pairing over the enveloping algebra. -/
theorem tensorBimoduleEquiv_toLinearMap :
    (tensorBimoduleEquiv k S V W).toLinearMap = tensorBimoduleMap k S V W :=
  LinearMap.ext fun _ ↦ rfl

/-- The enveloping-algebra equivalence computes by ordered evaluation on pure tensors. -/
@[simp]
theorem tensorBimoduleEquiv_tmul_tmul (f : D W) (g : D V) (v : V) (w : W) :
    tensorBimoduleEquiv k S V W (tm f g) (tm v w) = f (g v • w) :=
  tensorBimoduleMap_tmul_tmul k S V W f g v w

end Tensor

attribute [scoped instance 1100] rightModule rightSMul
attribute [scoped instance] smulCommClass rightSMulCommClass rightIsScalarTower

end BimoduleRightDual

end TauCeti
