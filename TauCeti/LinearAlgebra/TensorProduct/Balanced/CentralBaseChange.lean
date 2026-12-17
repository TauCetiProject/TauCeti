/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange

/-!
# Central base change of balanced tensor products

For a commutative `A`-algebra `S` and a possibly noncommutative `A`-algebra `Λ`, the central
base change `S ⊗[A] M` of a left `Λ`-module is extension of scalars along
`Λ → S ⊗[A] Λ`. This comparison lets extension along morphisms of orders be compared with
completion at primes of their central base ring.

For a right `Λ`-module `M` and a left `Λ`-module `N`, `BalancedTensorProduct.baseChangeEquiv`
identifies the balanced tensor product of `S ⊗[A] M` and `S ⊗[A] N` over `S ⊗[A] Λ` with
the scalar extension of the original balanced tensor product. The comparison descends
`TensorProduct.AlgebraTensorModule.distribBaseChange`. Both constructions use universal
properties and require no flatness.

`BalancedTensorProduct.includeRight` extends both factors by the unit of the new scalar ring.
Open `scoped TauCeti.CentralBaseChange` for the ground module structure and scalar tower on
the extended balanced tensor product, as well as the extended right action. Activate
`TauCeti.CentralBaseChange.module` with `attribute [local instance low]` for the extended
left action.
-/

public section

open scoped TensorProduct

namespace TauCeti.BalancedExtension

variable (A : Type*) [CommSemiring A] (S : Type*) [CommRing S] [Algebra A S]
  (Λ : Type*) [Ring Λ] [Algebra A Λ]
  (M : Type*) [AddCommGroup M] [Module A M] [Module Λ M] [IsScalarTower A Λ M]

attribute [local instance low] TauCeti.CentralBaseChange.module moduleBase

/-- The `A`-linear map `m ↦ 1 ⊗ m` into the extension along `Λ → S ⊗[A] Λ`. -/
private noncomputable def includeRightBase :
    M →ₗ[A] BalancedExtension
      (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight : Λ →ₐ[A] S ⊗[A] Λ)) M where
  toFun m := tmul _ 1 m
  map_add' := tmul_add 1
  map_smul' a m := by
    simp only [RingHom.id_apply]
    rw [smul_tmul', ← algebraMap_smul Λ a m, tmul_smul]
    simp only [one_mul, RingHom.coe_coe, AlgHom.commutes]
    rw [Algebra.algebraMap_eq_smul_one]

private theorem includeRightBase_apply (m : M) :
    includeRightBase A S Λ M m = tmul _ 1 m := rfl

private instance : IsScalarTower A S (BalancedExtension
    (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight : Λ →ₐ[A] S ⊗[A] Λ)) M) :=
  IsScalarTower.to₁₂₄ A S (S ⊗[A] Λ) _

/-- The map `s ⊗ m ↦ (s ⊗ 1) ⊗ m` into the balanced extension, inverse to `includeRightEquiv`. -/
private noncomputable def centralInverse :
    S ⊗[A] M →ₗ[S]
      BalancedExtension
      (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight : Λ →ₐ[A] S ⊗[A] Λ)) M :=
  (includeRightBase A S Λ M).liftBaseChange S

private theorem centralInverse_tmul (s : S) (m : M) :
    centralInverse A S Λ M (s ⊗ₜ[A] m) = tmul _ (s ⊗ₜ[A] 1) m := by
  simp only [centralInverse, LinearMap.liftBaseChange_tmul, includeRightBase_apply,
    smul_tmul', ← Algebra.algebraMap_eq_smul_one,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

private theorem lift_includeRight_tmul (s : S) (l : Λ) (m : M) :
    lift (CentralBaseChange.includeRight A S Λ M) (tmul _ (s ⊗ₜ[A] l) m) = s ⊗ₜ[A] (l • m) := by
  rw [lift_tmul, CentralBaseChange.includeRight_apply, CentralBaseChange.tmul_smul_tmul, mul_one]

private theorem rightInverse_centralInverse :
    Function.RightInverse (centralInverse A S Λ M)
      (lift (CentralBaseChange.includeRight A S Λ M)) := by
  have h := TensorProduct.AlgebraTensorModule.ext (A := S) (R := A)
    (g := ((lift (CentralBaseChange.includeRight A S Λ M)).restrictScalars S).comp
      (centralInverse A S Λ M)) (h := LinearMap.id) (fun s m ↦ by
        simp [centralInverse_tmul])
  intro x
  simpa only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearMap.id_apply] using
    LinearMap.congr_fun h x

private theorem leftInverse_centralInverse :
    Function.LeftInverse (centralInverse A S Λ M)
      (lift (CentralBaseChange.includeRight A S Λ M)) := by
  intro x
  induction x using induction_on with
  | tmul t m =>
    induction t using TensorProduct.inductionOn with
    | tmul s l =>
      -- Balancing moves `l` back from the module factor: `(s ⊗ 1) ⊗ l • m = (s ⊗ l) ⊗ m`.
      rw [lift_includeRight_tmul, centralInverse_tmul, tmul_smul, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul]
    | add t t' ht ht' => rw [add_tmul, _root_.map_add, _root_.map_add, ht, ht', ← add_tmul]
  | add x y hx hy => rw [_root_.map_add, _root_.map_add, hx, hy]

/-- Central base change `S ⊗[A] M` is balanced extension along `Λ → S ⊗[A] Λ`, `l ↦ 1 ⊗ l`. -/
noncomputable def includeRightEquiv :
    BalancedExtension
      (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight : Λ →ₐ[A] S ⊗[A] Λ)) M
      ≃ₗ[S ⊗[A] Λ] S ⊗[A] M :=
  { lift (CentralBaseChange.includeRight A S Λ M) with
    invFun := centralInverse A S Λ M
    left_inv := leftInverse_centralInverse A S Λ M
    right_inv := rightInverse_centralInverse A S Λ M }

/-- `includeRightEquiv` sends `(s ⊗ l) ⊗ m` to `s ⊗ (l • m)`. -/
@[simp]
theorem includeRightEquiv_tmul (s : S) (l : Λ) (m : M) :
    includeRightEquiv A S Λ M (tmul _ (s ⊗ₜ[A] l) m) = s ⊗ₜ[A] (l • m) := by
  exact lift_includeRight_tmul A S Λ M s l m

/-- The inverse of `includeRightEquiv` sends `s ⊗ m` to `(s ⊗ 1) ⊗ m`, inserting the unit
of `Λ`. -/
@[simp]
theorem includeRightEquiv_symm_tmul (s : S) (m : M) :
    (includeRightEquiv A S Λ M).symm (s ⊗ₜ[A] m) = tmul _ (s ⊗ₜ[A] 1) m := by
  exact centralInverse_tmul A S Λ M s m

/-- The comparison sends the balanced unit map to the central unit map. -/
@[simp]
theorem includeRightEquiv_one_tmul (m : M) :
    includeRightEquiv A S Λ M (tmul _ 1 m) = (1 : S) ⊗ₜ[A] m := by
  simpa only [Algebra.TensorProduct.one_def, one_smul] using
    includeRightEquiv_tmul A S Λ M 1 1 m

variable {Λ' : Type*} [Ring Λ'] [Algebra A Λ']
  (f : Λ →ₐ[A] Λ') [Module A (BalancedExtension (RingHomClass.toRingHom f) M)]
  [IsScalarTower A Λ' (BalancedExtension (RingHomClass.toRingHom f) M)]

/-- Balanced extension along an `A`-algebra homomorphism `f : Λ → Λ'` commutes with central
base change: extending `S ⊗[A] M` along the base-changed map `id_S ⊗ f` is the central base
change of `Λ' ⊗_Λ M`. Completion of an order at a prime is the case where `S` is the completion
of `A`. The extended module must have an `A`-action compatible with its `Λ'`-action;
activate `BalancedExtension.moduleBase` locally when no suitable action is already available. -/
noncomputable def baseChangeEquiv :
    BalancedExtension
      (RingHomClass.toRingHom (Algebra.TensorProduct.map (AlgHom.id A S) f)) (S ⊗[A] M)
      ≃ₗ[S ⊗[A] Λ'] S ⊗[A] BalancedExtension (RingHomClass.toRingHom f) M := by
  let i : Λ →ₐ[A] S ⊗[A] Λ := Algebra.TensorProduct.includeRight
  let j : Λ' →ₐ[A] S ⊗[A] Λ' := Algebra.TensorProduct.includeRight
  let g := Algebra.TensorProduct.map (AlgHom.id A S) f
  have h : (RingHomClass.toRingHom g).comp (RingHomClass.toRingHom i) =
      (RingHomClass.toRingHom j).comp (RingHomClass.toRingHom f) := by
    rw [← AlgHom.comp_toRingHom, ← AlgHom.comp_toRingHom]
    exact congrArg _ (Algebra.TensorProduct.map_comp_includeRight (AlgHom.id A S) f)
  exact (congr (RingHomClass.toRingHom g) (includeRightEquiv A S Λ M).symm).trans <|
    (cancelBaseChange (RingHomClass.toRingHom i) (RingHomClass.toRingHom g)).trans <|
      (congrRingHom h).trans <|
      (cancelBaseChange (RingHomClass.toRingHom f) (RingHomClass.toRingHom j)).symm.trans
        (includeRightEquiv A S Λ' (BalancedExtension (RingHomClass.toRingHom f) M))

/-- After central base change, a pure balanced tensor has the expected coefficient product. -/
@[simp]
theorem baseChangeEquiv_tmul (s t : S) (l : Λ') (m : M) :
    baseChangeEquiv A S Λ M f
      (tmul _ (s ⊗ₜ[A] l) (t ⊗ₜ[A] m)) =
        (s * t) ⊗ₜ[A] tmul (RingHomClass.toRingHom f) l m := by
  simp only [baseChangeEquiv, LinearEquiv.trans_apply, congr_tmul,
    includeRightEquiv_symm_tmul, cancelBaseChange_tmul, congrRingHom_tmul,
    cancelBaseChange_symm_tmul]
  have hmap : (RingHomClass.toRingHom (Algebra.TensorProduct.map (AlgHom.id A S) f))
      (t ⊗ₜ[A] (1 : Λ)) = t ⊗ₜ[A] (1 : Λ') := by
    simp
  rw [hmap, Algebra.TensorProduct.tmul_mul_tmul, mul_one, includeRightEquiv_tmul,
    smul_tmul, mul_one]

/-- The base-change comparison commutes with the balanced unit map. -/
@[simp]
theorem baseChangeEquiv_one_tmul (s : S) (m : M) :
    baseChangeEquiv A S Λ M f (tmul _ 1 (s ⊗ₜ[A] m)) =
      s ⊗ₜ[A] tmul (RingHomClass.toRingHom f) 1 m := by
  simpa only [Algebra.TensorProduct.one_def, one_mul] using
    baseChangeEquiv_tmul A S Λ M f 1 s 1 m

/-- The inverse of `baseChangeEquiv` sends `s ⊗ (l ⊗ m)` to `(s ⊗ l) ⊗ (1 ⊗ m)`, inserting the
unit of `S`. -/
@[simp]
theorem baseChangeEquiv_symm_tmul (s : S) (l : Λ') (m : M) :
    (baseChangeEquiv A S Λ M f).symm (s ⊗ₜ[A] tmul (RingHomClass.toRingHom f) l m) =
      tmul _ (s ⊗ₜ[A] l) ((1 : S) ⊗ₜ[A] m) := by
  apply (baseChangeEquiv A S Λ M f).injective
  rw [LinearEquiv.apply_symm_apply, baseChangeEquiv_tmul, mul_one]

end TauCeti.BalancedExtension

namespace TauCeti

noncomputable section

open MulOpposite
open scoped TauCeti.CentralBaseChange

section ScalarRestriction

variable (k K S M N : Type*) [CommSemiring k] [CommRing K] [Algebra k K]
  [Semiring S] [Algebra k S]
  [AddCommMonoid M] [Module k M] [Module Sᵐᵒᵖ M] [IsScalarTower k Sᵐᵒᵖ M]
  [AddCommMonoid N] [Module k N] [Module S N] [IsScalarTower k S N]

attribute [local instance low] CentralBaseChange.module

local notation "B" => K ⊗[k] S
local notation "U" => BalancedTensorProduct K B (K ⊗[k] M) (K ⊗[k] N)

namespace CentralBaseChange

/-- The ground module structure on the extended balanced tensor product, obtained by restricting
its `K`-scalars to `k`. Open `scoped TauCeti.CentralBaseChange` to use the unit map as a
`k`-linear map. -/
scoped instance balancedTensorModule : Module k U := Module.restrictScalars k K U

/-- The ground and extended scalar actions on the extended balanced tensor product form a
scalar tower. Open `scoped TauCeti.CentralBaseChange` to use this compatibility. -/
scoped instance balancedTensorTower : IsScalarTower k K U := IsScalarTower.restrictScalars k K U

end CentralBaseChange

end ScalarRestriction

namespace BalancedTensorProduct

variable (k K S M N : Type*) [CommRing k] [CommRing K] [Algebra k K]
  [Semiring S] [Algebra k S]
  [AddCommGroup M] [Module k M] [Module Sᵐᵒᵖ M] [IsScalarTower k Sᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module S N] [IsScalarTower k S N]

attribute [local instance low] CentralBaseChange.module

local notation "B" => K ⊗[k] S
local notation "T" => BalancedTensorProduct k S M N
local notation "U" => BalancedTensorProduct K B (K ⊗[k] M) (K ⊗[k] N)

/-- The unit map extends both factors of a balanced tensor by the unit of `K`. -/
def includeRight : T →ₗ[k] U := by
  let f := ((mk K B : (K ⊗[k] M) →ₗ[K] (K ⊗[k] N) →ₗ[K] U).restrictScalars₁₂ k k).compl₁₂
    (TensorProduct.mk k K M 1) (TensorProduct.mk k K N 1)
  refine lift f ?_
  intro s m n
  simpa only [f, LinearMap.compl₁₂_apply, LinearMap.restrictScalars₁₂_apply_apply, mk_apply,
    TensorProduct.mk_apply, CentralBaseChange.op_tmul_smul_tmul, CentralBaseChange.tmul_smul_tmul,
    one_mul] using balance K B ((1 : K) ⊗ₜ[k] s) ((1 : K) ⊗ₜ[k] m) ((1 : K) ⊗ₜ[k] n)

/-- The unit map inserts the unit scalar into each factor of a pure balanced tensor. -/
@[simp]
theorem includeRight_tmul (m : M) (n : N) :
    includeRight k K S M N (tmul k S m n) =
      tmul K B ((1 : K) ⊗ₜ[k] m) ((1 : K) ⊗ₜ[k] n) := by
  simp only [includeRight, lift_tmul, LinearMap.compl₁₂_apply,
    LinearMap.restrictScalars₁₂_apply_apply, mk_apply, TensorProduct.mk_apply]

private def baseChangeTensorMap : (K ⊗[k] M) ⊗[K] (K ⊗[k] N) →ₗ[K] K ⊗[k] T :=
  (mkQ k S).baseChange K ∘ₗ
    (TensorProduct.AlgebraTensorModule.distribBaseChange k K M N).symm.toLinearMap

omit [Algebra k S] [IsScalarTower k Sᵐᵒᵖ M] [IsScalarTower k S N] in
private theorem baseChangeTensorMap_tmul (a b : K) (m : M) (n : N) :
    baseChangeTensorMap k K S M N ((a ⊗ₜ[k] m) ⊗ₜ[K] (b ⊗ₜ[k] n)) =
      (a * b) ⊗ₜ[k] tmul k S m n := by
  simp only [baseChangeTensorMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, LinearMap.baseChange_tmul,
    mkQ_tmul]

private theorem baseChangeTensorMap_balanced (s : B) (x : K ⊗[k] M) (y : K ⊗[k] N) :
    baseChangeTensorMap k K S M N ((op s • x) ⊗ₜ[K] y) =
      baseChangeTensorMap k K S M N (x ⊗ₜ[K] (s • y)) := by
  induction s using TensorProduct.inductionOn with
  | add s t hs ht =>
    simp only [op_add, add_smul, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hs, ht]
  | tmul c s =>
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [smul_add, TensorProduct.add_tmul, map_add, hx, hx']
    | tmul a m =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => simp only [smul_add, TensorProduct.tmul_add, map_add, hy, hy']
      | tmul b n =>
        rw [CentralBaseChange.op_tmul_smul_tmul, CentralBaseChange.tmul_smul_tmul,
          baseChangeTensorMap_tmul, baseChangeTensorMap_tmul, balance, mul_assoc c a b,
          mul_left_comm c a b]

private def baseChangeMap : U →ₗ[K] K ⊗[k] T :=
  lift ((TensorProduct.mk K (K ⊗[k] M) (K ⊗[k] N)).compr₂ (baseChangeTensorMap k K S M N))
    (fun s x y ↦ by
      simpa only [LinearMap.compr₂_apply, TensorProduct.mk_apply] using
        baseChangeTensorMap_balanced k K S M N s x y)

private theorem baseChangeMap_tmul (a b : K) (m : M) (n : N) :
    baseChangeMap k K S M N (tmul K B (a ⊗ₜ[k] m) (b ⊗ₜ[k] n)) =
      (a * b) ⊗ₜ[k] tmul k S m n := by
  rw [baseChangeMap, lift_tmul, LinearMap.compr₂_apply, TensorProduct.mk_apply,
    baseChangeTensorMap_tmul]

private theorem liftBaseChange_includeRight_tmul (c : K) (m : M) (n : N) :
    (includeRight k K S M N).liftBaseChange K (c ⊗ₜ[k] tmul k S m n) =
      tmul K B (c ⊗ₜ[k] m) ((1 : K) ⊗ₜ[k] n) := by
  rw [LinearMap.liftBaseChange_tmul, includeRight_tmul, ← smul_tmul, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

private theorem baseChangeMap_rightInverse :
    (baseChangeMap k K S M N).comp ((includeRight k K S M N).liftBaseChange K) = LinearMap.id := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro c z
  induction z using induction_on with
  | ht m n =>
    rw [LinearMap.comp_apply, liftBaseChange_includeRight_tmul, baseChangeMap_tmul, mul_one,
      LinearMap.id_apply]
  | ha z z' hz hz' => simp only [TensorProduct.tmul_add, map_add, hz, hz']

private theorem baseChangeMap_leftInverse :
    ((includeRight k K S M N).liftBaseChange K).comp (baseChangeMap k K S M N) = LinearMap.id := by
  apply hom_ext
  intro x y
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx']
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
    | tmul b n =>
      rw [LinearMap.comp_apply, baseChangeMap_tmul, liftBaseChange_includeRight_tmul,
        LinearMap.id_apply]
      -- Move the second scalar coefficient to the first factor over `K`.
      rw [TensorProduct.tmul_eq_smul_one_tmul b n, tmul_smul, ← smul_tmul, TensorProduct.smul_tmul',
        smul_eq_mul, mul_comm b a]

/-- The balanced tensor product of the extended right and left modules over `K ⊗[k] S`
is the scalar extension of their balanced tensor product over `S`. -/
def baseChangeEquiv : U ≃ₗ[K] K ⊗[k] T :=
  LinearEquiv.ofLinearMap (baseChangeMap k K S M N) ((includeRight k K S M N).liftBaseChange K)
    (baseChangeMap_rightInverse k K S M N) (baseChangeMap_leftInverse k K S M N)

/-- The comparison multiplies the two scalar coefficients of a pure balanced tensor. -/
@[simp]
theorem baseChangeEquiv_tmul (a b : K) (m : M) (n : N) :
    baseChangeEquiv k K S M N (tmul K B (a ⊗ₜ[k] m) (b ⊗ₜ[k] n)) =
      (a * b) ⊗ₜ[k] tmul k S m n := by
  simp only [baseChangeEquiv, LinearEquiv.coe_ofLinearMap, baseChangeMap_tmul]

/-- The inverse comparison inserts the unit scalar into the second factor of a pure tensor. -/
@[simp]
theorem baseChangeEquiv_symm_tmul (c : K) (m : M) (n : N) :
    (baseChangeEquiv k K S M N).symm (c ⊗ₜ[k] tmul k S m n) =
      tmul K B (c ⊗ₜ[k] m) ((1 : K) ⊗ₜ[k] n) := by
  simp only [baseChangeEquiv, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    liftBaseChange_includeRight_tmul]

/-- Tensoring with the unit scalar corresponds to the unit map on balanced tensors. -/
@[simp]
theorem baseChangeEquiv_symm_one_tmul_eq_includeRight (z : T) :
    (baseChangeEquiv k K S M N).symm ((1 : K) ⊗ₜ[k] z) = includeRight k K S M N z := by
  simp only [baseChangeEquiv, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    LinearMap.liftBaseChange_one_tmul]

end BalancedTensorProduct

end

end TauCeti
