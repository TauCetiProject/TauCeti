/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Base change of relative Hopf modules

Let `k` be a commutative ring and `H` a commutative `k`-algebra with a coproduct `Δ`
and a counit `ε`. Let `f : A → B` be a homomorphism of commutative `k`-algebras, and let
`δ_A` and `δ_B` be `H`-coactions on `A` and `B` with `δ_B ∘ f = (f ⊗ id) ∘ δ_A`.
A relative `H`-Hopf module over `A` is an `A`-module `V` with a `k`-linear coaction
`ρ : V → V ⊗ H` that is semilinear over `δ_A`. The `B`-module `B ⊗[A] V` carries
the coaction `ρ_B (b ⊗ v) = δ_B b · J (ρ v)`, where `J (v ⊗ h) = (1 ⊗ v) ⊗ h`
and `·` is the action of `B ⊗ H` on `(B ⊗[A] V) ⊗ H`. The file proves that this
coaction is balanced, semilinear, counital and coassociative, and that an equivariant
`A`-linear map base changes to an equivariant `B`-linear map. The proofs use the given
`Δ` and `ε` only, not the bialgebra laws.

## Main definitions

* `TauCeti.RelativeHopfModule.tensorAct`: the action of `R ⊗ H` on `W ⊗ H` by
  `(r ⊗ h) · (w ⊗ h') = (r • w) ⊗ (h * h')`.
* `TauCeti.RelativeHopfModule.baseJ`: the map `J (v ⊗ h) = (1 ⊗ v) ⊗ h`.
* `TauCeti.RelativeHopfModule.baseBil`: the balanced bilinear map that defines the coaction.
* `TauCeti.RelativeHopfModule.baseCoactionAddHom`: the additive map induced by `baseBil`.
* `TauCeti.RelativeHopfModule.baseCoaction`: the coaction `ρ_B` on `B ⊗[A] V`.

## Main results

* `TauCeti.RelativeHopfModule.tensorAct_tmul_tmul`: the action on pure tensors.
* `TauCeti.RelativeHopfModule.tensorAct_mul`: the action is multiplicative in its first argument.
* `TauCeti.RelativeHopfModule.tensorAct_one`: the unit acts as the identity.
* `TauCeti.RelativeHopfModule.assoc_tensorAct`: the action commutes with the associator.
* `TauCeti.RelativeHopfModule.rTensor_tensorAct`: a semilinear coaction turns the action into
  the action of `R ⊗ (H ⊗ H)`.
* `TauCeti.RelativeHopfModule.lTensor_tensorAct`: the coproduct is multiplicative for the action.
* `TauCeti.RelativeHopfModule.counit_tensorAct`: the counit is compatible with the action.
* `TauCeti.RelativeHopfModule.counit_tmul_comm`: the scalar commutation used in the counit law.
* `TauCeti.RelativeHopfModule.co_smul`: coassociativity is closed under the action of `R`.
* `TauCeti.RelativeHopfModule.cu_smul`: the counit law is closed under the action of `R`.
* `TauCeti.RelativeHopfModule.rTensor_tensorAct_hom`: a linear map commutes with the action.
* `TauCeti.RelativeHopfModule.one_tmul_smul`: the relation `1 ⊗ (a • v) = a • (1 ⊗ v)`.
* `TauCeti.RelativeHopfModule.baseJ_tensorAct`: `J` intertwines the action of `A ⊗ H`.
* `TauCeti.RelativeHopfModule.baseJ_counit`: the counit after `J`.
* `TauCeti.RelativeHopfModule.baseJ_coproduct`: the coproduct after `J`.
* `TauCeti.RelativeHopfModule.baseJ_coassoc`: the coassociator after `J`.
* `TauCeti.RelativeHopfModule.baseJ_rTensor`: `J` commutes with base changed linear maps.
* `TauCeti.RelativeHopfModule.baseBil_smul`: `baseBil` is linear in its first argument.
* `TauCeti.RelativeHopfModule.baseBil_balance`: `baseBil` is balanced over `A`.
* `TauCeti.RelativeHopfModule.baseCoactionAddHom_tmul`: the value on a pure tensor.
* `TauCeti.RelativeHopfModule.baseCoaction_tmul`: the value of `baseCoaction` on `b ⊗ v`.
* `TauCeti.RelativeHopfModule.baseCoaction_one`: the value on `1 ⊗ v`.
* `TauCeti.RelativeHopfModule.baseCoaction_compat`: `ρ_B` is semilinear over `δ_B`.
* `TauCeti.RelativeHopfModule.base_induction`: every element is a sum of `b • (1 ⊗ v)`.
* `TauCeti.RelativeHopfModule.baseCoaction_coassoc`: the coassociativity law of `ρ_B`.
* `TauCeti.RelativeHopfModule.baseCoaction_counit`: the counit law of `ρ_B`.
* `TauCeti.RelativeHopfModule.baseHom_comm`: base change of an equivariant map commutes with
  the coactions.

## References

* V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories I*,
  Selecta Math. 16 (2010), 1–119, arXiv:0906.0620, §§4.2–4.4 (equivariantization).
-/

public section

open scoped TensorProduct

namespace TauCeti.RelativeHopfModule

section TensorAct

variable {k R H W : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing H] [Algebra k H]
  [AddCommGroup W] [Module k W] [Module R W] [IsScalarTower k R W]

/-- The action of `R ⊗ H` on `W ⊗ H` by `(r ⊗ h) · (w ⊗ h') = (r • w) ⊗ (h * h')`. -/
def tensorAct : R ⊗[k] H →ₗ[k] (W ⊗[k] H) →ₗ[k] (W ⊗[k] H) :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun r h => TensorProduct.map (r • (LinearMap.id : W →ₗ[k] W)) (LinearMap.mulLeft k h))
    (fun r₁ r₂ h => by ext; simp [add_smul, TensorProduct.add_tmul])
    (fun c r h => by ext; simp [smul_assoc, TensorProduct.smul_tmul'])
    (fun r h₁ h₂ => by ext; simp [add_mul, TensorProduct.tmul_add])
    (fun r c h => by ext; simp [TensorProduct.tmul_smul])

/-- The action on pure tensors `(r ⊗ h) · (w ⊗ h') = (r • w) ⊗ (h * h')`. -/
theorem tensorAct_tmul_tmul (r : R) (h h' : H) (w : W) :
    tensorAct (r ⊗ₜ[k] h) (w ⊗ₜ[k] h') = (r • w) ⊗ₜ[k] (h * h') := by
  simp [tensorAct]

/-- The action is multiplicative in its first argument. -/
theorem tensorAct_mul (x y : R ⊗[k] H) (z : W ⊗[k] H) :
    tensorAct (x * y) z = tensorAct x (tensorAct y z) := by
  induction x using TensorProduct.inductionOn with
  | tmul r h =>
    induction y using TensorProduct.inductionOn with
    | tmul r' h' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      induction z using TensorProduct.inductionOn with
      | tmul w h'' => simp [tensorAct_tmul_tmul, mul_assoc, mul_smul]
      | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | add y₁ y₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp [add_mul, h₁, h₂]

/-- The unit of `R ⊗ H` acts as the identity. -/
theorem tensorAct_one (z : W ⊗[k] H) : tensorAct (1 : R ⊗[k] H) z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul w h => rw [Algebra.TensorProduct.one_def, tensorAct_tmul_tmul]; simp
  | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]

/-- The associator turns the action on `W ⊗ H` into the action of `R ⊗ (H ⊗ H)`. -/
theorem assoc_tensorAct (y : R ⊗[k] H) (u : W ⊗[k] H) (h h' : H) :
    TensorProduct.assoc k W H H (tensorAct y u ⊗ₜ[k] (h * h')) =
      tensorAct (TensorProduct.assoc k R H H (y ⊗ₜ[k] h))
        (TensorProduct.assoc k W H H (u ⊗ₜ[k] h')) := by
  induction y using TensorProduct.inductionOn with
  | tmul c g =>
    induction u using TensorProduct.inductionOn with
    | tmul w g' =>
      simp only [tensorAct_tmul_tmul, TensorProduct.assoc_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add, TensorProduct.add_tmul, hu₁, hu₂]
  | add y₁ y₂ hy₁ hy₂ =>
    simp only [map_add, TensorProduct.add_tmul, LinearMap.add_apply, hy₁, hy₂]

/-- A semilinear coaction `ρ_W` turns the action of `R ⊗ H` into the action of `R ⊗ (H ⊗ H)`
after `ρ_W ⊗ id` and the associator. -/
theorem rTensor_tensorAct (δ : R →ₐ[k] R ⊗[k] H) (ρW : W →ₗ[k] W ⊗[k] H)
    (hc : ∀ (r : R) (w : W), ρW (r • w) = tensorAct (δ r) (ρW w))
    (x : R ⊗[k] H) (z : W ⊗[k] H) :
    TensorProduct.assoc k W H H (ρW.rTensor H (tensorAct x z)) =
      tensorAct (TensorProduct.assoc k R H H (δ.toLinearMap.rTensor H x))
        (TensorProduct.assoc k W H H (ρW.rTensor H z)) := by
  induction x using TensorProduct.inductionOn with
  | tmul c g =>
    induction z using TensorProduct.inductionOn with
    | tmul w h =>
      simp only [tensorAct_tmul_tmul, LinearMap.rTensor_tmul, hc, AlgHom.toLinearMap_apply]
      exact assoc_tensorAct _ _ _ _
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]

/-- The coproduct `id ⊗ Δ` is multiplicative for the action. -/
theorem lTensor_tensorAct (Δ : H →ₐ[k] H ⊗[k] H) (x : R ⊗[k] H) (z : W ⊗[k] H) :
    Δ.toLinearMap.lTensor W (tensorAct x z) =
      tensorAct (Δ.toLinearMap.lTensor R x) (Δ.toLinearMap.lTensor W z) := by
  induction x using TensorProduct.inductionOn with
  | tmul c g =>
    induction z using TensorProduct.inductionOn with
    | tmul w h =>
      simp only [tensorAct_tmul_tmul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_mul]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]

/-- The scalar commutation used in the counit law of the action. -/
theorem counit_tmul_comm (ε : H →ₐ[k] k) (c : R) (g h : H) (w : W) :
    ε g • ε h • c • w = ε g • c • ε h • w := by
  rw [smul_comm (ε h) c w]

/-- The counit `id ⊗ ε` is compatible with the action. -/
theorem counit_tensorAct (ε : H →ₐ[k] k) (x : R ⊗[k] H) (z : W ⊗[k] H) :
    TensorProduct.rid k W (ε.toLinearMap.lTensor W (tensorAct x z)) =
      TensorProduct.rid k R (ε.toLinearMap.lTensor R x) •
        TensorProduct.rid k W (ε.toLinearMap.lTensor W z) := by
  induction x using TensorProduct.inductionOn with
  | tmul c g =>
    induction z using TensorProduct.inductionOn with
    | tmul w h =>
      simp only [tensorAct_tmul_tmul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
        TensorProduct.rid_tmul, map_mul, mul_smul, smul_assoc]
      exact counit_tmul_comm ε c g h w
    | add z₁ z₂ h₁ h₂ => simp [smul_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp [add_smul, h₁, h₂]

/-- Coassociativity of a semilinear coaction is closed under the action of `R`. -/
theorem co_smul (δ : R →ₐ[k] R ⊗[k] H) (Δ : H →ₐ[k] H ⊗[k] H)
    (ρW : W →ₗ[k] W ⊗[k] H)
    (hc : ∀ (r : R) (w : W), ρW (r • w) = tensorAct (δ r) (ρW w))
    (hδco : ∀ r, TensorProduct.assoc k R H H (δ.toLinearMap.rTensor H (δ r)) =
      Δ.toLinearMap.lTensor R (δ r))
    (r : R) (w : W)
    (hw : TensorProduct.assoc k W H H (ρW.rTensor H (ρW w)) =
      Δ.toLinearMap.lTensor W (ρW w)) :
    TensorProduct.assoc k W H H (ρW.rTensor H (ρW (r • w))) =
      Δ.toLinearMap.lTensor W (ρW (r • w)) := by
  rw [hc, rTensor_tensorAct δ ρW hc, hδco, hw, lTensor_tensorAct]

/-- The counit law of a semilinear coaction is closed under the action of `R`. -/
theorem cu_smul (δ : R →ₐ[k] R ⊗[k] H) (ε : H →ₐ[k] k) (ρW : W →ₗ[k] W ⊗[k] H)
    (hc : ∀ (r : R) (w : W), ρW (r • w) = tensorAct (δ r) (ρW w))
    (hδε : ∀ r, TensorProduct.rid k R (ε.toLinearMap.lTensor R (δ r)) = r)
    (r : R) (w : W) (hw : TensorProduct.rid k W (ε.toLinearMap.lTensor W (ρW w)) = w) :
    TensorProduct.rid k W (ε.toLinearMap.lTensor W (ρW (r • w))) = r • w := by
  rw [hc, counit_tensorAct, hδε, hw]

/-- A `R`-linear map `f : W → W'` commutes with the action after `f ⊗ id`. -/
theorem rTensor_tensorAct_hom {W' : Type*} [AddCommGroup W'] [Module k W'] [Module R W']
    [IsScalarTower k R W'] (f : W →ₗ[R] W') (x : R ⊗[k] H) (z : W ⊗[k] H) :
    (f.restrictScalars k).rTensor H (tensorAct x z) =
      tensorAct x ((f.restrictScalars k).rTensor H z) := by
  induction x using TensorProduct.inductionOn with
  | tmul c g =>
    induction z using TensorProduct.inductionOn with
    | tmul w h =>
      simp only [tensorAct_tmul_tmul, LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply,
        map_smul]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]

end TensorAct

section Base

variable {k A B H V : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] [CommRing H] [Algebra k H]
  [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]

/-- The `k`-linear map `J (v ⊗ h) = (1 ⊗ v) ⊗ h` from `V ⊗ H` to `(B ⊗[A] V) ⊗ H`. -/
def baseJ : V ⊗[k] H →ₗ[k] (B ⊗[A] V) ⊗[k] H :=
  TensorProduct.map ((TensorProduct.mk A B V 1).restrictScalars k) LinearMap.id

/-- The value of `baseJ`: it is the map `TensorProduct.map` of `v ↦ 1 ⊗ v` and the identity. -/
theorem baseJ_apply (y : V ⊗[k] H) :
    baseJ (A := A) (B := B) y =
      TensorProduct.map ((TensorProduct.mk A B V 1).restrictScalars k) LinearMap.id y := by
  simp only [baseJ]

/-- The relation `1 ⊗ (a • v) = a • (1 ⊗ v)` in `B ⊗[A] V`. -/
theorem one_tmul_smul (a : A) (v : V) :
    (1 : B) ⊗ₜ[A] (a • v) = algebraMap A B a • ((1 : B) ⊗ₜ[A] v) := by
  simp [Algebra.smul_def, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

/-- `J` intertwines the action of `A ⊗ H` on `V ⊗ H` with the action of `B ⊗ H`. -/
theorem baseJ_tensorAct (x : A ⊗[k] H) (z : V ⊗[k] H) :
    baseJ (A := A) (B := B) (tensorAct x z) =
      tensorAct (R := B) (W := B ⊗[A] V)
        (TensorProduct.map (IsScalarTower.toAlgHom k A B).toLinearMap LinearMap.id x)
        (baseJ (A := A) (B := B) z) := by
  induction x using TensorProduct.inductionOn with
  | tmul a h =>
    induction z using TensorProduct.inductionOn with
    | tmul v h' =>
      simp [baseJ, tensorAct_tmul_tmul, TensorProduct.smul_tmul', TensorProduct.map_tmul]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]

/-- The counit after `J`: `(id ⊗ ε) (J y) = 1 ⊗ (id ⊗ ε) y`. -/
theorem baseJ_counit (ε : H →ₐ[k] k) (y : V ⊗[k] H) :
    TensorProduct.rid k (B ⊗[A] V)
        (ε.toLinearMap.lTensor (B ⊗[A] V) (baseJ (A := A) (B := B) y)) =
      (1 : B) ⊗ₜ[A] TensorProduct.rid k V (ε.toLinearMap.lTensor V y) := by
  induction y using TensorProduct.inductionOn with
  | tmul w h =>
    simp [baseJ, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  | add y₁ y₂ h₁ h₂ => simp [h₁, h₂, TensorProduct.tmul_add]

/-- The coproduct after `J`. -/
theorem baseJ_coproduct (Δ : H →ₐ[k] H ⊗[k] H) (y : V ⊗[k] H) :
    Δ.toLinearMap.lTensor (B ⊗[A] V) (baseJ (A := A) (B := B) y) =
      baseJ (A := A) (B := B) (H := H ⊗[k] H) (Δ.toLinearMap.lTensor V y) := by
  induction y using TensorProduct.inductionOn with
  | tmul w h => simp [baseJ]
  | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]

/-- The coassociator after `J`. -/
theorem baseJ_rTensor {V' : Type*} [AddCommGroup V'] [Module A V'] [Module k V']
    [IsScalarTower k A V'] (f : V →ₗ[A] V') (z : V ⊗[k] H) :
    ((f.baseChange B).restrictScalars k).rTensor H (baseJ (A := A) (B := B) z) =
      baseJ (A := A) (B := B) ((f.restrictScalars k).rTensor H z) := by
  induction z using TensorProduct.inductionOn with
  | tmul w h =>
    simp [baseJ, LinearMap.baseChange_tmul]
  | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]

/-- The bilinear map `(b, v) ↦ δ_B b · J (ρ v)` that defines the coaction on `B ⊗[A] V`. -/
def baseBil (δB : B →ₐ[k] B ⊗[k] H) (ρ : V →ₗ[k] V ⊗[k] H) :
    B →ₗ[k] V →ₗ[k] (B ⊗[A] V) ⊗[k] H :=
  ((tensorAct (R := B) (W := B ⊗[A] V)).comp δB.toLinearMap).compl₂
    ((baseJ (A := A) (B := B)) ∘ₗ ρ)

/-- The value of `baseBil` on `b` and `v`: it is `δ_B b · J (ρ v)`. -/
theorem baseBil_apply (δB : B →ₐ[k] B ⊗[k] H) (ρ : V →ₗ[k] V ⊗[k] H) (b : B) (v : V) :
    baseBil (A := A) δB ρ b v =
      tensorAct (R := B) (W := B ⊗[A] V) (δB b) (baseJ (A := A) (B := B) (ρ v)) := by
  simp only [baseBil, LinearMap.compl₂_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]

/-- The bilinear map `baseBil` is linear in its first argument. -/
theorem baseBil_smul (δB : B →ₐ[k] B ⊗[k] H) (ρ : V →ₗ[k] V ⊗[k] H)
    (c : k) (b : B) (v : V) :
    baseBil (A := A) δB ρ (c • b) v = c • baseBil (A := A) δB ρ b v := by
  simp [baseBil, map_smul]

/-- The bilinear map `baseBil` is balanced over `A`. -/
theorem baseBil_balance (δA : A →ₐ[k] A ⊗[k] H) (δB : B →ₐ[k] B ⊗[k] H)
    (ρ : V →ₗ[k] V ⊗[k] H)
    (hδ : ∀ a : A, δB (algebraMap A B a) =
      TensorProduct.map (IsScalarTower.toAlgHom k A B).toLinearMap LinearMap.id (δA a))
    (hρ : ∀ (a : A) (v : V), ρ (a • v) = tensorAct (δA a) (ρ v)) (a : A) (b : B) (v : V) :
    baseBil (A := A) δB ρ (a • b) v = baseBil (A := A) δB ρ b (a • v) := by
  simp only [baseBil, LinearMap.compl₂_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [hρ, baseJ_tensorAct, Algebra.smul_def, map_mul, hδ, ← tensorAct_mul, mul_comm]

/-- The additive map on `B ⊗[A] V` induced by the balanced map `baseBil`. -/
def baseCoactionAddHom (δA : A →ₐ[k] A ⊗[k] H) (δB : B →ₐ[k] B ⊗[k] H)
    (ρ : V →ₗ[k] V ⊗[k] H)
    (hδ : ∀ a : A, δB (algebraMap A B a) =
      TensorProduct.map (IsScalarTower.toAlgHom k A B).toLinearMap LinearMap.id (δA a))
    (hρ : ∀ (a : A) (v : V), ρ (a • v) = tensorAct (δA a) (ρ v)) :
    (B ⊗[A] V) →+ (B ⊗[A] V) ⊗[k] H :=
  TensorProduct.liftAddHom
    { toFun := fun b => (baseBil (A := A) δB ρ b).toAddMonoidHom
      map_zero' := by ext; simp
      map_add' := fun b b' => by ext; simp }
    (fun a b v => baseBil_balance δA δB ρ hδ hρ a b v)

/-- The value of `baseCoactionAddHom` on a pure tensor. -/
theorem baseCoactionAddHom_tmul (δA : A →ₐ[k] A ⊗[k] H) (δB : B →ₐ[k] B ⊗[k] H)
    (ρ : V →ₗ[k] V ⊗[k] H)
    (hδ : ∀ a : A, δB (algebraMap A B a) =
      TensorProduct.map (IsScalarTower.toAlgHom k A B).toLinearMap LinearMap.id (δA a))
    (hρ : ∀ (a : A) (v : V), ρ (a • v) = tensorAct (δA a) (ρ v)) (b : B) (v : V) :
    baseCoactionAddHom δA δB ρ hδ hρ (b ⊗ₜ[A] v) = baseBil (A := A) δB ρ b v := by
  unfold baseCoactionAddHom
  exact TensorProduct.liftAddHom_tmul _ _ _ _

/-- The coaction `ρ_B (b ⊗ v) = δ_B b · J (ρ v)` on the base change `B ⊗[A] V`. -/
def baseCoaction (δA : A →ₐ[k] A ⊗[k] H) (δB : B →ₐ[k] B ⊗[k] H)
    (ρ : V →ₗ[k] V ⊗[k] H)
    (hδ : ∀ a : A, δB (algebraMap A B a) =
      TensorProduct.map (IsScalarTower.toAlgHom k A B).toLinearMap LinearMap.id (δA a))
    (hρ : ∀ (a : A) (v : V), ρ (a • v) = tensorAct (δA a) (ρ v)) :
    (B ⊗[A] V) →ₗ[k] (B ⊗[A] V) ⊗[k] H where
  toFun := baseCoactionAddHom δA δB ρ hδ hρ
  map_add' := (baseCoactionAddHom δA δB ρ hδ hρ).map_add
  map_smul' c x := by
    induction x using TensorProduct.inductionOn with
    | tmul b v => simp [TensorProduct.smul_tmul', baseCoactionAddHom_tmul]
    | add x₁ x₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂, RingHom.id_apply]

/-- The value of `baseCoaction` on `b ⊗ v`. -/
theorem baseCoaction_tmul (δA : A →ₐ[k] A ⊗[k] H) (δB : B →ₐ[k] B ⊗[k] H)
    (ρ : V →ₗ[k] V ⊗[k] H)
    (hδ : ∀ a : A, δB (algebraMap A B a) =
      TensorProduct.map (IsScalarTower.toAlgHom k A B).toLinearMap LinearMap.id (δA a))
    (hρ : ∀ (a : A) (v : V), ρ (a • v) = tensorAct (δA a) (ρ v)) (b : B) (v : V) :
    baseCoaction δA δB ρ hδ hρ (b ⊗ₜ[A] v) =
      tensorAct (δB b) (baseJ (A := A) (B := B) (ρ v)) := by
  simp [baseCoaction, baseCoactionAddHom_tmul, baseBil]

/-- The value of `baseCoaction` on `1 ⊗ v`. -/
theorem baseCoaction_one (δA : A →ₐ[k] A ⊗[k] H) (δB : B →ₐ[k] B ⊗[k] H)
    (ρ : V →ₗ[k] V ⊗[k] H)
    (hδ : ∀ a : A, δB (algebraMap A B a) =
      TensorProduct.map (IsScalarTower.toAlgHom k A B).toLinearMap LinearMap.id (δA a))
    (hρ : ∀ (a : A) (v : V), ρ (a • v) = tensorAct (δA a) (ρ v)) (v : V) :
    baseCoaction δA δB ρ hδ hρ ((1 : B) ⊗ₜ[A] v) = baseJ (A := A) (B := B) (ρ v) := by
  rw [baseCoaction_tmul, map_one, tensorAct_one]

/-- The base-changed coaction is semilinear over `δ_B`. -/
theorem baseCoaction_compat (δA : A →ₐ[k] A ⊗[k] H) (δB : B →ₐ[k] B ⊗[k] H)
    (ρ : V →ₗ[k] V ⊗[k] H)
    (hδ : ∀ a : A, δB (algebraMap A B a) =
      TensorProduct.map (IsScalarTower.toAlgHom k A B).toLinearMap LinearMap.id (δA a))
    (hρ : ∀ (a : A) (v : V), ρ (a • v) = tensorAct (δA a) (ρ v)) (b' : B) (x : B ⊗[A] V) :
    baseCoaction δA δB ρ hδ hρ (b' • x) =
      tensorAct (δB b') (baseCoaction δA δB ρ hδ hρ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [TensorProduct.smul_tmul', baseCoaction_tmul, baseCoaction_tmul, smul_eq_mul, map_mul,
      tensorAct_mul]
  | add x₁ x₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]

/-- Every element of `B ⊗[A] V` is a sum of elements `b • (1 ⊗ v)`. -/
theorem base_induction {P : (B ⊗[A] V) → Prop}
    (h1 : ∀ (b : B) (v : V), P (b • ((1 : B) ⊗ₜ[A] v)))
    (hadd : ∀ x y, P x → P y → P (x + y)) (x : B ⊗[A] V) : P x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    have e : b ⊗ₜ[A] v = b • ((1 : B) ⊗ₜ[A] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e]
    exact h1 b v
  | add x y hx hy => exact hadd x y hx hy

/-- The coassociator after `ρ_B ⊗ id` on the image of `J`. -/
theorem baseJ_coassoc (δA : A →ₐ[k] A ⊗[k] H) (δB : B →ₐ[k] B ⊗[k] H)
    (ρ : V →ₗ[k] V ⊗[k] H)
    (hδ : ∀ a : A, δB (algebraMap A B a) =
      TensorProduct.map (IsScalarTower.toAlgHom k A B).toLinearMap LinearMap.id (δA a))
    (hρ : ∀ (a : A) (v : V), ρ (a • v) = tensorAct (δA a) (ρ v)) (y : V ⊗[k] H) :
    TensorProduct.assoc k (B ⊗[A] V) H H
        ((baseCoaction δA δB ρ hδ hρ).rTensor H (baseJ (A := A) (B := B) y)) =
      baseJ (A := A) (B := B) (H := H ⊗[k] H) (TensorProduct.assoc k V H H (ρ.rTensor H y)) := by
  induction y using TensorProduct.inductionOn with
  | tmul w h =>
    have e : baseJ (A := A) (B := B) (w ⊗ₜ[k] h) = ((1 : B) ⊗ₜ[A] w) ⊗ₜ[k] h := rfl
    rw [e, LinearMap.rTensor_tmul, baseCoaction_one, LinearMap.rTensor_tmul]
    generalize ρ w = z
    induction z using TensorProduct.inductionOn with
    | tmul w' g => simp [baseJ, TensorProduct.assoc_tmul]
    | add z₁ z₂ h₁ h₂ => simp [TensorProduct.add_tmul, h₁, h₂]
  | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]

/-- The coassociativity law of the base-changed coaction. -/
theorem baseCoaction_coassoc (δA : A →ₐ[k] A ⊗[k] H) (δB : B →ₐ[k] B ⊗[k] H)
    (ρ : V →ₗ[k] V ⊗[k] H) (Δ : H →ₐ[k] H ⊗[k] H)
    (hδ : ∀ a : A, δB (algebraMap A B a) =
      TensorProduct.map (IsScalarTower.toAlgHom k A B).toLinearMap LinearMap.id (δA a))
    (hρ : ∀ (a : A) (v : V), ρ (a • v) = tensorAct (δA a) (ρ v))
    (hco : ∀ v : V, TensorProduct.assoc k V H H (ρ.rTensor H (ρ v)) =
      Δ.toLinearMap.lTensor V (ρ v))
    (hδco : ∀ b : B, TensorProduct.assoc k B H H (δB.toLinearMap.rTensor H (δB b)) =
      Δ.toLinearMap.lTensor B (δB b))
    (x : B ⊗[A] V) :
    TensorProduct.assoc k (B ⊗[A] V) H H
        ((baseCoaction δA δB ρ hδ hρ).rTensor H (baseCoaction δA δB ρ hδ hρ x)) =
      Δ.toLinearMap.lTensor (B ⊗[A] V) (baseCoaction δA δB ρ hδ hρ x) := by
  induction x using base_induction with
  | h1 b v =>
    refine co_smul δB Δ _ (baseCoaction_compat δA δB ρ hδ hρ) hδco b _ ?_
    rw [baseCoaction_one, baseJ_coassoc δA δB ρ hδ hρ, hco, baseJ_coproduct Δ]
  | hadd x y hx hy => simp only [map_add, hx, hy]

/-- The counit law of the base-changed coaction. -/
theorem baseCoaction_counit (δA : A →ₐ[k] A ⊗[k] H) (δB : B →ₐ[k] B ⊗[k] H)
    (ρ : V →ₗ[k] V ⊗[k] H) (ε : H →ₐ[k] k)
    (hδ : ∀ a : A, δB (algebraMap A B a) =
      TensorProduct.map (IsScalarTower.toAlgHom k A B).toLinearMap LinearMap.id (δA a))
    (hρ : ∀ (a : A) (v : V), ρ (a • v) = tensorAct (δA a) (ρ v))
    (hcu : ∀ v : V, TensorProduct.rid k V (ε.toLinearMap.lTensor V (ρ v)) = v)
    (hδε : ∀ b : B, TensorProduct.rid k B (ε.toLinearMap.lTensor B (δB b)) = b)
    (x : B ⊗[A] V) :
    TensorProduct.rid k (B ⊗[A] V)
        (ε.toLinearMap.lTensor (B ⊗[A] V) (baseCoaction δA δB ρ hδ hρ x)) = x := by
  induction x using base_induction with
  | h1 b v =>
    refine cu_smul δB ε _ (baseCoaction_compat δA δB ρ hδ hρ) hδε b _ ?_
    rw [baseCoaction_one, baseJ_counit, hcu]
  | hadd x y hx hy => simp only [map_add, hx, hy]

/-- Base change of an equivariant `A`-linear map commutes with the base-changed coactions. -/
theorem baseHom_comm (δA : A →ₐ[k] A ⊗[k] H) (δB : B →ₐ[k] B ⊗[k] H)
    (ρ : V →ₗ[k] V ⊗[k] H)
    (hδ : ∀ a : A, δB (algebraMap A B a) =
      TensorProduct.map (IsScalarTower.toAlgHom k A B).toLinearMap LinearMap.id (δA a))
    (hρ : ∀ (a : A) (v : V), ρ (a • v) = tensorAct (δA a) (ρ v))
    {V' : Type*} [AddCommGroup V'] [Module A V'] [Module k V'] [IsScalarTower k A V']
    (ρ' : V' →ₗ[k] V' ⊗[k] H)
    (hρ' : ∀ (a : A) (v : V'), ρ' (a • v) = tensorAct (δA a) (ρ' v))
    (f : V →ₗ[A] V') (hf : ∀ v, ρ' (f v) = (f.restrictScalars k).rTensor H (ρ v))
    (x : B ⊗[A] V) :
    ((f.baseChange B).restrictScalars k).rTensor H (baseCoaction δA δB ρ hδ hρ x) =
      baseCoaction δA δB ρ' hδ hρ' ((f.baseChange B) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [baseCoaction_tmul, LinearMap.baseChange_tmul, baseCoaction_tmul, rTensor_tensorAct_hom,
      baseJ_rTensor, hf]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end Base

end TauCeti.RelativeHopfModule
