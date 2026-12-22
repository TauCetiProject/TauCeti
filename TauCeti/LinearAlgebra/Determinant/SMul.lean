/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.Pi

/-!
# The determinant of a commuting scalar action

Let `V` be a module over a commutative ring `E` with a commuting action of a semiring `k`. Each
`a ∈ k` acts on `V` by an `E`-linear map, so `a ↦ det_E(a | V)` is a monoid homomorphism
`k →* E`. This is the shape of the reflex norm of a CM type, `N_{k,Φ}(a) = det_E(a | V)`.

## Main definitions

* `TauCeti.smulDet E k V`: the monoid homomorphism `a ↦ det_E(a | V)`.
* `TauCeti.baseChangeModule C k E V`: the action of `E` on `k ⊗_C V` through `V`.
* `TauCeti.baseChangeBasis κ β`: the basis `κ_i ⊗ β_j` of `k ⊗_C V` over `E`.

## Main results

* `TauCeti.smulDet_congr`: it depends only on the isomorphism class of `V`.
* `TauCeti.smulDet_eq_symm_apply_of_map_smul`: a `σ`-semilinear isomorphism `V' ≃ V` changes it by
  `σ⁻¹`.
* `TauCeti.smulDet_eq_pow_of_smul_eq`: if `a` acts on a free module as `c ∈ E`, then
  `det_E(a | V) = c ^ dim_E V`.
* `TauCeti.smulDet_prod`: the determinant on `V × W` is the product of the determinants, since
  `a` acts on `V × W` componentwise (`DistribSMul.toLinearMap_prod`); `TauCeti.smulDet_pi` is the
  version for a finite family.
* `TauCeti.smulDet_self`: for an `E`-algebra `k` acting on itself, it is the norm `Nm_{k/E}`.

## Base change

Let `V` be a module over `E` with a commuting action of a commutative ring `C`, and `k` a
commutative `C`-algebra. Then `E` acts on `k ⊗_C V` through `V` (`TauCeti.baseChangeToModuleEnd`,
the module structure `TauCeti.baseChangeModule`), commuting with `k`, and a basis `κ` of `k` over
`C` and a basis `β` of `V` over `E` give the basis `κ_i ⊗ β_j` of `k ⊗_C V` over `E`
(`TauCeti.baseChangeBasis`). In it the identity
`det_E(a | k ⊗_C V) = det_E(Nm_{k/C}(a) | V)` is computed (`TauCeti.smulDet_baseChange`, in
`TauCeti.LinearAlgebra.Determinant.SMul.BaseChange.Norm`). If `C`, `k`, `E` and `V` are
compatible algebras and modules over a further ring `F`, the action of `F` on `k ⊗_C V` through
`k` forms a scalar tower with that of `E` (`TauCeti.isScalarTower_baseChangeModule`).
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (E : Type*) [CommRing E] (k : Type*) [Semiring k] (V : Type*) [AddCommGroup V]
  [Module E V] [Module k V] [SMulCommClass E k V]

/-- **The determinant of the scalar action.** For an `E`-module `V` with a commuting action of a
semiring `k`, the map `a ↦ det_E(a | V)`. -/
noncomputable def smulDet : k →* E :=
  haveI : SMulCommClass k E V := .symm E k V
  LinearMap.det.comp (DistribMulAction.toModuleEnd E V)

theorem smulDet_apply (a : k) :
    haveI : SMulCommClass k E V := .symm E k V
    smulDet E k V a = LinearMap.det (DistribSMul.toLinearMap E V a) :=
  (rfl)

variable {E k V}

/-- If `a ∈ k` acts on a free `E`-module `V` as `c ∈ E`, then `det_E(a | V) = c ^ dim_E V`. -/
theorem smulDet_eq_pow_of_smul_eq [Module.Free E V] {a : k} {c : E}
    (h : ∀ v : V, a • v = c • v) :
    smulDet E k V a = c ^ Module.finrank E V := by
  have : SMulCommClass k E V := .symm E k V
  have hc : DistribSMul.toLinearMap E V a = c • LinearMap.id := LinearMap.ext h
  rw [smulDet_apply, hc, LinearMap.det_smul, LinearMap.det_id, mul_one]

/-- **Independence of the module.** Isomorphic `E`-modules with commuting `k`-actions have the same
determinant of the scalar action: a `k`-linear isomorphism `V ≃ W` intertwining the actions of `E`
gives `det_E(a | V) = det_E(a | W)`. -/
theorem smulDet_congr {W : Type*} [AddCommGroup W] [Module E W] [Module k W]
    [SMulCommClass E k W] (e : V ≃ₗ[k] W) (he : ∀ (c : E) (v : V), e (c • v) = c • e v) :
    smulDet E k V = smulDet E k W := by
  have : SMulCommClass k E V := .symm E k V
  have : SMulCommClass k E W := .symm E k W
  -- `e` is also `E`-linear.
  let eE : V ≃ₗ[E] W := { e.toAddEquiv with map_smul' := he }
  ext a
  rw [smulDet_apply, smulDet_apply, ← LinearMap.det_conj _ eE]
  congr 1
  ext w
  simp [eE, e.map_smul]

/-- The determinant of the scalar action on a product is the product of the determinants. -/
theorem smulDet_prod {W : Type*} [AddCommGroup W] [Module E W] [Module k W] [SMulCommClass E k W]
    [Module.Free E V] [Module.Finite E V] [Module.Free E W] [Module.Finite E W] (a : k) :
    smulDet E k (V × W) a = smulDet E k V a * smulDet E k W a := by
  have : SMulCommClass k E V := .symm E k V
  have : SMulCommClass k E W := .symm E k W
  rw [smulDet_apply, smulDet_apply, smulDet_apply, DistribSMul.toLinearMap_prod,
    LinearMap.det_prodMap]

/-- The determinant of the scalar action on a finite product of finite free modules is the product
of the determinants on the factors. This is the dependent-family version of
`TauCeti.smulDet_prod`. -/
theorem smulDet_pi {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module E (W i)] [∀ i, Module k (W i)] [∀ i, SMulCommClass E k (W i)]
    [∀ i, Module.Free E (W i)] [∀ i, Module.Finite E (W i)] (a : k) :
    smulDet E k (∀ i, W i) a = ∏ i, smulDet E k (W i) a := by
  have (i : ι) : SMulCommClass k E (W i) := .symm E k (W i)
  simp_rw [smulDet_apply]
  rw [← LinearMap.det_piMap]
  exact congrArg LinearMap.det (LinearMap.ext fun v ↦ funext fun i ↦ by simp)

/-- **The determinant of multiplication is the norm.** For an algebra `k` over `E`, the
determinant over `E` of multiplication by `a ∈ k` on `k` is the norm `Nm_{k/E}(a)`. -/
@[simp]
theorem smulDet_self (k : Type*) [Ring k] [Algebra E k] :
    smulDet E k k = Algebra.norm E :=
  MonoidHom.ext fun a ↦ by
    rw [smulDet_apply, Algebra.norm_apply]
    exact congrArg LinearMap.det (LinearMap.ext fun x ↦ by simp)

/-- **A semilinear twist changes the determinant of the scalar action by `σ⁻¹`.** If a
`k`-linear isomorphism `e : V' ≃ V` satisfies `e (c • v) = σ c • e v` for a ring automorphism
`σ` of `E`, then `det_E(a | V') = σ⁻¹(det_E(a | V))` for every `a ∈ k`. -/
theorem smulDet_eq_symm_apply_of_map_smul {V' : Type*} [AddCommGroup V'] [Module E V']
    [Module k V'] [SMulCommClass E k V'] (σ : E ≃+* E) (e : V' ≃ₗ[k] V)
    (he : ∀ (c : E) (v : V'), e (c • v) = σ c • e v) (a : k) :
    smulDet E k V' a = σ.symm (smulDet E k V a) := by
  have : SMulCommClass k E V := .symm E k V
  have : SMulCommClass k E V' := .symm E k V'
  have := RingHomInvPair.of_ringEquiv σ
  have := RingHomInvPair.of_ringEquiv_symm σ
  -- `e⁻¹` is `σ⁻¹`-semilinear over `E`.
  let eE : V ≃ₛₗ[(σ.symm : E →+* E)] V' :=
    { e.symm.toAddEquiv with
      map_smul' c v := e.injective (by simp [he]) }
  -- `eE` is `k`-linear, since `e` is.
  have hk (a : k) (v : V) : eE (a • v) = a • eE v := e.symm.map_smul a v
  rw [smulDet_apply, smulDet_apply]
  by_cases H : ∃ s : Finset V, Nonempty (Module.Basis s E V)
  · classical
    obtain ⟨s, ⟨b⟩⟩ := H
    let b' := b.mapₛₗ eE
    have hb' (j : s) : b' j = eE (b j) := b.mapₛₗ_apply eE j
    -- `eE` applies `σ⁻¹` to the coordinates in `b` and reads the result in `b'`.
    have hb (v : V) (i : s) : b'.repr (eE v) i = σ.symm (b.repr v i) := by
      have h : eE v = b.semilinearMap σ.symm b' v :=
        LinearMap.congr_fun (b.ext (f₁ := (eE : V →ₛₗ[(σ.symm : E →+* E)] V')) fun j ↦ by
          simp [hb']) v
      simp [h]
    rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b', RingEquiv.map_det]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply, hb', ← hk, hb]
  · have H' : ¬∃ s : Finset V', Nonempty (Module.Basis s E V') := fun ⟨s, ⟨b⟩⟩ ↦ by
      classical
      exact H ⟨_, ⟨(b.mapₛₗ eE.symm).reindexFinsetRange⟩⟩
    classical
    simp [LinearMap.coe_det, H, H']

section BaseChangeToModuleEnd

variable (C k E V : Type*) [CommRing C] [CommRing k] [Algebra C k] [Semiring E]
  [AddCommGroup V] [Module E V] [Module C V] [SMulCommClass E C V]

/-- `E` acts on `k ⊗_C V` through `V`: `c (x ⊗ v) = x ⊗ c v`. This is the action of `E` on `V`
(`Module.toModuleEnd`) followed by the base change `Module.End.baseChangeHom`. -/
noncomputable def baseChangeToModuleEnd : E →+* Module.End k (k ⊗[C] V) :=
  (Module.End.baseChangeHom C k V).toRingHom.comp (Module.toModuleEnd C V)

@[simp]
theorem baseChangeToModuleEnd_apply (c : E) :
    baseChangeToModuleEnd C k E V c = (DistribSMul.toLinearMap C V c).baseChange k :=
  (rfl)

variable {C k} in
/-- The action of `E` on `k ⊗_C V` through `V` commutes with change of the algebra `k`. -/
theorem baseChangeToModuleEnd_rTensor {k' : Type*} [CommRing k'] [Algebra C k'] (φ : k →ₐ[C] k')
    (c : E) (x : k ⊗[C] V) :
    baseChangeToModuleEnd C k' E V c (φ.toLinearMap.rTensor V x) =
      φ.toLinearMap.rTensor V (baseChangeToModuleEnd C k E V c x) := by
  simp only [baseChangeToModuleEnd_apply, LinearMap.baseChange_eq_lTensor,
    ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

end BaseChangeToModuleEnd

section BaseChange

variable (C k E V : Type*) [CommRing C] [CommRing k] [Algebra C k] [CommRing E]
  [AddCommGroup V] [Module E V] [Module C V] [SMulCommClass E C V]

/-- The module structure of `k ⊗_C V` over `E` given by `TauCeti.baseChangeToModuleEnd`. -/
noncomputable abbrev baseChangeModule : Module E (k ⊗[C] V) :=
  Module.compHom _ (baseChangeToModuleEnd C k E V)

attribute [local instance] baseChangeModule

theorem smulCommClass_baseChangeModule : SMulCommClass E k (k ⊗[C] V) :=
  SMul.comp.smulCommClass (α := k ⊗[C] V) (β := k) (baseChangeToModuleEnd C k E V)

attribute [local instance] smulCommClass_baseChangeModule

variable {C k E V}

/-- Under `TauCeti.baseChangeModule`, `c ∈ E` acts on `k ⊗_C V` as the base change of its action
on `V`. -/
theorem toLinearMap_baseChangeModule (c : E) :
    DistribSMul.toLinearMap k (k ⊗[C] V) c = (DistribSMul.toLinearMap C V c).baseChange k := by
  rw [DistribSMul.toLinearMap_compHom, baseChangeToModuleEnd_apply]

@[simp]
theorem baseChangeModule_smul_tmul (c : E) (x : k) (v : V) :
    c • (x ⊗ₜ[C] v) = x ⊗ₜ[C] (c • v) := by
  rw [← DistribSMul.toLinearMap_apply k, toLinearMap_baseChangeModule]
  simp

/-- The coordinates `k ⊗_C V ≃ (ι →₀ V)` in a basis `κ` of `k` over `C`, that is
`TensorProduct.equivFinsuppOfBasisLeft κ`, are `E`-linear. -/
noncomputable def baseChangeFinsuppEquiv {ι : Type*} [DecidableEq ι] (κ : Module.Basis ι C k) :
    k ⊗[C] V ≃ₗ[E] (ι →₀ V) :=
  { TensorProduct.equivFinsuppOfBasisLeft κ with
    map_smul' c z := by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy =>
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap,
          smul_add, map_add] at hx hy ⊢
        rw [hx, hy]
      | tmul x v =>
        ext i
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap,
          baseChangeModule_smul_tmul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
          smul_apply, RingHom.id_apply]
        exact (smul_comm c (κ.repr x i) v).symm }

@[simp]
theorem baseChangeFinsuppEquiv_apply {ι : Type*} [DecidableEq ι] (κ : Module.Basis ι C k)
    (z : k ⊗[C] V) :
    baseChangeFinsuppEquiv (E := E) κ z = TensorProduct.equivFinsuppOfBasisLeft κ z :=
  (rfl)

@[simp]
theorem baseChangeFinsuppEquiv_symm_apply {ι : Type*} [DecidableEq ι] (κ : Module.Basis ι C k)
    (f : ι →₀ V) :
    (baseChangeFinsuppEquiv (E := E) κ).symm f =
      (TensorProduct.equivFinsuppOfBasisLeft κ).symm f :=
  (rfl)

open scoped Classical in
/-- The basis `κ_i ⊗ β_j` of `k ⊗_C V` over `E` (`TauCeti.baseChangeBasis_apply`). -/
noncomputable def baseChangeBasis {ι n : Type*} (κ : Module.Basis ι C k)
    (β : Module.Basis n E V) : Module.Basis (ι × n) E (k ⊗[C] V) :=
  ((Finsupp.basis fun _ ↦ β).reindex (Equiv.sigmaEquivProd _ _)).map
    (baseChangeFinsuppEquiv κ).symm

@[simp]
theorem baseChangeBasis_apply {ι n : Type*} (κ : Module.Basis ι C k) (β : Module.Basis n E V)
    (i : ι) (j : n) : baseChangeBasis κ β (i, j) = κ i ⊗ₜ[C] β j := by
  classical
  simp [baseChangeBasis, TensorProduct.equivFinsuppOfBasisLeft_symm_apply]

@[simp]
theorem baseChangeBasis_repr_tmul {ι n : Type*} (κ : Module.Basis ι C k)
    (β : Module.Basis n E V) (x : k) (v : V) (i : ι) (j : n) :
    (baseChangeBasis κ β).repr (x ⊗ₜ[C] v) (i, j) = β.repr (κ.repr x i • v) j := by
  classical
  simp [baseChangeBasis]

end BaseChange

section BaseChangeScalarTower

variable {F C k E V : Type*} [CommRing F] [CommRing C] [CommRing k] [CommRing E] [Algebra F C]
  [Algebra F k] [Algebra C k] [IsScalarTower F C k] [Algebra F E] [AddCommGroup V] [Module E V]
  [Module C V] [SMulCommClass E C V] [Module F V] [IsScalarTower F E V] [IsScalarTower F C V]

-- `TauCeti.baseChangeModule` would also give a second `F`-module structure on `k ⊗_C V`, through
-- `V`; at low priority, `F` acts through `k` (`TensorProduct.leftModule`).
attribute [local instance 100] baseChangeModule

/-- The `F`-module structure of `k ⊗_C V` coming from `k` is compatible with the action of `E`
through `V` (`TauCeti.baseChangeModule`). -/
theorem isScalarTower_baseChangeModule : IsScalarTower F E (k ⊗[C] V) where
  smul_assoc t c w := by
    induction w with
    | add x y hx hy => simp only [smul_add, hx, hy]
    | tmul x v =>
      -- Both sides are `algebraMap F C t • (x ⊗ c v)`, moving `t` across the tensor sign.
      simp only [baseChangeModule_smul_tmul, smul_assoc, TensorProduct.smul_tmul',
        ← algebraMap_smul C t x, ← algebraMap_smul C t (c • v), TensorProduct.smul_tmul]

end BaseChangeScalarTower

end TauCeti
