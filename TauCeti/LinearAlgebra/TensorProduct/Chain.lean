/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TauCeti.LinearAlgebra.LinearMap.Comp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Iterated tensor products of module chains

Given a family of `R`-modules `S : ℕ → Type u` over a commutative semiring `R`, this file defines
the iterated tensor product `TauCeti.TensorChain R S j = S (j - 1) ⊗[R] (⋯ ⊗[R] (S 0 ⊗[R] R))`
(isomorphic to `R` for `j = 0`), with step equivalences `TauCeti.TensorChain.zeroEquiv` and
`TauCeti.TensorChain.succEquiv` and extensionality on pure tensors (`TauCeti.TensorChain.ext`).

A chain of bilinear steps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)` induces a linear map
`TauCeti.TensorChain.liftₗ b j : M 0 →ₗ[R] TensorChain R S j →ₗ[R] M j` (unbundled as
`TauCeti.TensorChain.lift b x j`), extending the composite of the steps `b i (f i)` from pure
tensors (`TauCeti.TensorChain.lift_tprod`) to arbitrary tensors. Double steps
`S (2 * i) ⊗[R] S (2 * i + 1) →ₗ[R] M (2 * i) →ₗ[R] M (2 * (i + 1))`
(`TauCeti.TensorChain.liftInPairs`) regroup into `TauCeti.TensorChain.ofPairs`.

## Main definitions and results

* `TauCeti.TensorChain`: the iterated tensor product `S (j - 1) ⊗[R] ⋯ ⊗[R] S 0 ⊗[R] R`, with
  `zeroEquiv`, `succEquiv`, `ext_succ`, and `ext`.
* `TauCeti.TensorChain.tprod`: the pure tensor `f (j - 1) ⊗ₜ ⋯ ⊗ₜ f 0 ⊗ₜ 1`, with scaling
  (`tprod_smul`), congruence (`tprod_congr`), and multilinearity (`tprod_sum`).
* `TauCeti.TensorChain.liftₗ`, `TauCeti.TensorChain.lift`: the linear map
  `TensorChain R S j →ₗ[R] M j` attached to bilinear steps `b` and a starting vector `x : M 0`
  (linear in `x`), with `lift_zero_apply`, `lift_succ_tmul`, `lift_tprod`, `lift_zero_start`,
  `lift_add`, `lift_smul`, and `lift_sub`.
* `TauCeti.TensorChain.map`: the functorial map `TensorChain R S j →ₗ[R] TensorChain R S' j`
  induced by a family `t j : S j →ₗ[R] S' j`, with `map_zero_apply`, `map_succ_tmul`, `map_tprod`,
  `map_id`, `map_comp`, and `lift_comp_map`.
* `TauCeti.TensorChain.liftInPairs`, `TauCeti.TensorChain.ofPairs`,
  `TauCeti.TensorChain.lift_ofPairs`, `TauCeti.TensorChain.map_ofPairs`: regrouping double steps
  into pairs of adjacent factors.

## Provenance

Adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), `grh/src/Lib/General/LinearAlgebra/TensorChains.lean` (`New.TensorChain` and its
API), generalized from `ℂ`-vector spaces and `ModuleCat ℂ` to modules over an arbitrary
commutative semiring `R` in any universe, and from endomorphisms to arbitrary families of linear
maps in `TensorChain.map`.
-/

public section

open TensorProduct Finset

universe u v

/-! ### Iterated tensor products of a chain of modules -/

namespace TauCeti

/-- Auxiliary bundled recursion constructing `TensorChain R S j` together with its `AddCommMonoid`
and `Module R` structures. -/
@[expose]
protected def tensorChainAux (R : Type u) [CommSemiring R] (S : ℕ → Type u)
    [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)] :
    ℕ → Σ (T : Type u) (_ : AddCommMonoid T), Module R T
  | 0 => ⟨R, inferInstance, inferInstance⟩
  | j + 1 =>
    let ⟨T, _, _⟩ := TauCeti.tensorChainAux R S j
    ⟨S j ⊗[R] T, inferInstance, inferInstance⟩

/-- The iterated tensor product `S (j - 1) ⊗[R] (⋯ ⊗[R] (S 0 ⊗[R] R))`, isomorphic to `R` for
`j = 0`. -/
@[expose]
def TensorChain (R : Type u) [CommSemiring R] (S : ℕ → Type u)
    [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)] (j : ℕ) : Type u :=
  (TauCeti.tensorChainAux R S j).1

namespace TensorChain

section CommSemiring

variable {R : Type u} [CommSemiring R]
  {S : ℕ → Type u} [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {S' : ℕ → Type u} [∀ j, AddCommMonoid (S' j)] [∀ j, Module R (S' j)]
  {M : ℕ → Type v} [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]

/-- `AddCommMonoid` structure on `TensorChain R S j`. -/
instance instAddCommMonoid (j : ℕ) : AddCommMonoid (TensorChain R S j) :=
  (TauCeti.tensorChainAux R S j).2.1

/-- `Module R` structure on `TensorChain R S j`. -/
instance instModule (j : ℕ) : Module R (TensorChain R S j) :=
  (TauCeti.tensorChainAux R S j).2.2

/-- Identification of the `0`-step tensor chain `TensorChain R S 0` with `R`. -/
def zeroEquiv (R : Type u) [CommSemiring R] (S : ℕ → Type u)
    [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)] :
    TensorChain R S 0 ≃ₗ[R] R :=
  LinearEquiv.refl R R

/-- Identification of the `(j + 1)`-step tensor chain with `S j ⊗[R] TensorChain R S j`. -/
def succEquiv (R : Type u) [CommSemiring R] (S : ℕ → Type u)
    [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)] (j : ℕ) :
    TensorChain R S (j + 1) ≃ₗ[R] S j ⊗[R] TensorChain R S j :=
  LinearEquiv.refl R (S j ⊗[R] TensorChain R S j)

/-- Two linear maps out of `TensorChain R S (j + 1)` are equal if they agree on all elementary
tensors `(succEquiv R S j).symm (s ⊗ₜ z)`. -/
theorem ext_succ {N : Type*} [AddCommMonoid N] [Module R N] {j : ℕ}
    {f g : TensorChain R S (j + 1) →ₗ[R] N}
    (h : ∀ (s : S j) (z : TensorChain R S j),
      f ((succEquiv R S j).symm (s ⊗ₜ[R] z)) = g ((succEquiv R S j).symm (s ⊗ₜ[R] z))) :
    f = g := by
  have h' : f ∘ₗ (succEquiv R S j).symm.toLinearMap =
      g ∘ₗ (succEquiv R S j).symm.toLinearMap :=
    TensorProduct.ext' h
  ext z
  simpa using LinearMap.congr_fun h' (succEquiv R S j z)

/-- For a family of vectors `f i : S i`, the pure tensor `f (j - 1) ⊗ₜ ⋯ ⊗ₜ f 0 ⊗ₜ 1` in
`TensorChain R S j`; it is `(zeroEquiv R S).symm 1` for `j = 0`. -/
def tprod (R : Type u) [CommSemiring R] {S : ℕ → Type u}
    [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)] (f : ∀ j : ℕ, S j) (j : ℕ) :
    TensorChain R S j :=
  TauCeti.LinearMap.compUpTo (M := TensorChain R S)
    (fun i ↦ (succEquiv R S i).symm.toLinearMap ∘ₗ
      TensorProduct.mk R (S i) (TensorChain R S i) (f i)) j ((zeroEquiv R S).symm 1)

/-- The `0`-step pure tensor is `(zeroEquiv R S).symm 1`. -/
@[simp]
theorem tprod_zero (f : ∀ j : ℕ, S j) : tprod R f 0 = (zeroEquiv R S).symm 1 := by
  rw [tprod, TauCeti.LinearMap.compUpTo_zero_apply]

/-- The `(j + 1)`-step pure tensor is `(succEquiv R S j).symm (f j ⊗ₜ tprod R f j)`. -/
@[simp]
theorem tprod_succ (f : ∀ j : ℕ, S j) (j : ℕ) :
    tprod R f (j + 1) = (succEquiv R S j).symm (f j ⊗ₜ[R] tprod R f j) := by
  rw [tprod, TauCeti.LinearMap.compUpTo_succ_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_toLinearMap, ← tprod]

/-- Scaling the factor `f j` by `c j` for each `j < m` scales `tprod R f m` by
`∏ j ∈ range m, c j`. -/
theorem tprod_smul {f g : ∀ j : ℕ, S j} (c : ℕ → R) (m : ℕ)
    (hg : ∀ j : ℕ, j < m → g j = c j • f j) :
    tprod R g m = (∏ j ∈ range m, c j) • tprod R f m := by
  induction m with
  | zero => rw [prod_range_zero, one_smul, tprod_zero, tprod_zero]
  | succ m ih =>
    rw [tprod_succ, tprod_succ, hg m m.lt_succ_self,
      ih fun j hj ↦ hg j (hj.trans m.lt_succ_self), prod_range_succ_comm, ← map_smul]
    exact congrArg (succEquiv R S m).symm
      (smul_tmul_smul (c m) (∏ j ∈ range m, c j) (f m) (tprod R f m))

/-- `tprod R g m` depends only on the factors of index less than `m`. -/
@[congr]
theorem tprod_congr {g h : ∀ j : ℕ, S j} {m : ℕ} (hgh : ∀ j : ℕ, j < m → g j = h j) :
    tprod R g m = tprod R h m := by
  simpa using tprod_smul (R := R) (f := h) (g := g) 1 m (by simpa using hgh)

/-- Two linear maps out of `TensorChain R S j` are equal if they agree on all pure tensors
`tprod R v j`. -/
@[ext]
theorem ext {N : Type*} [AddCommMonoid N] [Module R N] {j : ℕ}
    {f g : TensorChain R S j →ₗ[R] N}
    (h : ∀ v : ∀ i : ℕ, S i, f (tprod R v j) = g (tprod R v j)) : f = g := by
  induction j with
  | zero =>
    refine LinearMap.ext fun z ↦ ?_
    have h1 : f ((zeroEquiv R S).symm 1) = g ((zeroEquiv R S).symm 1) := by
      simpa only [tprod_zero] using h fun _ ↦ 0
    have hz : z = zeroEquiv R S z • (zeroEquiv R S).symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    rw [hz, map_smul, map_smul, h1]
  | succ j ih =>
    refine ext_succ fun s z ↦ ?_
    let ins : TensorChain R S j →ₗ[R] TensorChain R S (j + 1) :=
      (succEquiv R S j).symm.toLinearMap ∘ₗ TensorProduct.mk R (S j) (TensorChain R S j) s
    have hfg : f ∘ₗ ins = g ∘ₗ ins := ih fun v ↦ by
      let v' : ∀ i : ℕ, S i := Function.update v j s
      have hv' : tprod R v' j = tprod R v j :=
        tprod_congr fun i hi ↦ Function.update_of_ne hi.ne s v
      have hts : tprod R v' (j + 1) = (succEquiv R S j).symm (s ⊗ₜ[R] tprod R v j) := by
        rw [tprod_succ, hv']
        dsimp only [v']
        rw [Function.update_self]
      simpa only [LinearMap.comp_apply, ins, TensorProduct.mk_apply,
        LinearEquiv.coe_toLinearMap, ← hts] using h v'
    simpa only [LinearMap.comp_apply, ins, TensorProduct.mk_apply,
      LinearEquiv.coe_toLinearMap] using LinearMap.congr_fun hfg z

/-- Two steps at once: the linear map from `S (2 * i) ⊗[R] S (2 * i + 1)` to
`M (2 * i) →ₗ[R] M (2 * (i + 1))` sending `s ⊗ₜ s'` to `b (2 * i + 1) s' ∘ₗ b (2 * i) s`. -/
def liftInPairs (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (i : ℕ) :
    S (2 * i) ⊗[R] S (2 * i + 1) →ₗ[R] M (2 * i) →ₗ[R] M (2 * (i + 1)) :=
  TensorProduct.lift
    ((LinearMap.llcomp R (M (2 * i)) (M (2 * i + 1)) (M (2 * i + 1 + 1))).compl₁₂
      (b (2 * i + 1)) (b (2 * i))).flip

/-- For bilinear steps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)`, the linear map
`M 0 →ₗ[R] TensorChain R S j →ₗ[R] M j` sending a starting vector `x : M 0` and pure tensor
`f (j - 1) ⊗ₜ ⋯ ⊗ₜ f 0 ⊗ₜ 1` to `(b (j - 1) (f (j - 1)) ∘ₗ ⋯ ∘ₗ b 0 (f 0)) x`. -/
def liftₗ (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) :
    ∀ j : ℕ, M 0 →ₗ[R] TensorChain R S j →ₗ[R] M j
  | 0 =>
    { toFun x := (LinearMap.toSpanSingleton R (M 0) x).comp (zeroEquiv R S).toLinearMap
      map_add' x y := LinearMap.ext fun z ↦ by
        rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, LinearMap.toSpanSingleton_apply,
          LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, smul_add]
      map_smul' c x := LinearMap.ext fun z ↦ by
        rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, LinearMap.toSpanSingleton_apply,
          LinearMap.toSpanSingleton_apply, RingHom.id_apply, smul_comm] }
  | j + 1 =>
    { toFun x :=
        (TensorProduct.lift ((b j).compl₂ (liftₗ b j x))).comp (succEquiv R S j).toLinearMap
      map_add' x y := ext_succ fun s z ↦ by
        rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, TensorProduct.lift.tmul,
          TensorProduct.lift.tmul, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
          LinearMap.compl₂_apply, LinearMap.compl₂_apply, map_add, LinearMap.add_apply, map_add]
      map_smul' c x := ext_succ fun s z ↦ by
        rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, TensorProduct.lift.tmul,
          TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.compl₂_apply, map_smul,
          LinearMap.smul_apply, map_smul, RingHom.id_apply] }

/-- For bilinear steps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)` and `x : M 0`, the linear map from
`TensorChain R S j` to `M j` sending `f (j - 1) ⊗ₜ ⋯ ⊗ₜ f 0 ⊗ₜ 1` to
`(b (j - 1) (f (j - 1)) ∘ₗ ⋯ ∘ₗ b 0 (f 0)) x`. -/
def lift (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (j : ℕ) :
    TensorChain R S j →ₗ[R] M j :=
  liftₗ b j x

/-- Applying the bundled `liftₗ b j` to `x : M 0` gives `lift b x j`. -/
@[simp]
theorem liftₗ_apply (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (j : ℕ) (x : M 0) :
    liftₗ b j x = lift b x j := by
  rw [lift]

/-- On `z : TensorChain R S 0`, the `0`-step lift scales `x` by `zeroEquiv R S z`. -/
@[simp]
theorem lift_zero_apply (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0)
    (z : TensorChain R S 0) :
    lift b x 0 z = zeroEquiv R S z • x := by
  simp only [lift, liftₗ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.toSpanSingleton_apply]

/-- On `(succEquiv R S j).symm (s ⊗ₜ z)`, the lift of length `j + 1` applies `b j s` to the lift
of `z`. -/
@[simp]
theorem lift_succ_tmul (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (j : ℕ)
    (s : S j) (z : TensorChain R S j) :
    lift b x (j + 1) ((succEquiv R S j).symm (s ⊗ₜ[R] z)) = b j s (lift b x j z) := by
  simp only [lift, liftₗ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, TensorProduct.lift.tmul,
    LinearMap.compl₂_apply]

/-- On the pure tensor `f (j - 1) ⊗ₜ ⋯ ⊗ₜ f 0 ⊗ₜ 1`, `lift b x j` evaluates the composite
`TauCeti.LinearMap.compUpTo (fun i ↦ b i (f i)) j` at `x`. -/
@[simp]
theorem lift_tprod (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (f : ∀ j : ℕ, S j) (x : M 0)
    (j : ℕ) :
    lift b x j (tprod R f j) = TauCeti.LinearMap.compUpTo (fun i ↦ b i (f i)) j x := by
  induction j with
  | zero =>
    rw [tprod_zero, lift_zero_apply, LinearEquiv.apply_symm_apply, one_smul,
      TauCeti.LinearMap.compUpTo_zero_apply]
  | succ j ih => rw [tprod_succ, lift_succ_tmul, ih, TauCeti.LinearMap.compUpTo_succ_apply]

/-- `lift` vanishes when the starting vector is `0`. -/
@[simp]
theorem lift_zero_start (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (j : ℕ)
    (z : TensorChain R S j) :
    lift b (0 : M 0) j z = 0 := by
  rw [← liftₗ_apply, map_zero, LinearMap.zero_apply]

/-- `lift` is additive in the starting vector `x`. -/
theorem lift_add (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x y : M 0) (j : ℕ)
    (z : TensorChain R S j) :
    lift b (x + y) j z = lift b x j z + lift b y j z := by
  rw [← liftₗ_apply, map_add, LinearMap.add_apply, liftₗ_apply, liftₗ_apply]

/-- `lift` is `R`-homogeneous in the starting vector `x`. -/
theorem lift_smul (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (c : R) (x : M 0) (j : ℕ)
    (z : TensorChain R S j) :
    lift b (c • x) j z = c • lift b x j z := by
  rw [← liftₗ_apply, map_smul, LinearMap.smul_apply, liftₗ_apply]

/-- For linear maps `t j : S j →ₗ[R] S' j`, the induced map
`t (j - 1) ⊗ ⋯ ⊗ t 0 : TensorChain R S j →ₗ[R] TensorChain R S' j`; the identity of `R` for
`j = 0`. -/
def map (t : ∀ j : ℕ, S j →ₗ[R] S' j) : ∀ j : ℕ, TensorChain R S j →ₗ[R] TensorChain R S' j :=
  lift (M := TensorChain R S')
    (fun i ↦ (TensorProduct.mk R (S' i) (TensorChain R S' i)).compr₂
      (succEquiv R S' i).symm.toLinearMap ∘ₗ t i)
    ((zeroEquiv R S').symm 1)

/-- Explicit expression for `map t j` as a `lift`. -/
theorem map_eq_lift (t : ∀ j : ℕ, S j →ₗ[R] S' j) (j : ℕ) :
    map t j = lift (M := TensorChain R S')
      (fun i ↦ (TensorProduct.mk R (S' i) (TensorChain R S' i)).compr₂
        (succEquiv R S' i).symm.toLinearMap ∘ₗ t i)
      ((zeroEquiv R S').symm 1) j := by
  rw [map]

/-- At length `0`, `map t 0` transfers along `zeroEquiv`. -/
@[simp]
theorem map_zero_apply (t : ∀ j : ℕ, S j →ₗ[R] S' j) (z : TensorChain R S 0) :
    map t 0 z = (zeroEquiv R S').symm (zeroEquiv R S z) := by
  rw [map_eq_lift, lift_zero_apply, ← map_smul, smul_eq_mul, mul_one]

/-- On `(succEquiv R S j).symm (s ⊗ₜ z)`, `map t (j + 1)` applies `t j` to `s` and `map t j` to
`z`. -/
@[simp]
theorem map_succ_tmul (t : ∀ j : ℕ, S j →ₗ[R] S' j) (j : ℕ) (s : S j) (z : TensorChain R S j) :
    map t (j + 1) ((succEquiv R S j).symm (s ⊗ₜ[R] z)) =
      (succEquiv R S' j).symm (t j s ⊗ₜ[R] map t j z) := by
  rw [map_eq_lift, lift_succ_tmul, LinearMap.comp_apply, LinearMap.compr₂_apply,
    TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap, ← map_eq_lift]

/-- `map t j` sends the pure tensor `tprod R f j` to `tprod R (fun i ↦ t i (f i)) j`. -/
@[simp]
theorem map_tprod (t : ∀ j : ℕ, S j →ₗ[R] S' j) (f : ∀ j : ℕ, S j) (j : ℕ) :
    map t j (tprod R f j) = tprod R (fun i ↦ t i (f i)) j := by
  induction j with
  | zero => simp
  | succ j ih => simp [ih]

/-- Mapping the identity family gives the identity on `TensorChain R S j`. -/
@[simp]
theorem map_id (j : ℕ) : map (R := R) (S := S) (fun _ ↦ LinearMap.id) j = LinearMap.id :=
  ext fun _ ↦ by simp

/-- `TensorChain.map` respects composition of families of linear maps. -/
theorem map_comp {S'' : ℕ → Type u} [∀ j, AddCommMonoid (S'' j)] [∀ j, Module R (S'' j)]
    (t' : ∀ j : ℕ, S' j →ₗ[R] S'' j) (t : ∀ j : ℕ, S j →ₗ[R] S' j) (j : ℕ) :
    map (fun i ↦ t' i ∘ₗ t i) j = map t' j ∘ₗ map t j :=
  ext fun _ ↦ by simp

/-- Precomposing `lift b x j` with `map t j` replaces each bilinear step `b i` by `b i ∘ₗ t i`. -/
theorem lift_comp_map (b : ∀ j : ℕ, S' j →ₗ[R] M j →ₗ[R] M (j + 1))
    (t : ∀ j : ℕ, S j →ₗ[R] S' j) (x : M 0) (j : ℕ) :
    lift b x j ∘ₗ map t j = lift (fun i ↦ b i ∘ₗ t i) x j :=
  ext fun _ ↦ by simp

/-- Multilinearity: the pure tensor of finite sums `∑ a, g i a` (`i : Fin n`), extended by `0`
beyond `n`, is the sum over tuples `y` of the pure tensors of the terms `g i (y i)`. -/
theorem tprod_sum {n : ℕ} {Y : Fin n → Type*} [∀ i, Fintype (Y i)]
    (g : ∀ i : Fin n, Y i → S i)
    (F : (∀ i : Fin n, Y i) → ∀ j : ℕ, S j)
    (hF : ∀ (y : ∀ i : Fin n, Y i) (i : Fin n), F y i = g i (y i)) :
    tprod R (fun j : ℕ ↦ if h : j < n then ∑ a : Y ⟨j, h⟩, g ⟨j, h⟩ a else 0) n =
      ∑ y : (∀ i : Fin n, Y i), tprod R (F y) n := by
  induction n with
  | zero => rw [Fintype.sum_unique, tprod_zero, tprod_zero]
  | succ n ih =>
    let e : Y (Fin.last n) × (∀ i : Fin n, Y i.castSucc) ≃ ∀ i : Fin (n + 1), Y i :=
      Fin.snocEquiv Y
    have h_last (a : Y (Fin.last n)) (z : ∀ i : Fin n, Y i.castSucc) :
        F (e (a, z)) n = g (Fin.last n) a := by
      simpa [e, Fin.snocEquiv_apply, Fin.snoc_last] using hF (e (a, z)) (Fin.last n)
    have h_init (a : Y (Fin.last n)) :
        tprod R (fun j : ℕ ↦ if h : j < n + 1 then ∑ a' : Y ⟨j, h⟩, g ⟨j, h⟩ a' else 0) n =
          ∑ z : (∀ i : Fin n, Y i.castSucc), tprod R (F (e (a, z))) n := by
      have hcongr :
          tprod R (fun j : ℕ ↦ if h : j < n + 1 then ∑ a' : Y ⟨j, h⟩, g ⟨j, h⟩ a' else 0) n =
            tprod R (fun j : ℕ ↦
              if h : j < n then
                ∑ a' : Y (⟨j, h⟩ : Fin n).castSucc, g (⟨j, h⟩ : Fin n).castSucc a'
              else 0) n :=
        tprod_congr fun j hj ↦ by
          rw [dite_eq_left (hj.trans n.lt_succ_self), dite_eq_left hj]
          simp only [Fin.castSucc_mk]
      rw [hcongr]
      exact ih (fun i ↦ g i.castSucc) (fun z ↦ F (e (a, z))) fun z i ↦ by
        simpa [e, Fin.snocEquiv_apply, Fin.snoc_castSucc] using hF (e (a, z)) i.castSucc
    rw [← e.sum_comp, Fintype.sum_prod_type, tprod_succ, dite_eq_left n.lt_succ_self, sum_tmul,
      map_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [h_init a, tmul_sum, map_sum]
    exact sum_congr rfl fun z _ ↦ by
      rw [tprod_succ, h_last]
      congr 2

/-- The double step with datum `s ⊗ₜ s'` is `b (2 * i) s` followed by `b (2 * i + 1) s'`. -/
@[simp]
theorem liftInPairs_tmul (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (i : ℕ)
    (s : S (2 * i)) (s' : S (2 * i + 1)) (y : M (2 * i)) :
    liftInPairs b i (s ⊗ₜ[R] s') y = b (2 * i + 1) s' (b (2 * i) s y) := by
  simp [liftInPairs]

/-- Composing the double steps `liftInPairs b i (f (2 * i) ⊗ₜ f (2 * i + 1))` for `i < p` gives
the same value at `x` as composing the single steps `b j (f j)` for `j < 2 * p`. -/
theorem compUpTo_liftInPairs_tmul (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1))
    (f : ∀ j : ℕ, S j) (p : ℕ) (x : M 0) :
    TauCeti.LinearMap.compUpTo (M := fun i ↦ M (2 * i))
        (fun i ↦ liftInPairs b i (f (2 * i) ⊗ₜ[R] f (2 * i + 1))) p x =
      TauCeti.LinearMap.compUpTo (fun j ↦ b j (f j)) (2 * p) x := by
  induction p with
  | zero =>
    -- `2 * 0` is definitionally `0`.
    rw [TauCeti.LinearMap.compUpTo_zero_apply]
    exact (TauCeti.LinearMap.compUpTo_zero_apply (fun j ↦ b j (f j)) x).symm
  | succ p ih =>
    rw [TauCeti.LinearMap.compUpTo_succ_apply, ih, liftInPairs_tmul,
      TauCeti.LinearMap.compUpTo_two_mul_succ]

/-- For data `τ i : S (2 * i) ⊗[R] S (2 * i + 1)` of `p` double steps, the tensor
`τ (p - 1) ⊗ ⋯ ⊗ τ 0` regrouped into `2 * p` single factors in `TensorChain R S (2 * p)`. -/
def ofPairs (R : Type u) [CommSemiring R] {S : ℕ → Type u}
    [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
    (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) : TensorChain R S (2 * p) :=
  TauCeti.LinearMap.compUpTo (M := fun i ↦ TensorChain R S (2 * i))
    (fun i ↦ liftInPairs (M := TensorChain R S)
      (fun j ↦ (TensorProduct.mk R (S j) (TensorChain R S j)).compr₂
        (succEquiv R S j).symm.toLinearMap) i (τ i)) p ((zeroEquiv R S).symm 1)

/-- Regrouping `0` pairs gives `(zeroEquiv R S).symm 1`. -/
@[simp]
theorem ofPairs_zero (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) :
    ofPairs R τ 0 = (zeroEquiv R S).symm 1 := by
  rw [ofPairs, TauCeti.LinearMap.compUpTo_zero_apply]

/-- Regrouping `p + 1` pairs applies the `p`-th double insertion to `ofPairs R τ p`. -/
@[simp]
theorem ofPairs_succ (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) :
    ofPairs R τ (p + 1) =
      liftInPairs (M := TensorChain R S)
        (fun j ↦ (TensorProduct.mk R (S j) (TensorChain R S j)).compr₂
          (succEquiv R S j).symm.toLinearMap) p (τ p) (ofPairs R τ p) := by
  rw [ofPairs, TauCeti.LinearMap.compUpTo_succ_apply, ← ofPairs]

/-- The chain of `2 * p` steps with the regrouped tensor `ofPairs R τ p` as data is the composite
of the `p` double steps with data `τ i`. -/
theorem lift_ofPairs (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1))
    (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) (x : M 0) :
    lift b x (2 * p) (ofPairs R τ p) =
      TauCeti.LinearMap.compUpTo (M := fun i ↦ M (2 * i))
        (fun i ↦ liftInPairs b i (τ i)) p x := by
  induction p with
  | zero =>
    -- `2 * 0` is definitionally `0`.
    rw [ofPairs_zero, TauCeti.LinearMap.compUpTo_zero_apply]
    exact (lift_zero_apply b x ((zeroEquiv R S).symm 1)).trans (by simp)
  | succ p ih =>
    have h_step (s : S (2 * p) ⊗[R] S (2 * p + 1)) (r : TensorChain R S (2 * p)) :
        lift b x (2 * (p + 1))
            (liftInPairs (M := TensorChain R S)
              (fun j ↦ (TensorProduct.mk R (S j) (TensorChain R S j)).compr₂
                (succEquiv R S j).symm.toLinearMap) p s r) =
          liftInPairs b p s (lift b x (2 * p) r) := by
      induction s with
      | tmul s s' =>
        -- `2 * (p + 1)` is definitionally `(2 * p + 1) + 1`.
        rw [liftInPairs_tmul, liftInPairs_tmul, LinearMap.compr₂_apply, LinearMap.compr₂_apply,
          TensorProduct.mk_apply, TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.coe_toLinearMap]
        exact (lift_succ_tmul b x (2 * p + 1) s' ((succEquiv R S (2 * p)).symm (s ⊗ₜ[R] r))).trans
          (congrArg (b (2 * p + 1) s') (lift_succ_tmul b x (2 * p) s r))
      | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
    rw [ofPairs_succ, TauCeti.LinearMap.compUpTo_succ_apply, ← ih]
    exact h_step (τ p) (ofPairs R τ p)

/-- Acting by `t j` on each factor of `ofPairs R τ p` is acting by `t (2 * i) ⊗ t (2 * i + 1)`
on each `τ i`. -/
theorem map_ofPairs (t : ∀ j : ℕ, S j →ₗ[R] S' j)
    (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) :
    map t (2 * p) (ofPairs R τ p) =
      ofPairs R (fun i ↦ TensorProduct.map (t (2 * i)) (t (2 * i + 1)) (τ i)) p := by
  induction p with
  | zero =>
    -- `2 * 0` is definitionally `0`.
    rw [ofPairs_zero, ofPairs_zero]
    exact (map_zero_apply t ((zeroEquiv R S).symm 1)).trans (by simp)
  | succ p ih =>
    rw [ofPairs_succ, ofPairs_succ, ← ih]
    induction τ p with
    | tmul s s' =>
      -- `2 * (p + 1)` is definitionally `(2 * p + 1) + 1`.
      rw [liftInPairs_tmul, TensorProduct.map_tmul, liftInPairs_tmul,
        LinearMap.compr₂_apply, LinearMap.compr₂_apply,
        LinearMap.compr₂_apply, LinearMap.compr₂_apply,
        TensorProduct.mk_apply, TensorProduct.mk_apply,
        TensorProduct.mk_apply, TensorProduct.mk_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap]
      exact (map_succ_tmul t (2 * p + 1) s'
          ((succEquiv R S (2 * p)).symm (s ⊗ₜ[R] ofPairs R τ p))).trans
        (congrArg (fun z ↦ (succEquiv R S' (2 * p + 1)).symm (t (2 * p + 1) s' ⊗ₜ[R] z))
          (map_succ_tmul t (2 * p) s (ofPairs R τ p)))
    | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']

end CommSemiring

section AddCommGroup

variable {R : Type u} [CommSemiring R]
  {S : ℕ → Type u} [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {M : ℕ → Type v} [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]

/-- `lift` preserves subtraction in the starting vector `x`. -/
theorem lift_sub (b : ∀ k : ℕ, S k →ₗ[R] M k →ₗ[R] M (k + 1)) (j : ℕ)
    (x y : M 0) (z : TensorChain R S j) :
    lift b (x - y) j z = lift b x j z - lift b y j z := by
  rw [← liftₗ_apply, map_sub, LinearMap.sub_apply, liftₗ_apply, liftₗ_apply]

end AddCommGroup

end TensorChain

end TauCeti
