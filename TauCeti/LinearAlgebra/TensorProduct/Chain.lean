/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TauCeti.LinearAlgebra.LinearMap.Comp
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Linear lifts and pair regrouping on finite tensor chains

Given a family of `R`-modules `S : ℕ → Type*` over a commutative semiring `R`, the `j`-fold tensor
chain is Mathlib's `⨂[R] i : Fin j, S i` (`PiTensorProduct R fun i : Fin j ↦ S i`), with pure
tensors `PiTensorProduct.tprod R`, extensionality `PiTensorProduct.ext`, functoriality
`PiTensorProduct.map`, and multilinearity `MultilinearMap.map_sum` / `MultilinearMap.map_smul_univ`.

A chain of bilinear steps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)` gives a multilinear map
`TauCeti.TensorChain.compUpToMultilinear b j : (∀ i : Fin j, S i) →ₘₗ[R] M 0 →ₗ[R] M j`, which
descends via `PiTensorProduct.lift` to
`TauCeti.TensorChain.liftₗ b j : M 0 →ₗ[R] (⨂[R] i : Fin j, S i) →ₗ[R] M j` (unbundled as
`TauCeti.TensorChain.lift b x j`). Double steps
`S (2 * i) ⊗[R] S (2 * i + 1) →ₗ[R] M (2 * i) →ₗ[R] M (2 * (i + 1))`
(`TauCeti.TensorChain.liftInPairs`) regroup into `TauCeti.TensorChain.ofPairs` using the
one-step insertion map `TauCeti.TensorChain.cons`.

## Main definitions and results

* `TauCeti.TensorChain.compUpToMultilinear`: the multilinear map sending `f : ∀ i : Fin j, S i` to
  the composite `b (j - 1) (f (j - 1)) ∘ₗ ⋯ ∘ₗ b 0 (f 0)`.
* `TauCeti.TensorChain.liftₗ`, `TauCeti.TensorChain.lift`: the linear extension of
  `compUpToMultilinear` to `⨂[R] i : Fin j, S i` (linear in the starting vector `x : M 0`), with
  `lift_tprod`, `lift_tprod_nat`, `lift_zero_start`, `lift_add`, `lift_smul`, `lift_sub`, and
  `lift_comp_map`.
* `TauCeti.TensorChain.cons`: appending a factor `s : S j` to `⨂[R] i : Fin j, S i` to obtain
  `⨂[R] i : Fin (j + 1), S i`, with `cons_tprod`, `lift_cons`, and `map_cons`.
* `TauCeti.TensorChain.liftInPairs`, `TauCeti.TensorChain.ofPairs`,
  `TauCeti.TensorChain.ofPairs_tmul`, `TauCeti.TensorChain.lift_liftInPairs_cons`,
  `TauCeti.TensorChain.lift_ofPairs`, `TauCeti.TensorChain.compUpTo_liftInPairs_tmul`,
  `TauCeti.TensorChain.map_ofPairs`: regrouping double steps into pairs of adjacent factors.

## Provenance

Adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), `grh/src/Lib/General/LinearAlgebra/TensorChains.lean` (`New.TensorChain` and its
API), rebuilt on Mathlib's `PiTensorProduct` (`⨂[R] i : Fin j, S i`) and generalized from
`ℂ`-vector spaces and `ModuleCat ℂ` to modules over an arbitrary commutative semiring `R` in any
universes.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti.TensorChain

section CommSemiring

variable {R : Type*} [CommSemiring R]
  {S : ℕ → Type*} [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {S' : ℕ → Type*} [∀ j, AddCommMonoid (S' j)] [∀ j, Module R (S' j)]
  {M : ℕ → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]

/-! ### Multilinear composite and universal lift -/

/-- For bilinear steps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)`, the multilinear map sending
`f : ∀ i : Fin j, S i` to the composite `b (j - 1) (f (j - 1)) ∘ₗ ⋯ ∘ₗ b 0 (f 0)`. -/
def compUpToMultilinear (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) :
    ∀ j : ℕ, (Π i : Fin j, S i) →ₘₗ[R] (M 0 →ₗ[R] M j)
  | 0 =>
    { toFun _ := LinearMap.id
      map_update_add' _ i := Fin.elim0 i
      map_update_smul' _ i := Fin.elim0 i }
  | j + 1 =>
    { toFun f := b j (f (Fin.last j)) ∘ₗ compUpToMultilinear b j (fun k : Fin j ↦ f k.castSucc)
      map_update_add' f i x y := by
        induction i using Fin.lastCases with
        | last =>
          have hcast (z : S (Fin.last j)) :
              (fun k : Fin j ↦ Function.update f (Fin.last j) z k.castSucc) =
                fun k : Fin j ↦ f k.castSucc :=
            funext fun k ↦ Function.update_of_ne k.castSucc_lt_last.ne _ _
          simp only [Function.update_self, hcast, map_add, LinearMap.add_comp]
        | cast k =>
          have hupd (z : S k.castSucc) :
              (fun l : Fin j ↦ Function.update f k.castSucc z l.castSucc) =
                Function.update (fun l : Fin j ↦ f l.castSucc) k z := by
            ext l
            by_cases hlk : l = k
            · subst hlk; simp
            · simp [Function.update_of_ne hlk,
                Function.update_of_ne (Fin.castSucc_injective j |>.ne hlk)]
          simp only [Function.update_of_ne k.castSucc_lt_last.ne.symm, hupd,
            MultilinearMap.map_update_add, LinearMap.comp_add]
      map_update_smul' f i c x := by
        induction i using Fin.lastCases with
        | last =>
          have hcast (z : S (Fin.last j)) :
              (fun k : Fin j ↦ Function.update f (Fin.last j) z k.castSucc) =
                fun k : Fin j ↦ f k.castSucc :=
            funext fun k ↦ Function.update_of_ne k.castSucc_lt_last.ne _ _
          simp only [Function.update_self, hcast, map_smul, LinearMap.smul_comp, RingHom.id_apply]
        | cast k =>
          have hupd (z : S k.castSucc) :
              (fun l : Fin j ↦ Function.update f k.castSucc z l.castSucc) =
                Function.update (fun l : Fin j ↦ f l.castSucc) k z := by
            ext l
            by_cases hlk : l = k
            · subst hlk; simp
            · simp [Function.update_of_ne hlk,
                Function.update_of_ne (Fin.castSucc_injective j |>.ne hlk)]
          simp only [Function.update_of_ne k.castSucc_lt_last.ne.symm, hupd,
            MultilinearMap.map_update_smul, LinearMap.comp_smul, RingHom.id_apply] }

/-- At length `0`, `compUpToMultilinear` evaluates to `LinearMap.id`. -/
@[simp]
theorem compUpToMultilinear_zero (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1))
    (f : ∀ i : Fin 0, S i) :
    compUpToMultilinear b 0 f = LinearMap.id := by
  rw [compUpToMultilinear]; rfl

/-- At length `j + 1`, `compUpToMultilinear` composes `b j (f (Fin.last j))` with the `j`-step
composite on `f ∘ Fin.castSucc`. -/
@[simp]
theorem compUpToMultilinear_succ (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (j : ℕ)
    (f : ∀ i : Fin (j + 1), S i) :
    compUpToMultilinear b (j + 1) f =
      b j (f (Fin.last j)) ∘ₗ compUpToMultilinear b j (fun k : Fin j ↦ f k.castSucc) := by
  rw [compUpToMultilinear]; rfl

/-- On the restriction of a sequence `f : ∀ i : ℕ, S i` to `Fin j`, `compUpToMultilinear` agrees
with `TauCeti.LinearMap.compUpTo`. -/
@[simp]
theorem compUpToMultilinear_nat (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (f : ∀ i : ℕ, S i)
    (j : ℕ) :
    compUpToMultilinear b j (fun i : Fin j ↦ f i) =
      TauCeti.LinearMap.compUpTo (fun i ↦ b i (f i)) j := by
  induction j with
  | zero => rw [compUpToMultilinear_zero, TauCeti.LinearMap.compUpTo_zero]
  | succ j ih =>
    rw [compUpToMultilinear_succ, TauCeti.LinearMap.compUpTo_succ, ← ih]
    rfl

/-- Precomposing `compUpToMultilinear` with a family of linear maps `t i : S i →ₗ[R] S' i`. -/
theorem compUpToMultilinear_comp (b : ∀ j : ℕ, S' j →ₗ[R] M j →ₗ[R] M (j + 1))
    (t : ∀ j : ℕ, S j →ₗ[R] S' j) (j : ℕ) (f : ∀ i : Fin j, S i) :
    compUpToMultilinear b j (fun i : Fin j ↦ t i (f i)) =
      compUpToMultilinear (fun i ↦ b i ∘ₗ t i) j f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [compUpToMultilinear_succ, Fin.val_castSucc, ih]
    rfl

/-- For bilinear steps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)`, the linear map
`M 0 →ₗ[R] (⨂[R] i : Fin j, S i) →ₗ[R] M j` sending a starting vector `x : M 0` and pure tensor
`⨂ₜ[R] i, f i` to `compUpToMultilinear b j f x`. -/
def liftₗ (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (j : ℕ) :
    M 0 →ₗ[R] (⨂[R] i : Fin j, S i) →ₗ[R] M j :=
  (PiTensorProduct.lift (compUpToMultilinear b j)).flip

/-- For bilinear steps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)` and `x : M 0`, the linear map from
`⨂[R] i : Fin j, S i` to `M j` extending `f ↦ compUpToMultilinear b j f x`. -/
def lift (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (j : ℕ) :
    (⨂[R] i : Fin j, S i) →ₗ[R] M j :=
  liftₗ b j x

/-- Applying the bundled `liftₗ b j` to `x : M 0` gives `lift b x j`. -/
@[simp]
theorem liftₗ_apply (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (j : ℕ) (x : M 0) :
    liftₗ b j x = lift b x j := by
  rw [lift]

/-- On a pure tensor `PiTensorProduct.tprod R f`, `lift b x j` evaluates `compUpToMultilinear`. -/
@[simp]
theorem lift_tprod (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (j : ℕ)
    (f : ∀ i : Fin j, S i) :
    lift b x j (PiTensorProduct.tprod R f) = compUpToMultilinear b j f x := by
  simp only [lift, liftₗ, LinearMap.flip_apply, PiTensorProduct.lift.tprod]

/-- On the pure tensor of a sequence `f : ∀ i : ℕ, S i`, `lift b x j` evaluates
`TauCeti.LinearMap.compUpTo (fun i ↦ b i (f i)) j x`. -/
theorem lift_tprod_nat (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (f : ∀ i : ℕ, S i) (x : M 0)
    (j : ℕ) :
    lift b x j (PiTensorProduct.tprod R (fun i : Fin j ↦ f i)) =
      TauCeti.LinearMap.compUpTo (fun i ↦ b i (f i)) j x := by
  rw [lift_tprod, compUpToMultilinear_nat]

/-- On the empty tensor product `⨂[R] i : Fin 0, S i`, `lift b x 0` scales `x` by
`PiTensorProduct.isEmptyEquiv (Fin 0) z`. -/
@[simp]
theorem lift_zero_apply (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0)
    (z : ⨂[R] i : Fin 0, S i) :
    lift b x 0 z = PiTensorProduct.isEmptyEquiv (Fin 0) z • x := by
  have h : lift b x 0 =
      (LinearMap.toSpanSingleton R (M 0) x).comp
        (PiTensorProduct.isEmptyEquiv (Fin 0) : (⨂[R] i : Fin 0, S i) ≃ₗ[R] R).toLinearMap := by
    apply PiTensorProduct.ext
    ext f
    simp
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.toSpanSingleton_apply] using LinearMap.congr_fun h z

/-- `lift` vanishes when the starting vector is `0`. -/
@[simp]
theorem lift_zero_start (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (j : ℕ)
    (z : ⨂[R] i : Fin j, S i) :
    lift b (0 : M 0) j z = 0 := by
  rw [← liftₗ_apply, map_zero, LinearMap.zero_apply]

/-- `lift` is additive in the starting vector `x`. -/
@[simp]
theorem lift_add (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x y : M 0) (j : ℕ)
    (z : ⨂[R] i : Fin j, S i) :
    lift b (x + y) j z = lift b x j z + lift b y j z := by
  rw [← liftₗ_apply, map_add, LinearMap.add_apply, liftₗ_apply, liftₗ_apply]

/-- `lift` is `R`-homogeneous in the starting vector `x`. -/
@[simp]
theorem lift_smul (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (c : R) (x : M 0) (j : ℕ)
    (z : ⨂[R] i : Fin j, S i) :
    lift b (c • x) j z = c • lift b x j z := by
  rw [← liftₗ_apply, map_smul, LinearMap.smul_apply, liftₗ_apply]

/-- Precomposing `lift b x j` with `PiTensorProduct.map (fun i : Fin j ↦ t i)` replaces each
bilinear step `b i` by `b i ∘ₗ t i`. -/
theorem lift_comp_map (b : ∀ j : ℕ, S' j →ₗ[R] M j →ₗ[R] M (j + 1))
    (t : ∀ j : ℕ, S j →ₗ[R] S' j) (x : M 0) (j : ℕ) :
    lift b x j ∘ₗ PiTensorProduct.map (fun i : Fin j ↦ t i) =
      lift (fun i ↦ b i ∘ₗ t i) x j := by
  apply PiTensorProduct.ext
  ext f
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod,
    lift_tprod, compUpToMultilinear_comp]

/-! ### Appending a factor and regrouping in pairs -/

/-- Multilinear map sending `f : ∀ i : Fin j, S i` and `s : S j` to
`PiTensorProduct.tprod R (Fin.snoc f s)`. -/
private def snocMultilinear (R : Type*) [CommSemiring R] {S : ℕ → Type*}
    [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)] (j : ℕ) :
    (Π i : Fin j, S i) →ₘₗ[R] (S j →ₗ[R] ⨂[R] i : Fin (j + 1), S i) where
  toFun f :=
    { toFun s := PiTensorProduct.tprod R (Fin.snoc (α := fun i : Fin (j + 1) ↦ S i) f s)
      map_add' s₁ s₂ := by
        have h : Fin.snoc (α := fun i : Fin (j + 1) ↦ S i) f (s₁ + s₂) =
            Function.update (Fin.snoc (α := fun i : Fin (j + 1) ↦ S i) f s₁) (Fin.last j)
              (s₁ + s₂) := by
          ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
        rw [h, MultilinearMap.map_update_add]
        congr 1 <;> apply congrArg (PiTensorProduct.tprod R) <;> ext i <;>
          refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
      map_smul' c s := by
        have h : Fin.snoc (α := fun i : Fin (j + 1) ↦ S i) f (c • s) =
            Function.update (Fin.snoc (α := fun i : Fin (j + 1) ↦ S i) f s) (Fin.last j)
              (c • s) := by
          ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
        rw [h, MultilinearMap.map_update_smul, RingHom.id_apply]
        congr 1; apply congrArg (PiTensorProduct.tprod R); ext i
        refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp }
  map_update_add' f k x y := by
    ext s
    have hupd (z : S k) : Fin.snoc (α := fun i : Fin (j + 1) ↦ S i) (Function.update f k z) s =
        Function.update (Fin.snoc (α := fun i : Fin (j + 1) ↦ S i) f s) k.castSucc z := by
      ext i; refine Fin.lastCases ?_ (fun l ↦ ?_) i
      · simp [Function.update_of_ne k.castSucc_lt_last.ne.symm]
      · by_cases hlk : l = k
        · subst hlk; simp
        · simp [Function.update_of_ne hlk,
            Function.update_of_ne (Fin.castSucc_injective j |>.ne hlk)]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hupd,
      MultilinearMap.map_update_add]
  map_update_smul' f k c x := by
    ext s
    have hupd (z : S k) : Fin.snoc (α := fun i : Fin (j + 1) ↦ S i) (Function.update f k z) s =
        Function.update (Fin.snoc (α := fun i : Fin (j + 1) ↦ S i) f s) k.castSucc z := by
      ext i; refine Fin.lastCases ?_ (fun l ↦ ?_) i
      · simp [Function.update_of_ne k.castSucc_lt_last.ne.symm]
      · by_cases hlk : l = k
        · subst hlk; simp
        · simp [Function.update_of_ne hlk,
            Function.update_of_ne (Fin.castSucc_injective j |>.ne hlk)]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, hupd,
      MultilinearMap.map_update_smul]

/-- Appending a factor `s : S j` to a tensor in `⨂[R] i : Fin j, S i` to obtain a tensor in
`⨂[R] i : Fin (j + 1), S i`. -/
def cons (R : Type*) [CommSemiring R] {S : ℕ → Type*}
    [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)] (j : ℕ) :
    S j →ₗ[R] (⨂[R] i : Fin j, S i) →ₗ[R] ⨂[R] i : Fin (j + 1), S i :=
  (PiTensorProduct.lift (snocMultilinear R (S := S) j)).flip

/-- Appending `s` to a pure tensor `PiTensorProduct.tprod R f` gives
`PiTensorProduct.tprod R (Fin.snoc f s)`. -/
@[simp]
theorem cons_tprod (j : ℕ) (s : S j) (f : ∀ i : Fin j, S i) :
    cons R j s (PiTensorProduct.tprod R f) =
      PiTensorProduct.tprod R (Fin.snoc (α := fun i : Fin (j + 1) ↦ S i) f s) := by
  simp [cons, snocMultilinear]

/-- Evaluating `lift b x (j + 1)` on `cons R j s z` applies `b j s` to `lift b x j z`. -/
@[simp]
theorem lift_cons (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (j : ℕ) (s : S j)
    (z : ⨂[R] i : Fin j, S i) :
    lift b x (j + 1) (cons R j s z) = b j s (lift b x j z) := by
  have h : lift b x (j + 1) ∘ₗ cons R j s = b j s ∘ₗ lift b x j := by
    apply PiTensorProduct.ext
    ext f
    simp
  exact LinearMap.congr_fun h z

/-- `PiTensorProduct.map` commutes with `cons`. -/
@[simp]
theorem map_cons (t : ∀ j : ℕ, S j →ₗ[R] S' j) (j : ℕ) (s : S j) (z : ⨂[R] i : Fin j, S i) :
    PiTensorProduct.map (fun i : Fin (j + 1) ↦ t i) (cons R j s z) =
      cons R j (t j s) (PiTensorProduct.map (fun i : Fin j ↦ t i) z) := by
  have h : PiTensorProduct.map (fun i : Fin (j + 1) ↦ t i) ∘ₗ cons R j s =
      cons R j (t j s) ∘ₗ PiTensorProduct.map (fun i : Fin j ↦ t i) := by
    apply PiTensorProduct.ext
    ext f
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, cons_tprod,
      PiTensorProduct.map_tprod]
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
  exact LinearMap.congr_fun h z

/-- Two steps at once: the linear map from `S (2 * i) ⊗[R] S (2 * i + 1)` to
`M (2 * i) →ₗ[R] M (2 * (i + 1))` sending `s ⊗ₜ s'` to `b (2 * i + 1) s' ∘ₗ b (2 * i) s`. -/
def liftInPairs (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (i : ℕ) :
    S (2 * i) ⊗[R] S (2 * i + 1) →ₗ[R] M (2 * i) →ₗ[R] M (2 * (i + 1)) :=
  -- `2 * (i + 1)` is definitionally `(2 * i + 1) + 1`.
  TensorProduct.lift
    ((LinearMap.llcomp R (M (2 * i)) (M (2 * i + 1)) (M (2 * i + 1 + 1))).compl₁₂
      (b (2 * i + 1)) (b (2 * i))).flip

/-- The double step with datum `s ⊗ₜ s'` is `b (2 * i) s` followed by `b (2 * i + 1) s'`. -/
@[simp]
theorem liftInPairs_tmul (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (i : ℕ)
    (s : S (2 * i)) (s' : S (2 * i + 1)) (y : M (2 * i)) :
    liftInPairs b i (s ⊗ₜ[R] s') y = b (2 * i + 1) s' (b (2 * i) s y) := by
  simp [liftInPairs]

/-- For data `τ i : S (2 * i) ⊗[R] S (2 * i + 1)` of `p` double steps, the tensor
`τ (p - 1) ⊗ ⋯ ⊗ τ 0` regrouped into `⨂[R] k : Fin (2 * p), S k`. -/
def ofPairs (R : Type*) [CommSemiring R] {S : ℕ → Type*}
    [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
    (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) :
    ⨂[R] k : Fin (2 * p), S k :=
  TauCeti.LinearMap.compUpTo (M := fun i ↦ ⨂[R] k : Fin (2 * i), S k)
    (fun i ↦ liftInPairs (M := fun j ↦ ⨂[R] k : Fin j, S k) (cons R) i (τ i)) p
    ((PiTensorProduct.isEmptyEquiv (Fin 0)).symm 1)

/-- Regrouping `0` pairs gives `(PiTensorProduct.isEmptyEquiv (Fin 0)).symm 1`. -/
@[simp]
theorem ofPairs_zero (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) :
    ofPairs R τ 0 = (PiTensorProduct.isEmptyEquiv (Fin 0)).symm 1 := by
  rw [ofPairs, TauCeti.LinearMap.compUpTo_zero_apply]

/-- Regrouping `p + 1` pairs applies the `p`-th double insertion to `ofPairs R τ p`. -/
@[simp]
theorem ofPairs_succ (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) :
    ofPairs R τ (p + 1) =
      liftInPairs (M := fun j ↦ ⨂[R] k : Fin j, S k) (cons R) p (τ p) (ofPairs R τ p) := by
  rw [ofPairs, TauCeti.LinearMap.compUpTo_succ_apply, ← ofPairs]

/-- Regrouping pure pairs `f (2 * i) ⊗ₜ f (2 * i + 1)` recovers
`PiTensorProduct.tprod R (fun k : Fin (2 * p) ↦ f k)`. -/
@[simp]
theorem ofPairs_tmul (f : ∀ j : ℕ, S j) (p : ℕ) :
    ofPairs R (fun i ↦ f (2 * i) ⊗ₜ[R] f (2 * i + 1)) p =
      PiTensorProduct.tprod R (fun k : Fin (2 * p) ↦ f k) := by
  induction p with
  | zero =>
    -- `2 * 0` is definitionally `0`.
    rw [ofPairs_zero]
    apply (PiTensorProduct.isEmptyEquiv (Fin 0)).injective
    simp
  | succ p ih =>
    -- `2 * (p + 1)` is definitionally `(2 * p + 1) + 1`.
    rw [ofPairs_succ, liftInPairs_tmul, ih, cons_tprod, cons_tprod]
    congr 1
    ext k
    refine Fin.lastCases ?_ (fun l ↦ Fin.lastCases ?_ (fun m ↦ ?_) l) k <;> simp

/-- Applying `lift b x` to a double insertion `liftInPairs (cons R) p τ r` equals applying the
double step `liftInPairs b p τ` to `lift b x (2 * p) r`. -/
@[simp]
theorem lift_liftInPairs_cons (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (p : ℕ)
    (τ : S (2 * p) ⊗[R] S (2 * p + 1)) (r : ⨂[R] k : Fin (2 * p), S k) :
    lift b x (2 * (p + 1))
        (liftInPairs (M := fun j ↦ ⨂[R] k : Fin j, S k) (cons R) p τ r) =
      liftInPairs b p τ (lift b x (2 * p) r) := by
  induction τ with
  | tmul s s' =>
    -- `2 * (p + 1)` is definitionally `(2 * p + 1) + 1`.
    rw [liftInPairs_tmul, liftInPairs_tmul]
    exact (lift_cons b x (2 * p + 1) s' (cons R (2 * p) s r)).trans
      (congrArg (b (2 * p + 1) s') (lift_cons b x (2 * p) s r))
  | add τ₁ τ₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

/-- The chain of `2 * p` steps with the regrouped tensor `ofPairs R τ p` as data is the composite
of the `p` double steps with data `τ i`. -/
@[simp]
theorem lift_ofPairs (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1))
    (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) (x : M 0) :
    lift b x (2 * p) (ofPairs R τ p) =
      TauCeti.LinearMap.compUpTo (M := fun i ↦ M (2 * i))
        (fun i ↦ liftInPairs b i (τ i)) p x := by
  induction p with
  | zero =>
    -- `2 * 0` is definitionally `0`.
    rw [ofPairs_zero, TauCeti.LinearMap.compUpTo_zero_apply]
    exact (lift_zero_apply b x ((PiTensorProduct.isEmptyEquiv (Fin 0)).symm 1)).trans (by simp)
  | succ p ih =>
    rw [ofPairs_succ, TauCeti.LinearMap.compUpTo_succ_apply, ← ih, lift_liftInPairs_cons]

/-- Composing the double steps `liftInPairs b i (f (2 * i) ⊗ₜ f (2 * i + 1))` for `i < p` gives
the same value at `x` as composing the single steps `b j (f j)` for `j < 2 * p`. -/
theorem compUpTo_liftInPairs_tmul (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1))
    (f : ∀ j : ℕ, S j) (p : ℕ) (x : M 0) :
    TauCeti.LinearMap.compUpTo (M := fun i ↦ M (2 * i))
        (fun i ↦ liftInPairs b i (f (2 * i) ⊗ₜ[R] f (2 * i + 1))) p x =
      TauCeti.LinearMap.compUpTo (fun j ↦ b j (f j)) (2 * p) x := by
  simpa only [ofPairs_tmul, lift_tprod_nat] using
    (lift_ofPairs b (fun i ↦ f (2 * i) ⊗ₜ[R] f (2 * i + 1)) p x).symm

/-- Acting by `t j` on each factor of `ofPairs R τ p` is acting by `t (2 * i) ⊗ t (2 * i + 1)`
on each `τ i`. -/
@[simp]
theorem map_ofPairs (t : ∀ j : ℕ, S j →ₗ[R] S' j)
    (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) :
    PiTensorProduct.map (fun k : Fin (2 * p) ↦ t k) (ofPairs R τ p) =
      ofPairs R (fun i ↦ TensorProduct.map (t (2 * i)) (t (2 * i + 1)) (τ i)) p := by
  have hmap (j : ℕ) : PiTensorProduct.map (fun k : Fin j ↦ t k) =
      lift (M := fun k ↦ ⨂[R] i : Fin k, S' i) (fun i ↦ cons R i ∘ₗ t i)
        ((PiTensorProduct.isEmptyEquiv (Fin 0)).symm 1) j := by
    induction j with
    | zero =>
      apply PiTensorProduct.ext; ext f
      apply (PiTensorProduct.isEmptyEquiv (Fin 0)).injective; simp
    | succ j ih =>
      apply PiTensorProduct.ext; ext f
      have hsnoc : f = Fin.snoc (α := fun i : Fin (j + 1) ↦ S i)
          (fun k : Fin j ↦ f k.castSucc) (f (Fin.last j)) := by
        ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
      simp only [LinearMap.compMultilinearMap_apply]
      rw [hsnoc, ← cons_tprod, map_cons, lift_cons, LinearMap.comp_apply, ih]
  have hpair (i : ℕ) :
      liftInPairs (M := fun j ↦ ⨂[R] k : Fin j, S' k) (fun j ↦ cons R j ∘ₗ t j) i =
        liftInPairs (M := fun j ↦ ⨂[R] k : Fin j, S' k) (cons R) i ∘ₗ
          TensorProduct.map (t (2 * i)) (t (2 * i + 1)) :=
    TensorProduct.ext' fun s s' ↦ LinearMap.ext fun y ↦ by simp
  rw [hmap, lift_ofPairs, ofPairs]
  exact congrArg (fun L ↦ TauCeti.LinearMap.compUpTo (M := fun i ↦ ⨂[R] k : Fin (2 * i), S' k) L p
    ((PiTensorProduct.isEmptyEquiv (Fin 0)).symm 1))
    (funext fun i ↦ LinearMap.congr_fun (hpair i) (τ i))

end CommSemiring

section AddCommGroup

variable {R : Type*} [CommSemiring R]
  {S : ℕ → Type*} [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {M : ℕ → Type*} [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]

/-- `lift` preserves subtraction in the starting vector `x`. -/
@[simp]
theorem lift_sub (b : ∀ k : ℕ, S k →ₗ[R] M k →ₗ[R] M (k + 1)) (j : ℕ)
    (x y : M 0) (z : ⨂[R] i : Fin j, S i) :
    lift b (x - y) j z = lift b x j z - lift b y j z := by
  rw [← liftₗ_apply, map_sub, LinearMap.sub_apply, liftₗ_apply, liftₗ_apply]

end AddCommGroup

end TauCeti.TensorChain
