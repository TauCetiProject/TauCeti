/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Iterated tensor products of module chains

Given a family of `R`-modules `S : ℕ → Type u` over a commutative semiring `R`, this file defines
the iterated tensor product `TauCeti.TensorChain R S j = S (j - 1) ⊗[R] (⋯ ⊗[R] (S 0 ⊗[R] R))`
(equal to `R` for `j = 0`), together with the composite `LinearMap.compUpTo` of an initial segment
of a chain of linear maps `M 0 →ₗ[R] M 1 →ₗ[R] ⋯`.

A chain of bilinear steps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)` and a starting vector `x : M 0`
induce a linear map `TauCeti.TensorChain.lift b x j : TensorChain R S j →ₗ[R] M j` extending the
composite of the steps `b i (f i)` from pure tensors (`TauCeti.TensorChain.lift_pure`) to
arbitrary tensors. Double steps `S (2 * i) ⊗[R] S (2 * i + 1) →ₗ[R] M (2 * i) →ₗ[R] M (2 * (i + 1))`
(`TauCeti.TensorChain.liftInPairs`) regroup into `TauCeti.TensorChain.ofPairs`.

## Main definitions and results

* `LinearMap.compUpTo`: the composite `L (j - 1) ∘ₗ ⋯ ∘ₗ L 0 : M 0 →ₗ[R] M j` of an initial
  segment of a chain of linear maps.
* `TauCeti.TensorChain`: the iterated tensor product `S (j - 1) ⊗[R] ⋯ ⊗[R] S 0 ⊗[R] R`.
* `TauCeti.TensorChain.pure`: the pure tensor `f (j - 1) ⊗ₜ ⋯ ⊗ₜ f 0 ⊗ₜ 1`, with scaling
  (`pure_smul`), congruence (`pure_congr`), and multilinearity (`pure_sum`).
* `TauCeti.TensorChain.lift`: the linear map `TensorChain R S j →ₗ[R] M j` attached to bilinear
  steps `b` and a starting vector `x : M 0`, with `lift_pure`, `lift_add`, `lift_smul`, and
  `lift_sub`.
* `TauCeti.TensorChain.map`: the functorial map `TensorChain R S j →ₗ[R] TensorChain R S' j`
  induced by a family `t j : S j →ₗ[R] S' j`, with `map_pure`.
* `TauCeti.TensorChain.liftInPairs`, `TauCeti.TensorChain.ofPairs`,
  `TauCeti.TensorChain.lift_ofPairs`, `TauCeti.TensorChain.map_ofPairs`: regrouping double steps
  into pairs of adjacent factors.

## Provenance

Adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), `grh/src/Lib/General/LinearAlgebra/TensorChains.lean` (`New.compUpTo`,
`New.TensorChain`, and its API), generalized from `ℂ`-vector spaces and `ModuleCat ℂ` to modules
over an arbitrary commutative semiring `R` in any universe, and from endomorphisms to arbitrary
families of linear maps in `TensorChain.map`.
-/

public section

open TensorProduct Finset

universe u v

/-! ### Composites of initial segments of chains of linear maps -/

namespace LinearMap

variable {R : Type*} [Semiring R] {M : ℕ → Type*}
  [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]

/-- For a chain of linear maps `L j : M j →ₗ[R] M (j + 1)`, the composite
`L (j - 1) ∘ₗ ⋯ ∘ₗ L 0 : M 0 →ₗ[R] M j`; the identity for `j = 0`. -/
def compUpTo (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1)) : ∀ j : ℕ, M 0 →ₗ[R] M j
  | 0 => LinearMap.id
  | j + 1 => L j ∘ₗ compUpTo L j

@[simp]
theorem compUpTo_zero (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1)) :
    compUpTo L 0 = LinearMap.id := by
  rw [compUpTo]

@[simp]
theorem compUpTo_succ (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1)) (j : ℕ) :
    compUpTo L (j + 1) = L j ∘ₗ compUpTo L j := by
  rw [compUpTo]

theorem compUpTo_zero_apply (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1)) (x : M 0) :
    compUpTo L 0 x = x := by
  rw [compUpTo_zero, id_apply]

theorem compUpTo_succ_apply (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1)) (j : ℕ) (x : M 0) :
    compUpTo L (j + 1) x = L j (compUpTo L j x) := by
  rw [compUpTo_succ, comp_apply]

end LinearMap

/-! ### Iterated tensor products of a chain of modules -/

namespace TauCeti

/-- Auxiliary bundled recursion constructing `TensorChain R S j` together with its `AddCommMonoid`
and `Module R` structures. -/
protected abbrev tensorChainAux (R : Type u) [CommSemiring R] (S : ℕ → Type u)
    [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)] :
    ℕ → Σ (T : Type u) (_ : AddCommMonoid T), Module R T
  | 0 => ⟨R, inferInstance, inferInstance⟩
  | j + 1 =>
    let ⟨T, _, _⟩ := TauCeti.tensorChainAux R S j
    ⟨S j ⊗[R] T, inferInstance, inferInstance⟩

/-- The iterated tensor product `S (j - 1) ⊗[R] (⋯ ⊗[R] (S 0 ⊗[R] R))`, equal to `R` for
`j = 0`. -/
abbrev TensorChain (R : Type u) [CommSemiring R] (S : ℕ → Type u)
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

/-- For a family of vectors `f i : S i`, the pure tensor `f (j - 1) ⊗ₜ ⋯ ⊗ₜ f 0 ⊗ₜ 1` in
`TensorChain R S j`; it is `1 : R` for `j = 0`. -/
def pure (R : Type u) [CommSemiring R] {S : ℕ → Type u}
    [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)] (f : ∀ j : ℕ, S j) (j : ℕ) :
    TensorChain R S j :=
  LinearMap.compUpTo (M := TensorChain R S)
    (fun i ↦ TensorProduct.mk R (S i) (TensorChain R S i) (f i)) j (1 : R)

@[simp]
theorem pure_zero (f : ∀ j : ℕ, S j) : pure R f 0 = (1 : R) := by
  rw [pure, LinearMap.compUpTo_zero_apply]

@[simp]
theorem pure_succ (f : ∀ j : ℕ, S j) (j : ℕ) : pure R f (j + 1) = f j ⊗ₜ[R] pure R f j := by
  rw [pure, LinearMap.compUpTo_succ_apply]
  rfl

/-- Two steps at once: the linear map from `S (2 * i) ⊗[R] S (2 * i + 1)` to
`M (2 * i) →ₗ[R] M (2 * (i + 1))` sending `s ⊗ₜ s'` to `b (2 * i + 1) s' ∘ₗ b (2 * i) s`. -/
def liftInPairs (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (i : ℕ) :
    S (2 * i) ⊗[R] S (2 * i + 1) →ₗ[R] M (2 * i) →ₗ[R] M (2 * (i + 1)) :=
  TensorProduct.lift
    ((LinearMap.llcomp R (M (2 * i)) (M (2 * i + 1)) (M (2 * i + 1 + 1))).compl₁₂
      (b (2 * i + 1)) (b (2 * i))).flip

/-- For bilinear steps `b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)` and `x : M 0`, the linear map from
`TensorChain R S j` to `M j` sending `f (j - 1) ⊗ₜ ⋯ ⊗ₜ f 0 ⊗ₜ 1` to
`(b (j - 1) (f (j - 1)) ∘ₗ ⋯ ∘ₗ b 0 (f 0)) x`. -/
def lift (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) :
    ∀ j : ℕ, TensorChain R S j →ₗ[R] M j
  | 0 => LinearMap.toSpanSingleton R (M 0) x
  | j + 1 => TensorProduct.lift ((b j).compl₂ (lift b x j))

theorem lift_zero_apply (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (c : R) :
    lift b x 0 c = c • x := by
  rw [lift, LinearMap.toSpanSingleton_apply]

/-- On `s ⊗ₜ z`, the lift of length `j + 1` applies the step `b j s` to the lift of `z`. -/
theorem lift_succ_tmul (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (j : ℕ)
    (s : S j) (z : TensorChain R S j) :
    lift b x (j + 1) (s ⊗ₜ[R] z) = b j s (lift b x j z) := by
  rw [lift, TensorProduct.lift.tmul, LinearMap.compl₂_apply]

/-- On the pure tensor `f (j - 1) ⊗ₜ ⋯ ⊗ₜ f 0 ⊗ₜ 1`, `lift b x j` evaluates the composite
`LinearMap.compUpTo (fun i ↦ b i (f i)) j` at `x`. -/
@[simp]
theorem lift_pure (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (f : ∀ j : ℕ, S j) (x : M 0)
    (j : ℕ) :
    lift b x j (pure R f j) = LinearMap.compUpTo (fun i ↦ b i (f i)) j x := by
  induction j with
  | zero => rw [pure_zero, lift_zero_apply, one_smul, LinearMap.compUpTo_zero_apply]
  | succ j ih => rw [pure_succ, lift_succ_tmul, ih, LinearMap.compUpTo_succ_apply]

/-- `lift` vanishes when the starting vector is `0`. -/
@[simp]
theorem lift_zero_start (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (j : ℕ)
    (z : TensorChain R S j) :
    lift b (0 : M 0) j z = 0 := by
  induction j with
  | zero => rw [lift_zero_apply, smul_zero]
  | succ j ih =>
    refine LinearMap.congr_fun (g := 0)
      (TensorProduct.ext' (M := S j) (N := TensorChain R S j) fun u r ↦ ?_) z
    rw [lift_succ_tmul, ih r, map_zero, LinearMap.zero_apply]

/-- `lift` is additive in the starting vector `x`. -/
theorem lift_add (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x y : M 0) (j : ℕ)
    (z : TensorChain R S j) :
    lift b (x + y) j z = lift b x j z + lift b y j z := by
  induction j with
  | zero => rw [lift_zero_apply, lift_zero_apply, lift_zero_apply, smul_add]
  | succ j ih =>
    refine LinearMap.congr_fun (g := lift b x (j + 1) + lift b y (j + 1))
      (TensorProduct.ext' (M := S j) (N := TensorChain R S j) fun u r ↦ ?_) z
    rw [lift_succ_tmul, LinearMap.add_apply, lift_succ_tmul, lift_succ_tmul, ih r, map_add]

/-- `lift` is `R`-homogeneous in the starting vector `x`. -/
theorem lift_smul (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (c : R) (x : M 0) (j : ℕ)
    (z : TensorChain R S j) :
    lift b (c • x) j z = c • lift b x j z := by
  induction j with
  | zero => rw [lift_zero_apply, lift_zero_apply, smul_comm]
  | succ j ih =>
    refine LinearMap.congr_fun (g := c • lift b x (j + 1))
      (TensorProduct.ext' (M := S j) (N := TensorChain R S j) fun u r ↦ ?_) z
    rw [lift_succ_tmul, LinearMap.smul_apply, lift_succ_tmul, ih r, map_smul]

/-- For linear maps `t j : S j →ₗ[R] S' j`, the induced map
`t (j - 1) ⊗ ⋯ ⊗ t 0 : TensorChain R S j →ₗ[R] TensorChain R S' j`; the identity of `R` for
`j = 0`. -/
def map (t : ∀ j : ℕ, S j →ₗ[R] S' j) : ∀ j : ℕ, TensorChain R S j →ₗ[R] TensorChain R S' j :=
  lift (M := TensorChain R S')
    (fun i ↦ TensorProduct.mk R (S' i) (TensorChain R S' i) ∘ₗ t i) (1 : R)

/-- `map t j` sends the pure tensor `pure R f j` to `pure R (fun i ↦ t i (f i)) j`. -/
@[simp]
theorem map_pure (t : ∀ j : ℕ, S j →ₗ[R] S' j) (f : ∀ j : ℕ, S j) (j : ℕ) :
    map t j (pure R f j) = pure R (fun i ↦ t i (f i)) j :=
  lift_pure (M := TensorChain R S')
    (fun i ↦ TensorProduct.mk R (S' i) (TensorChain R S' i) ∘ₗ t i) f (1 : R) j

/-- Scaling the factor `f j` by `c j` for each `j < m` scales `pure R f m` by `∏ j ∈ range m, c j`.
-/
theorem pure_smul {f g : ∀ j : ℕ, S j} (c : ℕ → R) (m : ℕ)
    (hg : ∀ j : ℕ, j < m → g j = c j • f j) :
    pure R g m = (∏ j ∈ range m, c j) • pure R f m := by
  induction m with
  | zero => rw [prod_range_zero, one_smul, pure_zero, pure_zero]
  | succ m ih =>
    rw [pure_succ, pure_succ, hg m m.lt_succ_self,
      ih fun j hj ↦ hg j (hj.trans m.lt_succ_self), prod_range_succ_comm]
    exact smul_tmul_smul (c m) (∏ j ∈ range m, c j) (f m) (pure R f m)

/-- `pure R g m` depends only on the factors of index less than `m`. -/
@[congr]
theorem pure_congr {g h : ∀ j : ℕ, S j} {m : ℕ} (hgh : ∀ j : ℕ, j < m → g j = h j) :
    pure R g m = pure R h m := by
  simpa using pure_smul (R := R) (f := h) (g := g) 1 m (by simpa using hgh)

/-- Multilinearity: the pure tensor of finite sums `∑ a, g i a` (`i : Fin n`), extended by `0`
beyond `n`, is the sum over tuples `y` of the pure tensors of the terms `g i (y i)`. -/
theorem pure_sum {n : ℕ} {Y : Fin n → Type*} [∀ i, Fintype (Y i)]
    (g : ∀ i : Fin n, Y i → S i)
    (F : (∀ i : Fin n, Y i) → ∀ j : ℕ, S j)
    (hF : ∀ (y : ∀ i : Fin n, Y i) (i : Fin n), F y i = g i (y i)) :
    pure R (fun j : ℕ ↦ if h : j < n then ∑ a : Y ⟨j, h⟩, g ⟨j, h⟩ a else 0) n =
      ∑ y : (∀ i : Fin n, Y i), pure R (F y) n := by
  induction n with
  | zero => rw [Fintype.sum_unique, pure_zero, pure_zero]
  | succ n ih =>
    let e : Y (Fin.last n) × (∀ i : Fin n, Y i.castSucc) ≃ ∀ i : Fin (n + 1), Y i :=
      Fin.snocEquiv Y
    have h_last (a : Y (Fin.last n)) (z : ∀ i : Fin n, Y i.castSucc) :
        F (e (a, z)) n = g (Fin.last n) a := by
      simpa [e, Fin.snocEquiv] using hF (e (a, z)) (Fin.last n)
    have h_init (a : Y (Fin.last n)) :
        pure R (fun j : ℕ ↦ if h : j < n + 1 then ∑ a' : Y ⟨j, h⟩, g ⟨j, h⟩ a' else 0) n =
          ∑ z : (∀ i : Fin n, Y i.castSucc), pure R (F (e (a, z))) n := by
      have hcongr :
          pure R (fun j : ℕ ↦ if h : j < n + 1 then ∑ a' : Y ⟨j, h⟩, g ⟨j, h⟩ a' else 0) n =
            pure R (fun j : ℕ ↦
              if h : j < n then
                ∑ a' : Y (⟨j, h⟩ : Fin n).castSucc, g (⟨j, h⟩ : Fin n).castSucc a'
              else 0) n :=
        pure_congr fun j hj ↦ by
          rw [dite_eq_left (hj.trans n.lt_succ_self), dite_eq_left hj]; rfl
      rw [hcongr]
      exact ih (fun i ↦ g i.castSucc) (fun z ↦ F (e (a, z))) fun z i ↦ by
        simpa [e, Fin.snocEquiv] using hF (e (a, z)) i.castSucc
    rw [← e.sum_comp, Fintype.sum_prod_type, pure_succ, dite_eq_left n.lt_succ_self, sum_tmul]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [h_init a, tmul_sum]
    exact sum_congr rfl fun z _ ↦ by rw [pure_succ, h_last]; rfl

/-- The double step with datum `s ⊗ₜ s'` is `b (2 * i) s` followed by `b (2 * i + 1) s'`. -/
@[simp]
theorem liftInPairs_tmul (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (i : ℕ)
    (s : S (2 * i)) (s' : S (2 * i + 1)) (y : M (2 * i)) :
    liftInPairs b i (s ⊗ₜ[R] s') y = b (2 * i + 1) s' (b (2 * i) s y) := by
  rw [liftInPairs, TensorProduct.lift.tmul]
  rfl

/-- Composing the double steps `liftInPairs b i (f (2 * i) ⊗ₜ f (2 * i + 1))` for `i < p` gives
the same value at `x` as composing the single steps `b j (f j)` for `j < 2 * p`. -/
theorem compUpTo_liftInPairs_tmul (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1))
    (f : ∀ j : ℕ, S j) (p : ℕ) (x : M 0) :
    LinearMap.compUpTo (M := fun i ↦ M (2 * i))
        (fun i ↦ liftInPairs b i (f (2 * i) ⊗ₜ[R] f (2 * i + 1))) p x =
      LinearMap.compUpTo (fun j ↦ b j (f j)) (2 * p) x := by
  induction p with
  | zero =>
    rw [LinearMap.compUpTo_zero_apply]
    exact (LinearMap.compUpTo_zero_apply (fun j ↦ b j (f j)) x).symm
  | succ p ih =>
    rw [LinearMap.compUpTo_succ_apply, ih, liftInPairs_tmul]
    rfl

/-- For data `τ i : S (2 * i) ⊗[R] S (2 * i + 1)` of `p` double steps, the tensor
`τ (p - 1) ⊗ ⋯ ⊗ τ 0` regrouped into `2 * p` single factors in `TensorChain R S (2 * p)`. -/
def ofPairs (R : Type u) [CommSemiring R] {S : ℕ → Type u}
    [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
    (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) : TensorChain R S (2 * p) :=
  LinearMap.compUpTo (M := fun i ↦ TensorChain R S (2 * i))
    (fun i ↦ liftInPairs (M := TensorChain R S)
      (fun j ↦ TensorProduct.mk R (S j) (TensorChain R S j)) i (τ i)) p (1 : R)

/-- The chain of `2 * p` steps with the regrouped tensor `ofPairs R τ p` as data is the composite
of the `p` double steps with data `τ i`. -/
theorem lift_ofPairs (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1))
    (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) (x : M 0) :
    lift b x (2 * p) (ofPairs R τ p) =
      LinearMap.compUpTo (M := fun i ↦ M (2 * i)) (fun i ↦ liftInPairs b i (τ i)) p x := by
  induction p with
  | zero =>
    rw [ofPairs, LinearMap.compUpTo_zero_apply, LinearMap.compUpTo_zero_apply]
    exact (lift_zero_apply b x 1).trans (one_smul R x)
  | succ p ih =>
    have h_step (s : S (2 * p) ⊗[R] S (2 * p + 1)) (r : TensorChain R S (2 * p)) :
        lift b x (2 * (p + 1))
            (liftInPairs (M := TensorChain R S)
              (fun j ↦ TensorProduct.mk R (S j) (TensorChain R S j)) p s r) =
          liftInPairs b p s (lift b x (2 * p) r) := by
      induction s with
      | tmul s s' =>
        rw [liftInPairs_tmul, liftInPairs_tmul]
        exact lift_succ_tmul b x (2 * p + 1) s' (s ⊗ₜ[R] r)
      | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
    rw [ofPairs, LinearMap.compUpTo_succ_apply, LinearMap.compUpTo_succ_apply, ← ih]
    exact h_step (τ p) (ofPairs R τ p)

/-- Acting by `t j` on each factor of `ofPairs R τ p` is acting by `t (2 * i) ⊗ t (2 * i + 1)`
on each `τ i`. -/
theorem map_ofPairs (t : ∀ j : ℕ, S j →ₗ[R] S' j)
    (τ : ∀ i : ℕ, S (2 * i) ⊗[R] S (2 * i + 1)) (p : ℕ) :
    map t (2 * p) (ofPairs R τ p) =
      ofPairs R (fun i ↦ TensorProduct.map (t (2 * i)) (t (2 * i + 1)) (τ i)) p := by
  let mkChain (j : ℕ) : S' j →ₗ[R] TensorChain R S' j →ₗ[R] TensorChain R S' (j + 1) :=
    TensorProduct.mk R (S' j) (TensorChain R S' j)
  have h_pair (i : ℕ) : liftInPairs (fun j ↦ mkChain j ∘ₗ t j) i =
      liftInPairs mkChain i ∘ₗ TensorProduct.map (t (2 * i)) (t (2 * i + 1)) :=
    TensorProduct.ext' fun s s' ↦ LinearMap.ext fun y ↦ by
      rw [LinearMap.comp_apply, TensorProduct.map_tmul, liftInPairs_tmul, liftInPairs_tmul,
        LinearMap.comp_apply, LinearMap.comp_apply]
  refine (lift_ofPairs (fun j ↦ mkChain j ∘ₗ t j) τ p (1 : R)).trans ?_
  simp only [h_pair, LinearMap.comp_apply, ofPairs, mkChain]

end CommSemiring

section AddCommGroup

variable {R : Type u} [CommSemiring R]
  {S : ℕ → Type u} [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {M : ℕ → Type v} [instM : ∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]

/-- `lift` preserves subtraction in the starting vector `x` whenever the endpoints `M 0` and `M j`
carry compatible `AddCommGroup` structures (intermediate stages need only be additive monoids). -/
theorem lift_sub (b : ∀ k : ℕ, S k →ₗ[R] M k →ₗ[R] M (k + 1)) {j : ℕ}
    [G₀ : AddCommGroup (M 0)] [Gj : AddCommGroup (M j)]
    (h₀ : G₀.toAddCommMonoid = instM 0 := by rfl)
    (hj : Gj.toAddCommMonoid = instM j := by rfl)
    (x y : M 0) (z : TensorChain R S j) :
    lift b (x - y) j z = lift b x j z - lift b y j z := by
  have hz₀ : @Zero.zero (M 0) G₀.toZero = @Zero.zero (M 0) (instM 0).toZero :=
    congrArg (fun I : AddCommMonoid (M 0) ↦ @Zero.zero (M 0) I.toZero) h₀
  have hzj : @Zero.zero (M j) Gj.toZero = @Zero.zero (M j) (instM j).toZero :=
    congrArg (fun I : AddCommMonoid (M j) ↦ @Zero.zero (M j) I.toZero) hj
  have ha₀ (a₁ a₂ : M 0) : @HAdd.hAdd _ _ _ (@instHAdd _ G₀.toAdd) a₁ a₂ =
      @HAdd.hAdd _ _ _ (@instHAdd _ (instM 0).toAdd) a₁ a₂ :=
    congrArg (fun I : AddCommMonoid (M 0) ↦ @HAdd.hAdd _ _ _ (@instHAdd _ I.toAdd) a₁ a₂) h₀
  have haj (a₁ a₂ : M j) : @HAdd.hAdd _ _ _ (@instHAdd _ Gj.toAdd) a₁ a₂ =
      @HAdd.hAdd _ _ _ (@instHAdd _ (instM j).toAdd) a₁ a₂ :=
    congrArg (fun I : AddCommMonoid (M j) ↦ @HAdd.hAdd _ _ _ (@instHAdd _ I.toAdd) a₁ a₂) hj
  let f : @AddMonoidHom (M 0) (M j) G₀.toAddZero Gj.toAddZero :=
    { toFun a := lift b a j z
      map_zero' := (congrArg (fun a ↦ lift b a j z) hz₀).trans
        ((lift_zero_start b j z).trans hzj.symm)
      map_add' a₁ a₂ := (congrArg (fun a ↦ lift b a j z) (ha₀ a₁ a₂)).trans
        ((lift_add b a₁ a₂ j z).trans (haj _ _).symm) }
  exact map_sub f x y

end AddCommGroup

end TensorChain

end TauCeti
