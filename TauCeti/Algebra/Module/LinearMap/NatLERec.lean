/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Order.DirectedInverseSystem
import TauCeti.Data.Nat.Recursion

/-!
# Composites of a sequence of linear maps

A sequence of linear maps `f n : M n →ₗ[R] M (n + 1)` generates, for `i ≤ j`, the composite
`LinearMap.natLERec f i j h : M i →ₗ[R] M j` of the maps `f k` for `i ≤ k < j`. These composites
form a directed system (`LinearMap.natLERec.directedSystem`), whose direct limit is the colimit of
the sequence. A family of maps out of the `M n` compatible with the adjacent maps is compatible
with all the composites (`LinearMap.apply_natLERec_eq`), and so is a family of maps between two
sequences (`LinearMap.comp_natLERec`). The composites of injective maps are injective.

This is the linear version of Mathlib's `FirstOrder.Language.DirectedSystem.natLERec` and of
`ContinuousLinearMap.natLERec`, whose construction through `Nat.leRecOn` it follows. The ring of
scalars need not be commutative.
-/

public section

namespace LinearMap

variable {R : Type*} [Semiring R] {M : ℕ → Type*} [∀ n, AddCommMonoid (M n)]
  [∀ n, Module R (M n)] (f : ∀ n, M n →ₗ[R] M (n + 1))

/-- For a sequence of linear maps `f n : M n →ₗ[R] M (n + 1)` and `i ≤ j`, the composite
`M i →ₗ[R] M j` of the maps `f k` for `i ≤ k < j`. -/
def natLERec (i j : ℕ) (h : i ≤ j) : M i →ₗ[R] M j :=
  Nat.leRecOn h (fun {k} g ↦ (f k).comp g) LinearMap.id

/-- The composite from a stage to itself is the identity. -/
@[simp]
theorem natLERec_self (i : ℕ) (h : i ≤ i) : natLERec f i i h = LinearMap.id :=
  Nat.leRecOn_self _

/-- The composite to the stage after `k` is `f k` after the composite to `k`. -/
theorem natLERec_succ {i k : ℕ} (h : i ≤ k) (h' : i ≤ k + 1) :
    natLERec f i (k + 1) h' = (f k).comp (natLERec f i k h) :=
  Nat.leRecOn_succ h _

/-- The composite from a stage to the next one is the map `f` at that stage. -/
@[simp]
theorem natLERec_self_succ (n : ℕ) (h : n ≤ n + 1) : natLERec f n (n + 1) h = f n := by
  rw [natLERec_succ f le_rfl, natLERec_self, LinearMap.comp_id]

/-- As a function, the composite is the recursion `Nat.leRecOn` along the maps `f k`. -/
theorem coe_natLERec {i j : ℕ} (h : i ≤ j) :
    ⇑(natLERec f i j h) = Nat.leRecOn h (fun {k} ↦ f k) := by
  induction j, h using Nat.le_induction with
  | base => funext x; rw [natLERec_self, Nat.leRecOn_self, LinearMap.id_apply]
  | succ j hij ih =>
    funext x
    rw [natLERec_succ f hij, Nat.leRecOn_succ hij, LinearMap.comp_apply, ih]

/-- Applying two successive composites is applying the composite across the combined stages. -/
@[simp↓]
theorem natLERec_natLERec {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : M i) :
    natLERec f j k hjk (natLERec f i j hij x) = natLERec f i k (hij.trans hjk) x := by
  simp only [coe_natLERec]
  exact (Nat.leRecOn_trans hij hjk x).symm

/-- The composites compose. -/
@[simp↓]
theorem natLERec_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    natLERec f j k hjk ∘ₗ natLERec f i j hij = natLERec f i k (hij.trans hjk) :=
  LinearMap.ext (natLERec_natLERec f hij hjk)

/-- The composites of a sequence of linear maps form a directed system. -/
instance natLERec.directedSystem : DirectedSystem M fun i j h ↦ natLERec f i j h where
  map_self i x := by rw [natLERec_self, LinearMap.id_apply]
  map_map k j i hij hjk x := natLERec_natLERec f hij hjk x

/-- A family of maps out of the stages that is compatible with the adjacent maps `f n` is
compatible with all the composites. -/
theorem apply_natLERec_eq {Y : Sort*} (g : ∀ n, M n → Y) (hg : ∀ n x, g (n + 1) (f n x) = g n x)
    {i j : ℕ} (h : i ≤ j) (x : M i) : g j (natLERec f i j h x) = g i x := by
  rw [coe_natLERec]
  exact Nat.apply_leRecOn_eq g hg h x

variable {f} in
/-- A family of linear maps between two sequences that commutes with the adjacent maps commutes with
all the composites. -/
theorem comp_natLERec {N : ℕ → Type*} [∀ n, AddCommMonoid (N n)] [∀ n, Module R (N n)]
    {f' : ∀ n, N n →ₗ[R] N (n + 1)} (g : ∀ n, M n →ₗ[R] N n)
    (hg : ∀ n, g (n + 1) ∘ₗ f n = f' n ∘ₗ g n) {i j : ℕ} (h : i ≤ j) :
    g j ∘ₗ natLERec f i j h = natLERec f' i j h ∘ₗ g i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [natLERec_succ f hij, natLERec_succ f' hij, ← comp_assoc, hg, comp_assoc, ih, comp_assoc]

variable {f} in
/-- The composites of injective linear maps are injective. -/
theorem natLERec_injective (hf : ∀ n, Function.Injective (f n)) {i j : ℕ} (h : i ≤ j) :
    Function.Injective (natLERec f i j h) := by
  rw [coe_natLERec]
  exact Nat.leRecOn_injective h _ hf

end LinearMap
