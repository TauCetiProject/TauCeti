/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Rat
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Iterates of additive and linear maps

Mathlib records that the iterates `f^[n]` of an additive map preserve zero, addition, negation
and integer multiples (`iterate_map_zero`, `iterate_map_add`, ...). This file adds finite sums
and rational scalar multiplication, and the fact that once an iterate kills a vector, every
later iterate kills it too. An iterate of a semilinear map is semilinear for the corresponding
iterate of the scalar endomorphism. If the latter is the identity, the iterate is linear. The
iterates of a scalar multiple `c • φ` are the iterates of `φ`, scaled by the twisted norms of `c`.

## Main results

* `LinearMap.semilinearIterate`: the iterate with a specified scalar twist.
* `LinearMap.linearIterate`: the linear endomorphism induced by a semilinear iterate whose
  scalar twist is the identity.
* `LinearMap.iterate_smul_apply_eq_twistedNorm_smul`: the iterates of `c • φ` for a semilinear map
  `φ`.
* `LinearMap.iterate_mul_apply_eq_zpow_smul`: if `σ` fixes `c`, an equation `φ^[n] x = c ^ k • x`
  for a `σ`-semilinear map `φ` persists for the multiples of `n`.
* `Module.End.sum_range_mul_pow_apply_mem`: if a stable submodule contains the sum of the first `n`
  translates of `x`, it contains the sum of the first `n * m` translates.
* `TauCeti.iterate_map_eq_zero_of_le`: an iterate killing a vector is followed by iterates
  killing it.
* `TauCeti.iterate_map_sum`: the iterates of an additive map preserve finite sums.
* `TauCeti.iterate_map_rat_smul`: the iterates of an additive map between `ℚ`-modules preserve
  rational scalar multiplication.
-/

public section

namespace TauCeti

variable {F M : Type*} [FunLike F M M]

/-- Once an iterate of a zero-preserving map kills a vector, every later iterate kills it too. -/
theorem iterate_map_eq_zero_of_le [Zero M] [ZeroHomClass F M M] (f : F) {x : M} {n m : ℕ}
    (hn : f^[n] x = 0) (hnm : n ≤ m) : f^[m] x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [add_comm, Function.iterate_add_apply, hn, iterate_map_zero]

/-- The iterates of an additive map preserve finite sums. -/
theorem iterate_map_sum [AddCommMonoid M] [AddMonoidHomClass F M M] (f : F) {ι : Type*}
    (n : ℕ) (s : Finset ι) (g : ι → M) : f^[n] (∑ i ∈ s, g i) = ∑ i ∈ s, f^[n] (g i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

/-- The iterates of an additive map between `ℚ`-modules preserve rational scalar
multiplication. -/
theorem iterate_map_rat_smul [AddCommGroup M] [Module ℚ M] [AddMonoidHomClass F M M] (f : F)
    (n : ℕ) (q : ℚ) (x : M) : f^[n] (q • x) = q • f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_rat_smul, Function.iterate_succ_apply']

end TauCeti

namespace LinearMap

/-- The `n`-fold iterate of a `σ`-semilinear map is `τ`-semilinear when `τ = σ^[n]`. -/
def semilinearIterate {E V : Type*} [Semiring E] [AddCommMonoid V] [Module E V]
    {σ τ : E →+* E} (φ : V →ₛₗ[σ] V) {n : ℕ} (hn : (σ : E → E)^[n] = τ) : V →ₛₗ[τ] V where
  toFun := φ^[n]
  map_add' := iterate_map_add φ n
  map_smul' a v := by rw [TauCeti.iterate_map_smulₛₗ φ, hn]

@[simp] theorem coe_semilinearIterate {E V : Type*} [Semiring E] [AddCommMonoid V]
    [Module E V] {σ τ : E →+* E} (φ : V →ₛₗ[σ] V) {n : ℕ} (hn : (σ : E → E)^[n] = τ) :
    ⇑(φ.semilinearIterate hn) = φ^[n] := (rfl)

@[simp↓] theorem semilinearIterate_apply {E V : Type*} [Semiring E] [AddCommMonoid V]
    [Module E V] {σ τ : E →+* E} (φ : V →ₛₗ[σ] V) {n : ℕ} (hn : (σ : E → E)^[n] = τ)
    (v : V) : φ.semilinearIterate hn v = φ^[n] v := (rfl)

/-- The iterate of a semilinear endomorphism is linear when the corresponding iterate
of its scalar endomorphism is the identity. The coercion of `RingHom.id E` to a function
is definitionally the identity function. -/
def linearIterate {E V : Type*} [Semiring E] [AddCommMonoid V] [Module E V]
    {σ : E →+* E} (φ : V →ₛₗ[σ] V) {n : ℕ} (hn : (σ : E → E)^[n] = _root_.id) : Module.End E V :=
  φ.semilinearIterate (τ := RingHom.id E) hn

/-- A linear iterate is the semilinear iterate with identity scalar twist. -/
theorem linearIterate_eq_semilinearIterate {E V : Type*} [Semiring E] [AddCommMonoid V]
    [Module E V] {σ : E →+* E} (φ : V →ₛₗ[σ] V) {n : ℕ} (hn : (σ : E → E)^[n] = _root_.id) :
    φ.linearIterate hn = φ.semilinearIterate (τ := RingHom.id E) hn := (rfl)

@[simp↓] theorem linearIterate_apply {E V : Type*} [Semiring E] [AddCommMonoid V] [Module E V]
    {σ : E →+* E} (φ : V →ₛₗ[σ] V) {n : ℕ} (hn : (σ : E → E)^[n] = _root_.id) (v : V) :
    φ.linearIterate hn v = φ^[n] v := (rfl)

/-- The `n`-th iterate of `c • φ`, for a `σ`-semilinear map `φ`, is the `n`-th iterate of `φ`
scaled by the twisted norm `c * σ c * ⋯ * σ^(n - 1) c`. -/
theorem iterate_smul_apply_eq_twistedNorm_smul {E V : Type*} [CommSemiring E] [AddCommMonoid V]
    [Module E V] {σ : E →+* E} (φ : V →ₛₗ[σ] V) (c : E) (n : ℕ) (v : V) :
    (⇑(c • φ))^[n] v = (σ : E →* E).twistedNorm n c • φ^[n] v := by
  simpa only [LinearMap.coe_smul] using
    (σ : E →* E).iterate_smul_apply_eq_twistedNorm_smul (fun a x ↦ by simp) c n v

/-- If `σ` fixes `c` and an iterate of a `σ`-semilinear map satisfies `φ^[n] x = c ^ k • x`, then
`φ^[n * m] x = c ^ (k * m) • x`. This is `TauCeti.iterate_mul_apply_eq_pow_smul` for integer powers
of `c`. -/
theorem iterate_mul_apply_eq_zpow_smul {E V : Type*} [DivisionRing E] [AddCommMonoid V]
    [Module E V] {σ : E →+* E} {φ : V →ₛₗ[σ] V} {c : E} (hc : σ c = c) {n : ℕ} {k : ℤ} {x : V}
    (hx : φ^[n] x = c ^ k • x) (m : ℕ) : φ^[n * m] x = c ^ (k * m) • x := by
  rw [TauCeti.iterate_mul_apply_eq_pow_smul φ (by rw [map_zpow₀, hc]) hx m, ← zpow_natCast,
    ← zpow_mul]

end LinearMap

/-- If a submodule stable under the endomorphism `f` contains the sum of the first `n` translates
`fⁱ x` of `x`, it contains the sum of the first `n * m` translates. -/
theorem Module.End.sum_range_mul_pow_apply_mem {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] {f : Module.End R V} {p : Submodule R V} (hf : ∀ y ∈ p, f y ∈ p) {n : ℕ} {x : V}
    (h : ∑ i ∈ Finset.range n, (f ^ i) x ∈ p) (m : ℕ) :
    ∑ i ∈ Finset.range (n * m), (f ^ i) x ∈ p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add_one, Finset.sum_range_add]
    refine add_mem ih ?_
    simp_rw [pow_add, mul_apply_eq_comp, ← map_sum]
    exact Module.End.pow_apply_mem_of_forall_mem _ hf _ h
