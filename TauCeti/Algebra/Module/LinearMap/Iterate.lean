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
* `LinearMap.iterate_mul_apply_eq_twistedNorm_smul`: an eigenvector of `φ ^ n` with eigenvalue `c`
  is an eigenvector of `φ ^ (n * m)`, with eigenvalue the `m`-th twisted norm of `c` under `σ ^ n`.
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

/-- If `φ^[n]` acts on `v` as the scalar `c`, for a `σ`-semilinear map `φ`, then `φ^[n * m]` acts on
`v` as the twisted norm `c * σ^n c * ⋯ * σ^(n * (m - 1)) c`. If `σ` fixes `c`, this is `c ^ m`
(`TauCeti.iterate_mul_apply_eq_pow_smul`). -/
theorem iterate_mul_apply_eq_twistedNorm_smul {E V : Type*} [CommSemiring E] [AddCommMonoid V]
    [Module E V] {σ : E →+* E} (φ : V →ₛₗ[σ] V) {n : ℕ} {c : E} {v : V} (hv : φ^[n] v = c • v)
    (m : ℕ) : φ^[n * m] v = ((σ ^ n : E →+* E) : E →* E).twistedNorm m c • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : φ^[n * (m + 1)] v = φ^[n] (φ^[n * m] v) := by
      rw [← Function.iterate_add_apply, Nat.mul_succ, add_comm (n * m) n]
    rw [h, ih, TauCeti.iterate_map_smulₛₗ, hv, smul_smul, MonoidHom.twistedNorm_succ, mul_comm c,
      MonoidHom.coe_ofClass, RingHom.coe_pow]

end LinearMap
