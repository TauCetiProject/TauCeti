/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Dynamics.FixedPoints.Basic
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import TauCeti.Algebra.Group.Units.Basic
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
* `LinearMap.smulIterate`: the multiple `a • φ^[n]` of an iterate by a scalar, with a specified
  scalar twist.
* `LinearMap.linearIterate`: the linear endomorphism induced by a semilinear iterate whose
  scalar twist is the identity.
* `LinearMap.iterate_smul_apply_eq_twistedNorm_smul`: the iterates of `c • φ` for a semilinear map
  `φ`.
* `LinearMap.iterate_mul_apply_eq_zpow_smul`: if `σ` fixes `c`, an equation `φ^[n] x = c ^ k • x`
  for a `σ`-semilinear map `φ` persists for the multiples of `n`.
* `LinearMap.iterate_map_zpow_smul`: if `σ` fixes the unit `u`, the iterates of a `σ`-semilinear
  map commute with the powers of `u`.
* `LinearMap.iterate_mul_apply_eq_units_zpow_smul`: if `σ` fixes the unit `u`, an equation
  `φ^[n] x = u ^ k • x` for a `σ`-semilinear map `φ` persists for the multiples of `n`.
* `LinearMap.iterate_zpow_smul_iterate`: if `σ` fixes the unit `u`, the iterates of
  `u ^ c • φ^[d]` for a `σ`-semilinear map `φ` are the `u ^ (c * m) • φ^[d * m]`.
* `TauCeti.iterate_map_eq_zero_of_le`: an iterate killing a vector is followed by iterates
  killing it.
* `TauCeti.iterate_map_sum`: the iterates of an additive map preserve finite sums.
* `Function.Semiconj.map_iterate_eq_iterate_add`: lifts of iterates along a map intertwining two
  self-maps can be moved to a later stage.
* `Function.Semiconj.bijOn_fixedPoints`: an additive map intertwining an additive endomorphism with
  a self-map, and bijective up to their iterates, is a bijection on fixed points.
* `TauCeti.iterate_map_rat_smul`: the iterates of an additive map between `ℚ`-modules preserve
  rational scalar multiplication.
-/

public section

namespace TauCeti

/-- Let `g` intertwine the self-maps `φ` and `ψ`. If `a` lifts the iterate `ψᵏ x` along `g`, then
`φˡ a` lifts the later iterate `ψˡ⁺ᵏ x`. This brings lifts of several elements to a common stage. -/
theorem _root_.Function.Semiconj.map_iterate_eq_iterate_add {α β : Type*} {g : α → β} {φ : α → α}
    {ψ : β → β} (hg : Function.Semiconj g φ ψ) {k : ℕ} {x : β} {a : α} (ha : ψ^[k] x = g a)
    (l : ℕ) : g (φ^[l] a) = ψ^[l + k] x := by
  rw [(hg.iterate_right l).eq, ← ha, Function.iterate_add_apply]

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

/-- Let an additive map `J : M → M'` intertwine an endomorphism `F` with a self-map `F'`. If every
element of `ker J` is killed by an iterate of `F`, and every element of `M'` is carried into the
image of `J` by an iterate of `F'`, then `J` is a bijection from the fixed points of `F` to those
of `F'`. -/
theorem _root_.Function.Semiconj.bijOn_fixedPoints {M M' : Type*} [AddGroup M] [AddGroup M']
    {F : M →+ M} {F' : M' → M'} {J : M →+ M'} (hJ : Function.Semiconj J F F')
    (hinj : ∀ m, J m = 0 → ∃ n : ℕ, F^[n] m = 0) (hsurj : ∀ x, ∃ (n : ℕ) (m : M), F'^[n] x = J m) :
    Set.BijOn J (Function.fixedPoints F) (Function.fixedPoints F') := by
  refine ⟨hJ.mapsTo_fixedPoints, fun m hm m' hm' hmm' ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hinj (m - m') (by rw [map_sub, hmm', sub_self])
    rw [iterate_map_sub, Function.iterate_fixed hm, Function.iterate_fixed hm'] at hn
    exact sub_eq_zero.mp hn
  · -- If `x = J m`, then `F m - m` is killed by some `Fᵏ`, so `Fᵏ m` is a fixed point over `x`.
    obtain ⟨n, m, hm⟩ := hsurj x
    rw [Function.iterate_fixed hx] at hm
    obtain ⟨k, hk⟩ := hinj (F m - m) (by rw [map_sub, hJ, ← hm, hx, sub_self])
    rw [iterate_map_sub, sub_eq_zero, ← Function.iterate_succ_apply,
      Function.iterate_succ_apply'] at hk
    exact ⟨F^[k] m, hk, by rw [hJ.iterate_right k m, ← hm, Function.iterate_fixed hx]⟩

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

/-- The multiple `a • φ^[n]` of the `n`-fold iterate of a `σ`-semilinear map by a scalar `a` whose
action commutes with the one of `E`. It is `τ`-semilinear when `τ = σ^[n]`. -/
def smulIterate {S E V : Type*} [Semiring E] [AddCommMonoid V] [Module E V] [DistribSMul S V]
    [SMulCommClass E S V] {σ τ : E →+* E} (φ : V →ₛₗ[σ] V) (a : S) {n : ℕ}
    (hn : (σ : E → E)^[n] = τ) : V →ₛₗ[τ] V :=
  a • φ.semilinearIterate hn

/-- The underlying function of `LinearMap.smulIterate`. -/
@[simp] theorem coe_smulIterate {S E V : Type*} [Semiring E] [AddCommMonoid V] [Module E V]
    [DistribSMul S V] [SMulCommClass E S V] {σ τ : E →+* E} (φ : V →ₛₗ[σ] V) (a : S) {n : ℕ}
    (hn : (σ : E → E)^[n] = τ) : ⇑(φ.smulIterate a hn) = a • φ^[n] := by
  simp [smulIterate]

/-- The value of `LinearMap.smulIterate` at a vector. As for `LinearMap.restrictScalarsₛₗ_apply`,
`simp` proves this by `LinearMap.coe_smulIterate`. -/
theorem smulIterate_apply {S E V : Type*} [Semiring E] [AddCommMonoid V] [Module E V]
    [DistribSMul S V] [SMulCommClass E S V] {σ τ : E →+* E} (φ : V →ₛₗ[σ] V) (a : S) {n : ℕ}
    (hn : (σ : E → E)^[n] = τ) (x : V) : φ.smulIterate a hn x = a • φ^[n] x := by
  simp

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

/-- If `σ` fixes the unit `u`, the iterates of a `σ`-semilinear map commute with the powers
of `u`. -/
theorem iterate_map_zpow_smul {E V : Type*} [Semiring E] [AddCommMonoid V] [Module E V]
    {σ : E →+* E} (φ : V →ₛₗ[σ] V) {u : Eˣ} (hu : σ u = u) (c : ℤ) (d : ℕ) (x : V) :
    φ^[d] (u ^ c • x) = u ^ c • φ^[d] x := by
  rw [Units.smul_def, TauCeti.iterate_map_smulₛₗ,
    Function.iterate_fixed (Units.map_val_zpow hu c), ← Units.smul_def]

/-- If `σ` fixes the unit `u` and an iterate of a `σ`-semilinear map satisfies
`φ^[n] x = u ^ k • x`, then `φ^[n * m] x = u ^ (k * m) • x`. This is
`TauCeti.iterate_mul_apply_eq_pow_smul` for integer powers of a unit. -/
theorem iterate_mul_apply_eq_units_zpow_smul {E V : Type*} [Semiring E] [AddCommMonoid V]
    [Module E V] {σ : E →+* E} {φ : V →ₛₗ[σ] V} {u : Eˣ} (hu : σ u = u) {n : ℕ} {k : ℤ} {x : V}
    (hx : φ^[n] x = u ^ k • x) (m : ℕ) : φ^[n * m] x = u ^ (k * m) • x := by
  rw [TauCeti.iterate_mul_apply_eq_pow_smul φ (Units.map_val_zpow hu k)
    (hx.trans (Units.smul_def _ _)) m, ← Units.val_pow_eq_pow_val, ← Units.smul_def,
    ← zpow_natCast, ← zpow_mul]

/-- If `σ` fixes the unit `u`, the iterates of `u ^ c • φ^[d]` for a `σ`-semilinear map `φ` are
`(u ^ c • φ^[d])^[m] = u ^ (c * m) • φ^[d * m]`. -/
theorem iterate_zpow_smul_iterate {E V : Type*} [Semiring E] [AddCommMonoid V] [Module E V]
    {σ : E →+* E} (φ : V →ₛₗ[σ] V) {u : Eˣ} (hu : σ u = u) (c : ℤ) (d m : ℕ) :
    (u ^ c • φ^[d])^[m] = u ^ (c * m) • φ^[d * m] := by
  have hcomp (v : Eˣ) (n : ℕ) : v • φ^[n] = (v • · : V → V) ∘ φ^[n] := funext fun x ↦ by
    rw [Pi.smul_apply, Function.comp_apply]
  have hcomm : Function.Commute (u ^ c • · : V → V) φ^[d] := fun x ↦
    (iterate_map_zpow_smul φ hu c d x).symm
  rw [hcomp, hcomp, hcomm.comp_iterate, smul_iterate, ← Function.iterate_mul, zpow_mul,
    zpow_natCast]

end LinearMap
