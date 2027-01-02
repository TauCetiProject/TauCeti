/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Module.Torsion.ScalarAction
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# The inverse limit of a module along an endomorphism

For an endomorphism `φ` of an `R`-module `M`, the inverse limit of the tower
`⋯ → M → M → M` with all transition maps equal to `φ` is the module of sequences `(xₙ)` in `M`
with `φ (xₙ₊₁) = xₙ`. Whatever `φ` is, it acts bijectively on this limit: applying `φ` to every
coordinate is inverse to forgetting the zeroth coordinate. In particular, if `φ` is multiplication
by a scalar `a`, then `a` acts bijectively on the limit.

Here `R` is a semiring and the limit consists of sequences in `M` itself, so it inherits a topology
from `M`. For towers of varying modules over a ring, as functors to `ModuleCat R`, and for their
derived limits, see `TauCeti.ModuleTower`; there the terms of the tower of multiplication by a
scalar, `TauCeti.ModuleTower.smulTower`, are objects of `ModuleCat R`.

## Main definitions

* `Module.End.inverseLimit φ`: the submodule of `ℕ → M` of sequences with `φ (xₙ₊₁) = xₙ`.
* `Module.End.inverseLimitShift φ`: the linear automorphism of the inverse limit forgetting the
  zeroth coordinate, with inverse the coordinatewise action of `φ`.
* `Module.End.inverseLimitLift φ`: a compatible family of linear maps to `M` induces a linear map to
  the inverse limit.

## Main results

* `Module.End.pow_apply_inverseLimit_coe_add`: `φ ^ k` carries `xₙ₊ₖ` to `xₙ`.
* `Module.End.inverseLimit_ext`: coordinates of large index determine an element.
* `Module.End.exists_pow_apply_inverseLimit_coe_eq_zero_iff`: one coordinate is killed by a power
  of `φ` exactly when the zeroth coordinate is.
* `Module.End.exists_inverseLimit_coe_zero_eq`: if every element of a submodule is the image
  under `φ` of an element of it, then every element of the submodule is the zeroth coordinate of an
  element of the inverse limit.
* `Module.End.inverseLimit_coe_zero_surjective`: if `φ` is surjective, every element of `M` is the
  zeroth coordinate of an element of the inverse limit.
* `Module.End.inverseLimit_coe_zero_bijective`: if `φ` is bijective, the zeroth coordinate
  identifies the inverse limit with `M`.
* `Module.End.bijective_smul_inverseLimit`: a scalar acts bijectively on the inverse limit along
  its own multiplication map.
* `Module.End.exists_smul_inverseLimit_eq`: over a ring precomplete for the powers of `a`, if `t` is
  in the inverse limit along `a`, `t₀ = 0` and only multiples of `aⁿ` kill `tₙ`, then every element
  of the inverse limit whose coordinates are multiples of those of `t` is a multiple of `t`.
-/

public section

namespace Module.End

variable {R M N : Type*}

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The inverse limit of `M` along the endomorphism `φ`: the sequences `(xₙ)` in `M` with
`φ (xₙ₊₁) = xₙ`. -/
def inverseLimit (φ : End R M) : Submodule R (ℕ → M) where
  carrier := {x | ∀ n, φ (x (n + 1)) = x n}
  add_mem' hx hy n := by simp [hx n, hy n]
  zero_mem' n := by simp
  smul_mem' c x hx n := by simp [hx n]

@[simp]
theorem mem_inverseLimit {φ : End R M} {x : ℕ → M} :
    x ∈ φ.inverseLimit ↔ ∀ n, φ (x (n + 1)) = x n :=
  Iff.rfl

variable {φ : End R M}

/-- The coordinates of an element of the inverse limit are compatible under `φ`. -/
@[simp]
theorem apply_inverseLimit_coe_succ (x : φ.inverseLimit) (n : ℕ) :
    φ ((x : ℕ → M) (n + 1)) = (x : ℕ → M) n :=
  mem_inverseLimit.1 x.property n

/-- The `k`-th power of `φ` carries the coordinate of index `n + k` to that of index `n`. -/
@[simp]
theorem pow_apply_inverseLimit_coe_add (x : φ.inverseLimit) (n k : ℕ) :
    (φ ^ k) ((x : ℕ → M) (n + k)) = (x : ℕ → M) n := by
  simpa only [Module.End.smul_def, add_zero] using
    TauCeti.pow_smul_eq_of_forall_smul_succ_eq (a := φ) (x := fun i ↦ (x : ℕ → M) (n + i))
      (fun i ↦ apply_inverseLimit_coe_succ x (n + i)) k

/-- An element of the inverse limit is determined by its coordinates of large index. -/
theorem inverseLimit_ext {x y : φ.inverseLimit} (N : ℕ)
    (h : ∀ n, N ≤ n → (x : ℕ → M) n = (y : ℕ → M) n) : x = y := by
  refine Subtype.ext (funext fun n ↦ ?_)
  rw [← pow_apply_inverseLimit_coe_add x n N, ← pow_apply_inverseLimit_coe_add y n N,
    h _ (Nat.le_add_left N n)]

/-- The coordinate of index `n` of an element of the inverse limit is killed by a power of `φ`
exactly when its zeroth coordinate is. -/
theorem exists_pow_apply_inverseLimit_coe_eq_zero_iff (x : φ.inverseLimit) (n : ℕ) :
    (∃ k, (φ ^ k) ((x : ℕ → M) n) = 0) ↔ ∃ k, (φ ^ k) ((x : ℕ → M) 0) = 0 := by
  have h := pow_apply_inverseLimit_coe_add x 0 n
  rw [Nat.zero_add] at h
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k + n, ?_⟩⟩
  · rw [← h, ← mul_apply_eq_comp, ← pow_add, add_comm, pow_add, mul_apply_eq_comp, hk,
      map_zero]
  · rw [pow_add, mul_apply_eq_comp, h, hk]

/-- If every element of a submodule `N` of `M` is the image under `φ` of an element of `N`, then
every element of `N` is the zeroth coordinate of an element of the inverse limit. -/
theorem exists_inverseLimit_coe_zero_eq {N : Submodule R M} (hN : N ≤ N.map φ) {y : M}
    (hy : y ∈ N) : ∃ x : φ.inverseLimit, (x : ℕ → M) 0 = y := by
  have h (z : N) : ∃ w : N, φ w = z := by
    obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.1 (hN z.property)
    exact ⟨⟨w, hw⟩, hwz⟩
  choose g hg using h
  exact ⟨⟨fun n ↦ (g^[n] ⟨y, hy⟩ : N), mem_inverseLimit.2 fun n ↦ by
    rw [Function.iterate_succ_apply', hg]⟩, rfl⟩

/-- If `φ` is surjective, every element of `M` is the zeroth coordinate of an element of the
inverse limit. -/
theorem inverseLimit_coe_zero_surjective (hφ : Function.Surjective φ) :
    Function.Surjective fun x : φ.inverseLimit ↦ (x : ℕ → M) 0 := fun _ ↦
  exists_inverseLimit_coe_zero_eq (N := ⊤)
    (by rw [Submodule.map_top, LinearMap.range_eq_top.2 hφ]) Submodule.mem_top

/-- If `φ` is bijective, the zeroth coordinate is a bijection from the inverse limit to `M`. -/
theorem inverseLimit_coe_zero_bijective (hφ : Function.Bijective φ) :
    Function.Bijective fun x : φ.inverseLimit ↦ (x : ℕ → M) 0 := by
  refine ⟨?_, inverseLimit_coe_zero_surjective hφ.2⟩
  intro x y h
  have heq : ∀ n, (x : ℕ → M) n = (y : ℕ → M) n := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      apply hφ.1
      rw [apply_inverseLimit_coe_succ, apply_inverseLimit_coe_succ]
      exact ih
  exact inverseLimit_ext 0 fun n _ ↦ heq n

variable (φ) in
/-- Forgetting the zeroth coordinate is a linear automorphism of the inverse limit, with inverse
the coordinatewise action of `φ`. -/
def inverseLimitShift : φ.inverseLimit ≃ₗ[R] φ.inverseLimit where
  toFun x := ⟨fun n ↦ (x : ℕ → M) (n + 1), fun n ↦ apply_inverseLimit_coe_succ x (n + 1)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨fun n ↦ φ ((x : ℕ → M) n), fun n ↦
    congrArg φ (apply_inverseLimit_coe_succ x n)⟩
  left_inv x := Subtype.ext <| funext fun n ↦ apply_inverseLimit_coe_succ x n
  right_inv x := Subtype.ext <| funext fun n ↦ apply_inverseLimit_coe_succ x n

@[simp]
theorem coe_inverseLimitShift (x : φ.inverseLimit) (n : ℕ) :
    (φ.inverseLimitShift x : ℕ → M) n = (x : ℕ → M) (n + 1) :=
  (rfl)

@[simp]
theorem coe_inverseLimitShift_symm (x : φ.inverseLimit) (n : ℕ) :
    (φ.inverseLimitShift.symm x : ℕ → M) n = φ ((x : ℕ → M) n) :=
  (rfl)

variable (φ) in
/-- The universal property of the inverse limit: linear maps `fₙ : N → M` with `φ ∘ fₙ₊₁ = fₙ` are
the coordinates of a linear map to the inverse limit, which is unique by
`Module.End.inverseLimit_ext`. -/
def inverseLimitLift (f : ℕ → N →ₗ[R] M) (hf : ∀ n, φ ∘ₗ f (n + 1) = f n) :
    N →ₗ[R] φ.inverseLimit :=
  (LinearMap.pi f).codRestrict _ fun x ↦ mem_inverseLimit.2 fun n ↦ by
    simpa using LinearMap.congr_fun (hf n) x

@[simp]
theorem coe_inverseLimitLift (f : ℕ → N →ₗ[R] M) (hf : ∀ n, φ ∘ₗ f (n + 1) = f n) (x : N)
    (n : ℕ) : (φ.inverseLimitLift f hf x : ℕ → M) n = f n x :=
  (rfl)

end Semiring

section Scalar

variable [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- A scalar `a` acts bijectively on the inverse limit of `M` along multiplication by `a`. -/
theorem bijective_smul_inverseLimit (a : R) :
    Function.Bijective fun x : (algebraMap R (End R M) a).inverseLimit ↦ a • x := by
  convert (inverseLimitShift (algebraMap R (End R M) a)).symm.bijective using 1
  ext x n
  simp

end Scalar

section Precomplete

variable [CommRing R] [AddCommGroup M] [Module R M]

/-- Let `R` be precomplete for the powers of a scalar `a`, and let `t` be an element of the inverse
limit along multiplication by `a` with `t₀ = 0` such that only multiples of `aⁿ` kill `tₙ`. If each
coordinate of `y` is a multiple of the same coordinate of `t`, then `y` is a multiple of `t`. -/
theorem exists_smul_inverseLimit_eq {a : R} [IsPrecomplete (Ideal.span {a}) R]
    {t y : (algebraMap R (End R M) a).inverseLimit} (ht₀ : (t : ℕ → M) 0 = 0)
    (ht : ∀ (n : ℕ) (c : R), c • (t : ℕ → M) n = 0 → a ^ n ∣ c)
    (hy : ∀ n, ∃ c : R, c • (t : ℕ → M) n = (y : ℕ → M) n) : ∃ c : R, c • t = y := by
  choose c hc using hy
  have hsucc (x : (algebraMap R (End R M) a).inverseLimit) (n : ℕ) :
      a • (x : ℕ → M) (n + 1) = (x : ℕ → M) n := by
    simpa only [Module.algebraMap_end_apply] using apply_inverseLimit_coe_succ x n
  -- Both `c n` and `c (n + 1)` carry `t n` to `y n`, so they agree modulo `a ^ n`.
  have hcauchy (n : ℕ) : c (n + 1) - c n ∈ Ideal.span {a} ^ n • (⊤ : Submodule R R) := by
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    refine ht n _ ?_
    rw [sub_smul, hc, ← hsucc t, smul_comm, hc, hsucc, sub_self]
  obtain ⟨b, hb⟩ := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem hcauchy
  refine ⟨b, inverseLimit_ext 0 fun n _ ↦ ?_⟩
  -- The limit `b` agrees with `c n` modulo `a ^ n`, which kills `t n`.
  have hmem := hb n
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow] at hmem
  have htn := pow_apply_inverseLimit_coe_add t 0 n
  rw [Nat.zero_add, ht₀, ← map_pow, Module.algebraMap_end_apply] at htn
  rw [Submodule.coe_smul, Pi.smul_apply, ← hc]
  simpa only [RingHom.id_apply] using ((RingHom.id R).smul_eq_of_sub_mem_span hmem
    (by simpa only [Set.forall_mem_singleton, RingHom.id_apply] using htn)).symm

end Precomplete

end Module.End
