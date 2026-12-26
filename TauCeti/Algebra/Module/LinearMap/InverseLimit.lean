/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi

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
* `Module.End.inverseLimit_coe_zero_surjective`: if `φ` is surjective, every element of `M` is the
  zeroth coordinate of an element of the inverse limit.
* `Module.End.bijective_smul_inverseLimit`: a scalar acts bijectively on the inverse limit along
  its own multiplication map.
* `TauCeti.pow_smul_eq_of_forall_smul_succ_eq`: for `a` in a monoid acting on `M`, a sequence with
  `a • xₙ₊₁ = xₙ` satisfies `aⁿ • xₙ = x₀`.
* `TauCeti.exists_forall_smul_succ_eq`: if `a` acts surjectively, every element of `M` is the `x₀`
  of such a sequence.
-/

public section

namespace TauCeti

variable {S M : Type*} {a : S}

/-- In a system `a • xₙ₊₁ = xₙ` of divisions by `a`, `aⁿ • xₙ = x₀`. -/
theorem pow_smul_eq_of_forall_smul_succ_eq [Monoid S] [MulAction S M] {x : ℕ → M}
    (hx : ∀ n, a • x (n + 1) = x n) (n : ℕ) : a ^ n • x n = x 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, hx, ih]

/-- If `a` acts surjectively on `M`, every element of `M` has a compatible system of divisions by
the powers of `a`. -/
theorem exists_forall_smul_succ_eq [SMul S M] (ha : Function.Surjective fun m : M ↦ a • m)
    (m : M) : ∃ x : ℕ → M, x 0 = m ∧ ∀ n, a • x (n + 1) = x n :=
  ⟨fun n ↦ (Function.surjInv ha)^[n] m, rfl, fun n ↦ by
    simpa only [Function.iterate_succ_apply'] using Function.surjInv_eq ha _⟩

end TauCeti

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

/-- If `φ` is surjective, every element of `M` is the zeroth coordinate of an element of the
inverse limit. -/
theorem inverseLimit_coe_zero_surjective (hφ : Function.Surjective φ) :
    Function.Surjective fun x : φ.inverseLimit ↦ (x : ℕ → M) 0 := by
  intro z
  obtain ⟨x, h0, hx⟩ := TauCeti.exists_forall_smul_succ_eq (a := φ) (by simpa using hφ) z
  exact ⟨⟨x, mem_inverseLimit.2 (by simpa using hx)⟩, h0⟩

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

end Module.End
