/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Pi

/-!
# The inverse limit of a module along an endomorphism

For an endomorphism `φ` of an `R`-module `M`, the inverse limit of the tower
`⋯ → M → M → M` with all transition maps equal to `φ` is the module of sequences `(xₙ)` in `M`
with `φ (xₙ₊₁) = xₙ`. Whatever `φ` is, it acts bijectively on this limit: applying `φ` to every
coordinate is inverse to forgetting the zeroth coordinate. In particular, if `φ` is multiplication
by a scalar `a`, then `a` acts bijectively on the limit.

## Main definitions

* `Module.End.inverseLimit φ`: the submodule of `ℕ → M` of sequences with `φ (xₙ₊₁) = xₙ`.
* `Module.End.inverseLimitShift φ`: the linear automorphism of the inverse limit forgetting the
  zeroth coordinate, with inverse the coordinatewise action of `φ`.
* `Module.End.inverseLimitMap`: a linear map intertwining two endomorphisms induces a linear map
  of inverse limits.

## Main results

* `Module.End.pow_apply_inverseLimit_coe_add`: `φ ^ k` carries `xₙ₊ₖ` to `xₙ`.
* `Module.End.inverseLimit_ext`: coordinates of large index determine an element.
* `Module.End.inverseLimit_coe_zero_surjective`: if `φ` is surjective, every element of `M` is the
  zeroth coordinate of an element of the inverse limit.
* `Module.End.bijective_smul_inverseLimit`: a scalar acts bijectively on the inverse limit along
  its own multiplication map.
-/

public section

namespace Module.End

variable {R M N P : Type*}

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P]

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

variable {φ : End R M} {ψ : End R N} {χ : End R P}

/-- The coordinates of an element of the inverse limit are compatible under `φ`. -/
@[simp]
theorem apply_inverseLimit_coe_succ (x : φ.inverseLimit) (n : ℕ) :
    φ ((x : ℕ → M) (n + 1)) = (x : ℕ → M) n :=
  mem_inverseLimit.1 x.property n

/-- The `k`-th power of `φ` carries the coordinate of index `n + k` to that of index `n`. -/
@[simp]
theorem pow_apply_inverseLimit_coe_add (x : φ.inverseLimit) (n k : ℕ) :
    (φ ^ k) ((x : ℕ → M) (n + k)) = (x : ℕ → M) n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_apply_eq_comp, ← add_assoc, apply_inverseLimit_coe_succ, ih]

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
  refine ⟨⟨fun n ↦ (Function.surjInv hφ)^[n] z, fun n ↦ ?_⟩, rfl⟩
  simp only [Function.iterate_succ_apply', Function.surjInv_eq hφ]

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

/-- A linear map intertwining `φ` and `ψ` acts coordinatewise on the inverse limits. -/
def inverseLimitMap (f : M →ₗ[R] N) (hf : f ∘ₗ φ = ψ ∘ₗ f) :
    φ.inverseLimit →ₗ[R] ψ.inverseLimit :=
  (f.compLeft ℕ).restrict fun x hx n ↦
    (LinearMap.congr_fun hf (x (n + 1))).symm.trans (congrArg f (hx n))

@[simp]
theorem coe_inverseLimitMap (f : M →ₗ[R] N) (hf : f ∘ₗ φ = ψ ∘ₗ f) (x : φ.inverseLimit) (n : ℕ) :
    (inverseLimitMap f hf x : ℕ → N) n = f ((x : ℕ → M) n) :=
  (rfl)

@[simp]
theorem inverseLimitMap_id :
    inverseLimitMap (φ := φ) (ψ := φ) LinearMap.id rfl = LinearMap.id :=
  (rfl)

theorem inverseLimitMap_comp (g : N →ₗ[R] P) (hg : g ∘ₗ ψ = χ ∘ₗ g) (f : M →ₗ[R] N)
    (hf : f ∘ₗ φ = ψ ∘ₗ f) :
    inverseLimitMap (φ := φ) (ψ := χ) (g ∘ₗ f)
      (by rw [LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hg, LinearMap.comp_assoc]) =
      inverseLimitMap g hg ∘ₗ inverseLimitMap f hf :=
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
