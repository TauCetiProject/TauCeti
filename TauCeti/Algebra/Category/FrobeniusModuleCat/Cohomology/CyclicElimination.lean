/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Fixed vectors of a cyclic difference system

For an endomorphism `T` of a module `M` and a scalar `u`, the operator `cyclicDifference T u n`
on `Fin (n + 1) → M` sends `x` to `(u • T x_n, T x_0, …, T x_{n-1})`. Eliminating the
noninitial coordinates identifies its fixed vectors with the fixed vectors of `u • T ^ (n + 1)`
on `M`. This reduces degree zero of a difference system with a cyclic vector to a single
coordinate.

## Main results

* `Module.End.cyclicDifference`: the operator `x ↦ (u • T x_n, T x_0, …, T x_{n-1})`.
* `Module.End.mem_ker_cyclicDifference_sub_one_iff`: coordinates of its fixed vectors.
* `Module.End.mem_ker_smul_pow_sub_one_iff`: fixed vectors of `u • T ^ (n + 1)` on `M`.
* `Module.End.eq_pow_apply_zero_of_mem_ker_cyclicDifference_sub_one`: a fixed vector consists
  of the iterates of its first coordinate.
* `Module.End.cyclicFixedEquiv`: the linear equivalence `ker (F - 1) ≃ₗ ker (u • T ^ (n + 1) - 1)`
  given by the first coordinate, with inverse `y ↦ (T ^ i y)ᵢ`.

## References

L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
arXiv:2102.13459 (2021), Section II.2.
-/

public section

namespace Module.End

section Semiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  (T : Module.End R M) (u : R) (n : ℕ)

/-- The operator `x ↦ (u • T x_n, T x_0, …, T x_{n-1})` on `Fin (n + 1) → M`. -/
def cyclicDifference : (Fin (n + 1) → M) →ₗ[R] (Fin (n + 1) → M) where
  toFun x := Fin.cons (α := fun _ => M) (u • T (x (Fin.last n))) fun i => T (x i.castSucc)
  map_add' x y := by
    funext i
    induction i using Fin.cases with
    | zero => simp [smul_add]
    | succ j => simp
  map_smul' m x := by
    funext i
    induction i using Fin.cases with
    | zero => simp [smul_comm u m]
    | succ j => simp

/-- The first coordinate of `cyclicDifference T u n x` is `u • T x_n`. -/
@[simp]
theorem cyclicDifference_apply_zero (x : Fin (n + 1) → M) :
    T.cyclicDifference u n x 0 = u • T (x (Fin.last n)) := by
  simp [cyclicDifference]

/-- The coordinate `i + 1` of `cyclicDifference T u n x` is `T x_i`. -/
@[simp]
theorem cyclicDifference_apply_succ (x : Fin (n + 1) → M) (i : Fin n) :
    T.cyclicDifference u n x i.succ = T (x i.castSucc) := by
  simp [cyclicDifference]

private theorem pow_succ_apply (j : ℕ) (z : M) : (T ^ (j + 1)) z = T ((T ^ j) z) := by
  rw [pow_succ', mul_apply_eq_comp]

end Semiring

section Ring

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (T : Module.End R M) (u : R) (n : ℕ)

/-- The coordinates of a vector fixed by `cyclicDifference T u n`. -/
theorem mem_ker_cyclicDifference_sub_one_iff {x : Fin (n + 1) → M} :
    x ∈ LinearMap.ker (T.cyclicDifference u n - 1) ↔
      x 0 = u • T (x (Fin.last n)) ∧ ∀ i : Fin n, x i.succ = T (x i.castSucc) := by
  have h : x ∈ LinearMap.ker (T.cyclicDifference u n - 1) ↔ T.cyclicDifference u n x = x := by
    simp [sub_eq_zero]
  rw [h]
  constructor
  · intro hx
    refine ⟨?_, fun i => ?_⟩
    · have h0 := congrFun hx 0
      rw [cyclicDifference_apply_zero] at h0
      exact h0.symm
    · have h1 := congrFun hx i.succ
      rw [cyclicDifference_apply_succ] at h1
      exact h1.symm
  · rintro ⟨h0, hs⟩
    funext i
    induction i using Fin.cases with
    | zero => rw [cyclicDifference_apply_zero]; exact h0.symm
    | succ j => rw [cyclicDifference_apply_succ]; exact (hs j).symm

/-- A vector is fixed by `u • T ^ (n + 1)` exactly when `u • T (T ^ n y) = y`. -/
theorem mem_ker_smul_pow_sub_one_iff {y : M} :
    y ∈ LinearMap.ker (u • T ^ (n + 1) - 1) ↔ u • T ((T ^ n) y) = y := by
  have h : y ∈ LinearMap.ker (u • T ^ (n + 1) - 1) ↔ u • (T ^ (n + 1)) y = y := by
    simp [sub_eq_zero]
  rw [h, pow_succ_apply]

/-- A vector fixed by `cyclicDifference T u n` consists of the iterates of its first
coordinate. -/
theorem eq_pow_apply_zero_of_mem_ker_cyclicDifference_sub_one {x : Fin (n + 1) → M}
    (hx : x ∈ LinearMap.ker (T.cyclicDifference u n - 1)) (i : Fin (n + 1)) :
    x i = (T ^ (i : ℕ)) (x 0) := by
  have h := ((mem_ker_cyclicDifference_sub_one_iff T u n).1 hx).2
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [h j, ih]
    -- the coordinates `j.castSucc` and `j.succ` have values `j` and `j + 1`
    exact (pow_succ_apply T (j : ℕ) (x 0)).symm

private theorem apply_zero_mem_ker_smul_pow_sub_one {x : Fin (n + 1) → M}
    (hx : x ∈ LinearMap.ker (T.cyclicDifference u n - 1)) :
    x 0 ∈ LinearMap.ker (u • T ^ (n + 1) - 1) := by
  have h0 := ((mem_ker_cyclicDifference_sub_one_iff T u n).1 hx).1
  -- the coordinate `Fin.last n` has value `n`
  have hl : x (Fin.last n) = (T ^ n) (x 0) :=
    eq_pow_apply_zero_of_mem_ker_cyclicDifference_sub_one T u n hx (Fin.last n)
  rw [mem_ker_smul_pow_sub_one_iff, ← hl]
  exact h0.symm

private theorem pow_apply_mem_ker_cyclicDifference_sub_one {y : M}
    (hy : y ∈ LinearMap.ker (u • T ^ (n + 1) - 1)) :
    (fun i : Fin (n + 1) => (T ^ (i : ℕ)) y) ∈ LinearMap.ker (T.cyclicDifference u n - 1) := by
  rw [mem_ker_smul_pow_sub_one_iff] at hy
  rw [mem_ker_cyclicDifference_sub_one_iff]
  refine ⟨?_, fun i => ?_⟩
  · simpa using hy.symm
  · -- the coordinates `i.succ` and `i.castSucc` have values `i + 1` and `i`
    change (T ^ ((i : ℕ) + 1)) y = T ((T ^ (i : ℕ)) y)
    exact pow_succ_apply T (i : ℕ) y

/-- **Cyclic elimination.** The first coordinate identifies the fixed vectors of
`cyclicDifference T u n` with the fixed vectors of `u • T ^ (n + 1)`. -/
def cyclicFixedEquiv :
    LinearMap.ker (T.cyclicDifference u n - 1) ≃ₗ[R] LinearMap.ker (u • T ^ (n + 1) - 1) where
  toFun x := ⟨x.val 0, apply_zero_mem_ker_smul_pow_sub_one T u n x.property⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)
  invFun y := ⟨fun i => (T ^ (i : ℕ)) y.val,
    pow_apply_mem_ker_cyclicDifference_sub_one T u n y.property⟩
  left_inv x :=
    Subtype.ext <| funext fun i =>
      (eq_pow_apply_zero_of_mem_ker_cyclicDifference_sub_one T u n x.property i).symm
  right_inv y := Subtype.ext (by simp)

/-- The image of a fixed vector under `cyclicFixedEquiv` is its first coordinate. -/
@[simp]
theorem cyclicFixedEquiv_apply (x : LinearMap.ker (T.cyclicDifference u n - 1)) :
    (cyclicFixedEquiv T u n x : M) = (x : Fin (n + 1) → M) 0 := (rfl)

/-- The coordinate `i` of the preimage of `y` under `cyclicFixedEquiv` is `T ^ i y`. -/
@[simp]
theorem cyclicFixedEquiv_symm_apply (y : LinearMap.ker (u • T ^ (n + 1) - 1))
    (i : Fin (n + 1)) :
    ((cyclicFixedEquiv T u n).symm y : Fin (n + 1) → M) i = (T ^ (i : ℕ)) (y : M) := (rfl)

end Ring

end Module.End
