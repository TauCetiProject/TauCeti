/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Kernel and cokernel of a cyclic difference system

For an endomorphism `T` of a module `M` and a scalar `u`, the operator `cyclicDifference T u n`
on `Fin (n + 1) → M` sends `x` to `(u • T x_n, T x_0, …, T x_{n-1})`. Eliminating the
noninitial coordinates identifies its fixed vectors with the fixed vectors of `u • T ^ (n + 1)`
on `M`. This reduces degree zero of a difference system with a cyclic vector to a single
coordinate. The cokernels of the two operators minus the identity are identified in the same way.

## Main results

* `Module.End.cyclicDifference`: the operator `x ↦ (u • T x_n, T x_0, …, T x_{n-1})`.
* `Module.End.mem_ker_cyclicDifference_sub_one_iff`: coordinates of its fixed vectors.
* `Module.End.mem_ker_smul_pow_sub_one_iff`: fixed vectors of `u • T ^ (n + 1)` on `M`.
* `Module.End.eq_pow_apply_zero_of_mem_ker_cyclicDifference_sub_one`: a fixed vector consists
  of the iterates of its first coordinate.
* `Module.End.cyclicFixedEquiv`: the linear equivalence `ker (F - 1) ≃ₗ ker (u • T ^ (n + 1) - 1)`
  given by the first coordinate, with inverse `y ↦ (T ^ i y)ᵢ`.
* `Module.End.cyclicCokerEquiv`: the linear equivalence between the cokernels of the same operators,
  whose inverse is induced by `m ↦ (m, 0, …, 0)`.
* `Module.End.cyclicDifference_sub_one_surjective_iff`: one operator is surjective exactly when the
  other is.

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
  rw [h, pow_succ', mul_apply_eq_comp]

/-- A vector fixed by `cyclicDifference T u n` consists of the iterates of its first
coordinate. -/
theorem eq_pow_apply_zero_of_mem_ker_cyclicDifference_sub_one {x : Fin (n + 1) → M}
    (hx : x ∈ LinearMap.ker (T.cyclicDifference u n - 1)) (i : Fin (n + 1)) :
    x i = (T ^ (i : ℕ)) (x 0) := by
  have h := ((mem_ker_cyclicDifference_sub_one_iff T u n).1 hx).2
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [h j, ih, Fin.val_castSucc, Fin.val_succ, pow_succ', mul_apply_eq_comp]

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
  · simp only [Fin.val_succ, Fin.val_castSucc, pow_succ', mul_apply_eq_comp]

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

/-- In the cokernel of `cyclicDifference T u n - 1`, a vector supported in the coordinate `i` can be
moved to the first coordinate by applying `u • T ^ (n + 1 - i)`. -/
private theorem mk_single_zero_eq_mk_single (i : Fin (n + 1)) (m : M) :
    (LinearMap.range (T.cyclicDifference u n - 1)).mkQ
        (Pi.single 0 ((u • T ^ (n + 1 - (i : ℕ))) m)) =
      (LinearMap.range (T.cyclicDifference u n - 1)).mkQ (Pi.single i m) := by
  -- `(F - 1) (single j m)` is the difference of the two vectors in each of the following steps.
  have hstep {j j' : Fin (n + 1)} {m m' : M}
      (h : T.cyclicDifference u n (Pi.single j m) = Pi.single j' m') :
      (LinearMap.range (T.cyclicDifference u n - 1)).mkQ (Pi.single j' m') =
        (LinearMap.range (T.cyclicDifference u n - 1)).mkQ (Pi.single j m) := by
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ⟨Pi.single j m, by simp [h]⟩
  induction i using Fin.reverseInduction generalizing m with
  | last =>
    refine hstep (funext fun k ↦ ?_)
    induction k using Fin.cases with
    | zero => simp
    | succ k => simp
  | cast i ih =>
    have he : n + 1 - (i.castSucc : ℕ) = n + 1 - (i.succ : ℕ) + 1 := by
      rw [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [he, pow_succ, ← smul_mul_assoc, mul_apply_eq_comp, ih]
    refine hstep (funext fun k ↦ ?_)
    induction k using Fin.cases with
    | zero => simp [(Fin.succ_ne_zero i).symm]
    | succ k => simp [Pi.single_apply, apply_ite T]

private theorem range_cyclicDifference_sub_one_le_comap :
    LinearMap.range (T.cyclicDifference u n - 1) ≤
      (LinearMap.range (u • T ^ (n + 1) - 1)).comap
        (∑ i : Fin (n + 1), (u • T ^ (n + 1 - (i : ℕ))) ∘ₗ LinearMap.proj i) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨u • T (x (Fin.last n)), ?_⟩
  -- After splitting off the first and the last term, the two sums over `Fin n` cancel.
  have h : ∑ i : Fin (n + 1), (u • T ^ (n + 1 - (i : ℕ))) (T.cyclicDifference u n x i) =
      (u • T ^ (n + 1)) (u • T (x (Fin.last n))) +
        ∑ i : Fin n, (u • T ^ (n + 1 - (i.castSucc : ℕ))) (x i.castSucc) := by
    rw [Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have he : n + 1 - (i.castSucc : ℕ) = n + 1 - (i.succ : ℕ) + 1 := by
      rw [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [he, pow_succ, cyclicDifference_apply_succ, ← smul_mul_assoc, mul_apply_eq_comp]
  simp only [LinearMap.sub_apply, map_sub, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, h, one_apply_eq_self]
  rw [Fin.sum_univ_castSucc (fun i ↦ (u • T ^ (n + 1 - (i : ℕ))) (x i))]
  simp only [Fin.val_last, Nat.add_sub_cancel_left, pow_one, LinearMap.smul_apply]
  abel

private theorem range_smul_pow_sub_one_le_comap :
    LinearMap.range (u • T ^ (n + 1) - 1) ≤
      (LinearMap.range (T.cyclicDifference u n - 1)).comap (LinearMap.single R (fun _ ↦ M) 0) := by
  rintro _ ⟨m, rfl⟩
  rw [Submodule.mem_comap, ← Submodule.ker_mkQ (LinearMap.range _), LinearMap.mem_ker,
    LinearMap.sub_apply, map_sub, map_sub, sub_eq_zero]
  exact mk_single_zero_eq_mk_single T u n 0 m

/-- **Cyclic elimination in degree one.** The cokernel of `cyclicDifference T u n - 1` is the
cokernel of `u • T ^ (n + 1) - 1`: the class of `y` corresponds to the class of
`∑ i, u • T ^ (n + 1 - i) y_i`, and the class of `m` to the class of `(m, 0, …, 0)`. -/
def cyclicCokerEquiv :
    ((Fin (n + 1) → M) ⧸ LinearMap.range (T.cyclicDifference u n - 1)) ≃ₗ[R]
      M ⧸ LinearMap.range (u • T ^ (n + 1) - 1) :=
  .ofLinearMap (Submodule.mapQ _ _ _ (range_cyclicDifference_sub_one_le_comap T u n))
    (Submodule.mapQ _ _ _ (range_smul_pow_sub_one_le_comap T u n))
    (Submodule.linearMap_qext _ <| LinearMap.ext fun m ↦
      (Submodule.Quotient.eq _).2 ⟨m, by simp [Fin.sum_univ_succ]⟩)
    (Submodule.linearMap_qext _ <| LinearMap.pi_ext fun i m ↦ by
      have h : (∑ j : Fin (n + 1), (u • T ^ (n + 1 - (j : ℕ))) ∘ₗ LinearMap.proj j)
          (Pi.single i m) = (u • T ^ (n + 1 - (i : ℕ))) m := by
        rw [LinearMap.sum_apply, Fintype.sum_eq_single i fun j hj ↦ by simp [hj]]
        simp
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.mapQ_apply, h, Submodule.mapQ_apply]
      exact mk_single_zero_eq_mk_single T u n i m)

@[simp]
theorem cyclicCokerEquiv_mk (y : Fin (n + 1) → M) :
    cyclicCokerEquiv T u n (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (∑ i : Fin (n + 1), u • (T ^ (n + 1 - (i : ℕ))) (y i)) := by
  simp [cyclicCokerEquiv]

@[simp]
theorem cyclicCokerEquiv_symm_mk (m : M) :
    (cyclicCokerEquiv T u n).symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (Pi.single 0 m) := (rfl)

/-- `cyclicDifference T u n - 1` is surjective exactly when `u • T ^ (n + 1) - 1` is. -/
theorem cyclicDifference_sub_one_surjective_iff :
    Function.Surjective (T.cyclicDifference u n - 1 : Module.End R (Fin (n + 1) → M)) ↔
      Function.Surjective (u • T ^ (n + 1) - 1 : Module.End R M) := by
  rw [← LinearMap.range_eq_top, ← LinearMap.range_eq_top,
    ← Submodule.Quotient.subsingleton_iff, ← Submodule.Quotient.subsingleton_iff]
  exact (cyclicCokerEquiv T u n).toEquiv.subsingleton_congr

end Ring

end Module.End
