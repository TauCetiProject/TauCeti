/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-!
# Path sums for rectangular linear kernels

A kernel has one linear map for each pair of indices at successive stages. Both the index
set and the coefficient module can change from stage to stage. Iterating the finite-sum
operators of the kernels gives a sum over paths, with one composite of entries per path.
-/

public section

namespace TauCeti

variable {R : Type*} [Semiring R]

/-- Apply a sequence of linear kernels from the last stage to the first, summing at each
intermediate index and at the input index. -/
noncomputable def linearKernelChain : {n : ℕ} → (A V : Fin (n + 1) → Type*) →
    [∀ i : Fin n, Fintype (A i.succ)] → [∀ i, AddCommMonoid (V i)] → [∀ i, Module R (V i)] →
    (∀ i : Fin n, Matrix (A i.castSucc) (A i.succ) (V i.succ →ₗ[R] V i.castSucc)) →
    (A (Fin.last n) → V (Fin.last n)) → A 0 → V 0
  | 0, _, _, _, _, _, _, v, j => v j
  | n + 1, A, V, _, _, _, K, v, j =>
    ∑ k, K 0 j k (@linearKernelChain n (A ∘ Fin.succ) (V ∘ Fin.succ)
      (fun i ↦ inferInstanceAs (Fintype (A i.succ.succ)))
      (fun i ↦ inferInstanceAs (AddCommMonoid (V i.succ)))
      (fun i ↦ inferInstanceAs (Module R (V i.succ))) (fun i ↦ K i.succ) v k)

/-- Apply the entries of a sequence of linear kernels selected by a single path. The
path specifies every index including the first and the last. -/
def linearKernelPath : {n : ℕ} → (A V : Fin (n + 1) → Type*) →
    [∀ i, AddCommMonoid (V i)] → [∀ i, Module R (V i)] →
    (∀ i : Fin n, Matrix (A i.castSucc) (A i.succ) (V i.succ →ₗ[R] V i.castSucc)) →
    (A (Fin.last n) → V (Fin.last n)) → (∀ i, A i) → V 0
  | 0, _, _, _, _, _, v, w => v (w 0)
  | n + 1, A, V, _, _, K, v, w =>
    K 0 (w 0) (w (Fin.succ 0)) (@linearKernelPath n (A ∘ Fin.succ) (V ∘ Fin.succ)
      (fun i ↦ inferInstanceAs (AddCommMonoid (V i.succ)))
      (fun i ↦ inferInstanceAs (Module R (V i.succ))) (fun i ↦ K i.succ) v (fun i ↦ w i.succ))

variable {n : ℕ} {A V : Fin (n + 1) → Type*} [∀ i : Fin n, Fintype (A i.succ)]
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]

/-- An empty kernel chain returns the input at the requested index. -/
@[simp] theorem linearKernelChain_zero {A V : Fin 1 → Type*} [∀ i : Fin 0, Fintype (A i.succ)]
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    (K : ∀ i : Fin 0, Matrix (A i.castSucc) (A i.succ) (V i.succ →ₗ[R] V i.castSucc))
    (v : A 0 → V 0) (j : A 0) : linearKernelChain A V K v j = v j := (rfl)

/-- A path with no edges evaluates the input at its only vertex. -/
@[simp] theorem linearKernelPath_zero {A V : Fin 1 → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    (K : ∀ i : Fin 0, Matrix (A i.castSucc) (A i.succ) (V i.succ →ₗ[R] V i.castSucc))
    (v : A 0 → V 0) (w : ∀ i, A i) : linearKernelPath A V K v w = v (w 0) := (rfl)

/-- The first kernel acts on the tail by summing over the next index. -/
theorem linearKernelChain_succ {A V : Fin (n + 2) → Type*}
    [∀ i : Fin (n + 1), Fintype (A i.succ)]
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    (K : ∀ i : Fin (n + 1), Matrix (A i.castSucc) (A i.succ) (V i.succ →ₗ[R] V i.castSucc))
    (v : A (Fin.last (n + 1)) → V (Fin.last (n + 1))) (j : A 0) :
    linearKernelChain A V K v j =
      ∑ k : A (Fin.succ 0), K 0 j k
        (@linearKernelChain R _ n (A ∘ Fin.succ) (V ∘ Fin.succ) (fun i ↦ inferInstanceAs
          (Fintype (A i.succ.succ))) (fun i ↦ inferInstanceAs (AddCommMonoid (V i.succ)))
          (fun i ↦ inferInstanceAs (Module R (V i.succ))) (fun i ↦ K i.succ) v k) := (rfl)

/-- Along a path the first kernel acts by just the entry selected by its first two vertices. -/
theorem linearKernelPath_succ {A V : Fin (n + 2) → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    (K : ∀ i : Fin (n + 1), Matrix (A i.castSucc) (A i.succ) (V i.succ →ₗ[R] V i.castSucc))
    (v : A (Fin.last (n + 1)) → V (Fin.last (n + 1))) (w : ∀ i, A i) :
    linearKernelPath A V K v w = K 0 (w 0) (w (Fin.succ 0))
      (@linearKernelPath R _ n (A ∘ Fin.succ) (V ∘ Fin.succ)
        (fun i ↦ inferInstanceAs (AddCommMonoid (V i.succ)))
        (fun i ↦ inferInstanceAs (Module R (V i.succ))) (fun i ↦ K i.succ) v (fun i ↦ w i.succ)) :=
  (rfl)

/-- Iterating linear kernels equals summing the pathwise composites at a fixed output index. -/
theorem linearKernelChain_eq_sum_path
    (K : ∀ i : Fin n, Matrix (A i.castSucc) (A i.succ) (V i.succ →ₗ[R] V i.castSucc))
    (v : A (Fin.last n) → V (Fin.last n)) (j : A 0) :
    linearKernelChain A V K v j =
      ∑ w : ∀ i : Fin n, A i.succ, linearKernelPath A V K v (Fin.cons j w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let (i : Fin (n + 1)) : Fintype ((A ∘ Fin.succ) i) := inferInstanceAs (Fintype (A i.succ))
    let (i : Fin n) : Fintype ((A ∘ Fin.succ) i.succ) := inferInstanceAs (Fintype (A i.succ.succ))
    let (i : Fin (n + 1)) : AddCommMonoid ((V ∘ Fin.succ) i) :=
      inferInstanceAs (AddCommMonoid (V i.succ))
    let (i : Fin (n + 1)) : Module R ((V ∘ Fin.succ) i) := inferInstanceAs (Module R (V i.succ))
    let e := Fin.consEquiv (A ∘ Fin.succ)
    have h := e.sum_comp (fun w ↦ linearKernelPath A V K v (Fin.cons j w))
    rw [Fintype.sum_prod_type] at h
    refine Eq.trans ?_ h
    rw [linearKernelChain_succ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ih, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [e, linearKernelPath_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rfl

end TauCeti
