/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Insertion

/-!
# Insertion bounds from vanishing on a block of letters

The insertion formula preceding Lemma 5.3 in Koenig–Külshammer–Ovsienko, *Quasi-hereditary
algebras, exact Borel subalgebras, A-infinity-categories and boxes*, §5.2 (arXiv:1305.2315),
motivates a finiteness bound for any linear map on words that kills a long enough run of a
fixed letter. We use `TauCeti.TensorWords.insertions_cons` to count insertions in the first
gap and recurse on the remaining word.
-/

public section

namespace TauCeti.TensorWords

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

-- Extend vanishing on pure words with a given prefix to arbitrary suffixes.
private theorem apply_cons_pow_eq_zero_of_prefix {a : M} {k : ℕ} (f : TensorWords R M →ₗ[R] N)
    (hf : ∀ {m : ℕ} (x : Fin m → M), k ≤ m → (∀ i : Fin m, i.val < k → x i = a) →
      f (of R M m (PiTensorProduct.tprod R x)) = 0)
    (w : TensorWords R M) : f ((cons R M a ^ k) w) = 0 := by
  induction k generalizing f with
  | zero =>
    have h : f = 0 := linearMap_ext R M fun _ x ↦ hf x (Nat.zero_le _) (by simp)
    rw [h, LinearMap.zero_apply]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    refine ih (f ∘ₗ cons R M a) ?_
    intro m x hm hx
    rw [LinearMap.comp_apply, cons_of_tprod]
    refine hf _ (Nat.succ_le_succ hm) ?_
    intro i hi
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact hx i (Nat.lt_of_succ_lt_succ hi)

private def VanishesOnBlock (f : TensorWords R M →ₗ[R] N) (a : M) (k : ℕ) : Prop :=
  ∀ {m : ℕ} (x : Fin m → M) (s : ℕ), s + k ≤ m →
    (∀ i : Fin m, s ≤ i.val → i.val < s + k → x i = a) →
    f (of R M m (PiTensorProduct.tprod R x)) = 0

-- Prepending any letter shifts the starting position of a block in the remaining word.
private theorem VanishesOnBlock.comp_cons {a : M} {k : ℕ} {f : TensorWords R M →ₗ[R] N}
    (h : VanishesOnBlock f a k) (b : M) : VanishesOnBlock (f ∘ₗ cons R M b) a k := by
  intro m x s hs hx
  rw [LinearMap.comp_apply, cons_of_tprod]
  refine h _ (s + 1) (by omega) ?_
  intro i hi hi'
  cases i using Fin.cases with
  | zero => simp at hi
  | succ i =>
    rw [Fin.val_succ] at hi hi'
    exact hx i (by omega) (by omega)

private theorem VanishesOnBlock.comp_cons_pow {a : M} {k : ℕ} {f : TensorWords R M →ₗ[R] N}
    (h : VanishesOnBlock f a k) (j : ℕ) : VanishesOnBlock (f ∘ₗ cons R M a ^ j) a k := by
  induction j with
  | zero => rw [pow_zero]; exact h
  | succ j ih =>
    rw [pow_succ]
    exact ih.comp_cons a

/-- If a linear map on words kills every word containing a block of `k + 1` copies of `a`,
it kills the sum inserting more than `(n + 1) * k` copies of `a` into a word of length `n`.
Indeed at least one of the `n + 1` gaps then receives a full block. -/
theorem apply_insertions_of_eq_zero_of_block {a : M} {k n t : ℕ} (f : TensorWords R M →ₗ[R] N)
    (hf : ∀ {m : ℕ} (x : Fin m → M) (s : ℕ), s + (k + 1) ≤ m →
      (∀ i : Fin m, s ≤ i.val → i.val < s + (k + 1) → x i = a) →
      f (of R M m (PiTensorProduct.tprod R x)) = 0)
    (ht : (n + 1) * k < t) (z : TensorPower R n M) :
    f (insertions R a t (of R M n z)) = 0 := by
  induction z using PiTensorProduct.induction_on with
  | add z w hz hw => rw [map_add, map_add, map_add, hz, hw, add_zero]
  | smul_tprod r y =>
    rw [map_smul, map_smul, map_smul]
    suffices f (insertions R a t (of R M n (PiTensorProduct.tprod R y))) = 0 by
      rw [this, smul_zero]
    induction n generalizing f t with
    | zero =>
      rw [Subsingleton.elim y fun i ↦ i.elim0, ← one_eq_of_zero,
        insertions_apply_one, cons_pow_apply_one_eq_of]
      exact hf _ 0 (by simpa using ht) (by simp)
    | succ n ih =>
      rw [← Fin.cons_self_tail y, ← cons_of_tprod, insertions_cons, map_sum]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [Nat.succ_mul] at ht
      by_cases h : k < p.1
      · refine apply_cons_pow_eq_zero_of_prefix f ?_ _
        intro m x hm hx
        refine hf x 0 (by omega) ?_
        exact fun i _ hi ↦ hx i (by omega)
      · have hb : VanishesOnBlock f a (k + 1) := hf
        refine ih (f := (f ∘ₗ cons R M a ^ p.1) ∘ₗ cons R M (y 0)) (t := p.2)
          (VanishesOnBlock.comp_cons (hb.comp_cons_pow p.1) (y 0)) ?_ (Fin.tail y)
        omega

end TauCeti.TensorWords
