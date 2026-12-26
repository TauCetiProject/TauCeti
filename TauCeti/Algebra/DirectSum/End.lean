/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.Data.List.ProdOfFn

/-!
# Block endomorphisms of a direct sum

A single block is a linear map between two summands, extended by zero to the whole sum.
Multiplication composes matching blocks and vanishes at a mismatch.
-/

public section

open scoped DirectSum

namespace DirectSum.Block

noncomputable section

variable (R : Type*) [CommSemiring R] {ι : Type*} (M : ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Include one summand in the direct sum. -/
def inclusion (p : ι) : M p →ₗ[R] (⨁ i, M i) :=
  letI := Classical.decEq ι
  DirectSum.lof R _ M p

/-- The canonical inclusion agrees with Mathlib's inclusion for any decidable equality. -/
theorem inclusion_eq_lof [d : DecidableEq ι] (p : ι) :
    inclusion R M p = DirectSum.lof R ι M p := by
  -- The inclusion chooses classical decidable equality, which is unique.
  cases Subsingleton.elim d (Classical.decEq ι)
  rfl

/-- Projection retracts the corresponding inclusion. -/
@[simp]
theorem component_inclusion (p : ι) (x : M p) :
    DirectSum.component R ι M p (inclusion R M p x) = x := by
  classical
  simp [inclusion_eq_lof]

/-- Projection kills all other summands. -/
@[simp]
theorem component_inclusion_of_ne {p q : ι} (h : p ≠ q) (x : M p) :
    DirectSum.component R ι M q (inclusion R M p x) = 0 := by
  classical
  simp [inclusion_eq_lof, DirectSum.component.of, h]

/-- Extend a map between two summands by zero on the other summands. -/
def extend (p q : ι) :
    (M p →ₗ[R] M q) →ₗ[R] Module.End R (⨁ i, M i) where
  toFun f := inclusion R M q ∘ₗ f ∘ₗ DirectSum.component R ι M p
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Read the block from summand `p` to summand `q` of an endomorphism. -/
def restrict (p q : ι) :
    (Module.End R (⨁ i, M i)) →ₗ[R] (M p →ₗ[R] M q) where
  toFun f := DirectSum.component R ι M q ∘ₗ f ∘ₗ inclusion R M p
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- An extended block reads only the source coordinate and writes to the target. -/
@[simp]
theorem extend_apply (p q : ι) (f : M p →ₗ[R] M q) (x : ⨁ i, M i) :
    extend R M p q f x = inclusion R M q (f (DirectSum.component R ι M p x)) := (rfl)

/-- Evaluate a block by including the input and projecting the output. -/
@[simp]
theorem restrict_apply (p q : ι) (f : Module.End R (⨁ i, M i)) (x : M p) :
    restrict R M p q f x = DirectSum.component R ι M q (f (inclusion R M p x)) := (rfl)

/-- Reading the extended block recovers the original map. -/
@[simp]
theorem restrict_extend (p q : ι) (f : M p →ₗ[R] M q) :
    restrict R M p q (extend R M p q f) = f := by
  ext x
  simp

/-- Every other block of an extension is zero. -/
@[simp]
theorem restrict_extend_of_ne {p q p' q' : ι} (h : (p, q) ≠ (p', q'))
    (f : M p →ₗ[R] M q) : restrict R M p' q' (extend R M p q f) = 0 := by
  ext x
  by_cases hp : p' = p
  · subst p'
    have hq : q ≠ q' := fun e ↦ h (by rw [e])
    simp [hq]
  · simp [hp]

/-- Multiplication of blocks inserts the intermediate projection and inclusion. -/
theorem extend_mul_extend {p q q' r : ι}
    (g : M q' →ₗ[R] M r) (f : M p →ₗ[R] M q) :
    extend R M q' r g * extend R M p q f =
      extend R M p r (g ∘ₗ DirectSum.component R ι M q' ∘ₗ inclusion R M q ∘ₗ f) := by
  ext
  simp

/-- When the intermediate indices agree, multiplication composes the block maps. -/
@[simp]
theorem extend_mul_extend_same {p q r : ι}
    (g : M q →ₗ[R] M r) (f : M p →ₗ[R] M q) :
    extend R M q r g * extend R M p q f = extend R M p r (g ∘ₗ f) := by
  rw [extend_mul_extend R M]
  congr 1
  ext
  simp

/-- Blocks with mismatched intermediate indices multiply to zero. -/
@[simp]
theorem extend_mul_extend_of_ne {p q q' r : ι}
    (h : q ≠ q') (g : M q' →ₗ[R] M r) (f : M p →ₗ[R] M q) :
    extend R M q' r g * extend R M p q f = 0 := by
  rw [extend_mul_extend R M]
  have hz : g ∘ₗ DirectSum.component R ι M q' ∘ₗ inclusion R M q ∘ₗ f = 0 := by
    ext
    simp [h]
  rw [hz, map_zero]

/-- A nonempty product of blocks is supported on its two outer indices. -/
theorem exists_prod_extend_eq_extend {n : ℕ} (s t : Fin (n + 1) → ι)
    (f : ∀ i, M (s i) →ₗ[R] M (t i)) {p q : ι}
    (hs : s (Fin.last n) = p) (ht : t 0 = q) :
    ∃ g, (List.ofFn fun i ↦ extend R M (s i) (t i) (f i)).prod =
      extend R M p q g := by
  subst p q
  induction n with
  | zero => exact ⟨f 0, by simp [List.ofFn_succ]⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih (fun i ↦ s i.succ) (fun i ↦ t i.succ) (fun i ↦ f i.succ)
    refine ⟨f 0 ∘ₗ DirectSum.component R ι M (s 0) ∘ₗ
      inclusion R M (t (Fin.succ 0)) ∘ₗ g, ?_⟩
    rw [List.ofFn_succ, List.prod_cons, hg, extend_mul_extend R M]
    simp only [Fin.succ_last]

/-- A mismatch at any adjacent pair makes the product zero. -/
theorem prod_extend_eq_zero_of_ne {n : ℕ} (s t : Fin n → ι)
    (f : ∀ i, M (s i) →ₗ[R] M (t i))
    (i j : Fin n) (hij : j.val = i.val + 1) (hne : t j ≠ s i) :
    (List.ofFn fun k ↦ extend R M (s k) (t k) (f k)).prod = 0 := by
  rw [List.prod_ofFn_eq_take_mul_mul_drop _ hij.symm, extend_mul_extend_of_ne R M hne,
    mul_zero, zero_mul]

/-- A composable string of blocks multiplies to the block of the composite. -/
theorem prod_extend_eq_extend_compFin {n : ℕ} (X : Fin (n + 2) → ι)
    (f : ∀ i : Fin (n + 1), M (X i.succ) →ₗ[R] M (X i.castSucc)) :
    (List.ofFn fun i ↦ extend R M (X i.succ) (X i.castSucc) (f i)).prod =
      extend R M (X (Fin.last (n + 1))) (X 0)
        (LinearMap.compFin (fun k ↦ M (X k)) f) := by
  induction n with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    rw [LinearMap.compFin_succ, LinearMap.compFin_zero, LinearMap.comp_id]
    -- The sole map has source slot X (Fin.last 1) and target X 0 by reduction of
    -- succ and castSucc on Fin 1, respectively.
    rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    refine (congrArg (fun g ↦ extend R M _ _ (f 0) * g)
      (ih (fun i ↦ X i.succ) (fun i ↦ f i.succ))).trans ?_
    rw [extend_mul_extend_same R M, LinearMap.compFin_succ (n := n + 1)]
    simp only [Fin.succ_last, Fin.castSucc_zero, Nat.succ_eq_add_one]
    -- The shifted family and its module instances now agree by beta reduction.
    rfl

end

end DirectSum.Block
