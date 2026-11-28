/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.SieveSystem.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Iterating entry estimates in a sieve system

A sampled prefix is followed by a fixed tail. Appending a sample on each side of a pairing
extends the prefix by one, so a one-entry sampling bound can be iterated. At the last entry
only equal samples are summed and the sample family may be different from the earlier ones.
The result keeps the product of the sampling constants and the sum of the normalized errors.

The iteration follows the mathematical argument of `New.Filling.sieve` in
`grh/src/New/Spanning/MainTerm/GlobalSieve.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open Finset Function MeasureTheory

namespace TauCeti.SieveSystem

variable {A U : Type*}

/-- A head whose first `i` entries are the samples selected by `p`, and whose remaining entries
are taken from `tail`. The sampling map can vary with the position. -/
def sampledHead (a : ℕ → A → U) {i : ℕ} (p : Fin i → A) (tail : ℕ → U) (j : ℕ) : U :=
  if h : j < i then a j (p ⟨j, h⟩) else tail j

/-- Inside the sampled prefix, a head takes the prescribed sample. -/
@[simp] theorem sampledHead_apply_lt (a : ℕ → A → U) {i : ℕ} (p : Fin i → A)
    (tail : ℕ → U) {j : ℕ} (hj : j < i) : sampledHead a p tail j = a j (p ⟨j, hj⟩) := by
  simp [sampledHead, hj]

/-- Beyond the sampled prefix, a head agrees with its tail. -/
@[simp] theorem sampledHead_apply_ge (a : ℕ → A → U) {i : ℕ} (p : Fin i → A)
    (tail : ℕ → U) {j : ℕ} (hj : i ≤ j) : sampledHead a p tail j = tail j := by
  simp [sampledHead, not_lt.mpr hj]

/-- Appending a sample overwrites just the first entry of the tail. -/
@[simp] theorem sampledHead_snoc (a : ℕ → A → U) {i : ℕ} (p : Fin i → A) (x : A)
    (tail : ℕ → U) :
    sampledHead a (Fin.snoc p x) tail = update (sampledHead a p tail) i (a i x) := by
  funext j
  rcases lt_trichotomy j i with hj | h | hj
  · have hj' : j < i + 1 := by omega
    rw [update_of_ne hj.ne, sampledHead_apply_lt _ _ _ hj, sampledHead_apply_lt _ _ _ hj']
    have he := Fin.snoc_castSucc (α := fun _ : Fin (i + 1) ↦ A) x p ⟨j, hj⟩
    exact congrArg (a j) he
  · subst j
    rw [update_self, sampledHead_apply_lt _ _ _ (Nat.lt_succ_self i)]
    exact congrArg (a i) (Fin.snoc_last (α := fun _ : Fin (i + 1) ↦ A) x p)
  · rw [update_of_ne hj.ne', sampledHead_apply_ge _ _ _ hj.le, sampledHead_apply_ge _ _ _ hj]

variable [Fintype A]

/-- The sum of the stage `i` pairing over independently sampled prefixes on the two sides,
with fixed tails. -/
noncomputable def prefixSum (J : ℕ → (ℕ → U) → (ℕ → U) → ℂ) (a : ℕ → A → U)
    (i : ℕ) (p q : ℕ → U) : ℝ :=
  (∑ x : Fin i → A, ∑ y : Fin i → A, J i (sampledHead a x p) (sampledHead a y q)).re

/-- The prefix sum takes the real part after summing all pairs of sampled heads. -/
theorem prefixSum_def (J : ℕ → (ℕ → U) → (ℕ → U) → ℂ) (a : ℕ → A → U)
    (i : ℕ) (p q : ℕ → U) :
    prefixSum J a i p q =
      (∑ x : Fin i → A, ∑ y : Fin i → A, J i (sampledHead a x p) (sampledHead a y q)).re := (rfl)

/-- With empty prefixes, the sum is just the bottom pairing of the given heads. -/
@[simp] theorem prefixSum_zero (J : ℕ → (ℕ → U) → (ℕ → U) → ℂ) (a : ℕ → A → U)
    (p q : ℕ → U) : prefixSum J a 0 p q = (J 0 p q).re := by
  have h (f : Fin 0 → A) (tail : ℕ → U) : sampledHead a f tail = tail :=
    funext fun j ↦ sampledHead_apply_ge a f tail (Nat.zero_le j)
  simp [prefixSum_def, h]

/-- The next prefix sum can be read with its last samples on the outside. This is the form
for applying an entry estimate to the pairs of heads from the preceding stage. -/
theorem prefixSum_succ (J : ℕ → (ℕ → U) → (ℕ → U) → ℂ) (a : ℕ → A → U)
    (i : ℕ) (p q : ℕ → U) :
    prefixSum J a (i + 1) p q =
      (∑ s : A, ∑ t : A, ∑ x : Fin i → A, ∑ y : Fin i → A,
        J (i + 1) (update (sampledHead a x p) i (a i s))
          (update (sampledHead a y q) i (a i t))).re := by
  rw [prefixSum_def]
  let e := Fin.snocEquiv fun _ : Fin (i + 1) ↦ A
  rw [← e.sum_comp]
  simp_rw [← e.sum_comp (fun y ↦ J (i + 1) _ (sampledHead a y q)), Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_comm]
  simp only [e, Fin.snocEquiv_apply, sampledHead_snoc]

/-- Iterate ordinary entry bounds through a prefix of length `n`. The normalized error `ε i`
contributes `ε i` times the product of all sampling constants through `i` to the new sum.
Nonnegative sampling constants may vanish. -/
theorem prefixSum_le {J : ℕ → (ℕ → U) → (ℕ → U) → ℂ} (a : ℕ → A → U)
    (p q : ℕ → U) (P ε : ℕ → ℝ) {En : ℝ} {n : ℕ} (hbot : (J 0 p q).re ≤ En)
    (hP : ∀ i < n, 0 ≤ P i)
    (hstep : ∀ i < n, prefixSum J a (i + 1) p q ≤
      P i * (prefixSum J a i p q + (∏ j ∈ range i, P j) * ε i)) :
    prefixSum J a n p q ≤ (∏ j ∈ range n, P j) * (En + ∑ j ∈ range n, ε j) := by
  induction n with
  | zero => simpa using hbot
  | succ i ih =>
    have hprev := ih (fun j hj ↦ hP j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    calc
      _ ≤ P i * (prefixSum J a i p q + (∏ j ∈ range i, P j) * ε i) :=
        hstep i (Nat.lt_succ_self i)
      _ ≤ P i * ((∏ j ∈ range i, P j) * (En + ∑ j ∈ range i, ε j) +
          (∏ j ∈ range i, P j) * ε i) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hprev _) (hP i (Nat.lt_succ_self i))
      _ = _ := by rw [prod_range_succ, sum_range_succ]; ring

variable {C : Type*} [Ring C] [MeasureSpace C] [TopologicalSpace U]
  {u : C → U} {ι : U → C} {n : ℕ} {J : ℕ → (ℕ → U) → (ℕ → U) → ℂ}
  {ψ : C → ℂ} {En : ℝ} {Λ : ℕ → (ℕ → U) → ℝ} {β : C → ℝ}

/-- Iterate all entry bounds, taking only equal samples at the last position. The terminal
sampling family `b` need not coincide with that used for the prefixes. -/
theorem re_sum_diagonal_last_le (K : SieveSystem u ι n J ψ En Λ β) (a : ℕ → A → U)
    (p : ℕ → U) {B : Type*} [Fintype B] (b : B → U) (P ε : ℕ → ℝ)
    (hP : ∀ i ≤ n, 0 ≤ P i)
    (hstep : ∀ i < n, prefixSum J a (i + 1) p p ≤
      P i * (prefixSum J a i p p + (∏ j ∈ range i, P j) * ε i))
    (hlast : (∑ t : B, ∑ x : Fin n → A, ∑ y : Fin n → A,
      J (n + 1) (update (sampledHead a x p) n (b t)) (update (sampledHead a y p) n (b t))).re ≤
        P n * (prefixSum J a n p p + (∏ j ∈ range n, P j) * ε n)) :
    (∑ t : B, ∑ x : Fin n → A, ∑ y : Fin n → A,
      J (n + 1) (update (sampledHead a x p) n (b t)) (update (sampledHead a y p) n (b t))).re ≤
      (∏ j ∈ range (n + 1), P j) * (En + ∑ j ∈ range (n + 1), ε j) := by
  have hbot := (Complex.re_le_norm (J 0 p p)).trans (K.norm_bot_le p p)
  have h := prefixSum_le a p p P ε hbot (fun i hi ↦ hP i hi.le) hstep
  calc
    _ ≤ P n * (prefixSum J a n p p + (∏ j ∈ range n, P j) * ε n) := hlast
    _ ≤ P n * ((∏ j ∈ range n, P j) * (En + ∑ j ∈ range n, ε j) +
        (∏ j ∈ range n, P j) * ε n) :=
      mul_le_mul_of_nonneg_left (add_le_add_left h _) (hP n le_rfl)
    _ = _ := by rw [prod_range_succ, sum_range_succ]; ring

end TauCeti.SieveSystem
