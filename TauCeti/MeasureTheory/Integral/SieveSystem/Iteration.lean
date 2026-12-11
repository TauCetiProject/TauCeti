/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Update
import TauCeti.Analysis.ODE.Gronwall.Discrete
import TauCeti.Data.Fintype.BigOperators

/-!
# Iterating one-entry bounds over sampled prefixes

A sampled prefix is followed by a fixed tail. Appending a sample on each side of a pairing
extends the prefix by one, so a one-entry sampling bound can be iterated. At the last entry
only equal samples are summed and the sample family may be different from the earlier ones.
The result keeps the product of the sampling constants and the sum of the normalized errors.

The statements only use the one-entry bounds and a bound for the bottom pairing, so they apply to
any family of pairings `J`; for a sieve system (`TauCeti.SieveSystem`), the bottom bound follows
from `TauCeti.SieveSystem.norm_bot_le` and `Complex.re_le_norm`. The iteration itself is
`TauCeti.discrete_gronwall_prod_mul_add_sum_range`.

The iteration follows the mathematical argument of `New.Filling.sieve` in
`grh/src/New/Spanning/MainTerm/GlobalSieve.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open Finset Function

namespace TauCeti

namespace SieveSystem

variable {A U : Type*}

/-- A head whose first `i` entries are the samples selected by `p`, and whose remaining entries
are taken from `tail`. The sampling map can vary with the position. -/
def sampledHead (a : ℕ → A → U) {i : ℕ} (p : Fin i → A) (tail : ℕ → U) : ℕ → U :=
  updateFinset tail (range i) fun k ↦ a k.val (p ⟨k.val, mem_range.mp k.property⟩)

/-- Inside the sampled prefix, a head takes the prescribed sample. -/
@[simp] theorem sampledHead_apply_lt (a : ℕ → A → U) {i : ℕ} (p : Fin i → A)
    (tail : ℕ → U) {j : ℕ} (hj : j < i) : sampledHead a p tail j = a j (p ⟨j, hj⟩) := by
  simp [sampledHead, updateFinset_def, hj]

/-- Beyond the sampled prefix, a head agrees with its tail. -/
@[simp] theorem sampledHead_apply_ge (a : ℕ → A → U) {i : ℕ} (p : Fin i → A)
    (tail : ℕ → U) {j : ℕ} (hj : i ≤ j) : sampledHead a p tail j = tail j := by
  simp [sampledHead, updateFinset_def, not_lt.mpr hj]

/-- With no samples, a head is its tail. -/
@[simp] theorem sampledHead_zero (a : ℕ → A → U) (p : Fin 0 → A) (tail : ℕ → U) :
    sampledHead a p tail = tail :=
  funext fun j ↦ sampledHead_apply_ge a p tail (Nat.zero_le j)

/-- Appending a sample overwrites just the first entry of the tail. -/
@[simp] theorem sampledHead_snoc (a : ℕ → A → U) {i : ℕ} (p : Fin i → A) (x : A)
    (tail : ℕ → U) :
    sampledHead a (Fin.snoc p x) tail = update (sampledHead a p tail) i (a i x) := by
  funext j
  rcases lt_trichotomy j i with hj | h | hj
  · rw [update_of_ne hj.ne, sampledHead_apply_lt _ _ _ hj,
      sampledHead_apply_lt _ _ _ (hj.trans (Nat.lt_succ_self i)), ← Fin.castSucc_mk _ _ hj,
      Fin.snoc_castSucc]
  · subst j
    have hlast : (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1)) = Fin.last i :=
      Fin.ext (Fin.val_last i).symm
    rw [update_self, sampledHead_apply_lt _ _ _ (Nat.lt_succ_self i), hlast, Fin.snoc_last]
  · rw [update_of_ne hj.ne', sampledHead_apply_ge _ _ _ hj.le, sampledHead_apply_ge _ _ _ hj]

variable [Fintype A]

/-- The `i`-th density sum: the real part of the sum of the stage `i` pairing over independently
sampled prefixes of length `i` on the two sides, with fixed tails. -/
noncomputable def densitySum (J : ℕ → (ℕ → U) → (ℕ → U) → ℂ) (a : ℕ → A → U)
    (i : ℕ) (p q : ℕ → U) : ℝ :=
  (∑ x : Fin i → A, ∑ y : Fin i → A, J i (sampledHead a x p) (sampledHead a y q)).re

/-- The density sum takes the real part after summing all pairs of sampled heads. -/
theorem densitySum_def (J : ℕ → (ℕ → U) → (ℕ → U) → ℂ) (a : ℕ → A → U)
    (i : ℕ) (p q : ℕ → U) :
    densitySum J a i p q =
      (∑ x : Fin i → A, ∑ y : Fin i → A, J i (sampledHead a x p) (sampledHead a y q)).re := (rfl)

/-- With empty prefixes, the sum is just the bottom pairing of the given heads. -/
@[simp] theorem densitySum_zero (J : ℕ → (ℕ → U) → (ℕ → U) → ℂ) (a : ℕ → A → U)
    (p q : ℕ → U) : densitySum J a 0 p q = (J 0 p q).re := by
  simp [densitySum_def]

/-- The next density sum can be read with its last samples on the outside. This is the form
for applying an entry estimate to the pairs of heads from the preceding stage. -/
theorem densitySum_succ (J : ℕ → (ℕ → U) → (ℕ → U) → ℂ) (a : ℕ → A → U)
    (i : ℕ) (p q : ℕ → U) :
    densitySum J a (i + 1) p q =
      (∑ s : A, ∑ t : A, ∑ x : Fin i → A, ∑ y : Fin i → A,
        J (i + 1) (update (sampledHead a x p) i (a i s))
          (update (sampledHead a y q) i (a i t))).re := by
  rw [densitySum_def, Fintype.sum_fin_snoc]
  simp_rw [Fintype.sum_fin_snoc (fun y ↦ J (i + 1) _ (sampledHead a y q)), sampledHead_snoc]
  rw [sum_comm]
  exact congrArg _ (sum_congr rfl fun s _ ↦ (sum_congr rfl fun x _ ↦ sum_comm).trans sum_comm)

/-- The real part of the sum of the stage `n + 1` pairing over pairs of heads sampled by `a` in
the first `n` entries, with a common entry `b t` at position `n`, summed over `t`. -/
noncomputable def diagonalLastSum (J : ℕ → (ℕ → U) → (ℕ → U) → ℂ) (a : ℕ → A → U)
    {B : Type*} [Fintype B] (b : B → U) (n : ℕ) (p q : ℕ → U) : ℝ :=
  (∑ t : B, ∑ x : Fin n → A, ∑ y : Fin n → A,
    J (n + 1) (update (sampledHead a x p) n (b t)) (update (sampledHead a y q) n (b t))).re

/-- The diagonal last sum takes the real part after summing over the common entry and all pairs
of sampled prefixes. -/
theorem diagonalLastSum_def (J : ℕ → (ℕ → U) → (ℕ → U) → ℂ) (a : ℕ → A → U)
    {B : Type*} [Fintype B] (b : B → U) (n : ℕ) (p q : ℕ → U) :
    diagonalLastSum J a b n p q = (∑ t : B, ∑ x : Fin n → A, ∑ y : Fin n → A,
      J (n + 1) (update (sampledHead a x p) n (b t)) (update (sampledHead a y q) n (b t))).re :=
  (rfl)

/-- Iterate ordinary entry bounds through a prefix of length `n`. The normalized error `ε i`
contributes `ε i` times the product of all sampling constants through `i` to the new sum.
Nonnegative sampling constants may vanish. -/
theorem densitySum_le {J : ℕ → (ℕ → U) → (ℕ → U) → ℂ} {a : ℕ → A → U} {p q : ℕ → U}
    {P ε : ℕ → ℝ} {En : ℝ} {n : ℕ} (hbot : (J 0 p q).re ≤ En) (hP : ∀ i < n, 0 ≤ P i)
    (hstep : ∀ i < n, densitySum J a (i + 1) p q ≤
      P i * (densitySum J a i p q + (∏ j ∈ range i, P j) * ε i)) :
    densitySum J a n p q ≤ (∏ j ∈ range n, P j) * (En + ∑ j ∈ range n, ε j) := by
  have hprod : 0 ≤ ∏ j ∈ range n, P j := prod_nonneg fun j hj ↦ hP j (mem_range.mp hj)
  refine (discrete_gronwall_prod_mul_add_sum_range (u := (densitySum J a · p q)) hP hstep).trans ?_
  rw [densitySum_zero]
  gcongr

/-- Iterate all entry bounds, taking only equal samples at the last position. The terminal
sampling family `b` need not coincide with that used for the prefixes. -/
theorem diagonalLastSum_le {J : ℕ → (ℕ → U) → (ℕ → U) → ℂ} {a : ℕ → A → U} {p q : ℕ → U}
    {B : Type*} [Fintype B] {b : B → U} {P ε : ℕ → ℝ} {En : ℝ} {n : ℕ}
    (hbot : (J 0 p q).re ≤ En) (hP : ∀ i ≤ n, 0 ≤ P i)
    (hstep : ∀ i < n, densitySum J a (i + 1) p q ≤
      P i * (densitySum J a i p q + (∏ j ∈ range i, P j) * ε i))
    (hlast : diagonalLastSum J a b n p q ≤
      P n * (densitySum J a n p q + (∏ j ∈ range n, P j) * ε n)) :
    diagonalLastSum J a b n p q ≤
      (∏ j ∈ range (n + 1), P j) * (En + ∑ j ∈ range (n + 1), ε j) := by
  have h := densitySum_le hbot (fun i hi ↦ hP i hi.le) hstep
  have hPn := hP n le_rfl
  calc
    _ ≤ P n * (densitySum J a n p q + (∏ j ∈ range n, P j) * ε n) := hlast
    _ ≤ P n * ((∏ j ∈ range n, P j) * (En + ∑ j ∈ range n, ε j) +
        (∏ j ∈ range n, P j) * ε n) := by gcongr
    _ = _ := by rw [prod_range_succ, sum_range_succ]; ring

end SieveSystem

end TauCeti
