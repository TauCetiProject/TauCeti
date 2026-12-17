/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Communication
public import TauCeti.LinearAlgebra.Matrix.DetailedBalance
public import TauCeti.LinearAlgebra.Matrix.TwoStateGenerator

import TauCeti.Data.Fin.Basic

import Mathlib.Order.SuccPred.Fin
import Mathlib.Order.SuccPred.Relation

/-!
# Birth–death generators and their stationary laws

A **birth–death generator** on the states `{0, …, N}`, written `Fin (N + 1)`, is the rate matrix
of a continuous-time chain that moves up or down by one: from `n` it jumps to `n + 1` at the
birth rate `b n` (for `n < N`) and to `n - 1` at the death rate `d n` (for `1 ≤ n ≤ N`). Its
diagonal entry is minus the total rate out of `n`, so every row sums to zero. These matrices are
the generators of the Markovian queues with a bounded number of customers, such as `M/M/1/N`,
the Erlang loss system `M/M/c/c` and the finite-source models.

The rates take values in an additive group (a ring for the stationarity statements, a field for
the product form) and no sign condition is built in. The generator is a Q-matrix exactly when the
rates it reads are nonnegative, and an irreducible generator exactly when they are positive. For
all rates, a row vector `π` is stationary, `π ᵥ* Q = 0`, exactly when
it satisfies detailed balance, which for a birth–death generator reduces to the equations
`π n * b n = π (n + 1) * d (n + 1)` for `n < N`. Over a field with nonzero death rates these
determine `π` from `π 0`: the stationary vectors are the multiples of the product weights
`∏_(k < n) b k / d (k + 1)`. With nonnegative birth rates and positive death rates the
normalized product weights form the unique stationary probability vector, even when a birth
rate vanishes and the generator is not irreducible.

## Main definitions

* `TauCeti.birthDeathGenerator N b d`: the birth–death generator on `Fin (N + 1)`.
* `TauCeti.productWeight b d n`: the product `∏_(k < n) b k / d (k + 1)`.
* `TauCeti.birthDeathLaw N b d`: the product weights on `Fin (N + 1)` divided by their sum.

## Main results

* `TauCeti.sum_birthDeathGenerator_apply`: the rows of a birth–death generator sum to zero.
* `TauCeti.isQMatrix_birthDeathGenerator_iff`,
  `TauCeti.isIrreducibleGenerator_birthDeathGenerator_iff`: the generator is a Q-matrix, resp. an
  irreducible generator, exactly when its rates are nonnegative, resp. positive.
* `TauCeti.vecMul_birthDeathGenerator_eq_zero_iff`: a row vector is stationary if and only if it
  satisfies detailed balance, and `TauCeti.hasDetailedBalance_birthDeathGenerator_iff` reduces
  detailed balance to neighbouring states.
* `TauCeti.vecMul_birthDeathGenerator_eq_zero_iff_eq_smul`: with nonzero death rates the
  stationary vectors are the multiples of the product weights.
* `TauCeti.eq_birthDeathLaw_of_vecMul_eq_zero`: with nonzero death rates, a stationary vector of
  total mass `1` is `TauCeti.birthDeathLaw`, whatever the signs of the rates.
* `TauCeti.stationary_iff_eq_birthDeathLaw`: with nonnegative birth rates and positive death
  rates, `TauCeti.birthDeathLaw` is the unique stationary probability vector.
* `TauCeti.twoStateGenerator_eq_birthDeathGenerator`: the two-state generator is the
  birth-death generator on `Fin (1 + 1)` with constant rates.

## References

* M. Zukerman, *Introduction to Queueing Theory and Stochastic Teletraffic Models*,
  arXiv:1307.2968, Section 2.5 and Chapter 11, equations (407)–(412).
* I. Adan and J. Resing, *Queueing Systems*, lecture notes, Eindhoven University of Technology,
  2015, Section 4.2.
-/

public section

open Finset Matrix Relation

namespace TauCeti

variable {R : Type*} {N : ℕ}

section Generator

variable [AddGroup R] {b d : ℕ → R}

/-- The **birth–death generator** on the states `{0, …, N}` with birth rates `b` and death rates
`d`: the entry `(n, n + 1)` is `b n` for `n < N`, the entry `(n, n - 1)` is `d n` for
`1 ≤ n ≤ N`, the diagonal entry is minus the sum of the rates out of `n`, and every other entry
is `0`. The values `b N` and `d 0` are never read. -/
def birthDeathGenerator (N : ℕ) (b d : ℕ → R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun i j ↦
    (if (j : ℕ) = i + 1 then b i else 0) + (if (i : ℕ) = j + 1 then d i else 0) -
      if i = j then (if (i : ℕ) < N then b i else 0) + (if 0 < (i : ℕ) then d i else 0) else 0

/-- The entries of the birth–death generator. -/
theorem birthDeathGenerator_apply (i j : Fin (N + 1)) :
    birthDeathGenerator N b d i j =
      (if (j : ℕ) = i + 1 then b i else 0) + (if (i : ℕ) = j + 1 then d i else 0) -
        if i = j then (if (i : ℕ) < N then b i else 0) + (if 0 < (i : ℕ) then d i else 0)
        else 0 :=
  (rfl)

/-- The entry from `i` to `i + 1` is the birth rate of `i`. -/
private theorem birthDeathGenerator_apply_of_birth {i j : Fin (N + 1)} (h : (j : ℕ) = i + 1) :
    birthDeathGenerator N b d i j = b i := by
  rw [birthDeathGenerator_apply]
  split_ifs <;> first | (simp only [Fin.ext_iff] at *; omega) | simp

/-- The entry from `j + 1` to `j` is the death rate of `j + 1`. -/
private theorem birthDeathGenerator_apply_of_death {i j : Fin (N + 1)} (h : (i : ℕ) = j + 1) :
    birthDeathGenerator N b d i j = d i := by
  rw [birthDeathGenerator_apply]
  split_ifs <;> first | (simp only [Fin.ext_iff] at *; omega) | simp

/-- The rate of a birth from `k` to `k + 1`. -/
@[simp]
theorem birthDeathGenerator_apply_castSucc_succ (k : Fin N) :
    birthDeathGenerator N b d k.castSucc k.succ = b k :=
  birthDeathGenerator_apply_of_birth (by simp)

/-- The rate of a death from `k + 1` to `k`. -/
@[simp]
theorem birthDeathGenerator_apply_succ_castSucc (k : Fin N) :
    birthDeathGenerator N b d k.succ k.castSucc = d (k + 1) :=
  birthDeathGenerator_apply_of_death (by simp)

/-- The diagonal entry is minus the total rate out of the state. -/
@[simp]
theorem birthDeathGenerator_apply_self (i : Fin (N + 1)) :
    birthDeathGenerator N b d i i =
      -((if (i : ℕ) < N then b i else 0) + (if 0 < (i : ℕ) then d i else 0)) := by
  simp [birthDeathGenerator_apply, sub_eq_add_neg]

/-- The entries joining two states that are neither equal nor neighbours vanish. -/
theorem birthDeathGenerator_apply_of_ne {i j : Fin (N + 1)} (hij : i ≠ j)
    (hb : (j : ℕ) ≠ i + 1) (hd : (i : ℕ) ≠ j + 1) : birthDeathGenerator N b d i j = 0 := by
  simp [birthDeathGenerator_apply, hij, hb, hd]

/-- The two-state generator is the birth-death generator on `Fin (1 + 1)` with the constant birth
rate `a` and the constant death rate `b`. -/
theorem twoStateGenerator_eq_birthDeathGenerator (a b : ℝ) :
    twoStateGenerator a b = birthDeathGenerator 1 (fun _ ↦ a) (fun _ ↦ b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [birthDeathGenerator_apply]

end Generator

section Sign

variable [AddGroup R] [Preorder R] {b d : ℕ → R}

/-- A birth–death generator is Metzler exactly when the rates it reads are nonnegative. -/
theorem isMetzler_birthDeathGenerator_iff :
    (birthDeathGenerator N b d).IsMetzler ↔
      (∀ n < N, 0 ≤ b n) ∧ ∀ n, 1 ≤ n → n ≤ N → 0 ≤ d n := by
  refine ⟨fun h ↦ ⟨fun n hn ↦ ?_, fun n hn₁ hn₂ ↦ ?_⟩, fun ⟨hb, hd⟩ ↦ ?_⟩
  · have := h.apply_nonneg (i := (⟨n, hn⟩ : Fin N).castSucc) (j := (⟨n, hn⟩ : Fin N).succ)
      Fin.castSucc_lt_succ.ne
    rwa [birthDeathGenerator_apply_castSucc_succ] at this
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := h.apply_nonneg (i := (⟨m, by omega⟩ : Fin N).succ)
      (j := (⟨m, by omega⟩ : Fin N).castSucc) Fin.castSucc_lt_succ.ne'
    rwa [birthDeathGenerator_apply_succ_castSucc] at this
  · refine isMetzler_iff.mpr fun i j hij ↦ ?_
    by_cases h₁ : (j : ℕ) = i + 1
    · rw [birthDeathGenerator_apply_of_birth h₁]
      exact hb i (by omega)
    by_cases h₂ : (i : ℕ) = j + 1
    · rw [birthDeathGenerator_apply_of_death h₂]
      exact hd i (by omega) (by omega)
    · simp [birthDeathGenerator_apply, hij, h₁, h₂]

/-- A positive entry of a birth–death generator off the diagonal is a birth or death rate. -/
private theorem lt_of_birthDeathGenerator_pos {i j : Fin (N + 1)} (hij : i ≠ j)
    (h : 0 < birthDeathGenerator N b d i j) :
    ((j : ℕ) = i + 1 ∧ 0 < b i) ∨ ((i : ℕ) = j + 1 ∧ 0 < d i) := by
  by_cases h₁ : (j : ℕ) = i + 1
  · rw [birthDeathGenerator_apply_of_birth h₁] at h
    exact Or.inl ⟨h₁, h⟩
  by_cases h₂ : (i : ℕ) = j + 1
  · rw [birthDeathGenerator_apply_of_death h₂] at h
    exact Or.inr ⟨h₂, h⟩
  · simp [birthDeathGenerator_apply, hij, h₁, h₂] at h

/-- If a birth–death generator leads from a state at most `n` to a state above `n`, the birth
rate of `n` is positive: a birth from `n` is the only way upwards across the cut between `n` and
`n + 1`. -/
private theorem birthRate_pos_of_leadsTo {n : ℕ} {i j : Fin (N + 1)}
    (h : (birthDeathGenerator N b d).LeadsTo i j) (hi : (i : ℕ) ≤ n) (hj : n < j) :
    0 < b n := by
  by_contra hbn
  refine absurd (h.mem_of_mem (s := {a : Fin (N + 1) | (a : ℕ) ≤ n})
    (fun a ha c hac hpos ↦ ?_) hi) (by simpa using hj)
  simp only [Set.mem_ofPred_eq] at ha ⊢
  rcases lt_of_birthDeathGenerator_pos hac hpos with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
  · rcases ha.lt_or_eq with ha | ha
    · omega
    · exact absurd (ha ▸ h₂) hbn
  · omega

/-- If a birth–death generator leads from a state at least `n` to a state below `n`, the death
rate of `n` is positive: a death from `n` is the only way downwards across the cut between `n - 1`
and `n`. -/
private theorem deathRate_pos_of_leadsTo {n : ℕ} {i j : Fin (N + 1)}
    (h : (birthDeathGenerator N b d).LeadsTo i j) (hi : n ≤ (i : ℕ)) (hj : (j : ℕ) < n) :
    0 < d n := by
  by_contra hdn
  refine absurd (h.mem_of_mem (s := {a : Fin (N + 1) | n ≤ (a : ℕ)})
    (fun a ha c hac hpos ↦ ?_) hi) (by simpa using hj)
  simp only [Set.mem_ofPred_eq] at ha ⊢
  rcases lt_of_birthDeathGenerator_pos hac hpos with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
  · omega
  · rcases ha.lt_or_eq with ha | ha
    · omega
    · exact absurd (ha ▸ h₂) hdn

/-- A birth–death generator is an irreducible generator exactly when the rates it reads are
positive: a positive birth rate is the only way across the cut between `n` and `n + 1` upwards,
and a positive death rate the only way downwards. -/
theorem isIrreducibleGenerator_birthDeathGenerator_iff :
    (birthDeathGenerator N b d).IsIrreducibleGenerator ↔
      (∀ n < N, 0 < b n) ∧ ∀ n, 1 ≤ n → n ≤ N → 0 < d n := by
  rw [isIrreducibleGenerator_iff]
  refine ⟨fun h ↦ ⟨fun n hn ↦ ?_, fun n hn₁ hn₂ ↦ ?_⟩, fun ⟨hb, hd⟩ i j ↦ ?_⟩
  · exact birthRate_pos_of_leadsTo (h ⟨n, by omega⟩ ⟨n + 1, by omega⟩) le_rfl n.lt_add_one
  · exact deathRate_pos_of_leadsTo (h ⟨n, by omega⟩ ⟨n - 1, by omega⟩) le_rfl
      (show n - 1 < n by omega)
  · refine leadsTo_iff.mpr (reflTransGen_of_succ _ (fun a ha ↦ ?_) fun a ha ↦ ?_)
    · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (ha.2.trans_le (Fin.le_last j)).ne
      rw [Fin.orderSucc_castSucc]
      exact ⟨Fin.castSucc_lt_succ.ne, by simpa using hb k k.isLt⟩
    · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (ha.2.trans_le (Fin.le_last i)).ne
      rw [Fin.orderSucc_castSucc]
      exact ⟨Fin.castSucc_lt_succ.ne', by simpa using hd (k + 1) (by omega) (by omega)⟩

end Sign

section AddCommGroup

variable [AddCommGroup R] {b d : ℕ → R}

/-- The rows of a birth–death generator sum to zero, whatever the rates. -/
theorem sum_birthDeathGenerator_apply (i : Fin (N + 1)) :
    ∑ j, birthDeathGenerator N b d i j = 0 := by
  simp only [birthDeathGenerator_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_ite_val_eq, sum_ite_val_add _ _ 1, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hi := i.isLt
  by_cases h₁ : (i : ℕ) < N <;> by_cases h₂ : 0 < (i : ℕ) <;>
    simp [h₁, h₂, show (i : ℕ) + 1 < N + 1 ↔ (i : ℕ) < N by omega,
      show 1 ≤ (i : ℕ) ↔ 0 < (i : ℕ) by omega, hi.le]

/-- A birth–death generator is a Q-matrix exactly when the rates it reads are nonnegative. -/
theorem isQMatrix_birthDeathGenerator_iff [Preorder R] :
    (birthDeathGenerator N b d).IsQMatrix ↔
      (∀ n < N, 0 ≤ b n) ∧ ∀ n, 1 ≤ n → n ≤ N → 0 ≤ d n := by
  rw [isQMatrix_iff, isMetzler_birthDeathGenerator_iff]
  exact and_iff_left sum_birthDeathGenerator_apply

end AddCommGroup

/-- For a birth–death generator, detailed balance reduces to the equations
`π n * b n = π (n + 1) * d (n + 1)` between neighbouring states. -/
theorem hasDetailedBalance_birthDeathGenerator_iff [NonUnitalNonAssocRing R] {b d : ℕ → R}
    {π : Fin (N + 1) → R} :
    (birthDeathGenerator N b d).HasDetailedBalance π ↔
      ∀ k : Fin N, π k.castSucc * b k = π k.succ * d (k + 1) := by
  refine ⟨fun h k ↦ by simpa using hasDetailedBalance_iff.mp h k.castSucc k.succ,
    fun h ↦ hasDetailedBalance_iff.mpr fun i j ↦ ?_⟩
  by_cases h₁ : (j : ℕ) = i + 1
  · obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin N, i = k.castSucc ∧ j = k.succ :=
      ⟨⟨i, by omega⟩, rfl, Fin.ext (by simp [h₁])⟩
    simpa using h k
  by_cases h₂ : (i : ℕ) = j + 1
  · obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin N, j = k.castSucc ∧ i = k.succ :=
      ⟨⟨j, by omega⟩, rfl, Fin.ext (by simp [h₂])⟩
    simpa using (h k).symm
  by_cases h₃ : i = j
  · rw [h₃]
  · rw [birthDeathGenerator_apply_of_ne h₃ h₁ h₂,
      birthDeathGenerator_apply_of_ne (Ne.symm h₃) (by omega) (by omega), mul_zero, mul_zero]

section Ring

variable [Ring R] {b d : ℕ → R}

/-- The flux `π n * b n - π (n + 1) * d (n + 1)` across the edge between `n` and `n + 1`,
indexed by the upper end `n + 1` of the edge, and set to `0` at the ends `0` and `N + 1`. -/
private def edgeFlux (b d : ℕ → R) (π : Fin (N + 1) → R) (m : ℕ) : R :=
  if h : 0 < m ∧ m ≤ N then
    π ⟨m - 1, by omega⟩ * b (m - 1) - π ⟨m, by omega⟩ * d m
  else 0

/-- Each entry of `π ᵥ* Q` is the flux into the state from below minus the flux out of it
upwards. -/
private theorem vecMul_birthDeathGenerator_apply (π : Fin (N + 1) → R) (j : Fin (N + 1)) :
    (π ᵥ* birthDeathGenerator N b d) j = edgeFlux b d π j - edgeFlux b d π (j + 1) := by
  simp only [vecMul, dotProduct, birthDeathGenerator_apply, mul_sub, mul_add, mul_ite, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ite_val_eq, sum_ite_val_add _ _ 1,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, edgeFlux]
  have hN : (j : ℕ) ≤ N := Nat.lt_succ_iff.mp j.isLt
  have hb : (j : ℕ) + 1 ≤ N ↔ (j : ℕ) < N := by omega
  have hd : 1 ≤ (j : ℕ) ↔ 0 < (j : ℕ) := by omega
  by_cases h₁ : (j : ℕ) < N <;> by_cases h₂ : 0 < (j : ℕ)
  · -- At an interior state both neighbours contribute.
    grind
  all_goals simp [h₁, h₂, hN, hb, hd]

/-- **Stationary vectors of a birth–death generator satisfy detailed balance.** For all rates
and every row vector `π`, `π ᵥ* Q = 0` if and only if `π i * Q i j = π j * Q j i` for all
states `i` and `j`. -/
theorem vecMul_birthDeathGenerator_eq_zero_iff {π : Fin (N + 1) → R} :
    π ᵥ* birthDeathGenerator N b d = 0 ↔ (birthDeathGenerator N b d).HasDetailedBalance π := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.vecMul_eq_zero_of_mulVec_one_eq_zero ?_⟩
  · -- The fluxes across all edges agree with the flux `0` below the state `0`.
    have hflux : ∀ m ≤ N + 1, edgeFlux b d π m = 0 := by
      intro m hm
      induction m with
      | zero => simp [edgeFlux]
      | succ m ih =>
        have := congrFun h ⟨m, by omega⟩
        simpa [vecMul_birthDeathGenerator_apply, ih (by omega)] using this
    refine hasDetailedBalance_birthDeathGenerator_iff.mpr fun k ↦ ?_
    have := hflux (k + 1) (by omega)
    simp only [edgeFlux, show 0 < (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ N from ⟨by omega, k.isLt⟩,
      add_tsub_cancel_right] at this
    exact sub_eq_zero.mp this
  · ext i
    simp [mulVec, dotProduct, sum_birthDeathGenerator_apply]

end Ring

/-! ### The product form of the stationary law -/

section ProductWeight

variable [Field R] {b d : ℕ → R}

/-- The **product weight** `∏_(k < n) b k / d (k + 1)` of the state `n`: the stationary mass of
`n` relative to that of `0`. -/
def productWeight (b d : ℕ → R) (n : ℕ) : R :=
  ∏ k ∈ range n, b k / d (k + 1)

/-- The product weight of `n` is the product `∏_(k < n) b k / d (k + 1)`. -/
theorem productWeight_def (b d : ℕ → R) (n : ℕ) :
    productWeight b d n = ∏ k ∈ range n, b k / d (k + 1) :=
  (rfl)

/-- The state `0` has product weight `1`. -/
@[simp]
theorem productWeight_zero : productWeight b d 0 = 1 := by
  simp [productWeight_def]

/-- The product weight of `n + 1` is that of `n` times the ratio `b n / d (n + 1)`. -/
theorem productWeight_succ (n : ℕ) :
    productWeight b d (n + 1) = productWeight b d n * (b n / d (n + 1)) :=
  prod_range_succ _ _

/-- For the linear death rates `d k = k μ`, the product weight of `n` is
`(∏_(k < n) b k / μ) / n!`. -/
theorem productWeight_linear_death (b : ℕ → R) (μ : R) (n : ℕ) :
    productWeight b (fun k ↦ (k : R) * μ) n =
      (∏ k ∈ range n, b k / μ) / (n.factorial : R) := by
  rw [productWeight_def, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
    ← prod_div_distrib]
  simp_rw [div_mul_eq_div_div_swap]

/-- The product weights satisfy detailed balance for a birth–death generator with nonzero death
rates. -/
theorem hasDetailedBalance_productWeight (hd : ∀ n, 1 ≤ n → n ≤ N → d n ≠ 0) :
    (birthDeathGenerator N b d).HasDetailedBalance fun i ↦ productWeight b d i := by
  refine hasDetailedBalance_birthDeathGenerator_iff.mpr fun k ↦ ?_
  have hk : d (k + 1) ≠ 0 := hd (k + 1) (by omega) (by omega)
  simp only [Fin.val_succ, Fin.val_castSucc, productWeight_succ]
  field_simp

/-- The product weights form a stationary row vector of a birth–death generator with nonzero
death rates. -/
theorem productWeight_vecMul_birthDeathGenerator_eq_zero (hd : ∀ n, 1 ≤ n → n ≤ N → d n ≠ 0) :
    (fun i : Fin (N + 1) ↦ productWeight b d i) ᵥ* birthDeathGenerator N b d = 0 :=
  vecMul_birthDeathGenerator_eq_zero_iff.mpr (hasDetailedBalance_productWeight hd)

/-- With nonzero death rates, the stationary row vectors of a birth–death generator are the
multiples of the product weights. -/
theorem vecMul_birthDeathGenerator_eq_zero_iff_eq_smul (hd : ∀ n, 1 ≤ n → n ≤ N → d n ≠ 0)
    {π : Fin (N + 1) → R} :
    π ᵥ* birthDeathGenerator N b d = 0 ↔ π = π 0 • fun i : Fin (N + 1) ↦ productWeight b d i := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hdb := hasDetailedBalance_birthDeathGenerator_iff.mp
      (vecMul_birthDeathGenerator_eq_zero_iff.mp h)
    -- Solve the detailed-balance equations upwards from the state `0`.
    have key : ∀ n (hn : n < N + 1), π ⟨n, hn⟩ = π 0 * productWeight b d n := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hk := hdb ⟨n, by omega⟩
        simp only [Fin.castSucc_mk, Fin.succ_mk] at hk
        have hdn : d (n + 1) ≠ 0 := hd (n + 1) (by omega) (by omega)
        rw [productWeight_succ, ← mul_assoc, ← ih (by omega)]
        field_simp
        linear_combination -hk
    ext i
    simpa using key i i.isLt
  · rw [h, smul_vecMul, productWeight_vecMul_birthDeathGenerator_eq_zero hd, smul_zero]

/-- The product weights are nonnegative when the rates they read are. -/
theorem productWeight_nonneg [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}
    (hb : ∀ k < n, 0 ≤ b k) (hd : ∀ k < n, 0 ≤ d (k + 1)) : 0 ≤ productWeight b d n :=
  prod_nonneg fun k hk ↦ div_nonneg (hb k (mem_range.mp hk)) (hd k (mem_range.mp hk))

/-- With nonnegative rates the product weights sum to at least `1`, the weight of the state
`0`. -/
theorem one_le_sum_productWeight [LinearOrder R] [IsStrictOrderedRing R]
    (hb : ∀ n < N, 0 ≤ b n) (hd : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ d n) :
    1 ≤ ∑ m : Fin (N + 1), productWeight b d m := by
  calc (1 : R) = productWeight b d ((0 : Fin (N + 1)) : ℕ) := by simp
    _ ≤ ∑ m : Fin (N + 1), productWeight b d m :=
      single_le_sum (fun m _ ↦ productWeight_nonneg (fun k hk ↦ hb k (by omega))
        fun k hk ↦ hd (k + 1) (by omega) (by omega)) (mem_univ _)

/-- The **birth–death law** on `{0, …, N}`: the product weights divided by their sum. -/
def birthDeathLaw (N : ℕ) (b d : ℕ → R) : Fin (N + 1) → R :=
  fun n ↦ productWeight b d n / ∑ m : Fin (N + 1), productWeight b d m

/-- The entries of the birth–death law. -/
theorem birthDeathLaw_apply (n : Fin (N + 1)) :
    birthDeathLaw N b d n = productWeight b d n / ∑ m : Fin (N + 1), productWeight b d m :=
  (rfl)

/-- The birth–death law is the multiple of the product weights by the inverse of their sum. -/
theorem birthDeathLaw_eq_smul :
    birthDeathLaw N b d =
      (∑ m : Fin (N + 1), productWeight b d m)⁻¹ • fun i : Fin (N + 1) ↦ productWeight b d i := by
  ext i
  simp [birthDeathLaw_apply, div_eq_inv_mul]

/-- The birth–death law has total mass `1` when the product weights do not sum to `0`. -/
theorem sum_birthDeathLaw (h : ∑ m : Fin (N + 1), productWeight b d m ≠ 0) :
    ∑ i, birthDeathLaw N b d i = 1 := by
  simp only [birthDeathLaw_apply, ← sum_div, div_self h]

/-- The birth–death law is nonnegative when the rates it reads are. -/
theorem birthDeathLaw_nonneg [LinearOrder R] [IsStrictOrderedRing R]
    (hb : ∀ n < N, 0 ≤ b n) (hd : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ d n) (i : Fin (N + 1)) :
    0 ≤ birthDeathLaw N b d i :=
  div_nonneg (productWeight_nonneg (fun k hk ↦ hb k (by omega))
    fun k hk ↦ hd (k + 1) (by omega) (by omega))
    (zero_le_one.trans (one_le_sum_productWeight hb hd))

/-- The birth–death law is a stationary row vector of the birth–death generator with nonzero
death rates. -/
theorem birthDeathLaw_vecMul_birthDeathGenerator_eq_zero (hd : ∀ n, 1 ≤ n → n ≤ N → d n ≠ 0) :
    birthDeathLaw N b d ᵥ* birthDeathGenerator N b d = 0 := by
  rw [birthDeathLaw_eq_smul, smul_vecMul, productWeight_vecMul_birthDeathGenerator_eq_zero hd,
    smul_zero]

/-- With nonzero death rates, a stationary row vector of total mass `1` is the birth–death law,
whatever the signs of the rates. -/
theorem eq_birthDeathLaw_of_vecMul_eq_zero (hd : ∀ n, 1 ≤ n → n ≤ N → d n ≠ 0)
    {π : Fin (N + 1) → R} (hπ : ∑ i, π i = 1) (h : π ᵥ* birthDeathGenerator N b d = 0) :
    π = birthDeathLaw N b d := by
  rw [vecMul_birthDeathGenerator_eq_zero_iff_eq_smul hd] at h
  have hS : π 0 * ∑ m : Fin (N + 1), productWeight b d m = 1 := by
    rw [mul_sum, ← hπ]
    exact sum_congr rfl fun i _ ↦ by simpa using (congrFun h i).symm
  ext i
  rw [birthDeathLaw_apply, eq_div_iff (right_ne_zero_of_mul_eq_one hS), congrFun h i]
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination productWeight b d i * hS

/-- **Product form of the stationary law.** If the birth rates `b n`, `n < N`, are nonnegative
and the death rates `d n`, `1 ≤ n ≤ N`, are positive, the birth–death law is the unique
stationary probability vector of the birth–death generator. Birth rates may vanish, in which case
the generator need not be irreducible and the states above a vanishing birth rate get mass `0`. -/
theorem stationary_iff_eq_birthDeathLaw [LinearOrder R] [IsStrictOrderedRing R]
    (hb : ∀ n < N, 0 ≤ b n) (hd : ∀ n, 1 ≤ n → n ≤ N → 0 < d n) (π : Fin (N + 1) → R) :
    ((∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ π ᵥ* birthDeathGenerator N b d = 0) ↔
      π = birthDeathLaw N b d := by
  have hd' : ∀ n, 1 ≤ n → n ≤ N → d n ≠ 0 := fun n h₁ h₂ ↦ (hd n h₁ h₂).ne'
  refine ⟨fun ⟨_, hπ, h⟩ ↦ eq_birthDeathLaw_of_vecMul_eq_zero hd' hπ h, ?_⟩
  rintro rfl
  have hd₀ : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ d n := fun n h₁ h₂ ↦ (hd n h₁ h₂).le
  exact ⟨birthDeathLaw_nonneg hb hd₀,
    sum_birthDeathLaw (zero_lt_one.trans_le (one_le_sum_productWeight hb hd₀)).ne',
    birthDeathLaw_vecMul_birthDeathGenerator_eq_zero hd'⟩

end ProductWeight

section Examples

/-! ### Examples

With `N = 2`, birth rate `1` and death rate `2` the generator is `[[-1, 1, 0], [2, -3, 1],
[0, 2, -2]]`, an irreducible Q-matrix, with stationary law `(4/7, 2/7, 1/7)`. With birth rates
`(1, 0)` and death rate `1` the state `2` is not reached from `0`, so the generator is not
irreducible, but it still has the unique stationary law `(1/2, 1/2, 0)`. -/

example :
    birthDeathGenerator 2 (fun _ ↦ (1 : ℚ)) (fun _ ↦ 2) = !![-1, 1, 0; 2, -3, 1; 0, 2, -2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [birthDeathGenerator_apply]

example : (birthDeathGenerator 2 (fun _ ↦ (1 : ℚ)) (fun _ ↦ 2)).IsIrreducibleGenerator :=
  isIrreducibleGenerator_birthDeathGenerator_iff.mpr ⟨fun _ _ ↦ one_pos, fun _ _ _ ↦ two_pos⟩

example : birthDeathLaw 2 (fun _ ↦ (1 : ℚ)) (fun _ ↦ 2) = ![4 / 7, 2 / 7, 1 / 7] := by
  ext i
  fin_cases i <;> simp [birthDeathLaw_apply, productWeight_def, Fin.sum_univ_three] <;> norm_num

example : ¬ (birthDeathGenerator 2 (fun n ↦ if n = 0 then (1 : ℚ) else 0)
    (fun _ ↦ 1)).IsIrreducibleGenerator := by
  rw [isIrreducibleGenerator_birthDeathGenerator_iff]
  exact fun h ↦ by simpa using h.1 1 (by norm_num)

example (π : Fin 3 → ℚ) :
    ((∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧
      π ᵥ* birthDeathGenerator 2 (fun n ↦ if n = 0 then (1 : ℚ) else 0) (fun _ ↦ 1) = 0) ↔
      π = ![1 / 2, 1 / 2, 0] := by
  rw [stationary_iff_eq_birthDeathLaw (fun n _ ↦ by positivity) fun _ _ _ ↦ one_pos]
  convert Iff.rfl using 2
  ext i
  fin_cases i <;> simp [birthDeathLaw_apply, productWeight_def, Fin.sum_univ_three,
    prod_range_succ] <;> norm_num

end Examples

end TauCeti
