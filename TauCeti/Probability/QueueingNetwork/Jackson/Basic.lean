/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Balance
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Jackson's theorem for open migration processes

An open migration process (an open Jackson network) has `J` stations. Its states are the
vectors `n : Fin J → ℕ` of station counts. A customer moves from station `j` to station `k ≠ j`
at rate `lam j k * φ j (n j)`, leaves the network from `j` at rate `μ j * φ j (n j)` (both only
when `n j > 0`), and enters station `k` from outside at rate `ν k`. The service function
`φ j r` is read only at `r ≥ 1`. All data are in `ℝ≥0`, where `x / 0 = 0`.

## Main definitions

* `TauCeti.Probability.jacksonRate lam μ ν φ n m`: the rate from `n` to `m`.
* `TauCeti.Probability.nodeWeight α φ j n`: the weight `∏_{r = 1}^{n} α j / φ j r` of station
  `j` with `n` customers.
* `TauCeti.Probability.jacksonWeight α φ n`: the product weight `∏_j nodeWeight α φ j (n j)`.

## Main statements

* `TauCeti.Probability.sum_mul_eq_sum_of_traffic`: a solution `α` of the traffic equations
  satisfies `∑_j α j * μ j = ∑_j ν j` (the exit flow equals the entry flow).
* `TauCeti.Probability.isBalanced_jacksonWeight`: **Jackson's theorem**, part (a). Let
  `φ j r ≠ 0` for `r ≥ 1` and let `α` solve the traffic equations
  `α j (μ j + ∑_{k ≠ j} lam j k) = ν j + ∑_{k ≠ j} α k lam k j`. Then the product weights are
  balanced for the rates of the network. No positivity of `α` and no irreducibility is assumed.
* `TauCeti.Probability.reverseRate_jacksonRate`: if `φ j r ≠ 0` for `r ≥ 1` and `α j ≠ 0` for
  every `j`, the reversed rates of the network with respect to the product weights are the rates
  of the open migration process with routing `α k lam k j / α j`, exit rates `ν j / α j` and
  entry rates `α k μ k`. The traffic equations are not assumed.

The proof of balance follows Kelly's partial balance argument. For `n j ≥ 1` the product weights
satisfy `w n * φ j (n j) = w (n - e_j) * α j` (`jacksonWeight_update_succ_mul`). With it, the flow
into a state through arrivals at `j` and the flow out of it through departures from `j` are the two
sides of the traffic equation at `j`, times `w (n - e_j)`. The entries and the exits agree since
`∑_j α j * μ j = ∑_j ν j`.

## References

* F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979, (2.8) p. 48, (2.9) p. 49,
  Theorem 2.4, p. 49, with its proof on p. 50, and the proof of Theorem 2.5, p. 51.
-/

public section

open Finset Function
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {J : ℕ}

/-- The rates of an **open migration process** (Jackson network) on `Fin J → ℕ`: a customer
moves from station `j` to station `k ≠ j` at rate `lam j k * φ j (n j)`, leaves the network from
`j` at rate `μ j * φ j (n j)` (both only when `n j > 0`), and enters station `k` from outside at
rate `ν k`. -/
noncomputable def jacksonRate (lam : Fin J → Fin J → ℝ≥0) (μ ν : Fin J → ℝ≥0)
    (φ : Fin J → ℕ → ℝ≥0) (n m : Fin J → ℕ) : ℝ≥0∞ :=
  (∑ j, ∑ k, if j ≠ k ∧ 0 < n j ∧ m = update (update n j (n j - 1)) k (n k + 1)
    then ((lam j k * φ j (n j) : ℝ≥0) : ℝ≥0∞) else 0) +
  (∑ j, if 0 < n j ∧ m = update n j (n j - 1)
    then ((μ j * φ j (n j) : ℝ≥0) : ℝ≥0∞) else 0) +
  ∑ k, if m = update n k (n k + 1) then ((ν k : ℝ≥0) : ℝ≥0∞) else 0

/-- The defining formula of `jacksonRate`. -/
theorem jacksonRate_def (lam : Fin J → Fin J → ℝ≥0) (μ ν : Fin J → ℝ≥0)
    (φ : Fin J → ℕ → ℝ≥0) (n m : Fin J → ℕ) :
    jacksonRate lam μ ν φ n m =
      (∑ j, ∑ k, if j ≠ k ∧ 0 < n j ∧ m = update (update n j (n j - 1)) k (n k + 1)
        then ((lam j k * φ j (n j) : ℝ≥0) : ℝ≥0∞) else 0) +
      (∑ j, if 0 < n j ∧ m = update n j (n j - 1)
        then ((μ j * φ j (n j) : ℝ≥0) : ℝ≥0∞) else 0) +
      ∑ k, if m = update n k (n k + 1) then ((ν k : ℝ≥0) : ℝ≥0∞) else 0 := (rfl)

/-- No transition of an open migration process leaves the state unchanged. -/
@[simp]
theorem jacksonRate_self (lam : Fin J → Fin J → ℝ≥0) (μ ν : Fin J → ℝ≥0)
    (φ : Fin J → ℕ → ℝ≥0) (n : Fin J → ℕ) : jacksonRate lam μ ν φ n n = 0 := by
  have h₁ (j k : Fin J) :
      (j ≠ k ∧ 0 < n j ∧ n = update (update n j (n j - 1)) k (n k + 1)) ↔ False := by
    refine iff_false_intro fun ⟨_, _, h⟩ ↦ ?_
    have := congrFun h k
    simp only [update_self] at this
    omega
  have h₂ (j : Fin J) : (0 < n j ∧ n = update n j (n j - 1)) ↔ False := by
    refine iff_false_intro fun ⟨_, h⟩ ↦ ?_
    have := congrFun h j
    simp only [update_self] at this
    omega
  have h₃ (k : Fin J) : (n = update n k (n k + 1)) ↔ False := by
    refine iff_false_intro fun h ↦ ?_
    have := congrFun h k
    simp only [update_self] at this
    omega
  simp only [jacksonRate_def, h₁, h₂, h₃, ite_false, sum_const_zero, add_zero]

/-- The **weight of station `j` holding `n` customers**: `∏_{r = 1}^{n} α j / φ j r`. -/
noncomputable def nodeWeight (α : Fin J → ℝ≥0) (φ : Fin J → ℕ → ℝ≥0) (j : Fin J) (n : ℕ) :
    ℝ≥0∞ :=
  ∏ r ∈ Icc 1 n, ((α j / φ j r : ℝ≥0) : ℝ≥0∞)

/-- The defining formula of `nodeWeight`. -/
theorem nodeWeight_def (α : Fin J → ℝ≥0) (φ : Fin J → ℕ → ℝ≥0) (j : Fin J) (n : ℕ) :
    nodeWeight α φ j n = ∏ r ∈ Icc 1 n, ((α j / φ j r : ℝ≥0) : ℝ≥0∞) := (rfl)

/-- An empty station has weight `1`. -/
@[simp]
theorem nodeWeight_zero (α : Fin J → ℝ≥0) (φ : Fin J → ℕ → ℝ≥0) (j : Fin J) :
    nodeWeight α φ j 0 = 1 := by
  simp [nodeWeight_def]

/-- One more customer at station `j` multiplies its weight by `α j / φ j (n + 1)`. -/
theorem nodeWeight_succ (α : Fin J → ℝ≥0) (φ : Fin J → ℕ → ℝ≥0) (j : Fin J) (n : ℕ) :
    nodeWeight α φ j (n + 1) = nodeWeight α φ j n * ((α j / φ j (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  rw [nodeWeight_def, nodeWeight_def, prod_Icc_succ_top (by omega)]

/-- The **product weight** of a state: `∏_j nodeWeight α φ j (n j)`. -/
noncomputable def jacksonWeight (α : Fin J → ℝ≥0) (φ : Fin J → ℕ → ℝ≥0) (n : Fin J → ℕ) :
    ℝ≥0∞ :=
  ∏ j, nodeWeight α φ j (n j)

/-- The defining formula of `jacksonWeight`. -/
theorem jacksonWeight_def (α : Fin J → ℝ≥0) (φ : Fin J → ℕ → ℝ≥0) (n : Fin J → ℕ) :
    jacksonWeight α φ n = ∏ j, nodeWeight α φ j (n j) := (rfl)

/-- The product weight of a state that differs from `n` only at station `j` splits into the
weight of station `j` and the weights of the other stations in `n`. -/
private theorem jacksonWeight_update (α : Fin J → ℝ≥0) (φ : Fin J → ℕ → ℝ≥0)
    (n : Fin J → ℕ) (j : Fin J) (v : ℕ) :
    jacksonWeight α φ (update n j v) =
      nodeWeight α φ j v * ∏ i ∈ univ.erase j, nodeWeight α φ i (n i) := by
  rw [jacksonWeight_def,
    ← mul_prod_erase univ (fun i ↦ nodeWeight α φ i (update n j v i)) (mem_univ j), update_self]
  exact congrArg _ (prod_congr rfl fun i hi ↦ by rw [update_of_ne (ne_of_mem_erase hi)])

/-- **The product weights shift by one customer**: if `φ j (n j + 1) ≠ 0`, then the weight of
the state with one more customer at `j`, times the service rate `φ j (n j + 1)`, is the weight
of `n` times `α j`. -/
theorem jacksonWeight_update_succ_mul {α : Fin J → ℝ≥0} {φ : Fin J → ℕ → ℝ≥0}
    {n : Fin J → ℕ} {j : Fin J} (hφ : φ j (n j + 1) ≠ 0) :
    jacksonWeight α φ (update n j (n j + 1)) * φ j (n j + 1) = jacksonWeight α φ n * α j := by
  have h : ((α j / φ j (n j + 1) : ℝ≥0) : ℝ≥0∞) * φ j (n j + 1) = α j := by
    rw [← ENNReal.coe_mul, div_mul_cancel₀ _ hφ]
  conv_rhs => rw [← update_eq_self j n]
  rw [jacksonWeight_update, jacksonWeight_update, nodeWeight_succ, ← h]
  ring

/-- A state with a customer at `j`: its weight times `φ j (m j)` is the weight of the state with
one customer fewer at `j`, times `α j`. -/
private theorem jacksonWeight_mul_of_pos {α : Fin J → ℝ≥0} {φ : Fin J → ℕ → ℝ≥0}
    (hφ : ∀ j r, 1 ≤ r → φ j r ≠ 0) {m : Fin J → ℕ} {j : Fin J} (hj : 0 < m j) :
    jacksonWeight α φ m * φ j (m j) = jacksonWeight α φ (update m j (m j - 1)) * α j := by
  have h := jacksonWeight_update_succ_mul (α := α) (n := update m j (m j - 1)) (j := j)
    (by rw [update_self]; exact hφ j _ (by omega))
  rwa [update_self, update_idem, Nat.sub_add_cancel hj, update_eq_self] at h

/-- A move from `j` to `k` leads from `n` to `m` exactly when it is the reverse move from `k`
to `j` that leads from `m` to `n`. -/
private theorem move_iff {n m : Fin J → ℕ} {j k : Fin J} :
    (j ≠ k ∧ 0 < n j ∧ m = update (update n j (n j - 1)) k (n k + 1)) ↔
      (j ≠ k ∧ 0 < m k) ∧ n = update (update m k (m k - 1)) j (m j + 1) := by
  constructor
  · rintro ⟨hjk, hn, rfl⟩
    refine ⟨⟨hjk, by simp⟩, funext fun i ↦ ?_⟩
    simp only [update_apply]
    split_ifs <;> simp_all
    omega
  · rintro ⟨⟨hjk, hm⟩, rfl⟩
    refine ⟨hjk, by simp, funext fun i ↦ ?_⟩
    simp only [update_apply]
    split_ifs <;> simp_all
    omega

/-- An exit from `j` leads from `n` to `m` exactly when `n` has one more customer at `j`. -/
private theorem exit_iff {n m : Fin J → ℕ} {j : Fin J} :
    (0 < n j ∧ m = update n j (n j - 1)) ↔ n = update m j (m j + 1) := by
  constructor
  · rintro ⟨hn, rfl⟩
    funext i
    simp only [update_apply]
    split_ifs <;> simp_all
    omega
  · rintro rfl
    refine ⟨by simp, funext fun i ↦ ?_⟩
    simp only [update_apply]
    split_ifs <;> simp_all

/-- An entry at `k` leads from `n` to `m` exactly when `n` has one customer fewer at `k`. -/
private theorem entry_iff {n m : Fin J → ℕ} {k : Fin J} :
    m = update n k (n k + 1) ↔ 0 < m k ∧ n = update m k (m k - 1) := by
  constructor
  · rintro rfl
    refine ⟨by simp, funext fun i ↦ ?_⟩
    simp only [update_apply]
    split_ifs <;> simp_all
  · rintro ⟨hm, rfl⟩
    funext i
    simp only [update_apply]
    split_ifs <;> simp_all
    omega

/-- A sum over states of terms selected by `p ∧ n = x` has the one term at `x`, if `p` holds. -/
private theorem tsum_ite_and_eq {α : Type*} {p : Prop} [Decidable p] {x : α}
    {inst : ∀ n, Decidable (p ∧ n = x)} (f : α → ℝ≥0∞) :
    (∑' n, @ite _ (p ∧ n = x) (inst n) (f n) 0) = if p then f x else 0 := by
  by_cases hp : p
  · rw [tsum_eq_single x fun n hn ↦ by simp [hn]]
    simp [hp]
  · simp [hp]

/-- A sum over states of terms selected by `n = x` is the term at `x`. -/
private theorem tsum_ite_eq_self {α : Type*} {x : α} {inst : ∀ n, Decidable (n = x)}
    (f : α → ℝ≥0∞) : (∑' n, @ite _ (n = x) (inst n) (f n) 0) = f x := by
  rw [tsum_eq_single x fun n hn ↦ by simp [hn]]
  simp

/-- The total rate out of a state of an open migration process. -/
private theorem outRate_jacksonRate (lam : Fin J → Fin J → ℝ≥0) (μ ν : Fin J → ℝ≥0)
    (φ : Fin J → ℕ → ℝ≥0) (m : Fin J → ℕ) :
    outRate (jacksonRate lam μ ν φ) m =
      (∑ j, if 0 < m j then ((φ j (m j) * (μ j + ∑ k ∈ univ.erase j, lam j k) : ℝ≥0) : ℝ≥0∞)
        else 0) + ∑ k, ((ν k : ℝ≥0) : ℝ≥0∞) := by
  have hself : ∀ n, (if n = m then 0 else jacksonRate lam μ ν φ m n) =
      jacksonRate lam μ ν φ m n := fun n ↦ by
    split_ifs with h
    · rw [h, jacksonRate_self]
    · rfl
  rw [outRate_def]
  simp only [hself]
  simp only [jacksonRate_def, tsum_add,
    Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable, ← and_assoc, tsum_ite_and_eq,
    tsum_ite_eq_self]
  rw [← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hj : 0 < m j
  · simp only [hj, and_true, ↓reduceIte, ← sum_filter, filter_ne]
    push_cast
    rw [← sum_mul]
    ring
  · simp [hj]

/-- The total flow into a state of an open migration process, written through the states with
one customer fewer. -/
private theorem tsum_mul_jacksonRate {lam : Fin J → Fin J → ℝ≥0} {μ ν : Fin J → ℝ≥0}
    {φ : Fin J → ℕ → ℝ≥0} {α : Fin J → ℝ≥0} (hφ : ∀ j r, 1 ≤ r → φ j r ≠ 0)
    (m : Fin J → ℕ) :
    (∑' n, if n = m then 0 else jacksonWeight α φ n * jacksonRate lam μ ν φ n m) =
      (∑ k, if 0 < m k then jacksonWeight α φ (update m k (m k - 1)) *
          ((ν k + ∑ j ∈ univ.erase k, α j * lam j k : ℝ≥0) : ℝ≥0∞) else 0) +
        jacksonWeight α φ m * ((∑ j, α j * μ j : ℝ≥0) : ℝ≥0∞) := by
  have hself : ∀ n, (if n = m then 0 else jacksonWeight α φ n * jacksonRate lam μ ν φ n m) =
      jacksonWeight α φ n * jacksonRate lam μ ν φ n m := fun n ↦ by
    split_ifs with h
    · rw [h, jacksonRate_self, mul_zero]
    · rfl
  simp only [hself]
  simp only [jacksonRate_def, mul_add, mul_sum, mul_ite, mul_zero, tsum_add,
    Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  simp only [move_iff, tsum_ite_and_eq]
  simp only [exit_iff, tsum_ite_eq_self]
  simp only [entry_iff, tsum_ite_and_eq]
  rw [sum_comm, add_right_comm, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun k _ ↦ ?_
    by_cases hk : 0 < m k
    · simp only [hk, and_true, ↓reduceIte, ← sum_filter, filter_ne']
      push_cast
      rw [mul_add, mul_sum, add_comm]
      congr 1
      refine sum_congr rfl fun j hj ↦ ?_
      have h := jacksonWeight_update_succ_mul (α := α) (n := update m k (m k - 1)) (j := j)
        (hφ j _ (by omega))
      rw [update_of_ne (ne_of_mem_erase hj)] at h
      rw [update_self, mul_left_comm, h]
      ring
    · simp [hk]
  · push_cast
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [update_self, mul_left_comm, jacksonWeight_update_succ_mul (hφ j _ (by omega))]
    ring

/-- **The exit flow equals the entry flow.** If `α` solves the traffic equations
`α j (μ j + ∑_{k ≠ j} lam j k) = ν j + ∑_{k ≠ j} α k lam k j`, then
`∑_j α j * μ j = ∑_j ν j`. The data may lie in any semiring with right-cancellative addition. -/
theorem sum_mul_eq_sum_of_traffic {R : Type*} [NonUnitalNonAssocSemiring R]
    [IsRightCancelAdd R] {lam : Fin J → Fin J → R} {μ ν α : Fin J → R}
    (htraffic : ∀ j, α j * (μ j + ∑ k ∈ univ.erase j, lam j k) =
      ν j + ∑ k ∈ univ.erase j, α k * lam k j) :
    ∑ j, α j * μ j = ∑ j, ν j := by
  have h := sum_congr rfl fun j (_ : j ∈ univ) ↦ htraffic j
  simp only [mul_add, mul_sum, sum_add_distrib] at h
  have hswap : ∑ j, ∑ k ∈ univ.erase j, α k * lam k j =
      ∑ j, ∑ k ∈ univ.erase j, α j * lam j k := by
    simp only [← filter_ne', sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
    split_ifs <;> simp_all
  rw [hswap] at h
  exact add_right_cancel h

/-- **Jackson's theorem for open migration processes**, part (a). Let `φ j r ≠ 0` for `r ≥ 1`
and let `α` solve the traffic equations
`α j (μ j + ∑_{k ≠ j} lam j k) = ν j + ∑_{k ≠ j} α k lam k j`. Then the product weights
`jacksonWeight α φ` are balanced for the rates `jacksonRate lam μ ν φ`. The solution `α` may
vanish at some stations. -/
theorem isBalanced_jacksonWeight {lam : Fin J → Fin J → ℝ≥0} {μ ν : Fin J → ℝ≥0}
    {φ : Fin J → ℕ → ℝ≥0} {α : Fin J → ℝ≥0} (hφ : ∀ j r, 1 ≤ r → φ j r ≠ 0)
    (htraffic : ∀ j, α j * (μ j + ∑ k ∈ univ.erase j, lam j k) =
      ν j + ∑ k ∈ univ.erase j, α k * lam k j) :
    IsBalanced (jacksonRate lam μ ν φ) (jacksonWeight α φ) := by
  refine isBalanced_iff.2 fun m ↦ ?_
  rw [tsum_mul_jacksonRate hφ, outRate_jacksonRate, mul_add, mul_sum,
    sum_mul_eq_sum_of_traffic htraffic]
  congr 1
  · refine sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rw [ENNReal.coe_mul, ← mul_assoc, jacksonWeight_mul_of_pos hφ hk, mul_assoc,
        ← ENNReal.coe_mul, htraffic]
    · rw [mul_zero]
  · norm_cast

/-- The product weights are finite. -/
theorem jacksonWeight_ne_top (α : Fin J → ℝ≥0) (φ : Fin J → ℕ → ℝ≥0) (n : Fin J → ℕ) :
    jacksonWeight α φ n ≠ ⊤ := by
  rw [jacksonWeight_def]
  refine ENNReal.prod_ne_top fun j _ ↦ ?_
  rw [nodeWeight_def]
  exact ENNReal.prod_ne_top fun r _ ↦ ENNReal.coe_ne_top

/-- If `α j ≠ 0` and `φ j r ≠ 0` for `r ≥ 1`, then the product weights are nonzero. -/
theorem jacksonWeight_ne_zero {α : Fin J → ℝ≥0} {φ : Fin J → ℕ → ℝ≥0}
    (hφ : ∀ j r, 1 ≤ r → φ j r ≠ 0) (hα : ∀ j, α j ≠ 0) (n : Fin J → ℕ) :
    jacksonWeight α φ n ≠ 0 := by
  rw [jacksonWeight_def]
  refine prod_ne_zero_iff.2 fun j _ ↦ ?_
  rw [nodeWeight_def]
  exact prod_ne_zero_iff.2 fun r hr ↦
    ENNReal.coe_ne_zero.2 (div_ne_zero (hα j) (hφ j r (mem_Icc.1 hr).1))

/-- Two terms `a * (if p then b else 0)` and `c * (if p' then d else 0)` agree when `p ↔ p'` and
`a * b = c * d` under `p`. -/
private theorem mul_ite_eq_mul_ite {p p' : Prop} [Decidable p] [Decidable p']
    {a b c d : ℝ≥0∞} (h : p ↔ p') (habcd : p → a * b = c * d) :
    a * (if p then b else 0) = c * (if p' then d else 0) := by
  by_cases hp : p
  · simpa [hp, h.1 hp] using habcd hp
  · simp [hp, mt h.2 hp]

/-- The flow `w m * q m n` of the network equals the flow `w n * q' n m` of the reversed network
with routing `α k lam k j / α j`, exit rates `ν j / α j` and entry rates `α k μ k`. -/
private theorem jacksonWeight_mul_jacksonRate {lam : Fin J → Fin J → ℝ≥0}
    {μ ν : Fin J → ℝ≥0} {φ : Fin J → ℕ → ℝ≥0} {α : Fin J → ℝ≥0}
    (hφ : ∀ j r, 1 ≤ r → φ j r ≠ 0) (hα : ∀ j, α j ≠ 0) (m n : Fin J → ℕ) :
    jacksonWeight α φ m * jacksonRate lam μ ν φ m n =
      jacksonWeight α φ n *
        jacksonRate (fun j k ↦ α k * lam k j / α j) (fun j ↦ ν j / α j) (fun k ↦ α k * μ k) φ
          n m := by
  have hdiv (x : ℝ≥0) (k : Fin J) : ((x / α k : ℝ≥0) : ℝ≥0∞) * α k = x := by
    rw [← ENNReal.coe_mul, div_mul_cancel₀ _ (hα k)]
  simp only [jacksonRate_def, mul_add, mul_sum]
  conv_rhs => rw [add_right_comm, sum_comm]
  congr 1
  · congr 1
    · refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ mul_ite_eq_mul_ite
        (by rw [move_iff, ne_comm, and_assoc]) ?_
      rintro ⟨hjk, hm, rfl⟩
      have e1 := jacksonWeight_mul_of_pos (α := α) hφ hm
      have e2 := jacksonWeight_update_succ_mul (α := α) (n := update m j (m j - 1)) (j := k)
        (by rw [update_of_ne hjk.symm]; exact hφ k _ (by omega))
      rw [update_of_ne hjk.symm] at e2
      simp only [update_self, ENNReal.coe_mul]
      calc jacksonWeight α φ m * (lam j k * φ j (m j))
          = lam j k * (jacksonWeight α φ m * φ j (m j)) := by ring
        _ = jacksonWeight α φ (update m j (m j - 1)) * ((α j * lam j k / α k : ℝ≥0) * α k) := by
            rw [e1, hdiv]; push_cast; ring
        _ = _ := by
            rw [mul_left_comm (jacksonWeight α φ (update (update m j (m j - 1)) k (m k + 1))), e2]
            ring
    · refine sum_congr rfl fun j _ ↦ mul_ite_eq_mul_ite exit_iff ?_
      rintro ⟨hm, rfl⟩
      rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_left_comm, jacksonWeight_mul_of_pos hφ hm]
      ring
  · refine sum_congr rfl fun k _ ↦ mul_ite_eq_mul_ite entry_iff ?_
    rintro rfl
    simp only [update_self, ENNReal.coe_mul]
    rw [mul_left_comm, jacksonWeight_update_succ_mul (hφ k _ (by omega)), mul_left_comm,
      hdiv]

/-- **The reversed open network.** Let `φ j r ≠ 0` for `r ≥ 1` and `α j ≠ 0` for every `j`;
no traffic equations are assumed. The reversed rates of the open migration process with respect
to the product weights are the rates of the open migration process with routing
`α k lam k j / α j`, exit rates `ν j / α j` and entry rates `α k μ k`. -/
theorem reverseRate_jacksonRate {lam : Fin J → Fin J → ℝ≥0} {μ ν : Fin J → ℝ≥0}
    {φ : Fin J → ℕ → ℝ≥0} {α : Fin J → ℝ≥0} (hφ : ∀ j r, 1 ≤ r → φ j r ≠ 0)
    (hα : ∀ j, α j ≠ 0) (n m : Fin J → ℕ) :
    reverseRate (jacksonRate lam μ ν φ) (jacksonWeight α φ) n m =
      jacksonRate (fun j k ↦ α k * lam k j / α j) (fun j ↦ ν j / α j) (fun k ↦ α k * μ k) φ
        n m := by
  rw [reverseRate_apply, jacksonWeight_mul_jacksonRate hφ hα, mul_comm,
    ENNReal.mul_div_cancel_right (jacksonWeight_ne_zero hφ hα n) (jacksonWeight_ne_top α φ n)]

end TauCeti.Probability
