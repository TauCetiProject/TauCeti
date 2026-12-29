/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.QueueingNetwork.Jackson.Basic
public import TauCeti.LinearAlgebra.Matrix.Communication
public import TauCeti.Data.Fin.Tuple.NatAntidiagonal
public import TauCeti.Combinatorics.WeightedDigraph.OutLaplacian
import TauCeti.LinearAlgebra.Matrix.StationaryLaw
import TauCeti.Logic.Function.Update

/-!
# Closed migration processes and the Gordon–Newell product form

A closed migration process (a closed Jackson network) has `J` stations and a fixed number `N` of
customers, none of whom enter or leave. A customer moves from station `j` to station `k ≠ j` at
rate `lam j k * φ j (n j)` when `n j > 0`. The states are the vectors `n : Fin J → ℕ` with
`∑_j n j = N`, the finite type `ClosedState J N`. The data are real: the routing matrix `lam` is
Metzler, and the service function `φ j r` is read only at `r ≥ 1`. The rates are those of the
open migration process `TauCeti.Probability.jacksonRate` with no entries and no exits
(`ofReal_closedRate`).

## Main definitions

* `TauCeti.Probability.closedRate lam φ n m`: the rate from `n` to `m`.
* `TauCeti.Probability.ClosedState J N`: the states with `J` stations and `N` customers.
* `TauCeti.Probability.closedGenerator lam φ N`: the generator on `ClosedState J N`, the
  negative of the out-degree Laplacian `TauCeti.outLaplacian` of the rates: the rates off the
  diagonal and minus the row sums of the rates on it.
* `TauCeti.Probability.closedWeight α φ n`: the product weight
  `∏_j α j ^ n j / ∏_{r = 1}^{n j} φ j r`.
* `TauCeti.Probability.normalizingConstant α φ N`: the sum `G(N)` of the product weights over
  the states with `N` customers.
* `TauCeti.Probability.closedLaw α φ N n`: the **Gordon–Newell law**, `closedWeight α φ n / G(N)`
  on the states with `N` customers and `0` elsewhere.

## Main statements

* `TauCeti.Probability.isQMatrix_closedGenerator`: for a Metzler routing matrix and nonnegative
  service rates the generator is a Q-matrix.
* `TauCeti.Probability.isIrreducibleGenerator_closedGenerator`: if the routing matrix is an
  irreducible generator and the service rates are positive, so is the generator of the closed
  network with any number of customers.
* `TauCeti.Probability.closedWeight_add_single`: one more customer at station `j` multiplies the
  product weight by `α j / φ j (n j + 1)`.
* `TauCeti.Probability.vecMul_closedLaw_closedGenerator_eq_zero`: if `α ≥ 0` solves the traffic
  equations `α j ∑_{k ≠ j} lam j k = ∑_{k ≠ j} α k lam k j`, the Gordon–Newell law is annihilated
  by the generator. With `α > 0` and at least one station it is a probability vector
  (`sum_closedLaw`, `closedLaw_nonneg`).
* `TauCeti.Probability.stationary_iff_eq_closedLaw`: the **Gordon–Newell theorem**. With at least
  one station, a Metzler routing matrix that is an irreducible generator, positive service rates
  and a solution `α > 0` of the traffic equations, the Gordon–Newell law is the only stationary
  probability vector of the closed network with `N` customers.

The irreducibility proof moves one customer at a time along a chain of stations of positive
routing rate, each move bringing the state closer to the target in `ℓ¹` distance. Stationarity is
Jackson's theorem (`TauCeti.Probability.isBalanced_jacksonWeight`) for the open network with no
entries and no exits, restricted to the closed class of states with `N` customers
(`TauCeti.Probability.IsBalanced.subtype`), and read as `p ᵥ* Q = 0` through
`TauCeti.Probability.isBalanced_ofReal_iff_vecMul_eq_zero`. Uniqueness holds for every irreducible
Q-matrix on a finite set of states (`Matrix.IsQMatrix.eq_of_vecMul_eq_zero`).

## References

* F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979, (2.1) p. 40, (2.2) p. 41,
  Theorem 2.3, p. 41, with its proof on p. 42.
* W. J. Gordon and G. F. Newell, *Closed queuing systems with exponential servers*, Operations
  Research 15 (1967), 254–265.
-/

public section

open Finset Function Matrix
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {J : ℕ}

/-- The rates of a **closed migration process** on `Fin J → ℕ`: a customer moves from station
`j` to station `k ≠ j` at rate `lam j k * φ j (n j)` when `n j > 0`. -/
noncomputable def closedRate (lam : Fin J → Fin J → ℝ) (φ : Fin J → ℕ → ℝ) (n m : Fin J → ℕ) :
    ℝ :=
  ∑ j, ∑ k, if j ≠ k ∧ 0 < n j ∧ m = update (update n j (n j - 1)) k (n k + 1)
    then lam j k * φ j (n j) else 0

/-- The defining formula of `closedRate`. -/
theorem closedRate_def (lam : Fin J → Fin J → ℝ) (φ : Fin J → ℕ → ℝ) (n m : Fin J → ℕ) :
    closedRate lam φ n m =
      ∑ j, ∑ k, if j ≠ k ∧ 0 < n j ∧ m = update (update n j (n j - 1)) k (n k + 1)
        then lam j k * φ j (n j) else 0 := (rfl)

/-- The rate of moving one customer from `a` to `b ≠ a` is `lam a b * φ a (n a)`. -/
theorem closedRate_update_update (lam : Fin J → Fin J → ℝ) (φ : Fin J → ℕ → ℝ)
    {n : Fin J → ℕ} {a b : Fin J} (hab : a ≠ b) (ha : 0 < n a) :
    closedRate lam φ n (update (update n a (n a - 1)) b (n b + 1)) = lam a b * φ a (n a) := by
  have hcond (j k : Fin J) : (j ≠ k ∧ 0 < n j ∧ update (update n a (n a - 1)) b (n b + 1) =
      update (update n j (n j - 1)) k (n k + 1)) ↔ a = j ∧ b = k := by
    refine ⟨fun ⟨hjk, hj, h⟩ ↦ (update_update_sub_one_add_one_inj hjk hj).1 h, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact ⟨hab, ha, rfl⟩
  simp only [closedRate_def, hcond]
  rw [sum_eq_single a (fun j _ hj ↦ sum_eq_zero fun k _ ↦ by simp [hj.symm]) (by simp),
    sum_eq_single b (fun k _ hk ↦ by simp [hk.symm]) (by simp), ite_eq_left ⟨rfl, rfl⟩]

/-- No move of a closed migration process leaves the state unchanged. -/
@[simp]
theorem closedRate_self (lam : Fin J → Fin J → ℝ) (φ : Fin J → ℕ → ℝ) (n : Fin J → ℕ) :
    closedRate lam φ n n = 0 := by
  refine sum_eq_zero fun j _ ↦ sum_eq_zero fun k _ ↦ ite_eq_right ?_
  rintro ⟨hjk, hj, h⟩
  have := congrFun h j
  simp only [update_of_ne hjk, update_self] at this
  omega

/-- For a Metzler routing matrix and nonnegative service rates, the rates are nonnegative. -/
theorem closedRate_nonneg {lam : Fin J → Fin J → ℝ} (hlam : IsMetzler lam)
    {φ : Fin J → ℕ → ℝ} (hφ : ∀ j r, 1 ≤ r → 0 ≤ φ j r) (n m : Fin J → ℕ) :
    0 ≤ closedRate lam φ n m := by
  refine sum_nonneg fun j _ ↦ sum_nonneg fun k _ ↦ ?_
  split_ifs with h
  exacts [mul_nonneg (hlam.apply_nonneg h.1) (hφ j _ h.2.1), le_rfl]

/-- Through `Real.toNNReal`, the rates of a closed migration process are those of the open
migration process with the same routing and service rates and no entries or exits. -/
theorem ofReal_closedRate {lam : Fin J → Fin J → ℝ} (hlam : IsMetzler lam)
    {φ : Fin J → ℕ → ℝ} (hφ : ∀ j r, 1 ≤ r → 0 ≤ φ j r) (n m : Fin J → ℕ) :
    ENNReal.ofReal (closedRate lam φ n m) =
      jacksonRate (fun j k ↦ (lam j k).toNNReal) 0 0 (fun j r ↦ (φ j r).toNNReal) n m := by
  have hterm (j k : Fin J) : 0 ≤ if j ≠ k ∧ 0 < n j ∧
      m = update (update n j (n j - 1)) k (n k + 1) then lam j k * φ j (n j) else 0 := by
    split_ifs with h
    exacts [mul_nonneg (hlam.apply_nonneg h.1) (hφ j _ h.2.1), le_rfl]
  rw [closedRate_def, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sum_nonneg fun k _ ↦ hterm j k,
    jacksonRate_def]
  simp only [Pi.zero_apply, zero_mul, ENNReal.coe_zero, ite_self, sum_const_zero, add_zero]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hterm j k]
  refine sum_congr rfl fun k _ ↦ ?_
  split_ifs with h
  · rw [ENNReal.ofReal, Real.toNNReal_mul (hlam.apply_nonneg h.1), ENNReal.coe_mul]
  · exact ENNReal.ofReal_zero

/-- The **states of a closed network** with `J` stations and `N` customers. -/
abbrev ClosedState (J N : ℕ) := {n : Fin J → ℕ // n ∈ Nat.antidiagonalTuple J N}

/-- A rate of a closed migration process vanishes from a state with `N` customers to a state with
a different number of customers. -/
private theorem closedRate_eq_zero_of_mem_of_notMem (lam : Fin J → Fin J → ℝ)
    (φ : Fin J → ℕ → ℝ) {N : ℕ} {n m : Fin J → ℕ} (hn : n ∈ Nat.antidiagonalTuple J N)
    (hm : m ∉ Nat.antidiagonalTuple J N) : closedRate lam φ n m = 0 := by
  refine sum_eq_zero fun j _ ↦ sum_eq_zero fun k _ ↦ ite_eq_right ?_
  rintro ⟨hjk, hj, rfl⟩
  exact hm (Nat.update_update_sub_one_add_one_mem_antidiagonalTuple hn hjk hj)

/-- A rate of a closed migration process vanishes from a state with other than `N` customers to a
state with `N` customers. -/
private theorem closedRate_eq_zero_of_notMem_of_mem (lam : Fin J → Fin J → ℝ)
    (φ : Fin J → ℕ → ℝ) {N : ℕ} {n m : Fin J → ℕ} (hn : n ∉ Nat.antidiagonalTuple J N)
    (hm : m ∈ Nat.antidiagonalTuple J N) : closedRate lam φ n m = 0 := by
  refine sum_eq_zero fun j _ ↦ sum_eq_zero fun k _ ↦ ite_eq_right ?_
  intro h
  obtain ⟨⟨hkj, hk⟩, rfl⟩ := update_update_sub_one_add_one_eq_iff.1 h
  exact hn (Nat.update_update_sub_one_add_one_mem_antidiagonalTuple hm hkj.symm hk)

/-- The **generator of a closed migration process** with `N` customers, on its finite state
space: the negative of the out-degree Laplacian of the rates, so the rates off the diagonal, and
minus the row sums of the rates on it. -/
noncomputable def closedGenerator (lam : Fin J → Fin J → ℝ) (φ : Fin J → ℕ → ℝ) (N : ℕ) :
    Matrix (ClosedState J N) (ClosedState J N) ℝ :=
  -outLaplacian fun n m : ClosedState J N ↦ closedRate lam φ n m

/-- The defining formula of `closedGenerator`. -/
theorem closedGenerator_def (lam : Fin J → Fin J → ℝ) (φ : Fin J → ℕ → ℝ) (N : ℕ) :
    closedGenerator lam φ N = -outLaplacian fun n m : ClosedState J N ↦ closedRate lam φ n m :=
  (rfl)

/-- Off the diagonal, the generator is the rate. -/
@[simp]
theorem closedGenerator_apply_of_ne (lam : Fin J → Fin J → ℝ) (φ : Fin J → ℕ → ℝ) {N : ℕ}
    {n m : ClosedState J N} (h : n ≠ m) : closedGenerator lam φ N n m = closedRate lam φ n m := by
  rw [closedGenerator_def, Matrix.neg_apply, outLaplacian_apply_of_ne _ h, neg_neg]

/-- On the diagonal, the generator is minus the total rate of leaving the state. -/
@[simp]
theorem closedGenerator_apply_self (lam : Fin J → Fin J → ℝ) (φ : Fin J → ℕ → ℝ) {N : ℕ}
    (n : ClosedState J N) :
    closedGenerator lam φ N n n = -∑ m : ClosedState J N, closedRate lam φ n m := by
  rw [closedGenerator_def, Matrix.neg_apply, outLaplacian_apply_self,
    sum_erase (f := fun m : ClosedState J N ↦ closedRate lam φ n m) _ (closedRate_self lam φ n)]

/-- For a Metzler routing matrix and nonnegative service rates, the generator of a closed
migration process is a **Q-matrix**. -/
theorem isQMatrix_closedGenerator {lam : Fin J → Fin J → ℝ} (hlam : IsMetzler lam)
    {φ : Fin J → ℕ → ℝ} (hφ : ∀ j r, 1 ≤ r → 0 ≤ φ j r) (N : ℕ) :
    (closedGenerator lam φ N).IsQMatrix := by
  refine ⟨isMetzler_iff.2 fun n m h ↦ ?_, fun n ↦ ?_⟩
  · rw [closedGenerator_apply_of_ne lam φ h]
    exact closedRate_nonneg hlam hφ n m
  · simp only [closedGenerator_def, Matrix.neg_apply, sum_neg_distrib, sum_outLaplacian_apply,
      neg_zero]

/-- If station `c` leads to station `b` for the routing matrix and the state `x` has a customer
at `c`, then `x` leads, for the generator, to the state `y` with `y + e_c = x + e_b`: one customer
travels from `c` to `b` along a chain of positive routing rates. -/
private theorem leadsTo_closedGenerator_of_leadsTo {lam : Fin J → Fin J → ℝ}
    {φ : Fin J → ℕ → ℝ} (hφ : ∀ j r, 1 ≤ r → 0 < φ j r) {N : ℕ} {c b : Fin J}
    (hcb : LeadsTo lam c b) :
    ∀ x y : ClosedState J N, 0 < x.val c → y.val + Pi.single c 1 = x.val + Pi.single b 1 →
      (closedGenerator lam φ N).LeadsTo x y := by
  replace hcb : Relation.ReflTransGen (fun a d ↦ a ≠ d ∧ 0 < lam a d) c b := leadsTo_iff.1 hcb
  induction hcb using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro x y _ hxy
    rw [Subtype.ext (add_right_cancel hxy)]
  | @head c d hcd _ ih =>
    intro x y hx hxy
    obtain ⟨hcd, hlam⟩ := hcd
    -- Move one customer from `c` to `d`, then let it travel from `d` to `b`.
    let z : ClosedState J N := ⟨update (update x.val c (x.val c - 1)) d (x.val d + 1),
      Nat.update_update_sub_one_add_one_mem_antidiagonalTuple x.property hcd hx⟩
    have hz : z.val + Pi.single c 1 = x.val + Pi.single d 1 :=
      update_update_sub_one_add_one_add_single hcd hx
    have hxz : x ≠ z := fun h ↦ by
      have := congrArg (fun w : ClosedState J N ↦ w.val c) h
      simp only [z, update_of_ne hcd, update_self] at this
      omega
    refine (leadsTo_of_pos ?_).trans (ih z y (by simp [z]) ?_)
    · rw [closedGenerator_apply_of_ne lam φ hxz, closedRate_update_update lam φ hcd hx]
      exact mul_pos hlam (hφ c _ hx)
    · refine add_right_cancel (b := Pi.single c 1) ?_
      rw [add_right_comm, hxy, add_right_comm z.val, hz, add_right_comm]

/-- If the routing matrix is an irreducible generator and the service rates are positive, then
the generator of the closed migration process with `N` customers is an **irreducible generator**:
every state with `N` customers leads to every other. -/
theorem isIrreducibleGenerator_closedGenerator {lam : Fin J → Fin J → ℝ}
    (hirr : IsIrreducibleGenerator lam) {φ : Fin J → ℕ → ℝ}
    (hφ : ∀ j r, 1 ≤ r → 0 < φ j r) (N : ℕ) : (closedGenerator lam φ N).IsIrreducibleGenerator := by
  rw [isIrreducibleGenerator_iff]
  intro n m
  -- Induct on the number `∑_j (n j - m j)` of customers that must change station.
  induction hd : ∑ j, (n.val j - m.val j) using Nat.strong_induction_on generalizing n with
  | _ d ih =>
  have hsum : ∑ j, n.val j = ∑ j, m.val j := by
    rw [Nat.mem_antidiagonalTuple.1 n.property, Nat.mem_antidiagonalTuple.1 m.property]
  by_cases hle : ∀ j, n.val j ≤ m.val j
  · rw [Subtype.ext (funext ((sum_eq_sum_iff_of_le fun j _ ↦ hle j).1 hsum · (mem_univ _)))]
  push Not at hle
  obtain ⟨a, ha⟩ := hle
  obtain ⟨b, hb⟩ : ∃ b, n.val b < m.val b := by
    by_contra! hge
    exact ha.ne ((sum_eq_sum_iff_of_le fun j _ ↦ hge j).1 hsum.symm a (mem_univ _))
  have hab : a ≠ b := fun h ↦ by subst h; omega
  -- One customer moves from `a`, where `n` has too many, to `b`, where it has too few.
  let n' : ClosedState J N := ⟨update (update n.val a (n.val a - 1)) b (n.val b + 1),
    Nat.update_update_sub_one_add_one_mem_antidiagonalTuple n.property hab (by omega)⟩
  refine (leadsTo_closedGenerator_of_leadsTo hφ (isIrreducibleGenerator_iff.1 hirr a b) n n'
    (by omega) (update_update_sub_one_add_one_add_single hab (by omega))).trans (ih _ ?_ n' rfl)
  rw [← hd]
  refine sum_lt_sum (fun j _ ↦ ?_) ⟨a, mem_univ _, ?_⟩
  · simp only [n', update_apply]
    split_ifs <;> subst_vars <;> omega
  · simp only [n', update_of_ne hab, update_self]
    omega

/-- The **product weight** of a state: `∏_j α j ^ n j / ∏_{r = 1}^{n j} φ j r`. -/
noncomputable def closedWeight (α : Fin J → ℝ) (φ : Fin J → ℕ → ℝ) (n : Fin J → ℕ) : ℝ :=
  ∏ j, α j ^ n j / ∏ r ∈ Icc 1 (n j), φ j r

/-- The defining formula of `closedWeight`. -/
theorem closedWeight_def (α : Fin J → ℝ) (φ : Fin J → ℕ → ℝ) (n : Fin J → ℕ) :
    closedWeight α φ n = ∏ j, α j ^ n j / ∏ r ∈ Icc 1 (n j), φ j r := (rfl)

/-- For `α ≥ 0` and nonnegative service rates, the product weights are nonnegative. -/
theorem closedWeight_nonneg {α : Fin J → ℝ} (hα : ∀ j, 0 ≤ α j) {φ : Fin J → ℕ → ℝ}
    (hφ : ∀ j r, 1 ≤ r → 0 ≤ φ j r) (n : Fin J → ℕ) : 0 ≤ closedWeight α φ n :=
  prod_nonneg fun j _ ↦ div_nonneg (pow_nonneg (hα j) _)
    (prod_nonneg fun r hr ↦ hφ j r (mem_Icc.1 hr).1)

/-- For `α > 0` and positive service rates, the product weights are positive. -/
theorem closedWeight_pos {α : Fin J → ℝ} (hα : ∀ j, 0 < α j) {φ : Fin J → ℕ → ℝ}
    (hφ : ∀ j r, 1 ≤ r → 0 < φ j r) (n : Fin J → ℕ) : 0 < closedWeight α φ n :=
  prod_pos fun j _ ↦ div_pos (pow_pos (hα j) _) (prod_pos fun r hr ↦ hφ j r (mem_Icc.1 hr).1)

/-- The empty state has weight `1`. -/
@[simp]
theorem closedWeight_zero (α : Fin J → ℝ) (φ : Fin J → ℕ → ℝ) : closedWeight α φ 0 = 1 := by
  simp [closedWeight_def]

/-- The weight of the state with `r` customers at station `j` and none elsewhere is the factor
`α j ^ r / ∏_{i = 1}^{r} φ j i` of that station. -/
@[simp]
theorem closedWeight_single (α : Fin J → ℝ) (φ : Fin J → ℕ → ℝ) (j : Fin J) (r : ℕ) :
    closedWeight α φ (Pi.single j r) = α j ^ r / ∏ i ∈ Icc 1 r, φ j i := by
  rw [closedWeight_def, prod_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp), Pi.single_eq_same]

/-- One more customer at station `j` multiplies the product weight by `α j / φ j (n j + 1)`. -/
theorem closedWeight_add_single (α : Fin J → ℝ) (φ : Fin J → ℕ → ℝ) (n : Fin J → ℕ) (j : Fin J) :
    closedWeight α φ (n + Pi.single j 1) = closedWeight α φ n * (α j / φ j (n j + 1)) := by
  have h (k : Fin J) : α k ^ (n + Pi.single j 1 : Fin J → ℕ) k /
      ∏ r ∈ Icc 1 ((n + Pi.single j 1 : Fin J → ℕ) k), φ k r =
      (α k ^ n k / ∏ r ∈ Icc 1 (n k), φ k r) * if k = j then α j / φ j (n j + 1) else 1 := by
    rcases eq_or_ne k j with rfl | hk
    · simp [prod_Icc_succ_top, pow_succ, mul_div_mul_comm]
    · simp [hk]
  simp only [closedWeight_def, h, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]

/-- Through `Real.toNNReal`, the product weights of a closed migration process are the product
weights `TauCeti.Probability.jacksonWeight` of the open migration process. -/
theorem ofReal_closedWeight {α : Fin J → ℝ} (hα : ∀ j, 0 ≤ α j) {φ : Fin J → ℕ → ℝ}
    (hφ : ∀ j r, 1 ≤ r → 0 ≤ φ j r) (n : Fin J → ℕ) :
    ENNReal.ofReal (closedWeight α φ n) =
      jacksonWeight (fun j ↦ (α j).toNNReal) (fun j r ↦ (φ j r).toNNReal) n := by
  have hnode (j : Fin J) :
      α j ^ n j / ∏ r ∈ Icc 1 (n j), φ j r = ∏ r ∈ Icc 1 (n j), α j / φ j r := by
    rw [prod_div_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hdiv (j : Fin J) (r : ℕ) (hr : r ∈ Icc 1 (n j)) : 0 ≤ α j / φ j r :=
    div_nonneg (hα j) (hφ j r (mem_Icc.1 hr).1)
  simp_rw [closedWeight_def, hnode]
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ prod_nonneg (hdiv j), jacksonWeight_def]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [ENNReal.ofReal_prod_of_nonneg (hdiv j), nodeWeight_def]
  refine prod_congr rfl fun r _ ↦ ?_
  rw [ENNReal.ofReal, Real.toNNReal_div (hα j)]

/-- The **normalising constant** `G(N)`: the sum of the product weights over the states with `N`
customers. -/
noncomputable def normalizingConstant (α : Fin J → ℝ) (φ : Fin J → ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Nat.antidiagonalTuple J N, closedWeight α φ n

/-- The defining formula of `normalizingConstant`. -/
theorem normalizingConstant_def (α : Fin J → ℝ) (φ : Fin J → ℕ → ℝ) (N : ℕ) :
    normalizingConstant α φ N = ∑ n ∈ Nat.antidiagonalTuple J N, closedWeight α φ n := (rfl)

/-- Without customers the normalising constant is `1`. -/
@[simp]
theorem normalizingConstant_zero (α : Fin J → ℝ) (φ : Fin J → ℕ → ℝ) :
    normalizingConstant α φ 0 = 1 := by
  rw [normalizingConstant_def, Nat.antidiagonalTuple_zero_right, sum_singleton, closedWeight_zero]

/-- For `α ≥ 0` and nonnegative service rates, the normalising constant vanishes exactly when
every state with `N` customers has weight `0`. -/
theorem normalizingConstant_eq_zero_iff {α : Fin J → ℝ} (hα : ∀ j, 0 ≤ α j) {φ : Fin J → ℕ → ℝ}
    (hφ : ∀ j r, 1 ≤ r → 0 ≤ φ j r) {N : ℕ} :
    normalizingConstant α φ N = 0 ↔ ∀ n ∈ Nat.antidiagonalTuple J N, closedWeight α φ n = 0 := by
  rw [normalizingConstant_def, sum_eq_zero_iff_of_nonneg fun n _ ↦ closedWeight_nonneg hα hφ n]

/-- With at least one station, `α > 0` and positive service rates, the normalising constant is
positive. -/
theorem normalizingConstant_pos [NeZero J] {α : Fin J → ℝ} (hα : ∀ j, 0 < α j)
    {φ : Fin J → ℕ → ℝ} (hφ : ∀ j r, 1 ≤ r → 0 < φ j r) (N : ℕ) :
    0 < normalizingConstant α φ N := by
  refine sum_pos (fun n _ ↦ closedWeight_pos hα hφ n) ⟨Pi.single 0 N, ?_⟩
  rw [Nat.mem_antidiagonalTuple, sum_pi_single']
  simp

/-- The **Gordon–Newell law** with `N` customers: `closedWeight α φ n / G(N)` on the states with
`N` customers, and `0` elsewhere. -/
noncomputable def closedLaw (α : Fin J → ℝ) (φ : Fin J → ℕ → ℝ) (N : ℕ) (n : Fin J → ℕ) : ℝ :=
  if n ∈ Nat.antidiagonalTuple J N then closedWeight α φ n / normalizingConstant α φ N else 0

/-- The defining formula of `closedLaw`. -/
theorem closedLaw_def (α : Fin J → ℝ) (φ : Fin J → ℕ → ℝ) (N : ℕ) (n : Fin J → ℕ) :
    closedLaw α φ N n = if n ∈ Nat.antidiagonalTuple J N then
      closedWeight α φ n / normalizingConstant α φ N else 0 := (rfl)

/-- On the states with `N` customers, the Gordon–Newell law is the normalised product weight. -/
@[simp]
theorem closedLaw_of_mem (α : Fin J → ℝ) (φ : Fin J → ℕ → ℝ) {N : ℕ} {n : Fin J → ℕ}
    (hn : n ∈ Nat.antidiagonalTuple J N) :
    closedLaw α φ N n = closedWeight α φ n / normalizingConstant α φ N := by
  rw [closedLaw_def, ite_eq_left hn]

/-- The Gordon–Newell law vanishes off the states with `N` customers. -/
@[simp]
theorem closedLaw_of_notMem (α : Fin J → ℝ) (φ : Fin J → ℕ → ℝ) {N : ℕ} {n : Fin J → ℕ}
    (hn : n ∉ Nat.antidiagonalTuple J N) : closedLaw α φ N n = 0 := by
  rw [closedLaw_def, ite_eq_right hn]

/-- For `α ≥ 0` and nonnegative service rates, the Gordon–Newell law is nonnegative. -/
theorem closedLaw_nonneg {α : Fin J → ℝ} (hα : ∀ j, 0 ≤ α j) {φ : Fin J → ℕ → ℝ}
    (hφ : ∀ j r, 1 ≤ r → 0 ≤ φ j r) (N : ℕ) (n : Fin J → ℕ) : 0 ≤ closedLaw α φ N n := by
  by_cases hn : n ∈ Nat.antidiagonalTuple J N
  · rw [closedLaw_of_mem α φ hn]
    exact div_nonneg (closedWeight_nonneg hα hφ n)
      (sum_nonneg fun m _ ↦ closedWeight_nonneg hα hφ m)
  · rw [closedLaw_of_notMem α φ hn]

/-- If the normalising constant is nonzero, the Gordon–Newell law sums to `1` over the states
with `N` customers. -/
theorem sum_closedLaw_of_ne_zero {α : Fin J → ℝ} {φ : Fin J → ℕ → ℝ} {N : ℕ}
    (hG : normalizingConstant α φ N ≠ 0) : ∑ n : ClosedState J N, closedLaw α φ N n = 1 := by
  rw [sum_coe_sort (Nat.antidiagonalTuple J N) (closedLaw α φ N),
    sum_congr rfl fun n hn ↦ closedLaw_of_mem α φ hn, ← sum_div, ← normalizingConstant_def,
    div_self hG]

/-- With at least one station, `α > 0` and positive service rates, the Gordon–Newell law sums to
`1` over the states with `N` customers. -/
theorem sum_closedLaw [NeZero J] {α : Fin J → ℝ} (hα : ∀ j, 0 < α j) {φ : Fin J → ℕ → ℝ}
    (hφ : ∀ j r, 1 ≤ r → 0 < φ j r) (N : ℕ) : ∑ n : ClosedState J N, closedLaw α φ N n = 1 :=
  sum_closedLaw_of_ne_zero (normalizingConstant_pos hα hφ N).ne'

/-- **The product weights are stationary.** For a Metzler routing matrix,
positive service rates and a solution `α ≥ 0` of the traffic equations
`α j ∑_{k ≠ j} lam j k = ∑_{k ≠ j} α k lam k j`, the product weights on the states with `N`
customers are annihilated by the generator. -/
theorem vecMul_closedWeight_closedGenerator_eq_zero {lam : Fin J → Fin J → ℝ}
    (hlam : IsMetzler lam) {φ : Fin J → ℕ → ℝ} (hφ : ∀ j r, 1 ≤ r → 0 < φ j r)
    {α : Fin J → ℝ} (hα : ∀ j, 0 ≤ α j)
    (htraffic : ∀ j, α j * ∑ k ∈ univ.erase j, lam j k = ∑ k ∈ univ.erase j, α k * lam k j)
    (N : ℕ) : (fun n : ClosedState J N ↦ closedWeight α φ n) ᵥ* closedGenerator lam φ N = 0 := by
  have hφ' (j : Fin J) (r : ℕ) (hr : 1 ≤ r) : 0 ≤ φ j r := (hφ j r hr).le
  refine (isBalanced_ofReal_iff_vecMul_eq_zero (isQMatrix_closedGenerator hlam hφ' N)
    fun n ↦ closedWeight_nonneg hα hφ' n).1 ?_
  -- The traffic equations of the open network with no entries and no exits.
  have htraffic' (j : Fin J) :
      (α j).toNNReal * ((0 : Fin J → ℝ≥0) j + ∑ k ∈ univ.erase j, (lam j k).toNNReal) =
        (0 : Fin J → ℝ≥0) j + ∑ k ∈ univ.erase j, (α k).toNNReal * (lam k j).toNNReal := by
    have hlam' (i k : Fin J) (h : k ≠ i) : ((lam i k).toNNReal : ℝ) = lam i k :=
      Real.coe_toNNReal _ (hlam.apply_nonneg h.symm)
    refine NNReal.eq ?_
    simp only [Pi.zero_apply, zero_add, NNReal.coe_mul, NNReal.coe_sum,
      Real.coe_toNNReal _ (hα _)]
    rw [sum_congr rfl fun k hk ↦ hlam' j k (ne_of_mem_erase hk), htraffic j]
    exact sum_congr rfl fun k hk ↦ by rw [hlam' k j (ne_of_mem_erase hk).symm]
  have hbal := (isBalanced_jacksonWeight (φ := fun j r ↦ (φ j r).toNNReal)
      (fun j r hr _ ↦ (Real.toNNReal_pos.2 (hφ j r hr)).ne') htraffic').subtype
    (p := (· ∈ Nat.antidiagonalTuple J N))
    (fun i j hi hj ↦ by
      rw [← ofReal_closedRate hlam hφ', closedRate_eq_zero_of_mem_of_notMem lam φ hi hj,
        ENNReal.ofReal_zero])
    (fun i j hi hj ↦ by
      rw [← ofReal_closedRate hlam hφ', closedRate_eq_zero_of_notMem_of_mem lam φ hi hj,
        ENNReal.ofReal_zero])
  simp_rw [← ofReal_closedWeight hα hφ', ← ofReal_closedRate hlam hφ'] at hbal
  exact (isBalanced_congr fun n m h ↦ by rw [closedGenerator_apply_of_ne lam φ h]).2 hbal

/-- **The Gordon–Newell law is stationary.** For a Metzler routing matrix, positive service
rates and a solution `α ≥ 0` of the traffic equations
`α j ∑_{k ≠ j} lam j k = ∑_{k ≠ j} α k lam k j`, the Gordon–Newell law with `N` customers is
annihilated by the generator of the closed migration process. -/
theorem vecMul_closedLaw_closedGenerator_eq_zero {lam : Fin J → Fin J → ℝ}
    (hlam : IsMetzler lam) {φ : Fin J → ℕ → ℝ} (hφ : ∀ j r, 1 ≤ r → 0 < φ j r)
    {α : Fin J → ℝ} (hα : ∀ j, 0 ≤ α j)
    (htraffic : ∀ j, α j * ∑ k ∈ univ.erase j, lam j k = ∑ k ∈ univ.erase j, α k * lam k j)
    (N : ℕ) : (fun n : ClosedState J N ↦ closedLaw α φ N n) ᵥ* closedGenerator lam φ N = 0 := by
  have h : (fun n : ClosedState J N ↦ closedLaw α φ N n) =
      (normalizingConstant α φ N)⁻¹ • fun n : ClosedState J N ↦ closedWeight α φ n := by
    funext n
    rw [closedLaw_of_mem α φ n.property, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [h, smul_vecMul, vecMul_closedWeight_closedGenerator_eq_zero hlam hφ hα htraffic N, smul_zero]

/-- **The Gordon–Newell theorem.** Let there be at least one station, let the routing matrix `lam`
be Metzler and an irreducible generator, let `φ j r > 0` for `r ≥ 1`, and let `α` be positive with
`α j ∑_{k ≠ j} lam j k = ∑_{k ≠ j} α k lam k j` for every `j`. Then, for every `N`, a vector on the
states with `N` customers is nonnegative, sums to `1` and is annihilated by the generator of the
closed migration process if and only if it is the Gordon–Newell law. -/
theorem stationary_iff_eq_closedLaw [NeZero J] {lam : Fin J → Fin J → ℝ} (hlam : IsMetzler lam)
    (hirr : IsIrreducibleGenerator lam) {φ : Fin J → ℕ → ℝ} (hφ : ∀ j r, 1 ≤ r → 0 < φ j r)
    {α : Fin J → ℝ} (hα : ∀ j, 0 < α j)
    (htraffic : ∀ j, α j * ∑ k ∈ univ.erase j, lam j k = ∑ k ∈ univ.erase j, α k * lam k j)
    (N : ℕ) (p : ClosedState J N → ℝ) :
    ((∀ n, 0 ≤ p n) ∧ ∑ n, p n = 1 ∧ p ᵥ* closedGenerator lam φ N = 0) ↔
      p = fun n : ClosedState J N ↦ closedLaw α φ N n := by
  have hφ' (j : Fin J) (r : ℕ) (hr : 1 ≤ r) : 0 ≤ φ j r := (hφ j r hr).le
  have hsum := sum_closedLaw hα hφ N
  have hstat := vecMul_closedLaw_closedGenerator_eq_zero hlam hφ (fun j ↦ (hα j).le) htraffic N
  constructor
  · rintro ⟨-, hp, hpQ⟩
    exact (isQMatrix_closedGenerator hlam hφ' N).eq_of_vecMul_eq_zero
      (isIrreducibleGenerator_closedGenerator hirr hφ N) hp hpQ hsum hstat
  · rintro rfl
    exact ⟨fun n ↦ closedLaw_nonneg (fun j ↦ (hα j).le) hφ' N n, hsum, hstat⟩

section Examples

/-! ### Examples

With two stations, one customer, `φ = 1` and `α = (1, 1)`, the law is `1/2` at `(1, 0)` and at
`(0, 1)`. So the station counts are not independent: both stations hold a customer with
probability `0`, and each of them does with probability `1/2`. Without stations there is no state
with one customer, so no vector on the states sums to `1`, and the Gordon–Newell theorem needs a
station. -/

example : closedLaw 1 (fun _ _ ↦ 1) 1 ![1, 0] = 1 / 2 ∧
    closedLaw 1 (fun _ _ ↦ 1) 1 ![0, 1] = 1 / 2 := by
  have hG : normalizingConstant (1 : Fin 2 → ℝ) (fun _ _ ↦ 1) 1 = 2 := by
    simp [normalizingConstant_def, closedWeight_def, Nat.antidiagonalTuple_two,
      Nat.antidiagonal_succ, one_add_one_eq_two]
  constructor <;>
    rw [closedLaw_of_mem _ _ (by simp [Nat.mem_antidiagonalTuple]), hG] <;> simp [closedWeight_def]

example (p : ClosedState 0 1 → ℝ) : ∑ n, p n ≠ 1 := by
  simp

end Examples

end TauCeti.Probability
