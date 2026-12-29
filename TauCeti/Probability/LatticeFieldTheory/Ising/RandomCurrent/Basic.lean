/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.Sub.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Sym.Card
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Algebra.BigOperators.MultiIndexChoose
public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Fourier.BooleanCube.Walsh

/-!
# Currents on a finite set of sites

A *current* on a finite set `V` of sites is a function `n` from the unordered pairs of distinct
sites to `ℕ`. Its *sources* are the sites `x` with `∑_y n_{xy}` odd, and for a coupling
`J : Sym2 V → ℝ` its *weight* is `w_J(n) = ∏_{{x,y}} J_{xy} ^ n_{xy} / n_{xy}!`. Currents are the
indices of the expansion of the Ising Boltzmann weight into powers of the couplings: the spins enter
the term of `n` through the product of the spins at the sources of `n`. This file contains the
finite combinatorics of currents that this expansion and the switching lemma use.

## Main declarations

* `TauCeti.LatticeFieldTheory.Current V`: the currents, functions on the type `Edge V` of
  unordered pairs of distinct sites.
* `TauCeti.LatticeFieldTheory.sources n`: the sources of a current. The sources of a sum are the
  symmetric difference of the sources (`sources_add`).
* `TauCeti.LatticeFieldTheory.currentWeight J n`: the weight of a current. For the restriction of
  `J` to a set of pairs, only the currents carried by the set have a nonzero weight
  (`currentWeight_indicator`).
* `TauCeti.LatticeFieldTheory.subcurrentEvent B`: the event `𝓕_B` that a current `n` admits a
  current `m ≤ n` with sources `B`.
* `prod_sources`: for signs `s x = ±1` on the sites, the product of `s` over the sources of `n` is
  `∏_{{x,y}} (s x * s y) ^ n_{xy}`.
* `sum_multiIndexChoose_sources_eq`: if `N` admits a current `m ≤ N` with sources `B`, the binomial
  coefficients `multiIndexChoose N m = ∏ e, (N e).choose (m e)` of the currents `m ≤ N` with sources
  `B` have the same sum as those of the currents `m ≤ N` without sources. This is the combinatorial
  content of the switching lemma.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), Definitions 3.1–3.2 and Lemma 3.3.
-/

public section

noncomputable section

open Finset
open scoped symmDiff

namespace TauCeti.LatticeFieldTheory

/-- A current on a set of sites: a function from the unordered pairs of distinct sites to `ℕ`. -/
abbrev Current (V : Type*) : Type _ := Edge V → ℕ

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Sources -/

/-- The sources `∂n` of a current `n`: the sites `x` at which the total current `∑_y n_{xy}` is
odd. -/
def sources (n : Current V) : Finset V :=
  {x | Odd (∑ e with x ∈ e.val, n e)}

@[simp]
theorem mem_sources {n : Current V} {x : V} :
    x ∈ sources n ↔ Odd (∑ e with x ∈ e.val, n e) := by
  simp [sources]

@[simp]
theorem sources_zero : sources (0 : Current V) = ∅ := by
  ext x
  simp

/-- The sources of a sum of currents are the symmetric difference of the sources. -/
@[simp]
theorem sources_add (m n : Current V) : sources (m + n) = sources m ∆ sources n := by
  ext x
  simp only [mem_symmDiff, mem_sources, Pi.add_apply, sum_add_distrib, Nat.odd_iff]
  omega

/-- The current with value `1` on the pair `{x, y}` and `0` elsewhere has sources `x` and `y`. -/
@[simp]
theorem sources_single {x y : V} (hxy : ¬ s(x, y).IsDiag) :
    sources (Pi.single ⟨s(x, y), hxy⟩ 1 : Current V) = {x, y} := by
  ext z
  rw [mem_sources, sum_filter]
  simp only [Pi.single_apply, ← ite_and]
  rw [sum_eq_single_of_mem ⟨s(x, y), hxy⟩ (mem_univ _) fun e _ he ↦ by simp [he]]
  simp only [and_true, Sym2.mem_iff, mem_insert, mem_singleton]
  split_ifs with h <;> simp [h]

/-- For `m ≤ N`, the currents `N - m` and `m` have sources `A` and `B` exactly when `N` and `m` have
sources `A ∆ B` and `B`. -/
theorem sources_sub_eq_and_iff {m N : Current V} (hm : m ≤ N) {A B : Finset V} :
    sources (N - m) = A ∧ sources m = B ↔ sources N = A ∆ B ∧ sources m = B := by
  refine and_congr_left fun hB ↦ ?_
  have h := sources_add (N - m) m
  rw [tsub_add_cancel_of_le hm, hB] at h
  rw [h, symmDiff_left_inj]

/-- For a map `s` to a commutative monoid, the product over the edges `{x, y}` of
`(s x * s y) ^ n_{xy}` is the product over the sites of the powers of `s x` with the total current
at `x` as exponent. -/
theorem prod_mul_pow_current {M : Type*} [CommMonoid M] (s : V → M) (n : Current V) :
    ∏ e : Edge V, (e.val.map s).mul ^ n e = ∏ x, s x ^ ∑ e with x ∈ e.val, n e := by
  have hmul (e : Edge V) : (e.val.map s).mul = ∏ x with x ∈ e.val, s x := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      have hset : ({z | z ∈ s(x, y)} : Finset V) = {x, y} := by ext; simp
      rw [Sym2.map_mk, Sym2.mul_mk, hset, prod_pair (by simpa using he)]
  calc ∏ e : Edge V, (e.val.map s).mul ^ n e
      = ∏ e : Edge V, ∏ x, if x ∈ e.val then s x ^ n e else 1 :=
        prod_congr rfl fun e _ ↦ by rw [hmul, ← prod_pow, prod_filter]
    _ = ∏ x, ∏ e : Edge V, if x ∈ e.val then s x ^ n e else 1 := prod_comm
    _ = ∏ x, s x ^ ∑ e with x ∈ e.val, n e :=
        prod_congr rfl fun x _ ↦ by rw [← prod_filter, prod_pow_eq_pow_sum]

/-- For signs on the sites, the product over the sources of a current `n` is the product over the
edges `{x, y}` of `(s x * s y) ^ n_{xy}`. -/
theorem prod_sources (s : V → ℤˣ) (n : Current V) :
    ∏ x ∈ sources n, s x = ∏ e : Edge V, (e.val.map s).mul ^ n e := by
  rw [prod_mul_pow_current, sources, prod_filter]
  refine prod_congr rfl fun x _ ↦ ?_
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    rw [hk, pow_succ, pow_mul, Int.units_sq, one_pow, one_mul]
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 h
    rw [hk, ← two_mul, pow_mul, Int.units_sq, one_pow]

/-- If signs on the sites agree at the two ends of every edge that carries current, their product
over the sources is `1`. -/
theorem prod_sources_eq_one {s : V → ℤˣ} {n : Current V}
    (h : ∀ x y (hxy : ¬ s(x, y).IsDiag), n ⟨s(x, y), hxy⟩ ≠ 0 → s x = s y) :
    ∏ x ∈ sources n, s x = 1 := by
  rw [prod_sources]
  refine prod_eq_one fun ⟨e, he⟩ _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    by_cases hn : n ⟨s(x, y), he⟩ = 0
    · rw [hn, pow_zero]
    · rw [Sym2.map_mk, Sym2.mul_mk, h x y he hn, Int.units_mul_self, one_pow]

/-! ### Weights -/

/-- The weight `w_J(n) = ∏_{{x,y}} J_{xy} ^ n_{xy} / n_{xy}!` of a current `n` for a coupling
`J`. -/
def currentWeight (J : Sym2 V → ℝ) (n : Current V) : ℝ :=
  ∏ e : Edge V, J e ^ n e / ((n e).factorial : ℝ)

variable {J J' : Sym2 V → ℝ}

theorem currentWeight_def (J : Sym2 V → ℝ) (n : Current V) :
    currentWeight J n = ∏ e : Edge V, J e ^ n e / ((n e).factorial : ℝ) := by
  rw [currentWeight]

/-- The weights of currents depend only on the coupling between distinct sites. -/
theorem currentWeight_congr (h : ∀ e : Edge V, J e = J' e) :
    currentWeight J = currentWeight J' := by
  ext n
  simp only [currentWeight_def, h]

@[simp]
theorem currentWeight_zero_right (J : Sym2 V → ℝ) : currentWeight J 0 = 1 := by
  simp [currentWeight_def]

/-- The weight of a current for the coupling `J_{xy} K_{xy}`. -/
theorem currentWeight_mul_left (J K : Sym2 V → ℝ) (n : Current V) :
    currentWeight (fun e ↦ J e * K e) n = currentWeight J n * ∏ e : Edge V, K e ^ n e := by
  simp only [currentWeight_def, ← prod_mul_distrib, mul_pow]
  exact prod_congr rfl fun e _ ↦ by ring

open scoped Classical in
/-- The weight of a current for the coupling `J` restricted to a set `S` of pairs: the weight for
`J` if the current is carried by `S`, and `0` otherwise. -/
theorem currentWeight_indicator (S : Set (Sym2 V)) (J : Sym2 V → ℝ) (n : Current V) :
    currentWeight (S.indicator J) n =
      if ∀ e : Edge V, n e ≠ 0 → e.val ∈ S then currentWeight J n else 0 := by
  simp only [currentWeight_def]
  split_ifs with h
  · refine prod_congr rfl fun e _ ↦ ?_
    by_cases he : n e = 0
    · simp [he]
    · rw [Set.indicator_of_mem (h e he)]
  · push Not at h
    obtain ⟨e, he, heS⟩ := h
    exact prod_eq_zero (mem_univ e) (by simp [Set.indicator_of_notMem heS, he])

/-- For a ferromagnetic coupling the weights of currents are nonnegative. -/
theorem currentWeight_nonneg (hJ : ∀ e : Edge V, 0 ≤ J e) (n : Current V) :
    0 ≤ currentWeight J n :=
  Finset.prod_nonneg fun e _ ↦ div_nonneg (pow_nonneg (hJ e) _) (Nat.cast_nonneg _)

/-- For a ferromagnetic coupling, a current has positive weight exactly when the coupling is
positive on every edge that carries current. -/
theorem currentWeight_pos_iff (hJ : ∀ e : Edge V, 0 ≤ J e) {n : Current V} :
    0 < currentWeight J n ↔ ∀ e : Edge V, n e ≠ 0 → 0 < J e := by
  rw [(currentWeight_nonneg hJ n).lt_iff_ne', currentWeight_def, prod_ne_zero_iff]
  refine forall_congr' fun e ↦ ?_
  simp only [mem_univ, forall_const, ne_eq, div_eq_zero_iff, pow_eq_zero_iff', Nat.cast_eq_zero,
    (Nat.factorial_pos _).ne', or_false, not_and_or, not_not, (hJ e).lt_iff_ne']
  tauto

/-- The product of the weights of two currents is the weight of their sum times a multi-index
binomial coefficient. -/
theorem currentWeight_mul_currentWeight (J : Sym2 V → ℝ) (k m : Current V) :
    currentWeight J k * currentWeight J m =
      currentWeight J (k + m) * (multiIndexChoose (k + m) m : ℝ) := by
  simp only [currentWeight_def, multiIndexChoose_def, Nat.cast_prod, ← prod_mul_distrib,
    Pi.add_apply]
  refine prod_congr rfl fun e _ ↦ ?_
  have h : (((k e + m e).choose (m e) : ℕ) : ℝ) * (k e).factorial * (m e).factorial =
      (k e + m e).factorial := mod_cast Nat.add_choose_mul_factorial_mul_factorial (k e) (m e)
  have h₁ : ((k e).factorial : ℝ) ≠ 0 := by positivity
  have h₂ : ((m e).factorial : ℝ) ≠ 0 := by positivity
  have h₃ : ((k e + m e).factorial : ℝ) ≠ 0 := by positivity
  rw [pow_add]
  field_simp
  linear_combination (-(J e ^ k e * J e ^ m e)) * h

/-- The weight of one unit of current on the pair `e` is `J_e`. -/
@[simp]
theorem currentWeight_single (J : Sym2 V → ℝ) (e : Edge V) :
    currentWeight J (Pi.single e 1) = J e := by
  rw [currentWeight_def, prod_eq_single_of_mem e (mem_univ e) fun e' _ he' ↦ by simp [he']]
  simp

/-- Adding one unit of current on the pair `e` multiplies the weight by at most `J_e`. -/
theorem currentWeight_add_single_le (hJ : ∀ e : Edge V, 0 ≤ J e) (n : Current V) (e : Edge V) :
    currentWeight J (n + Pi.single e 1) ≤ J e * currentWeight J n := by
  have hc : 1 ≤ multiIndexChoose (n + Pi.single e 1) (Pi.single e 1) :=
    multiIndexChoose_pos_iff.2 le_add_self
  calc currentWeight J (n + Pi.single e 1)
      ≤ currentWeight J (n + Pi.single e 1) *
          (multiIndexChoose (n + Pi.single e 1) (Pi.single e 1) : ℝ) :=
        le_mul_of_one_le_right (currentWeight_nonneg hJ _) (mod_cast hc)
    _ = J e * currentWeight J n := by
        rw [← currentWeight_mul_currentWeight, currentWeight_single, mul_comm]

/-! ### Subcurrents with given sources -/

/-- The event `𝓕_B` of the currents `n` admitting a current `m ≤ n` with sources `B`. -/
def subcurrentEvent (B : Finset V) : Set (Current V) :=
  {n | ∃ m ≤ n, sources m = B}

@[simp]
theorem mem_subcurrentEvent {B : Finset V} {n : Current V} :
    n ∈ subcurrentEvent B ↔ ∃ m ≤ n, sources m = B := Iff.rfl

/-- Every current contains the zero current, which has no sources. -/
@[simp]
theorem subcurrentEvent_empty : subcurrentEvent (∅ : Finset V) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ ⟨0, zero_le, sources_zero⟩

theorem mem_subcurrentEvent_sources (n : Current V) : n ∈ subcurrentEvent (sources n) :=
  ⟨n, le_rfl, rfl⟩

/-- The events `𝓕_B` are increasing: adding current preserves them. -/
theorem isUpperSet_subcurrentEvent (B : Finset V) : IsUpperSet (subcurrentEvent B) :=
  fun _ _ h ⟨m, hm, hB⟩ ↦ ⟨m, hm.trans h, hB⟩

/-- The binomial weights of the currents `m ≤ N` with sources `B` as an average over signs on the
sites. -/
private theorem two_pow_mul_sum_multiIndexChoose_sources (N : Current V) (B : Finset V) :
    2 ^ Fintype.card V * ∑ m ∈ Iic N with sources m = B, (multiIndexChoose N m : ℝ) =
      ∑ s : V → ℤˣ, (∏ x ∈ B, ((s x : ℤ) : ℝ)) *
        ∏ e : Edge V, ((((e.val.map s).mul : ℤˣ) : ℤ) + 1 : ℝ) ^ N e := by
  symm
  calc ∑ s : V → ℤˣ, (∏ x ∈ B, ((s x : ℤ) : ℝ)) *
        ∏ e : Edge V, ((((e.val.map s).mul : ℤˣ) : ℤ) + 1 : ℝ) ^ N e
      = ∑ s : V → ℤˣ, ∑ m ∈ Iic N, (multiIndexChoose N m : ℝ) *
          ((∏ x ∈ B, ((s x : ℤ) : ℝ)) * ∏ x ∈ sources m, ((s x : ℤ) : ℝ)) := by
        refine sum_congr rfl fun s _ ↦ ?_
        rw [← sum_Iic_multiIndexChoose_mul_prod_pow, mul_sum]
        refine sum_congr rfl fun m _ ↦ ?_
        have h : ∏ x ∈ sources m, ((s x : ℤ) : ℝ) =
            ∏ e : Edge V, (((e.val.map s).mul : ℤ) : ℝ) ^ m e :=
          mod_cast congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℝ)) (prod_sources s m)
        simp only [h, one_pow, prod_const_one, mul_one]
        ring
    _ = ∑ m ∈ Iic N, (multiIndexChoose N m : ℝ) *
          if B = sources m then 2 ^ Fintype.card V else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun m _ ↦ by rw [← mul_sum, sum_prod_units_mul_prod_units]
    _ = _ := by
        rw [mul_sum, sum_filter]
        refine sum_congr rfl fun m _ ↦ ?_
        simp only [eq_comm (a := B)]
        split_ifs <;> ring

/-- **The combinatorial switching identity.** If a current `N` admits a current `m ≤ N` with sources
`B`, then the binomial coefficients `multiIndexChoose N m` of the currents `m ≤ N` with sources `B`
and those of the currents `m ≤ N` without sources have the same sum. -/
theorem sum_multiIndexChoose_sources_eq {N : Current V} {B : Finset V}
    (hN : N ∈ subcurrentEvent B) :
    ∑ m ∈ Iic N with sources m = B, multiIndexChoose N m =
      ∑ m ∈ Iic N with sources m = ∅, multiIndexChoose N m := by
  obtain ⟨M, hMN, rfl⟩ := hN
  have key : (2 : ℝ) ^ Fintype.card V *
        ∑ m ∈ Iic N with sources m = sources M, (multiIndexChoose N m : ℝ) =
      2 ^ Fintype.card V * ∑ m ∈ Iic N with sources m = ∅, (multiIndexChoose N m : ℝ) := by
    rw [two_pow_mul_sum_multiIndexChoose_sources, two_pow_mul_sum_multiIndexChoose_sources]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [prod_empty, one_mul]
    -- either the signs disagree along an edge carrying current, and both terms vanish, or the
    -- product of the signs over the sources of `M ≤ N` is `1`
    by_cases h : ∀ x y (hxy : ¬ s(x, y).IsDiag), N ⟨s(x, y), hxy⟩ ≠ 0 → s x = s y
    · have h₁ : ∏ x ∈ sources M, s x = 1 := prod_sources_eq_one fun x y hxy hM ↦
        h x y hxy fun h₀ ↦ hM (Nat.le_zero.1 ((hMN _).trans_eq h₀))
      have h₂ : ∏ x ∈ sources M, ((s x : ℤ) : ℝ) = 1 := by
        rw [← Int.cast_prod, ← Units.coe_prod, h₁, Units.val_one, Int.cast_one]
      rw [h₂, one_mul]
    · push Not at h
      obtain ⟨x, y, hxy, hN, hs⟩ := h
      have h₀ : ∏ e : Edge V, ((((e.val.map s).mul : ℤˣ) : ℤ) + 1 : ℝ) ^ N e = 0 := by
        refine prod_eq_zero (mem_univ ⟨s(x, y), hxy⟩) ?_
        rw [Sym2.map_mk, Sym2.mul_mk, Int.units_ne_iff_eq_neg.1 hs, neg_mul, Int.units_mul_self]
        simpa using hN
      rw [h₀, mul_zero]
  exact_mod_cast mul_left_cancel₀ (by positivity) key

end TauCeti.LatticeFieldTheory
