/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.Computability.AlgebraicCircuit.Basic
import TauCeti.Algebra.BigOperators.Finset.PartialSum

/-!
# The Baur-Strassen theorem

If a multivariate polynomial `f` over a commutative semiring `R` is computed by an arithmetic
circuit with `s` gates, then a single circuit with `5 * s + 2` gates computes `f` together with
all of its formal partial derivatives `MvPolynomial.pderiv v f` (`TauCeti.computesAll_pderiv`).
The bound holds for every type of variables `V` (possibly empty, possibly infinite) and every
commutative semiring `R` (no subtraction or cancellation is used).

The proof uses reverse accumulation (reverse-mode automatic differentiation). For a circuit
`c : Circuit V R s` and an output gate `o : Fin s`, each gate `u` has local edge weights
`c.edgeWeight u k` toward earlier gates `k < u`: `1` per matching input wire of an addition gate,
the sibling input's value per matching wire of a multiplication gate, and `0` otherwise. The
adjoint `c.adjoint o k` satisfies the backward recurrence
`c.adjoint o k = (if o = k then 1 else 0) + ∑ u, c.adjoint o u * c.edgeWeight u k` and the dual
forward recurrence
`c.adjoint o k = (if o = k then 1 else 0) + ∑ w, c.edgeWeight o w * c.adjoint w k`. By induction
on `o`, the partial derivative `pderiv v (c.val o)` equals the sum of `c.adjoint o k` over all
variable gates `k` reading `v` (`TauCeti.Circuit.pderiv_val_eq_sum_adjoint`).

To realize all adjoints and partial derivatives in one circuit, start from `c` and append the
constants `0` and `1` (`s + 2` gates). Sweeping `u` downward from `s - 1` to `0` accumulates
all adjoints using `0` new gates per input, `2` additions per addition gate, and `2`
multiplications plus `2` additions per multiplication gate. Sweeping `k` upward from `0` to
`s - 1` then sums the adjoints of each variable gate using `1` addition per variable gate, while
absent variables reuse the constant gate `0`. Each original gate incurs at most `4` extra gates,
giving at most `s + 2 + 4 * s = 5 * s + 2` gates, padded to `5 * s + 2`.

## Main declarations

* `TauCeti.Gate.var?`: extracts the variable from a variable input gate.
* `TauCeti.Circuit.edgeWeight`: local partial derivative of gate `u` with respect to wire `k`.
* `TauCeti.Circuit.adjoint`: reverse-accumulation adjoint of gate `k` with respect to output `o`.
* `TauCeti.Circuit.adjoint_eq_add_sum`, `TauCeti.Circuit.adjoint_eq_add_sum_left`: backward and
  forward recurrences for circuit adjoints.
* `TauCeti.Circuit.pderiv_val_eq_sum_adjoint`: reverse-mode differentiation identity for circuits.
* `TauCeti.Circuit.computesAll_pderiv`: explicit Baur-Strassen theorem for a circuit and output.
* `TauCeti.computesAll_pderiv`: Baur-Strassen theorem: `Computes f s` implies one circuit with
  `5 * s + 2` gates computes `f` and `pderiv v f` for all `v : V`.
* `TauCeti.Computes.pderiv`: single-derivative corollary of `TauCeti.computesAll_pderiv`.

## References

* W. Baur and V. Strassen, *The complexity of partial derivatives*, Theoretical Computer Science
  22 (1983), 317-330.
* R. Saptharishi, *A survey of lower bounds in arithmetic circuit complexity*, version 9.0.3,
  Lemma 6.3, p. 60, and Section 6.1.2, p. 61.
* A. Shpilka and A. Yehudayoff, *Arithmetic circuits: a survey of recent results and open
  questions*, Foundations and Trends in Theoretical Computer Science 5 (2010), Thm. 2.5, p. 15.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti

universe u v

namespace Gate

variable {V : Type u} {R : Type v} {k : ℕ}

/-- Extracts `some v` from a variable input gate `var v`, and `none` from every other gate. -/
def var? : Gate V R k → Option V
  | var v => some v
  | const _ => none
  | add _ _ => none
  | mul _ _ => none

@[simp]
theorem var?_var (v : V) : (var v : Gate V R k).var? = some v := by
  rfl

@[simp]
theorem var?_const (a : R) : (const a : Gate V R k).var? = none := by
  rfl

@[simp]
theorem var?_add (i j : Fin k) : (add i j : Gate V R k).var? = none := by
  rfl

@[simp]
theorem var?_mul (i j : Fin k) : (mul i j : Gate V R k).var? = none := by
  rfl

/-- A gate has `g.var? = some v` if and only if it is the variable input gate `var v`. -/
@[simp]
theorem var?_eq_some_iff {g : Gate V R k} {v : V} : g.var? = some v ↔ g = .var v := by
  cases g <;> simp

end Gate

namespace Circuit

variable {V : Type u} {R : Type v}

section Adjoint

variable [CommSemiring R] {s : ℕ}

/-- The local edge weight (local partial derivative) from gate `u` to wire `k` in a circuit `c`:
`0` for input gates, `1` per matching input wire for an addition gate, and the value of the other
input wire per matching wire for a multiplication gate. -/
def edgeWeight (c : Circuit V R s) (u k : Fin s) : MvPolynomial V R :=
  match c u with
  | .var _ => 0
  | .const _ => 0
  | .add i j =>
      (if Fin.castLT i (i.isLt.trans u.isLt) = k then 1 else 0) +
      (if Fin.castLT j (j.isLt.trans u.isLt) = k then 1 else 0)
  | .mul i j =>
      (if Fin.castLT i (i.isLt.trans u.isLt) = k then
        c.val (Fin.castLT j (j.isLt.trans u.isLt)) else 0) +
      (if Fin.castLT j (j.isLt.trans u.isLt) = k then
        c.val (Fin.castLT i (i.isLt.trans u.isLt)) else 0)

theorem edgeWeight_of_var (c : Circuit V R s) {u : Fin s} {w : V} (h : c u = .var w) (k : Fin s) :
    c.edgeWeight u k = 0 := by
  simp [edgeWeight, h]

theorem edgeWeight_of_const (c : Circuit V R s) {u : Fin s} {a : R} (h : c u = .const a)
    (k : Fin s) : c.edgeWeight u k = 0 := by
  simp [edgeWeight, h]

theorem edgeWeight_of_add (c : Circuit V R s) {u : Fin s} {i j : Fin u} (h : c u = .add i j)
    (k : Fin s) :
    c.edgeWeight u k =
      (if Fin.castLT i (i.isLt.trans u.isLt) = k then 1 else 0) +
      (if Fin.castLT j (j.isLt.trans u.isLt) = k then 1 else 0) := by
  simp [edgeWeight, h]

theorem edgeWeight_of_mul (c : Circuit V R s) {u : Fin s} {i j : Fin u} (h : c u = .mul i j)
    (k : Fin s) :
    c.edgeWeight u k =
      (if Fin.castLT i (i.isLt.trans u.isLt) = k then
        c.val (Fin.castLT j (j.isLt.trans u.isLt)) else 0) +
      (if Fin.castLT j (j.isLt.trans u.isLt) = k then
        c.val (Fin.castLT i (i.isLt.trans u.isLt)) else 0) := by
  simp [edgeWeight, h]

/-- Local edge weights vanish whenever `u ≤ k`, since every gate reads strictly earlier gates. -/
theorem edgeWeight_of_le (c : Circuit V R s) {u k : Fin s} (h : u ≤ k) :
    c.edgeWeight u k = 0 := by
  have hne (i : Fin u) : Fin.castLT i (i.isLt.trans u.isLt) ≠ k :=
    ne_of_lt (lt_of_lt_of_le (Fin.lt_def.mpr (by simp [i.isLt])) h)
  unfold edgeWeight
  rcases c u with w | a | ⟨i, j⟩ | ⟨i, j⟩
  · rfl
  · rfl
  · simp [hne i, hne j]
  · simp [hne i, hne j]

/-- The reverse-accumulation adjoint of gate `k` with respect to output gate `o`, defined by
backward recursion on `k`. -/
def adjoint (c : Circuit V R s) (o k : Fin s) : MvPolynomial V R :=
  (if o = k then 1 else 0) +
    ∑ u : Fin s, if _ : k < u then c.adjoint o u * c.edgeWeight u k else 0
termination_by s - k.val
decreasing_by omega

/-- Backward recurrence for `Circuit.adjoint`: the sum extends to all gates `u` because
`edgeWeight u k = 0` for `u ≤ k`. -/
theorem adjoint_eq_add_sum (c : Circuit V R s) (o k : Fin s) :
    c.adjoint o k = (if o = k then 1 else 0) + ∑ u : Fin s, c.adjoint o u * c.edgeWeight u k := by
  rw [adjoint]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [c.edgeWeight_of_le (not_lt.mp h), mul_zero]

/-- Forward recurrence for `Circuit.adjoint`, dual to `adjoint_eq_add_sum`. -/
theorem adjoint_eq_add_sum_left (c : Circuit V R s) (o k : Fin s) :
    c.adjoint o k = (if o = k then 1 else 0) + ∑ w : Fin s, c.edgeWeight o w * c.adjoint w k := by
  induction k using WellFoundedGT.induction generalizing o with
  | ind k ih =>
    have h1 : ∀ w : Fin s, c.edgeWeight o w * c.adjoint w k =
        c.edgeWeight o w * (if w = k then 1 else 0) +
        ∑ u : Fin s, (c.edgeWeight o w * c.adjoint w u) * c.edgeWeight u k := fun w ↦ by
      rw [c.adjoint_eq_add_sum w k, mul_add, Finset.mul_sum]
      simp_rw [mul_assoc]
    have h2 : ∑ w : Fin s, c.edgeWeight o w * (if w = k then 1 else 0) =
        ∑ u : Fin s, (if o = u then 1 else 0) * c.edgeWeight u k := by
      simp
    have h3 : ∑ u : Fin s, ((if o = u then 1 else 0) +
        ∑ w : Fin s, c.edgeWeight o w * c.adjoint w u) * c.edgeWeight u k =
        ∑ u : Fin s, c.adjoint o u * c.edgeWeight u k := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rcases lt_or_ge k u with hku | huk
      · rw [← ih u hku o]
      · simp [c.edgeWeight_of_le huk]
    rw [c.adjoint_eq_add_sum o k]
    congr 1
    calc ∑ u : Fin s, c.adjoint o u * c.edgeWeight u k
        = ∑ u : Fin s, (if o = u then 1 else 0) * c.edgeWeight u k +
            ∑ u : Fin s, (∑ w : Fin s, c.edgeWeight o w * c.adjoint w u) * c.edgeWeight u k := by
          rw [← h3, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [add_mul]
      _ = ∑ w : Fin s, c.edgeWeight o w * (if w = k then 1 else 0) +
            ∑ w : Fin s, ∑ u : Fin s, (c.edgeWeight o w * c.adjoint w u) * c.edgeWeight u k := by
          rw [h2, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp_rw [Finset.sum_mul]
      _ = ∑ w : Fin s, c.edgeWeight o w * c.adjoint w k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w _ ↦ (h1 w).symm

/-- Gates strictly after the output `o` have zero adjoint. -/
theorem adjoint_of_lt (c : Circuit V R s) {o k : Fin s} (h : o < k) : c.adjoint o k = 0 := by
  induction k using WellFoundedGT.induction with
  | ind k ih =>
    rw [adjoint, ite_eq_right (ne_of_lt h), zero_add]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with hku
    · rw [ih u hku (h.trans hku), zero_mul]
    · rfl

/-- The adjoint of the output gate with respect to itself is `1`. -/
@[simp]
theorem adjoint_self (c : Circuit V R s) (o : Fin s) : c.adjoint o o = 1 := by
  rw [adjoint, ite_eq_left rfl]
  suffices ∑ u : Fin s, (if _ : o < u then c.adjoint o u * c.edgeWeight u o else 0) = 0 by
    rw [this, add_zero]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  split_ifs with hou
  · rw [c.adjoint_of_lt hou, zero_mul]
  · rfl

/-- The local partial-derivative contribution of a single gate `o`. -/
private theorem pderiv_val_eq_add_sum_edgeWeight [DecidableEq V] (c : Circuit V R s) (o : Fin s)
    (v : V) :
    pderiv v (c.val o) =
      (if (c o).var? = some v then 1 else 0) +
      ∑ w : Fin s, c.edgeWeight o w * pderiv v (c.val w) := by
  rw [val_apply]
  cases h : c o with
  | var w =>
    simp only [Gate.eval_var, Gate.var?_var, Option.some.injEq, c.edgeWeight_of_var h, zero_mul,
      Finset.sum_const_zero, add_zero]
    by_cases hwv : w = v
    · subst hwv; simp
    · simp [hwv]
  | const a =>
    simp [c.edgeWeight_of_const h]
  | add i j =>
    simp only [Gate.eval_add, Gate.var?_add, reduceCtorEq, ↓reduceIte, zero_add,
      c.edgeWeight_of_add h, map_add, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | mul i j =>
    simp only [Gate.eval_mul, Gate.var?_mul, reduceCtorEq, ↓reduceIte, zero_add,
      c.edgeWeight_of_mul h, pderiv_mul, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact congrArg (· + _) (mul_comm _ _)

/-- **Reverse-mode differentiation for circuits.** The partial derivative `pderiv v (c.val o)`
equals the sum of the adjoints `c.adjoint o k` over all variable gates `k` reading `v`. -/
theorem pderiv_val_eq_sum_adjoint [DecidableEq V] (c : Circuit V R s) (o : Fin s) (v : V) :
    pderiv v (c.val o) = ∑ k : Fin s with (c k).var? = some v, c.adjoint o k := by
  suffices h : pderiv v (c.val o) =
      ∑ k : Fin s, c.adjoint o k * (if (c k).var? = some v then 1 else 0) by
    rw [h, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    rw [c.pderiv_val_eq_add_sum_edgeWeight o v]
    have hsum : ∑ w : Fin s, c.edgeWeight o w * pderiv v (c.val w) =
        ∑ w : Fin s, c.edgeWeight o w *
          ∑ k : Fin s, c.adjoint w k * (if (c k).var? = some v then 1 else 0) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rcases lt_or_ge w o with hwo | how
      · rw [ih w hwo]
      · simp [c.edgeWeight_of_le how]
    rw [hsum]
    have hlead : (if (c o).var? = some v then (1 : MvPolynomial V R) else 0) =
        ∑ k : Fin s, (if o = k then 1 else 0) * (if (c k).var? = some v then 1 else 0) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hlead]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [c.adjoint_eq_add_sum_left o k, add_mul, Finset.sum_mul]

end Adjoint

section GateCost

/-- Extra gates used in the backward adjoint sweep when processing one gate `g`. -/
private def adjStepCost {k : ℕ} : Gate V R k → ℕ
  | .var _ => 0
  | .const _ => 0
  | .add _ _ => 2
  | .mul _ _ => 4

/-- Extra gates used in the variable-accumulation sweep when processing one gate `g`. -/
private def varStepCost {k : ℕ} : Gate V R k → ℕ
  | .var _ => 1
  | .const _ => 0
  | .add _ _ => 0
  | .mul _ _ => 0

private theorem adjStepCost_add_varStepCost_le {k : ℕ} (g : Gate V R k) :
    adjStepCost g + varStepCost g ≤ 4 := by
  cases g <;> simp [adjStepCost, varStepCost]

end GateCost

section ReverseAccumulation

variable [CommSemiring R] {s : ℕ}

/-- Appends one addition gate to accumulate `d` into slot `t` of a family `F`. -/
private theorem exists_snoc_add_wire {ι : Type*} [DecidableEq ι] {n : ℕ} (c : Circuit V R n)
    {F : ι → MvPolynomial V R} (hF : ∀ k, F k ∈ Set.range c.val) (t : ι)
    {d : MvPolynomial V R} (hd : d ∈ Set.range c.val) :
    ∃ c' : Circuit V R (n + 1), Set.range c.val ⊆ Set.range c'.val ∧
      ∀ k, F k + (if t = k then d else 0) ∈ Set.range c'.val := by
  rcases hF t with ⟨i, hi⟩
  rcases hd with ⟨j, hj⟩
  refine ⟨c.snoc (.add i j), c.range_val_subset_range_val_snoc _, fun k ↦ ?_⟩
  by_cases htk : t = k
  · subst htk
    exact ⟨Fin.last n, by simp [hi, hj]⟩
  · simp [htk, c.range_val_subset_range_val_snoc _ (hF k)]

/-- Appends two addition gates to accumulate `d₁` into slot `t₁` and `d₂` into slot `t₂`. -/
private theorem exists_snoc_add_two_wires {n : ℕ} (c : Circuit V R n)
    {F : Fin s → MvPolynomial V R} (hF : ∀ k, F k ∈ Set.range c.val) (t₁ t₂ : Fin s)
    {d₁ d₂ : MvPolynomial V R} (hd₁ : d₁ ∈ Set.range c.val) (hd₂ : d₂ ∈ Set.range c.val) :
    ∃ c' : Circuit V R (n + 2), Set.range c.val ⊆ Set.range c'.val ∧
      ∀ k, F k + ((if t₁ = k then d₁ else 0) + (if t₂ = k then d₂ else 0)) ∈ Set.range c'.val := by
  obtain ⟨c₁, h₁, hF₁⟩ := exists_snoc_add_wire c hF t₁ hd₁
  obtain ⟨c₂, h₂, hF₂⟩ := exists_snoc_add_wire c₁ hF₁ t₂ (h₁ hd₂)
  refine ⟨c₂, h₁.trans h₂, fun k ↦ ?_⟩
  simpa [add_assoc] using hF₂ k

/-- Partial adjoint of gate `k` after processing the last `d` gates in reverse order. -/
private def partAdj (c : Circuit V R s) (o : Fin s) (d : ℕ) (k : Fin s) : MvPolynomial V R :=
  (if o = k then 1 else 0) +
    prefixSum d fun i : Fin s ↦ c.adjoint o i.rev * c.edgeWeight i.rev k

private theorem partAdj_rev_eq_adjoint (c : Circuit V R s) (o : Fin s) {d : ℕ} (hd : d < s) :
    partAdj c o d (⟨d, hd⟩ : Fin s).rev = c.adjoint o (⟨d, hd⟩ : Fin s).rev := by
  rw [partAdj, c.adjoint_eq_add_sum, prefixSum_def,
    ← Equiv.sum_comp Fin.revPerm fun u ↦ c.adjoint o u * c.edgeWeight u _, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.revPerm_apply]
  split_ifs with h
  · rfl
  · rw [c.edgeWeight_of_le (Fin.rev_le_rev.mpr (Fin.le_def.mpr (not_lt.mp h))), mul_zero]

/-- One backward step of reverse accumulation at gate `u₀ = (⟨d, hd⟩ : Fin s).rev`. -/
private theorem exists_circuit_partAdj_step (c : Circuit V R s) (o : Fin s) {d n : ℕ}
    (hd : d < s) (c' : Circuit V R n) (hc : Set.range c.val ⊆ Set.range c'.val)
    (hF : ∀ k : Fin s, partAdj c o d k ∈ Set.range c'.val) :
    ∃ n', n' ≤ n + adjStepCost (c (⟨d, hd⟩ : Fin s).rev) ∧
      ∃ c'' : Circuit V R n',
        Set.range c'.val ⊆ Set.range c''.val ∧
        ∀ k : Fin s, partAdj c o (d + 1) k ∈ Set.range c''.val := by
  set u₀ : Fin s := (⟨d, hd⟩ : Fin s).rev with hu₀
  have hstep : ∀ k, partAdj c o (d + 1) k =
      partAdj c o d k + c.adjoint o u₀ * c.edgeWeight u₀ k := fun k ↦ by
    rw [partAdj, partAdj, prefixSum_succ hd, add_assoc, ← hu₀]
  have hA : c.adjoint o u₀ ∈ Set.range c'.val := by
    rw [hu₀, ← partAdj_rev_eq_adjoint c o hd]
    exact hF u₀
  cases hu : c u₀ with
  | var w =>
    refine ⟨n, by simp [adjStepCost], c', Set.Subset.rfl, fun k ↦ ?_⟩
    rw [hstep k, c.edgeWeight_of_var hu, mul_zero, add_zero]
    exact hF k
  | const a =>
    refine ⟨n, by simp [adjStepCost], c', Set.Subset.rfl, fun k ↦ ?_⟩
    rw [hstep k, c.edgeWeight_of_const hu, mul_zero, add_zero]
    exact hF k
  | add i j =>
    set i' : Fin s := Fin.castLT i (i.isLt.trans u₀.isLt)
    set j' : Fin s := Fin.castLT j (j.isLt.trans u₀.isLt)
    obtain ⟨c₂, h₂, hF₂⟩ := exists_snoc_add_two_wires c' hF i' j' hA hA
    refine ⟨n + 2, by simp [adjStepCost], c₂, h₂, fun k ↦ ?_⟩
    rw [hstep k, c.edgeWeight_of_add hu, mul_add, mul_ite, mul_ite, mul_one, mul_zero]
    exact hF₂ k
  | mul i j =>
    set i' : Fin s := Fin.castLT i (i.isLt.trans u₀.isLt)
    set j' : Fin s := Fin.castLT j (j.isLt.trans u₀.isLt)
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hc ⟨j', rfl⟩
    obtain ⟨e, he⟩ := hc ⟨i', rfl⟩
    let c₁ := c'.snoc (.mul a b)
    let c₂ := c₁.snoc (.mul a.castSucc e.castSucc)
    have h₁₂ : Set.range c'.val ⊆ Set.range c₂.val :=
      (c'.range_val_subset_range_val_snoc _).trans (c₁.range_val_subset_range_val_snoc _)
    have hd₁ : c.adjoint o u₀ * c.val j' ∈ Set.range c₂.val :=
      ⟨(Fin.last n).castSucc, by simp [c₂, c₁, ha, hb]⟩
    have hd₂ : c.adjoint o u₀ * c.val i' ∈ Set.range c₂.val :=
      ⟨Fin.last (n + 1), by simp [c₂, c₁, ha, he]⟩
    obtain ⟨c₄, h₄, hF₄⟩ := exists_snoc_add_two_wires c₂ (fun k ↦ h₁₂ (hF k)) i' j' hd₁ hd₂
    refine ⟨n + 4, by simp [adjStepCost], c₄, h₁₂.trans h₄, fun k ↦ ?_⟩
    rw [hstep k, c.edgeWeight_of_mul hu, mul_add, mul_ite, mul_ite, mul_zero]
    exact hF₄ k

/-- Backward sweep computing all partial adjoints `partAdj c o d`. -/
private theorem exists_circuit_partAdj (c : Circuit V R s) (o : Fin s) (d : ℕ) :
    ∃ n, n ≤ s + 2 + prefixSum d (fun i : Fin s ↦ adjStepCost (c i.rev)) ∧
      ∃ c' : Circuit V R n,
        Set.range c.val ⊆ Set.range c'.val ∧
        (0 : MvPolynomial V R) ∈ Set.range c'.val ∧
        ∀ k : Fin s, partAdj c o d k ∈ Set.range c'.val := by
  induction d with
  | zero =>
    let c₁ := c.snoc (.const 0)
    let c₂ := c₁.snoc (.const 1)
    have hsub : Set.range c.val ⊆ Set.range c₂.val :=
      (c.range_val_subset_range_val_snoc _).trans (c₁.range_val_subset_range_val_snoc _)
    have h0 : (0 : MvPolynomial V R) ∈ Set.range c₂.val :=
      ⟨(Fin.last s).castSucc, by simp [c₂, c₁]⟩
    have h1 : (1 : MvPolynomial V R) ∈ Set.range c₂.val :=
      ⟨Fin.last (s + 1), by simp [c₂]⟩
    refine ⟨s + 2, by simp, c₂, hsub, h0, fun k ↦ ?_⟩
    simp only [partAdj, prefixSum_zero, add_zero]
    split_ifs
    · exact h1
    · exact h0
  | succ d ih =>
    obtain ⟨n, hn, c', hc', h0, hF⟩ := ih
    by_cases hd : d < s
    · obtain ⟨n', hn', c'', hsub, hF'⟩ := exists_circuit_partAdj_step c o hd c' hc' hF
      refine ⟨n', ?_, c'', hc'.trans hsub, hsub h0, hF'⟩
      rw [prefixSum_succ hd]
      omega
    · have hge : s ≤ d := not_lt.mp hd
      refine ⟨n, ?_, c', hc', h0, fun k ↦ ?_⟩
      · rw [prefixSum_of_le (hge.trans d.le_succ), ← prefixSum_of_le hge]
        exact hn
      · simpa only [partAdj, prefixSum_of_le (hge.trans d.le_succ), ← prefixSum_of_le hge] using
          hF k

/-- Forward sweep accumulating the partial derivatives of `c.val o` from the adjoints. -/
private theorem exists_circuit_partDeriv [DecidableEq V] (c : Circuit V R s) (o : Fin s)
    {n₁ : ℕ} (c₁ : Circuit V R n₁) (h0 : (0 : MvPolynomial V R) ∈ Set.range c₁.val)
    (hadj : ∀ k : Fin s, c.adjoint o k ∈ Set.range c₁.val) (t : ℕ) :
    ∃ n, n ≤ n₁ + prefixSum t (fun k : Fin s ↦ varStepCost (c k)) ∧
      ∃ c' : Circuit V R n,
        Set.range c₁.val ⊆ Set.range c'.val ∧
        ∀ v : V,
          prefixSum t (fun k : Fin s ↦ if (c k).var? = some v then c.adjoint o k else 0) ∈
            Set.range c'.val := by
  induction t with
  | zero =>
    exact ⟨n₁, Nat.le_add_right _ _, c₁, Set.Subset.rfl, fun _ ↦ by simpa using h0⟩
  | succ t ih =>
    obtain ⟨n, hn, c', hsub₁, hF⟩ := ih
    by_cases hts : t < s
    · cases hk : c ⟨t, hts⟩ with
      | var w =>
        obtain ⟨c'', hsub₂, hF'⟩ := exists_snoc_add_wire c' hF w (hsub₁ (hadj ⟨t, hts⟩))
        refine ⟨n + 1, ?_, c'', hsub₁.trans hsub₂, fun v ↦ ?_⟩
        · rw [prefixSum_succ hts, hk, varStepCost]
          omega
        · rw [prefixSum_succ hts, hk, Gate.var?_var]
          simpa only [Option.some.injEq] using hF' v
      | const a | add i j | mul i j =>
        refine ⟨n, ?_, c', hsub₁, fun v ↦ ?_⟩
        · rw [prefixSum_succ hts]
          omega
        · rw [prefixSum_succ hts, hk]
          simpa using hF v
    · have hge : s ≤ t := not_lt.mp hts
      refine ⟨n, ?_, c', hsub₁, fun v ↦ ?_⟩
      · rw [prefixSum_of_le (hge.trans t.le_succ), ← prefixSum_of_le hge]
        exact hn
      · simpa only [prefixSum_of_le (hge.trans t.le_succ), ← prefixSum_of_le hge] using hF v

/-- **Baur-Strassen theorem for a circuit.** For any circuit `c` with `s` gates and any output
position `o`, one circuit with `5 * s + 2` gates computes `c.val o` together with `pderiv v
(c.val o)` for every variable `v`. -/
theorem computesAll_pderiv (c : Circuit V R s) (o : Fin s) :
    ComputesAll (fun x : Option V ↦ x.elim (c.val o) fun v ↦ pderiv v (c.val o)) (5 * s + 2) := by
  classical
  obtain ⟨n₁, hn₁, c₁, hc₁, h0, hpart⟩ := exists_circuit_partAdj c o s
  have hadj : ∀ k : Fin s, c.adjoint o k ∈ Set.range c₁.val := fun k ↦ by
    have h := hpart k
    rw [partAdj, prefixSum_comp_rev le_rfl fun u ↦ c.adjoint o u * c.edgeWeight u k] at h
    simpa [← c.adjoint_eq_add_sum] using h
  obtain ⟨n₂, hn₂, c₂, hsub₂, hderiv⟩ := exists_circuit_partDeriv c o c₁ h0 hadj s
  have hcomp : ComputesAll
      (fun x : Option V ↦ x.elim (c.val o) fun v ↦ pderiv v (c.val o)) n₂ := by
    refine computesAll_iff.mpr ⟨c₂, fun x ↦ ?_⟩
    cases x with
    | none => exact hsub₂ (hc₁ ⟨o, rfl⟩)
    | some v =>
      have h := hderiv v
      rw [prefixSum_of_le le_rfl, ← Finset.sum_filter, ← c.pderiv_val_eq_sum_adjoint o v] at h
      exact h
  have hsum : ∑ k : Fin s, (adjStepCost (c k) + varStepCost (c k)) ≤ 4 * s := by
    calc ∑ k : Fin s, (adjStepCost (c k) + varStepCost (c k))
        ≤ ∑ _k : Fin s, 4 := Finset.sum_le_sum fun k _ ↦ adjStepCost_add_varStepCost_le (c k)
      _ = 4 * s := by simp [mul_comm]
  have hle : n₂ ≤ 5 * s + 2 := by
    rw [prefixSum_comp_rev le_rfl fun u ↦ adjStepCost (c u)] at hn₁
    simp only [Nat.sub_self, zero_le, Finset.filter_true] at hn₁
    rw [prefixSum_of_le le_rfl] at hn₂
    rw [Finset.sum_add_distrib] at hsum
    omega
  exact hcomp.mono hle

end ReverseAccumulation

end Circuit

section Main

variable {V : Type u} {R : Type v} [CommSemiring R]

/-- **Baur-Strassen theorem.** Over any commutative semiring `R`, if `f` is computed with `s`
gates, then one circuit with `5 * s + 2` gates computes `f` and all of its partial derivatives. -/
theorem computesAll_pderiv {f : MvPolynomial V R} {s : ℕ} (hf : Computes f s) :
    ComputesAll (fun o : Option V ↦ o.elim f fun v ↦ pderiv v f) (5 * s + 2) := by
  obtain ⟨c, o, rfl⟩ := computes_iff.mp hf
  exact c.computesAll_pderiv o

/-- If `f` is computed with `s` gates, then every partial derivative `pderiv v f` is computed with
`5 * s + 2` gates. -/
theorem Computes.pderiv {f : MvPolynomial V R} {s : ℕ} (hf : Computes f s) (v : V) :
    Computes (MvPolynomial.pderiv v f) (5 * s + 2) :=
  (computesAll_pderiv hf).computes (some v)

end Main

section Examples

/-- The two-gate squaring circuit `x, x * x` over `ℤ`. -/
private def sqCircuit : Circuit (Fin 1) ℤ 2
  | ⟨0, _⟩ => .var 0
  | ⟨1, _⟩ => .mul (0 : Fin 1) (0 : Fin 1)

private theorem sqCircuit_zero : sqCircuit 0 = .var 0 := rfl

private theorem sqCircuit_one : sqCircuit 1 = .mul (0 : Fin 1) (0 : Fin 1) := rfl

private theorem sqCircuit_val_zero : sqCircuit.val 0 = X 0 := by
  rw [Circuit.val_apply, sqCircuit_zero, Gate.eval_var]

private theorem sqCircuit_val_one : sqCircuit.val 1 = X 0 ^ 2 := by
  rw [Circuit.val_apply, sqCircuit_one, Gate.eval_mul]
  simpa [sq] using congrArg (fun p ↦ p * p) sqCircuit_val_zero

/-- Concrete check: for `f = x ^ 2` computed by `x, x * x` (`s = 2`), the adjoint of `x` is
`2 * x`, `pderiv x f = 2 * x`, and one circuit with `5 * 2 + 2 = 12` gates computes `f` and its
partial derivative. -/
example :
    sqCircuit.val 1 = X 0 ^ 2 ∧
    sqCircuit.adjoint 1 0 = 2 * X 0 ∧
    pderiv 0 (sqCircuit.val 1) = 2 * X 0 ∧
    ComputesAll (fun o : Option (Fin 1) ↦ o.elim (X 0 ^ 2 : MvPolynomial (Fin 1) ℤ)
      fun v ↦ pderiv v (X 0 ^ 2)) 12 := by
  have hadj : sqCircuit.adjoint 1 0 = 2 * X 0 := by
    rw [Circuit.adjoint_eq_add_sum, Fin.sum_univ_two]
    have he0 : sqCircuit.edgeWeight 0 0 = 0 := sqCircuit.edgeWeight_of_le le_rfl
    have he1 : sqCircuit.edgeWeight 1 0 = X 0 + X 0 := by
      rw [sqCircuit.edgeWeight_of_mul sqCircuit_one]
      simp [sqCircuit_val_zero]
    simp [he0, he1, two_mul]
  have hpd : pderiv 0 (sqCircuit.val 1) = 2 * X 0 := by
    rw [sqCircuit.pderiv_val_eq_sum_adjoint 1 0]
    have hfilt : Finset.univ.filter (fun k : Fin 2 ↦ (sqCircuit k).var? = some 0) = {0} := by
      ext k
      fin_cases k
      · simp [sqCircuit_zero]
      · simp [sqCircuit_one]
    rw [hfilt, Finset.sum_singleton, hadj]
  exact ⟨sqCircuit_val_one, hadj, hpd,
    computesAll_pderiv (computes_iff.mpr ⟨sqCircuit, 1, sqCircuit_val_one⟩)⟩

/-- Four-gate circuit `x, x * x, y, x * x + y` over variables `x = 0, y = 1, z = 2`. -/
private def nonLastCircuit : Circuit (Fin 3) ℤ 4
  | ⟨0, _⟩ => .var 0
  | ⟨1, _⟩ => .mul (0 : Fin 1) (0 : Fin 1)
  | ⟨2, _⟩ => .var 1
  | ⟨3, _⟩ => .add (1 : Fin 3) (2 : Fin 3)

/-- Concrete check: the output need not be the last gate, and absent variables have derivative `0`.
For `x, x * x, y, x * x + y` over variables `x = 0, y = 1, z = 2` with output `o = 1`, we obtain
`c.val 1 = x ^ 2`, `c.adjoint 1 2 = 0`, `c.adjoint 1 3 = 0`, `pderiv x = 2 * x`, `pderiv y = 0`,
and `pderiv z = 0`. -/
example :
    nonLastCircuit.val 1 = X 0 ^ 2 ∧
    nonLastCircuit.adjoint 1 2 = 0 ∧
    nonLastCircuit.adjoint 1 3 = 0 ∧
    pderiv 0 (nonLastCircuit.val 1) = 2 * X 0 ∧
    pderiv 1 (nonLastCircuit.val 1) = 0 ∧
    pderiv 2 (nonLastCircuit.val 1) = 0 := by
  have hv0 : nonLastCircuit.val 0 = X 0 := by
    rw [Circuit.val_apply]; simp [nonLastCircuit]
  have hv1 : nonLastCircuit.val 1 = X 0 ^ 2 := by
    rw [Circuit.val_apply]; simp [nonLastCircuit, hv0, sq]
  have ha2 : nonLastCircuit.adjoint 1 2 = 0 := nonLastCircuit.adjoint_of_lt (by decide)
  have ha3 : nonLastCircuit.adjoint 1 3 = 0 := nonLastCircuit.adjoint_of_lt (by decide)
  have hp0 : pderiv 0 (nonLastCircuit.val 1) = 2 * X 0 := by
    rw [hv1, pderiv_pow]; norm_num
  have h0 : nonLastCircuit 0 = .var 0 := rfl
  have h1 : nonLastCircuit 1 = .mul (0 : Fin 1) (0 : Fin 1) := rfl
  have h2 : nonLastCircuit 2 = .var 1 := rfl
  have h3 : nonLastCircuit 3 = .add (1 : Fin 3) (2 : Fin 3) := rfl
  have hp1 : pderiv 1 (nonLastCircuit.val 1) = 0 := by
    rw [nonLastCircuit.pderiv_val_eq_sum_adjoint 1 1, Finset.sum_filter, Fin.sum_univ_four]
    simp [h0, h1, h2, h3, ha2]
  have hp2 : pderiv 2 (nonLastCircuit.val 1) = 0 := by
    rw [nonLastCircuit.pderiv_val_eq_sum_adjoint 1 2, Finset.sum_filter, Fin.sum_univ_four]
    simp [h0, h1, h2, h3]
  exact ⟨hv1, ha2, ha3, hp0, hp1, hp2⟩

/-- Sharpness of `Circuit.adjoint_of_lt`: the strict inequality `o < k` cannot be relaxed to
`o ≤ k`, because `c.adjoint o o = 1 ≠ 0` over `ℤ`. -/
example : sqCircuit.adjoint 1 1 ≠ 0 := by
  rw [sqCircuit.adjoint_self]
  exact one_ne_zero

/-- Sharpness: the hypothesis `Computes f s` in `computesAll_pderiv` cannot be dropped. For
`f = X 0 ^ 3` over `ℤ` and `s = 0`, `f` has degree `3 > 2 ^ (2 - 1)`, so no circuit with
`5 * 0 + 2 = 2` gates computes `f` and its partial derivative. -/
example :
    ¬ Computes (X 0 ^ 3 : MvPolynomial (Fin 1) ℤ) 0 ∧
    ¬ ComputesAll (fun o : Option (Fin 1) ↦ o.elim (X 0 ^ 3 : MvPolynomial (Fin 1) ℤ)
      fun v ↦ pderiv v (X 0 ^ 3)) (5 * 0 + 2) := by
  refine ⟨not_computes_zero, fun h ↦ ?_⟩
  have hdeg := (h.computes none).totalDegree_le
  simp only [Option.elim] at hdeg
  rw [totalDegree_X_pow] at hdeg
  omega

/-- Sharpness: extra gates beyond `s` are strictly necessary to compute `f` together with its
partial derivatives. Over `ℤ`, `X 0 ^ 2` is computed with `2` gates, but no circuit with `2`
gates computes both `X 0 ^ 2` and `pderiv 0 (X 0 ^ 2) = 2 * X 0`. -/
example :
    Computes (X 0 ^ 2 : MvPolynomial (Fin 1) ℤ) 2 ∧
    ¬ ComputesAll (fun o : Option (Fin 1) ↦ o.elim (X 0 ^ 2 : MvPolynomial (Fin 1) ℤ)
      fun v ↦ pderiv v (X 0 ^ 2)) 2 := by
  refine ⟨computes_iff.mpr ⟨sqCircuit, 1, sqCircuit_val_one⟩, fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := computesAll_iff.mp h
  obtain ⟨k₀, hk₀⟩ := hc none
  obtain ⟨k₁, hk₁⟩ := hc (some 0)
  have hp : pderiv 0 (X 0 ^ 2 : MvPolynomial (Fin 1) ℤ) = 2 * X 0 := by
    rw [pderiv_pow]; norm_num
  simp only [Option.elim, hp] at hk₀ hk₁
  have h0 : IsProjEntry (c.val 0) := by
    rw [Circuit.val_apply]
    rcases c 0 with w | a | ⟨i, _⟩ | ⟨i, _⟩
    · rw [Gate.eval_var]; exact isProjEntry_X w
    · rw [Gate.eval_const]; exact isProjEntry_C a
    all_goals exact i.elim0
  have hne₀ : c.val 0 ≠ X 0 ^ 2 := fun heq ↦ by
    rcases isProjEntry_iff.mp h0 with ⟨w, hw⟩ | ⟨a, ha⟩
    · have := congrArg (eval fun _ ↦ (2 : ℤ)) (hw.symm.trans heq); simp at this
    · have h0' := congrArg (eval fun _ ↦ (0 : ℤ)) (ha.symm.trans heq)
      have h1' := congrArg (eval fun _ ↦ (1 : ℤ)) (ha.symm.trans heq)
      simp at h0' h1'; omega
  have hne₁ : c.val 0 ≠ 2 * X 0 := fun heq ↦ by
    rcases isProjEntry_iff.mp h0 with ⟨w, hw⟩ | ⟨a, ha⟩
    · have := congrArg (eval fun _ ↦ (1 : ℤ)) (hw.symm.trans heq); simp at this
    · have h0' := congrArg (eval fun _ ↦ (0 : ℤ)) (ha.symm.trans heq)
      have h1' := congrArg (eval fun _ ↦ (1 : ℤ)) (ha.symm.trans heq)
      simp at h0' h1'; omega
  have hk₀1 : k₀ = 1 := by fin_cases k₀ <;> first | exact absurd hk₀ hne₀ | rfl
  have hk₁1 : k₁ = 1 := by fin_cases k₁ <;> first | exact absurd hk₁ hne₁ | rfl
  have heq : (X 0 ^ 2 : MvPolynomial (Fin 1) ℤ) = 2 * X 0 := by
    rw [← hk₀, hk₀1, ← hk₁1, hk₁]
  have := congrArg (eval fun _ ↦ (1 : ℤ)) heq
  simp at this

end Examples

end TauCeti
