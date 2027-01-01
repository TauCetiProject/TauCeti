/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.Computability.TuringDegree

/-!
# Bounded evaluation of oracle programs, with use

This file defines `TauCeti.Oracle.Single.Code.evaln σ k c n`, the run of the program `c` on the
input `n` with fuel `k` against the oracle answers `σ : ℕ → Option ℕ`. A successful run records its
output together with its **use**: one more than the largest oracle address it queried, or `0` when
it made no query. An answer `σ z = none` means that no answer is supplied at `z`, not a negative
answer; a run that queries there fails. A finite oracle string `l` is the case `fun z => l[z]?`,
and a total oracle `O : ℕ → ℕ` the case `fun z => some (O z)`.

Bounded evaluation follows Mathlib's `Nat.Partrec.Code.evaln`: at fuel `k + 1` a run fails on
inputs above `k`, and the recursions of `prec` and `rfind'` consume fuel. Hence a run at fuel `k`
has input below `k` and queries only addresses below `k`, so its use is at most `k`.

Use is what makes oracle computations finitary: a successful run reads only the answers below its
use, so it succeeds unchanged against any answers agreeing there, and its output is then a value of
the program relative to every oracle extending those answers.

## Main definitions

* `TauCeti.Oracle.Single.Code.Halt`: the output and use of a successful run.
* `TauCeti.Oracle.Single.Code.evaln`: bounded evaluation against oracle answers.
* `TauCeti.Oracle.Single.Code.boundedAnswers`: answers computed within separate fuel and use bounds.
* `TauCeti.Oracle.Single.Code.stageUse`: the use of a run, or `0` when it fails.
* `TauCeti.Oracle.Single.Code.setAnswers`: the answers of the characteristic function of a set.

## Main results

* `TauCeti.Oracle.Single.Code.evaln_succ_pair_eq_some` and its neighbours: the clauses of bounded
  evaluation, one for each program constructor.
* `TauCeti.Oracle.Single.Code.evaln_mono`: a successful run persists, with the same output and
  use, at larger fuel; `TauCeti.Oracle.Single.Code.evaln_unique`: its output and use do not
  depend on the fuel.
* `TauCeti.Oracle.Single.Code.evaln_bound`, `TauCeti.Oracle.Single.Code.evaln_use_le`,
  `TauCeti.Oracle.Single.Code.evaln_use_le_of_forall_eq_none`: the input and the use of a run at
  fuel `k` are below `k`, respectively at most `k`, and the use is at most `m` when no answers are
  supplied from `m` onwards.
* `TauCeti.Oracle.Single.Code.evaln_eq_some_of_forall_eq_some`,
  `TauCeti.Oracle.Single.Code.evaln_eq_some_of_eqOn`: the **use principle**, a run succeeds with
  the same output and use against answers supplying the same values below its use.
* `TauCeti.Oracle.Single.Code.evaln_eq_of_eqOn`: two answer tables agreeing below the fuel produce
  the same bounded run, including failure.
* `TauCeti.Oracle.Single.Code.evaln_setAnswers_eq_some_of_forall_mem_iff`: a run against
  `setAnswers A` persists unchanged against `setAnswers B` when `A` and `B` agree below its use.
* `TauCeti.Oracle.Single.Code.evaln_eq_of_use_eq_zero`: if a program halts with use `0` against
  some answer table, its bounded run at any fuel does not depend on the oracle answers.
* `TauCeti.Oracle.Single.Code.evaln_sound`: the output of a successful run is a value of the
  program relative to every oracle whose values include the answers below the use.
* `TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln`: when the answers are exactly the values
  of an oracle, the values of a program relative to that oracle are exactly the outputs of its
  successful runs.
* `TauCeti.Oracle.Single.Code.exists_forall_evaln_eq_some_of_computable`: a computable function is
  computed by a program whose runs have use `0`, whatever answers are supplied.
* `TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln_range_map`: the values of a program
  relative to a total oracle are exactly the outputs of its successful runs against the finite
  initial segments of the oracle.
* `TauCeti.Oracle.Single.Code.mem_eval_oracle_iff_exists_evaln_finset`,
  `TauCeti.Oracle.Single.Code.dom_eval_oracle_iff_exists_evaln_finset`: the values and halting
  of a program relative to a set oracle are witnessed by successful runs against finite sets
  agreeing with the oracle below the use.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter III.1, in
  particular the use principle III.1.9.
* [PR #44791](https://github.com/TauCetiProject/TauCeti/pull/44791) introduced the finite-family
  raw-run preservation argument using the largest recorded use.
* The definition and the proofs of persistence, soundness and completeness follow Mathlib's
  `Nat.Partrec.Code.evaln`, `Nat.Partrec.Code.evaln_mono`, `Nat.Partrec.Code.evaln_sound` and
  `Nat.Partrec.Code.evaln_complete`, extended by the oracle instruction and the use.
-/

public section

namespace TauCeti.Oracle.Single.Code

/-- A successful finite run of a program: its `output`, and its `use`, one more than the largest
oracle address it queried, or `0` when it made no query. -/
@[ext]
structure Halt where
  /-- The output of the run. -/
  output : ℕ
  /-- One more than the largest address queried, or `0` when the run made no query. -/
  use : ℕ
  deriving DecidableEq

/-- Bounded evaluation of a program with fuel `k` against the oracle answers `σ`, where `σ z = none`
means that no answer is supplied at `z`. A successful run returns its output and its use; see
`TauCeti.Oracle.Single.Code.Halt`.

As in `Nat.Partrec.Code.evaln`, at fuel `k + 1` each instruction fails on inputs above `k`, and the
recursive calls of `prec` and `rfind'` at the next argument use fuel `k`. The `oracle` instruction
queries `σ` at its input `n` and has use `n + 1`; the other basic instructions have use `0`, and a
compound program has the largest use of the runs it makes. -/
def evaln (σ : ℕ → Option ℕ) : ℕ → Code → ℕ → Option Halt
  | 0, _ => fun _ => none
  | k + 1, zero => fun n => do
    guard (n ≤ k)
    return ⟨0, 0⟩
  | k + 1, succ => fun n => do
    guard (n ≤ k)
    return ⟨n + 1, 0⟩
  | k + 1, left => fun n => do
    guard (n ≤ k)
    return ⟨n.unpair.1, 0⟩
  | k + 1, right => fun n => do
    guard (n ≤ k)
    return ⟨n.unpair.2, 0⟩
  | k + 1, oracle => fun n => do
    guard (n ≤ k)
    let y ← σ n
    return ⟨y, n + 1⟩
  | k + 1, pair cf cg => fun n => do
    guard (n ≤ k)
    let df ← evaln σ (k + 1) cf n
    let dg ← evaln σ (k + 1) cg n
    return ⟨Nat.pair df.output dg.output, max df.use dg.use⟩
  | k + 1, comp cf cg => fun n => do
    guard (n ≤ k)
    let dg ← evaln σ (k + 1) cg n
    let df ← evaln σ (k + 1) cf dg.output
    return ⟨df.output, max dg.use df.use⟩
  | k + 1, prec cf cg => fun n => do
    guard (n ≤ k)
    n.unpaired fun a n =>
      n.casesOn (evaln σ (k + 1) cf a) fun y => do
        let di ← evaln σ k (prec cf cg) (Nat.pair a y)
        let d ← evaln σ (k + 1) cg (Nat.pair a (Nat.pair y di.output))
        return ⟨d.output, max di.use d.use⟩
  | k + 1, rfind' cf => fun n => do
    guard (n ≤ k)
    n.unpaired fun a m => do
      let dx ← evaln σ (k + 1) cf (Nat.pair a m)
      if dx.output = 0 then
        return ⟨m, dx.use⟩
      else
        let d ← evaln σ k (rfind' cf) (Nat.pair a (m + 1))
        return ⟨d.output, max dx.use d.use⟩

variable {σ : ℕ → Option ℕ}

/-- Nothing succeeds without fuel. -/
@[simp]
theorem evaln_zero (c : Code) (n : ℕ) : evaln σ 0 c n = none := by
  rw [evaln]

variable {k n : ℕ} {d : Halt}

/-- The `zero` instruction returns `0` without queries. -/
@[simp]
theorem evaln_succ_zero_eq_some : evaln σ (k + 1) zero n = some d ↔ n ≤ k ∧ d = ⟨0, 0⟩ := by
  simp only [evaln, bind, Option.bind_eq_some_iff, Option.guard_eq_some', exists_const]
  grind

/-- The `succ` instruction returns the successor of its input without queries. -/
@[simp]
theorem evaln_succ_succ_eq_some : evaln σ (k + 1) succ n = some d ↔ n ≤ k ∧ d = ⟨n + 1, 0⟩ := by
  simp only [evaln, bind, Option.bind_eq_some_iff, Option.guard_eq_some', exists_const]
  grind

/-- The `left` instruction returns the first component of its input without queries. -/
@[simp]
theorem evaln_succ_left_eq_some :
    evaln σ (k + 1) left n = some d ↔ n ≤ k ∧ d = ⟨n.unpair.1, 0⟩ := by
  simp only [evaln, bind, Option.bind_eq_some_iff, Option.guard_eq_some', exists_const]
  grind

/-- The `right` instruction returns the second component of its input without queries. -/
@[simp]
theorem evaln_succ_right_eq_some :
    evaln σ (k + 1) right n = some d ↔ n ≤ k ∧ d = ⟨n.unpair.2, 0⟩ := by
  simp only [evaln, bind, Option.bind_eq_some_iff, Option.guard_eq_some', exists_const]
  grind

/-- The `oracle` instruction returns the answer at its input `n`, when one is supplied, with use
`n + 1`. -/
@[simp]
theorem evaln_succ_oracle_eq_some :
    evaln σ (k + 1) oracle n = some d ↔ n ≤ k ∧ ∃ y, σ n = some y ∧ d = ⟨y, n + 1⟩ := by
  simp only [evaln, bind, Option.bind_eq_some_iff, Option.guard_eq_some', exists_const]
  grind

/-- `pair cf cg` pairs the outputs of runs of `cf` and `cg`, with the larger of their uses. -/
@[simp]
theorem evaln_succ_pair_eq_some {cf cg : Code} :
    evaln σ (k + 1) (pair cf cg) n = some d ↔ n ≤ k ∧ ∃ df dg,
      evaln σ (k + 1) cf n = some df ∧ evaln σ (k + 1) cg n = some dg ∧
        d = ⟨Nat.pair df.output dg.output, max df.use dg.use⟩ := by
  simp only [evaln, bind, Option.bind_eq_some_iff, Option.guard_eq_some', exists_const]
  grind

/-- `comp cf cg` runs `cg`, then `cf` on its output, with the larger of their uses. -/
@[simp]
theorem evaln_succ_comp_eq_some {cf cg : Code} :
    evaln σ (k + 1) (comp cf cg) n = some d ↔ n ≤ k ∧ ∃ dg df,
      evaln σ (k + 1) cg n = some dg ∧ evaln σ (k + 1) cf dg.output = some df ∧
        d = ⟨df.output, max dg.use df.use⟩ := by
  simp only [evaln, bind, Option.bind_eq_some_iff, Option.guard_eq_some', exists_const]
  grind

/-- Primitive recursion at zero runs the base program. -/
@[simp]
theorem evaln_succ_prec_zero_eq_some {cf cg : Code} {a : ℕ} :
    evaln σ (k + 1) (prec cf cg) (Nat.pair a 0) = some d ↔
      Nat.pair a 0 ≤ k ∧ evaln σ (k + 1) cf a = some d := by
  simp only [evaln, Nat.unpaired, Nat.unpair_pair, Nat.rec_zero, bind, Option.bind_eq_some_iff,
    Option.guard_eq_some', exists_const]

/-- Primitive recursion at a successor runs the recursion at the previous argument with one less
fuel, then the step program, with the larger of their uses. -/
@[simp]
theorem evaln_succ_prec_succ_eq_some {cf cg : Code} {a y : ℕ} :
    evaln σ (k + 1) (prec cf cg) (Nat.pair a (y + 1)) = some d ↔ Nat.pair a (y + 1) ≤ k ∧
      ∃ di d', evaln σ k (prec cf cg) (Nat.pair a y) = some di ∧
        evaln σ (k + 1) cg (Nat.pair a (Nat.pair y di.output)) = some d' ∧
          d = ⟨d'.output, max di.use d'.use⟩ := by
  simp only [evaln, Nat.unpaired, Nat.unpair_pair, bind, Option.bind_eq_some_iff,
    Option.guard_eq_some', exists_const]
  grind

/-- One bounded search step checks the paired input against the fuel and probes `cf`. A zero
result returns `m` with the probe's use. A nonzero result continues the search at `m + 1` with
one less fuel and takes the maximum of the two uses. -/
theorem evaln_succ_rfind' {cf : Code} {a m : ℕ} :
    evaln σ (k + 1) (rfind' cf) (Nat.pair a m) = (do
      guard (Nat.pair a m ≤ k)
      let probe ← evaln σ (k + 1) cf (Nat.pair a m)
      if probe.output = 0 then
        return ⟨m, probe.use⟩
      else
        let next ← evaln σ k (rfind' cf) (Nat.pair a (m + 1))
        return ⟨next.output, max probe.use next.use⟩) := by
  rw [evaln]
  simp only [Nat.unpaired, Nat.unpair_pair]

/-- `rfind' cf` probes `cf` at `Nat.pair a m`. A zero output returns `m`. A nonzero output
continues at `Nat.pair a (m + 1)` with one less fuel. The search records the largest use of
its probes. -/
@[simp]
theorem evaln_succ_rfind'_eq_some {cf : Code} {a m : ℕ} :
    evaln σ (k + 1) (rfind' cf) (Nat.pair a m) = some d ↔ Nat.pair a m ≤ k ∧
      ∃ dx, evaln σ (k + 1) cf (Nat.pair a m) = some dx ∧
        (dx.output = 0 ∧ d = ⟨m, dx.use⟩ ∨ dx.output ≠ 0 ∧
          ∃ d', evaln σ k (rfind' cf) (Nat.pair a (m + 1)) = some d' ∧
            d = ⟨d'.output, max dx.use d'.use⟩) := by
  simp only [evaln_succ_rfind', bind, Option.bind_eq_some_iff, Option.guard_eq_some', exists_const]
  refine and_congr_right fun _ => exists_congr fun dx => and_congr_right fun _ => ?_
  split_ifs with h <;>
    simp only [h, Option.pure_def, Option.some.injEq, Option.bind_eq_some_iff] <;> grind

/-- A successful run at fuel `k` has input below `k`. -/
theorem evaln_bound : ∀ {k c n d}, evaln σ k c n = some d → n < k
  | 0, c, n, d, h => by simp at h
  | k + 1, c, n, d, h => by
    suffices ∀ {o : Option Halt}, (do guard (n ≤ k); o) = some d → n < k + 1 by
      cases c <;> rw [evaln] at h <;> exact this h
    simpa [Option.bind_eq_some_iff] using Nat.lt_succ_of_le

/-- A run at fuel `k` fails on every input at or above `k`. -/
theorem evaln_eq_none_of_le {c : Code} (h : k ≤ n) : evaln σ k c n = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ hd => (evaln_bound hd).not_ge h

/-- A bounded run of `comp oracle t` queries the address returned by `t` if it is below the fuel
and an answer is supplied. Its use is the maximum of the address computation's use and one more
than the queried address. -/
theorem evaln_comp_oracle (t : Code) : evaln σ k (comp oracle t) n =
    (evaln σ k t n).bind (fun r =>
      if r.output < k then (σ r.output).map (fun y => ⟨y, max r.use (r.output + 1)⟩)
      else none) := by
  cases k with
  | zero => simp
  | succ k =>
    by_cases hn : n ≤ k
    · rw [evaln]
      cases ht : evaln σ (k + 1) t n with
      | none => simp [hn, ht]
      | some r =>
        by_cases hq : r.output ≤ k
        · cases ha : σ r.output <;> simp [evaln, hn, ht, hq, ha, Nat.lt_succ_iff]
        · simp [evaln, hn, ht, hq, Nat.lt_succ_iff]
    · have ht : evaln σ (k + 1) t n = none := evaln_eq_none_of_le (by omega)
      rw [evaln, ht]
      simp [hn]

/-- Every input is a pairing `Nat.pair a m`, the form in which the clauses for `prec` and
`rfind'` are stated. -/
private theorem exists_eq_pair (n : ℕ) : ∃ a m, n = Nat.pair a m :=
  ⟨_, _, (Nat.pair_unpair n).symm⟩

/-- **Persistence.** A successful run persists, with the same output and use, at larger fuel. -/
theorem evaln_mono : ∀ {k₁ k₂ c n d}, k₁ ≤ k₂ → evaln σ k₁ c n = some d →
    evaln σ k₂ c n = some d
  | 0, _, _, _, _, _, h => by simp at h
  | k + 1, 0, _, _, _, hl, _ => absurd hl (by omega)
  | k + 1, k₂ + 1, c, n, d, hl, h => by
    have hl' := Nat.le_of_succ_le_succ hl
    induction c generalizing n d with
    | zero | succ | left | right | oracle =>
      simp only [evaln_succ_zero_eq_some, evaln_succ_succ_eq_some, evaln_succ_left_eq_some,
        evaln_succ_right_eq_some, evaln_succ_oracle_eq_some] at h ⊢
      exact ⟨h.1.trans hl', h.2⟩
    | pair cf cg hf hg =>
      rw [evaln_succ_pair_eq_some] at h ⊢
      obtain ⟨hn, df, dg, hdf, hdg, rfl⟩ := h
      exact ⟨hn.trans hl', df, dg, hf _ _ hdf, hg _ _ hdg, rfl⟩
    | comp cf cg hf hg =>
      rw [evaln_succ_comp_eq_some] at h ⊢
      obtain ⟨hn, dg, df, hdg, hdf, rfl⟩ := h
      exact ⟨hn.trans hl', dg, df, hg _ _ hdg, hf _ _ hdf, rfl⟩
    | prec cf cg hf hg =>
      obtain ⟨a, m, rfl⟩ := exists_eq_pair n
      cases m with
      | zero =>
        rw [evaln_succ_prec_zero_eq_some] at h ⊢
        exact ⟨h.1.trans hl', hf _ _ h.2⟩
      | succ m =>
        rw [evaln_succ_prec_succ_eq_some] at h ⊢
        obtain ⟨hn, di, d', hdi, hd', rfl⟩ := h
        exact ⟨hn.trans hl', di, d', evaln_mono hl' hdi, hg _ _ hd', rfl⟩
    | rfind' cf hf =>
      obtain ⟨a, m, rfl⟩ := exists_eq_pair n
      rw [evaln_succ_rfind'_eq_some] at h ⊢
      obtain ⟨hn, dx, hdx, h⟩ := h
      exact ⟨hn.trans hl', dx, hf _ _ hdx,
        h.imp_right (And.imp_right (Exists.imp fun _ => And.imp_left (evaln_mono hl')))⟩

/-- **Uniqueness.** Two successful runs of a program on the same input, at any two fuels, have the
same output and the same use. -/
theorem evaln_unique {k₁ k₂ : ℕ} {c : Code} {d₁ d₂ : Halt} (h₁ : evaln σ k₁ c n = some d₁)
    (h₂ : evaln σ k₂ c n = some d₂) : d₁ = d₂ :=
  Option.some.inj <| (evaln_mono (le_max_left k₁ k₂) h₁).symm.trans
    (evaln_mono (le_max_right k₁ k₂) h₂)

/-- A successful run at fuel `k` has use at most `k`: it queries only addresses below `k`. -/
theorem evaln_use_le : ∀ {k c n d}, evaln σ k c n = some d → d.use ≤ k
  | 0, _, _, _, h => by simp at h
  | k + 1, c, n, d, h => by
    induction c generalizing n d with
    | zero | succ | left | right | oracle =>
      simp only [evaln_succ_zero_eq_some, evaln_succ_succ_eq_some, evaln_succ_left_eq_some,
        evaln_succ_right_eq_some, evaln_succ_oracle_eq_some] at h
      grind
    | pair cf cg hf hg =>
      obtain ⟨-, df, dg, hdf, hdg, rfl⟩ := evaln_succ_pair_eq_some.1 h
      exact max_le (hf _ _ hdf) (hg _ _ hdg)
    | comp cf cg hf hg =>
      obtain ⟨-, dg, df, hdg, hdf, rfl⟩ := evaln_succ_comp_eq_some.1 h
      exact max_le (hg _ _ hdg) (hf _ _ hdf)
    | prec cf cg hf hg =>
      obtain ⟨a, m, rfl⟩ := exists_eq_pair n
      cases m with
      | zero => exact hf _ _ (evaln_succ_prec_zero_eq_some.1 h).2
      | succ m =>
        obtain ⟨-, di, d', hdi, hd', rfl⟩ := evaln_succ_prec_succ_eq_some.1 h
        exact max_le ((evaln_use_le hdi).trans k.le_succ) (hg _ _ hd')
    | rfind' cf hf =>
      obtain ⟨a, m, rfl⟩ := exists_eq_pair n
      obtain ⟨-, dx, hdx, ⟨-, rfl⟩ | ⟨-, d', hd', rfl⟩⟩ := evaln_succ_rfind'_eq_some.1 h
      · exact hf _ dx hdx
      · exact max_le (hf _ _ hdx) ((evaln_use_le hd').trans k.le_succ)

/-- If the partial oracle answers `σ` supply `none` at every address `z ≥ m`, then every successful
bounded run against `σ` has use at most `m`. -/
theorem evaln_use_le_of_forall_eq_none {m : ℕ} (hσ : ∀ z, m ≤ z → σ z = none) :
    ∀ {k : ℕ} {c : Code} {n : ℕ} {d : Halt}, evaln σ k c n = some d → d.use ≤ m
  | 0, _, _, _, h => by simp at h
  | k + 1, c, n, d, h => by
    induction c generalizing n d with
    | zero | succ | left | right =>
      simp only [evaln_succ_zero_eq_some, evaln_succ_succ_eq_some, evaln_succ_left_eq_some,
        evaln_succ_right_eq_some] at h
      obtain ⟨-, rfl⟩ := h
      exact Nat.zero_le m
    | oracle =>
      obtain ⟨-, y, hy, rfl⟩ := evaln_succ_oracle_eq_some.1 h
      dsimp only
      by_contra hlt
      have hnone := hσ n (by omega)
      simp [hnone] at hy
    | pair cf cg hf hg =>
      obtain ⟨-, df, dg, hdf, hdg, rfl⟩ := evaln_succ_pair_eq_some.1 h
      exact max_le (hf _ _ hdf) (hg _ _ hdg)
    | comp cf cg hf hg =>
      obtain ⟨-, dg, df, hdg, hdf, rfl⟩ := evaln_succ_comp_eq_some.1 h
      exact max_le (hg _ _ hdg) (hf _ _ hdf)
    | prec cf cg hf hg =>
      obtain ⟨a, y, rfl⟩ := exists_eq_pair n
      cases y with
      | zero => exact hf _ _ (evaln_succ_prec_zero_eq_some.1 h).2
      | succ y =>
        obtain ⟨-, di, d', hdi, hd', rfl⟩ := evaln_succ_prec_succ_eq_some.1 h
        exact max_le (evaln_use_le_of_forall_eq_none hσ hdi) (hg _ _ hd')
    | rfind' cf hf =>
      obtain ⟨a, y, rfl⟩ := exists_eq_pair n
      obtain ⟨-, dx, hdx, ⟨-, rfl⟩ | ⟨-, d', hd', rfl⟩⟩ := evaln_succ_rfind'_eq_some.1 h
      · exact hf _ dx hdx
      · exact max_le (hf _ _ hdx) (evaln_use_le_of_forall_eq_none hσ hd')

/-- The **stage use** of the run of `c` on `n` with fuel `k` against the answers `σ`: the use of
the run when it succeeds, and `0` when it fails. A successful run can also have use `0`, so the
stage use does not record whether the run succeeded. -/
def stageUse (σ : ℕ → Option ℕ) (k : ℕ) (c : Code) (n : ℕ) : ℕ :=
  ((evaln σ k c n).map Halt.use).getD 0

/-- Equal stage runs have equal stage uses, including when both runs fail. -/
theorem stageUse_congr {τ : ℕ → Option ℕ} {k' : ℕ} {c : Code}
    (h : evaln σ k c n = evaln τ k' c n) : stageUse σ k c n = stageUse τ k' c n := by
  simp only [stageUse, h]

/-- The stage use of a successful run is its use. -/
theorem stageUse_eq_of_evaln_eq_some {c : Code} (h : evaln σ k c n = some d) :
    stageUse σ k c n = d.use := by
  simp [stageUse, h]

/-- The stage use of a failed run is `0`. -/
theorem stageUse_eq_zero_of_evaln_eq_none {c : Code} (h : evaln σ k c n = none) :
    stageUse σ k c n = 0 := by
  simp [stageUse, h]

/-- The stage use at fuel `k` is at most `k`. -/
theorem stageUse_le {c : Code} : stageUse σ k c n ≤ k := by
  cases h : evaln σ k c n with
  | none => simp [stageUse_eq_zero_of_evaln_eq_none h]
  | some d => exact (stageUse_eq_of_evaln_eq_some h).trans_le (evaln_use_le h)

/-- The oracle answers of a set `A`: the values of its characteristic function, supplied at every
address. -/
noncomputable def setAnswers (A : Set ℕ) : ℕ → Option ℕ :=
  fun z => some (A.indicator 1 z)

@[simp]
theorem setAnswers_apply (A : Set ℕ) (z : ℕ) : setAnswers A z = some (A.indicator 1 z) := by
  simp [setAnswers]

/-- The answers of two sets agree on `S` exactly when the sets have the same members in `S`. -/
theorem eqOn_setAnswers_iff {A B S : Set ℕ} :
    Set.EqOn (setAnswers A) (setAnswers B) S ↔ ∀ z ∈ S, (z ∈ A ↔ z ∈ B) := by
  refine forall₂_congr fun z _ => ?_
  by_cases hA : z ∈ A <;> by_cases hB : z ∈ B <;> simp [hA, hB]

/-- **Monotonicity in partial oracle answers.** A successful run against `σ` succeeds with the
same output and use against any `τ` agreeing with every answer `σ` supplies below the run's
use. -/
theorem evaln_eq_some_of_forall_eq_some {τ : ℕ → Option ℕ} :
    ∀ {k c n d}, evaln σ k c n = some d →
      (∀ z < d.use, ∀ y, σ z = some y → τ z = some y) → evaln τ k c n = some d
  | 0, _, _, _, h, _ => by simp at h
  | k + 1, c, n, d, h, hστ => by
    induction c generalizing n d with
    | zero | succ | left | right =>
      simp only [evaln_succ_zero_eq_some, evaln_succ_succ_eq_some, evaln_succ_left_eq_some,
        evaln_succ_right_eq_some] at h ⊢
      exact h
    | oracle =>
      obtain ⟨hn, y, hy, rfl⟩ := evaln_succ_oracle_eq_some.1 h
      exact evaln_succ_oracle_eq_some.2 ⟨hn, y, hστ n n.lt_succ_self y hy, rfl⟩
    | pair cf cg hf hg =>
      obtain ⟨hn, df, dg, hdf, hdg, rfl⟩ := evaln_succ_pair_eq_some.1 h
      exact evaln_succ_pair_eq_some.2 ⟨hn, df, dg,
        hf _ _ hdf fun z hz => hστ z (hz.trans_le (le_max_left _ _)),
        hg _ _ hdg fun z hz => hστ z (hz.trans_le (le_max_right _ _)), rfl⟩
    | comp cf cg hf hg =>
      obtain ⟨hn, dg, df, hdg, hdf, rfl⟩ := evaln_succ_comp_eq_some.1 h
      exact evaln_succ_comp_eq_some.2 ⟨hn, dg, df,
        hg _ _ hdg fun z hz => hστ z (hz.trans_le (le_max_left _ _)),
        hf _ _ hdf fun z hz => hστ z (hz.trans_le (le_max_right _ _)), rfl⟩
    | prec cf cg hf hg =>
      obtain ⟨a, m, rfl⟩ := exists_eq_pair n
      cases m with
      | zero =>
        obtain ⟨hn, h⟩ := evaln_succ_prec_zero_eq_some.1 h
        exact evaln_succ_prec_zero_eq_some.2 ⟨hn, hf _ _ h hστ⟩
      | succ m =>
        obtain ⟨hn, di, d', hdi, hd', rfl⟩ := evaln_succ_prec_succ_eq_some.1 h
        exact evaln_succ_prec_succ_eq_some.2 ⟨hn, di, d',
          evaln_eq_some_of_forall_eq_some hdi fun z hz => hστ z (hz.trans_le (le_max_left _ _)),
          hg _ _ hd' fun z hz => hστ z (hz.trans_le (le_max_right _ _)), rfl⟩
    | rfind' cf hf =>
      obtain ⟨a, m, rfl⟩ := exists_eq_pair n
      obtain ⟨hn, dx, hdx, ⟨hx0, rfl⟩ | ⟨hx0, d', hd', rfl⟩⟩ := evaln_succ_rfind'_eq_some.1 h
      · exact evaln_succ_rfind'_eq_some.2 ⟨hn, dx, hf _ _ hdx hστ, Or.inl ⟨hx0, rfl⟩⟩
      · exact evaln_succ_rfind'_eq_some.2 ⟨hn, dx,
          hf _ _ hdx fun z hz => hστ z (hz.trans_le (le_max_left _ _)), Or.inr ⟨hx0, d',
            evaln_eq_some_of_forall_eq_some hd' fun z hz =>
              hστ z (hz.trans_le (le_max_right _ _)), rfl⟩⟩

/-- **The use principle.** A successful run against the answers `σ` succeeds with the same output
and use against any answers `τ` agreeing with `σ` below its use. -/
theorem evaln_eq_some_of_eqOn {τ : ℕ → Option ℕ} {k : ℕ} {c : Code} {n : ℕ} {d : Halt}
    (h : evaln σ k c n = some d) (hστ : Set.EqOn σ τ (Set.Iio d.use)) :
    evaln τ k c n = some d :=
  evaln_eq_some_of_forall_eq_some h fun _ hz _ hy => (hστ hz).symm.trans hy

/-- Two answer tables agreeing below the fuel `k` produce the same bounded run, including
failure. -/
theorem evaln_eq_of_eqOn {τ : ℕ → Option ℕ} {c : Code} (h : Set.EqOn σ τ (Set.Iio k)) :
    evaln σ k c n = evaln τ k c n := by
  refine Option.ext fun d => ⟨fun hd => ?_, fun hd => ?_⟩
  · exact evaln_eq_some_of_eqOn hd (h.mono (Set.Iio_subset_Iio (evaln_use_le hd)))
  · exact evaln_eq_some_of_eqOn hd (h.symm.mono (Set.Iio_subset_Iio (evaln_use_le hd)))

/-- A successful run against `setAnswers A` persists unchanged against `setAnswers B` when
`A` and `B` agree below the run's use. -/
theorem evaln_setAnswers_eq_some_of_forall_mem_iff {A B : Set ℕ} {k n : ℕ} {c : Code}
    {d : Halt} (heval : evaln (setAnswers A) k c n = some d)
    (hagree : ∀ z < d.use, z ∈ A ↔ z ∈ B) :
    evaln (setAnswers B) k c n = some d :=
  evaln_eq_some_of_eqOn heval <| eqOn_setAnswers_iff.2 fun z hz => hagree z (Set.mem_Iio.1 hz)

/-- A finite family of raw runs persists at the original or any larger fuels when the
answers agree below the largest recorded use. -/
theorem forall_evaln_eq_some_of_eqOn_sup_use {ι : Type*} {I : Finset ι} {τ : ℕ → Option ℕ}
    {c : ι → Code} {x k : ι → ℕ} {d : ι → Halt}
    (hrun : ∀ i ∈ I, evaln σ (k i) (c i) (x i) = some (d i))
    (hστ : Set.EqOn σ τ (Set.Iio (I.sup fun i => (d i).use))) :
    ∀ i ∈ I, ∀ t ≥ k i, evaln τ t (c i) (x i) = some (d i) :=
  fun i hi _ ht => evaln_mono ht <| evaln_eq_some_of_eqOn (hrun i hi)
    (hστ.mono (Set.Iio_subset_Iio (Finset.le_sup (f := fun j => (d j).use) hi)))

/-- **The zero-query case.** A successful run with use `0` succeeds with the same output against
every oracle answers. -/
theorem evaln_eq_some_of_use_eq_zero (τ : ℕ → Option ℕ) {c : Code} (h : evaln σ k c n = some d)
    (hd : d.use = 0) : evaln τ k c n = some d :=
  evaln_eq_some_of_eqOn h <| by simp [hd]

/-- If a program halts with use `0` against some answer table `σ`, then its bounded run at any
fuel `s` does not depend on the oracle answers, including when it fails. -/
theorem evaln_eq_of_use_eq_zero {c : Code} (h : evaln σ k c n = some d) (hd : d.use = 0)
    (τ₁ τ₂ : ℕ → Option ℕ) (s : ℕ) : evaln τ₁ s c n = evaln τ₂ s c n := by
  have huse : ∀ ρ d', evaln ρ s c n = some d' → d'.use = 0 := fun ρ d' hd' =>
    (congrArg Halt.use (evaln_unique hd' (evaln_eq_some_of_use_eq_zero ρ h hd))).trans hd
  exact Option.ext fun d' =>
    ⟨fun hd' => evaln_eq_some_of_use_eq_zero τ₂ hd' (huse τ₁ d' hd'),
     fun hd' => evaln_eq_some_of_use_eq_zero τ₁ hd' (huse τ₂ d' hd')⟩

/-- Soundness against answers that are all correct for `O`. -/
private theorem evaln_sound_of_forall {O : ℕ →. ℕ} (hσ : ∀ z y, σ z = some y → y ∈ O z) :
    ∀ {k c n d}, evaln σ k c n = some d → d.output ∈ eval O c n
  | 0, _, _, _, h => by simp at h
  | k + 1, c, n, d, h => by
    induction c generalizing n d with
    | zero => obtain ⟨-, rfl⟩ := evaln_succ_zero_eq_some.1 h; simp
    | succ => obtain ⟨-, rfl⟩ := evaln_succ_succ_eq_some.1 h; simp
    | left => obtain ⟨-, rfl⟩ := evaln_succ_left_eq_some.1 h; simp
    | right => obtain ⟨-, rfl⟩ := evaln_succ_right_eq_some.1 h; simp
    | oracle =>
      obtain ⟨-, y, hy, rfl⟩ := evaln_succ_oracle_eq_some.1 h
      rw [eval_oracle]
      exact hσ _ _ hy
    | pair cf cg hf hg =>
      obtain ⟨-, df, dg, hdf, hdg, rfl⟩ := evaln_succ_pair_eq_some.1 h
      exact mem_eval_pair.2 ⟨_, hf _ _ hdf, _, hg _ _ hdg, rfl⟩
    | comp cf cg hf hg =>
      obtain ⟨-, dg, df, hdg, hdf, rfl⟩ := evaln_succ_comp_eq_some.1 h
      rw [eval_comp]
      exact Part.mem_bind (hg _ _ hdg) (hf _ df hdf)
    | prec cf cg hf hg =>
      obtain ⟨a, m, rfl⟩ := exists_eq_pair n
      cases m with
      | zero =>
        rw [eval_prec_zero]
        exact hf _ _ (evaln_succ_prec_zero_eq_some.1 h).2
      | succ m =>
        obtain ⟨-, di, d', hdi, hd', rfl⟩ := evaln_succ_prec_succ_eq_some.1 h
        rw [eval_prec_succ]
        exact Part.mem_bind (evaln_sound_of_forall hσ hdi) (hg _ d' hd')
    | rfind' cf hf =>
      obtain ⟨a, m, rfl⟩ := exists_eq_pair n
      obtain ⟨-, dx, hdx, ⟨hx0, rfl⟩ | ⟨hx0, d', hd', rfl⟩⟩ := evaln_succ_rfind'_eq_some.1 h
      · exact mem_eval_rfind'.2 ⟨_, hf _ _ hdx, Or.inl ⟨hx0, rfl⟩⟩
      · exact mem_eval_rfind'.2
          ⟨_, hf _ _ hdx, Or.inr ⟨hx0, evaln_sound_of_forall hσ (d := d') hd'⟩⟩

/-- **Soundness.** If a run against the answers `σ` succeeds, and every answer `σ` gives below its
use is a value of the oracle `O`, then the output of the run is a value of the program relative
to `O`. Answers at or above the use are not read, so they need not be correct. -/
theorem evaln_sound {O : ℕ →. ℕ} {k : ℕ} {c : Code} (h : evaln σ k c n = some d)
    (hσ : ∀ z < d.use, ∀ y, σ z = some y → y ∈ O z) : d.output ∈ eval O c n := by
  classical
  -- discard the answers at or above the use, which the run does not read
  refine evaln_sound_of_forall (σ := fun z => if z < d.use then σ z else none) ?_
    (evaln_eq_some_of_eqOn h fun z hz => by simp [Set.mem_Iio.1 hz])
  intro z y hy
  split_ifs at hy with hz
  exact hσ z hz y hy

/-- The `rfind'` case of `exists_evaln_eq_some_of_mem_eval`: if every value of the body `cf` is the
output of a successful run of `evaln` against `σ`, then so is every value of `rfind' cf`. -/
private theorem exists_evaln_eq_some_of_mem_eval_rfind' {O : ℕ →. ℕ} {cf : Code} {y : ℕ}
    (hf : ∀ {n y : ℕ}, y ∈ eval O cf n → ∃ k d, evaln σ k cf n = some d ∧ d.output = y)
    (h : y ∈ eval O (rfind' cf) n) : ∃ k d, evaln σ k (rfind' cf) n = some d ∧ d.output = y := by
  obtain ⟨a, m, rfl⟩ := exists_eq_pair n
  -- induction on the distance `y - m` the search still has to cover
  obtain ⟨j, rfl⟩ : ∃ j, y = j + m := ⟨y - m, by have := le_of_mem_eval_rfind' h; omega⟩
  induction j generalizing m with
  | zero =>
    obtain ⟨x, hx, ⟨rfl, -⟩ | ⟨-, hy⟩⟩ := mem_eval_rfind'.1 h
    · obtain ⟨k, dx, hdx, hx0⟩ := hf hx
      exact ⟨max k (Nat.pair a m) + 1, _, evaln_succ_rfind'_eq_some.2
        ⟨by omega, dx, evaln_mono (by omega) hdx, Or.inl ⟨hx0, rfl⟩⟩, by simp⟩
    · have := le_of_mem_eval_rfind' hy
      omega
  | succ j ih =>
    obtain ⟨x, hx, ⟨-, hy⟩ | ⟨hx0, hy⟩⟩ := mem_eval_rfind'.1 h
    · omega
    · obtain ⟨k₁, dx, hdx, rfl⟩ := hf hx
      obtain ⟨k₂, d', hd', hd'y⟩ := ih (m + 1) (by rwa [← Nat.add_assoc, Nat.add_right_comm])
      exact ⟨max (max k₁ k₂) (Nat.pair a m) + 1, _, evaln_succ_rfind'_eq_some.2
        ⟨by omega, dx, evaln_mono (by omega) hdx,
          Or.inr ⟨hx0, d', evaln_mono (by omega) hd', rfl⟩⟩, by simp [hd'y]; omega⟩

/-- **Completeness.** If the answers `σ` give every value of the oracle `O`, every value of a
program relative to `O` is the output of a successful run against `σ` at some fuel. The answers
may go beyond `O` at addresses where `O` is undefined. -/
theorem exists_evaln_eq_some_of_mem_eval {O : ℕ →. ℕ} (hσ : ∀ z y, y ∈ O z → σ z = some y)
    {c : Code} {y : ℕ} (h : y ∈ eval O c n) : ∃ k d, evaln σ k c n = some d ∧ d.output = y := by
  induction c generalizing n y with
  | zero =>
    rw [eval_zero, Part.mem_some_iff] at h
    exact ⟨n + 1, _, evaln_succ_zero_eq_some.2 ⟨le_rfl, rfl⟩, h.symm⟩
  | succ =>
    rw [eval_succ, Part.mem_some_iff] at h
    exact ⟨n + 1, _, evaln_succ_succ_eq_some.2 ⟨le_rfl, rfl⟩, h.symm⟩
  | left =>
    rw [eval_left, Part.mem_some_iff] at h
    exact ⟨n + 1, _, evaln_succ_left_eq_some.2 ⟨le_rfl, rfl⟩, h.symm⟩
  | right =>
    rw [eval_right, Part.mem_some_iff] at h
    exact ⟨n + 1, _, evaln_succ_right_eq_some.2 ⟨le_rfl, rfl⟩, h.symm⟩
  | oracle =>
    rw [eval_oracle] at h
    exact ⟨n + 1, _, evaln_succ_oracle_eq_some.2 ⟨le_rfl, y, hσ n y h, rfl⟩, rfl⟩
  | pair cf cg hf hg =>
    obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := mem_eval_pair.1 h
    obtain ⟨k₁, d₁, hd₁, rfl⟩ := hf h₁
    obtain ⟨k₂, d₂, hd₂, rfl⟩ := hg h₂
    have := evaln_bound hd₁
    exact ⟨max k₁ k₂ + 1, _, evaln_succ_pair_eq_some.2
      ⟨by omega, d₁, d₂, evaln_mono (by omega) hd₁, evaln_mono (by omega) hd₂, rfl⟩, rfl⟩
  | comp cf cg hf hg =>
    rw [eval_comp] at h
    obtain ⟨z, hz, hy⟩ := Part.mem_bind_iff.1 h
    obtain ⟨k₁, d₁, hd₁, rfl⟩ := hg hz
    obtain ⟨k₂, d₂, hd₂, rfl⟩ := hf hy
    have := evaln_bound hd₁
    exact ⟨max k₁ k₂ + 1, _, evaln_succ_comp_eq_some.2
      ⟨by omega, d₁, d₂, evaln_mono (by omega) hd₁, evaln_mono (by omega) hd₂, rfl⟩, rfl⟩
  | prec cf cg hf hg =>
    obtain ⟨a, m, rfl⟩ := exists_eq_pair n
    induction m generalizing y with
    | zero =>
      rw [eval_prec_zero] at h
      obtain ⟨k, d, hd, rfl⟩ := hf h
      exact ⟨max k (Nat.pair a 0) + 1, d,
        evaln_succ_prec_zero_eq_some.2 ⟨by omega, evaln_mono (by omega) hd⟩, rfl⟩
    | succ m ih =>
      rw [eval_prec_succ] at h
      obtain ⟨i, hi, hy⟩ := Part.mem_bind_iff.1 h
      obtain ⟨k₁, d₁, hd₁, rfl⟩ := ih hi
      obtain ⟨k₂, d₂, hd₂, rfl⟩ := hg hy
      exact ⟨max (max k₁ k₂) (Nat.pair a (m + 1)) + 1, _, evaln_succ_prec_succ_eq_some.2
        ⟨by omega, d₁, d₂, evaln_mono (by omega) hd₁, evaln_mono (by omega) hd₂, rfl⟩, rfl⟩
  | rfind' cf hf => exact exists_evaln_eq_some_of_mem_eval_rfind' hf h

/-- **Correspondence with evaluation.** If the answers `σ` are exactly the values of the oracle
`O`, the values of a program relative to `O` are exactly the outputs of its successful runs
against `σ`. -/
theorem mem_eval_iff_exists_evaln {O : ℕ →. ℕ} (hσ : ∀ z y, σ z = some y ↔ y ∈ O z)
    {c : Code} {y : ℕ} : y ∈ eval O c n ↔ ∃ k d, evaln σ k c n = some d ∧ d.output = y :=
  ⟨exists_evaln_eq_some_of_mem_eval fun z y => (hσ z y).2, fun ⟨_, _, h, hy⟩ =>
    hy ▸ evaln_sound h fun z _ y' hy' => (hσ z y').1 hy'⟩

/-- A value returned on the everywhere undefined oracle is returned without queries, at one fuel
for every answer table. -/
theorem exists_forall_evaln_eq_some_of_mem_eval_none {c : Code} {y : ℕ}
    (h : y ∈ eval (fun _ => Part.none) c n) : ∃ k, ∀ σ, evaln σ k c n = some ⟨y, 0⟩ := by
  obtain ⟨k, ⟨y, u⟩, hd, rfl⟩ := exists_evaln_eq_some_of_mem_eval (σ := fun _ => none) (by simp) h
  obtain rfl : u = 0 := Nat.le_zero.1 (evaln_use_le_of_forall_eq_none (fun _ _ => rfl) hd)
  exact ⟨k, fun σ => evaln_eq_some_of_use_eq_zero σ hd rfl⟩

/-- A computable function is computed by a program that makes no queries. The fuel for each input
does not depend on the answers supplied. -/
theorem exists_forall_evaln_eq_some_of_computable {g : ℕ → ℕ} (hg : Computable g) :
    ∃ c : Code, ∀ n, ∃ k, ∀ σ, evaln σ k c n = some ⟨g n, 0⟩ := by
  obtain ⟨c, hc⟩ := exists_code_of_computable hg
  exact ⟨c, fun n => exists_forall_evaln_eq_some_of_mem_eval_none (hc _ n ▸ Part.mem_some (g n))⟩

/-- If `t` computes the address `q` on the everywhere undefined oracle, then at sufficient
fuel `comp oracle t` looks up `q` with use `q + 1` when the answer is supplied, and fails
otherwise. The same threshold works for every answer table. -/
theorem exists_forall_evaln_comp_oracle_eq_map_of_mem_eval_none {t : Code} {x q : ℕ}
    (h : q ∈ eval (fun _ => Part.none) t x) :
    ∃ K, ∀ (σ : ℕ → Option ℕ) (k : ℕ), K ≤ k →
      evaln σ k (comp oracle t) x = (σ q).map (fun y => ⟨y, q + 1⟩) := by
  obtain ⟨j, hj⟩ := exists_forall_evaln_eq_some_of_mem_eval_none h
  refine ⟨max j (q + 1), fun σ k hk => ?_⟩
  have hrun := evaln_mono ((le_max_left _ _).trans hk) (hj σ)
  have hq : q < k := (le_max_right j (q + 1)).trans hk
  simp [evaln_comp_oracle, hrun, hq]

/-- If `t` computes the address `q` on the everywhere undefined oracle, then every successful
bounded run of `comp oracle t` has use `q + 1`, for every answer table and fuel. -/
theorem evaln_comp_oracle_use_eq_add_one_of_mem_eval_none {t : Code} {x q k : ℕ} {r : Halt}
    (ht : q ∈ eval (fun _ => Part.none) t x) (h : evaln σ k (comp oracle t) x = some r) :
    r.use = q + 1 := by
  obtain ⟨K, hK⟩ := exists_forall_evaln_comp_oracle_eq_map_of_mem_eval_none ht
  have hr := evaln_mono (le_max_left k K) h
  rw [hK σ _ (le_max_right k K)] at hr
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hr
  rfl

/-! ### Bounded oracle answers -/

section BoundedAnswers

/-- The answer computed by `d` at an address using fuel `k` and at most the first `u` base-oracle
coordinates. A missing run or a run using a larger prefix supplies no answer. -/
def boundedAnswers (d : Code) (σ : ℕ → Option ℕ) (k u : ℕ) (x : ℕ) : Option ℕ :=
  (evaln σ k d x).bind fun h => Option.guard (fun _ => h.use ≤ u) h.output

/-- Bounded answers filter the result of bounded evaluation by its use before returning its
output. -/
theorem boundedAnswers_def (d : Code) (σ : ℕ → Option ℕ) (k u x : ℕ) :
    d.boundedAnswers σ k u x =
      (evaln σ k d x).bind (fun h => Option.guard (fun _ => h.use ≤ u) h.output) := (rfl)

variable {d : Code} {j u x y : ℕ}

/-- No bounded answer is supplied with zero fuel. -/
@[simp]
theorem boundedAnswers_zero : d.boundedAnswers σ 0 u x = none := by
  simp [boundedAnswers]

/-- A bounded answer is supplied precisely by a successful run within the use bound. -/
@[simp]
theorem boundedAnswers_eq_some_iff :
    d.boundedAnswers σ j u x = some y ↔
      ∃ h, evaln σ j d x = some h ∧ h.use ≤ u ∧ h.output = y := by
  simp [boundedAnswers, Option.bind_eq_some_iff, and_comm]

/-- A bounded answer is missing if evaluation fails or the successful run exceeds the use bound. -/
@[simp]
theorem boundedAnswers_eq_none_iff :
    d.boundedAnswers σ j u x = none ↔
      evaln σ j d x = none ∨ ∃ h, evaln σ j d x = some h ∧ u < h.use := by
  cases h : evaln σ j d x <;> simp [boundedAnswers, h]

/-- Enlarging either bound retains any answer already supplied by a query program. -/
theorem boundedAnswers_eq_some_of_le {j' u' : ℕ} (hj : j ≤ j') (hu : u ≤ u')
    (h : d.boundedAnswers σ j u x = some y) : d.boundedAnswers σ j' u' x = some y := by
  obtain ⟨r, hr, hru, rfl⟩ := boundedAnswers_eq_some_iff.1 h
  exact boundedAnswers_eq_some_iff.2 ⟨r, evaln_mono hj hr, hru.trans hu, rfl⟩

/-- Query answers depend only on the allowed prefix of the base oracle, including when the
answer is missing. -/
theorem boundedAnswers_eq_of_eqOn {τ : ℕ → Option ℕ} (h : Set.EqOn σ τ (Set.Iio u)) :
    d.boundedAnswers σ j u x = d.boundedAnswers τ j u x := by
  apply Option.ext
  intro v
  simp only [boundedAnswers_eq_some_iff]
  constructor <;> rintro ⟨r, hr, hu, rfl⟩
  · exact ⟨r, evaln_eq_some_of_eqOn hr (h.mono (Set.Iio_subset_Iio hu)), hu, rfl⟩
  · exact ⟨r, evaln_eq_some_of_eqOn hr (h.symm.mono (Set.Iio_subset_Iio hu)), hu, rfl⟩

/-- With a fixed use bound `u`, the answers eventually supplied by `d` are exactly the
values it computes relative to the base oracle restricted to addresses below `u`, provided
the answer table agrees with the oracle at those addresses. -/
theorem mem_eval_restrict_iff_exists_boundedAnswers {O : ℕ →. ℕ}
    (hσ : ∀ z < u, ∀ v, σ z = some v ↔ v ∈ O z) :
    y ∈ eval (O.restrict (p := Set.Iio u ∩ O.Dom) Set.inter_subset_right) d x ↔
      ∃ j, d.boundedAnswers σ j u x = some y := by
  let τ (z : ℕ) := if z < u then σ z else none
  have hτ (z v : ℕ) :
      τ z = some v ↔ v ∈ O.restrict (p := Set.Iio u ∩ O.Dom) Set.inter_subset_right z := by
    by_cases hz : z < u
    · simp only [τ, hz, ite_true, PFun.mem_restrict, Set.mem_inter_iff, Set.mem_Iio, true_and,
        hσ z hz]
      exact ⟨fun hv => ⟨(PFun.mem_dom O z).2 ⟨v, hv⟩, hv⟩, And.right⟩
    · simp [τ, hz]
  have hagree : Set.EqOn σ τ (Set.Iio u) := fun z hz => by simp [τ, Set.mem_Iio.1 hz]
  simp only [mem_eval_iff_exists_evaln hτ, boundedAnswers_eq_of_eqOn hagree,
    boundedAnswers_eq_some_iff]
  constructor
  · rintro ⟨j, r, hr, rfl⟩
    have hu : r.use ≤ u :=
      evaln_use_le_of_forall_eq_none (fun z hz => by simp [τ, not_lt.2 hz]) hr
    exact ⟨j, r, hr, hu, rfl⟩
  · rintro ⟨j, r, hr, -, rfl⟩
    exact ⟨j, r, hr, rfl⟩

end BoundedAnswers

/-- A run with fuel `k` depends only on the first `k` optional answers. Truncating the answers
to a list of length `k` preserves failure as well as output and use. -/
theorem evaln_range_map_option (σ : ℕ → Option ℕ) (k : ℕ) (c : Code) (n : ℕ) :
    evaln (fun z => (((List.range k).map σ)[z]?).bind id) k c n = evaln σ k c n :=
  evaln_eq_of_eqOn fun z hz => by simp [Set.mem_Iio.1 hz]

/-- A run with fuel `s ≤ k` sees only the first `k` answers of a total oracle. -/
theorem evaln_range_map_of_le (O : ℕ → ℕ) {s k : ℕ} (hsk : s ≤ k) (c : Code) (n : ℕ) :
    evaln (fun z => ((List.range k).map O)[z]?) s c n =
      evaln (fun z => some (O z)) s c n :=
  evaln_eq_of_eqOn fun z hz => by
    have hzk : z < k := (Set.mem_Iio.1 hz).trans_le hsk
    simp [hzk]

/-- A run with fuel `k` sees only the first `k` answers of a total oracle. -/
theorem evaln_range_map (O : ℕ → ℕ) (k : ℕ) (c : Code) (n : ℕ) :
    evaln (fun z => ((List.range k).map O)[z]?) k c n =
      evaln (fun z => some (O z)) k c n :=
  evaln_range_map_of_le O le_rfl c n

/-- **Evaluation through finite initial segments.** For a total oracle `O`, the values of a
program relative to `O` are exactly the outputs of its successful runs, at some fuel `k`, against
the finite oracle string `O 0, …, O (k - 1)`. -/
theorem mem_eval_iff_exists_evaln_range_map {O : ℕ → ℕ} {c : Code} {n y : ℕ} :
    y ∈ eval (O : ℕ →. ℕ) c n ↔
      ∃ k d, evaln (fun z => ((List.range k).map O)[z]?) k c n = some d ∧ d.output = y := by
  simp_rw [evaln_range_map]
  exact mem_eval_iff_exists_evaln (σ := fun z => some (O z)) (by simp [eq_comm])

/-- **Halting through finite initial segments.** For a total oracle `O`, a program halts on `n`
if and only if its bounded run succeeds at some fuel `k` against the finite oracle string
`O 0, …, O (k - 1)`. -/
theorem dom_eval_iff_exists_evaln_range_map {O : ℕ → ℕ} {c : Code} {n : ℕ} :
    (eval (O : ℕ →. ℕ) c n).Dom ↔
      ∃ k, (evaln (fun z => ((List.range k).map O)[z]?) k c n).isSome := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨_, hy⟩
    obtain ⟨k, d, hd, -⟩ := mem_eval_iff_exists_evaln_range_map.1 hy
    exact ⟨k, by rw [hd]; rfl⟩
  · rintro ⟨k, hk⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hk
    exact ⟨d.output, mem_eval_iff_exists_evaln_range_map.2 ⟨k, d, hd, rfl⟩⟩

/-- If a bounded run with fuel `l₂.length` against a finite oracle string `l₂` fails to halt,
then it also fails with fuel `l₁.length` against any prefix `l₁` of `l₂`. -/
theorem evaln_eq_none_of_prefix {c : Code} {n : ℕ} {l₁ l₂ : List ℕ} (hp : l₁ <+: l₂)
    (h : evaln (fun z => l₂[z]?) l₂.length c n = none) :
    evaln (fun z => l₁[z]?) l₁.length c n = none := by
  cases hl : evaln (fun z => l₁[z]?) l₁.length c n with
  | none => rfl
  | some d =>
    obtain ⟨t, rfl⟩ := hp
    have huse : d.use ≤ l₁.length := evaln_use_le hl
    have heq : Set.EqOn (fun z => l₁[z]?) (fun z => (l₁ ++ t)[z]?) (Set.Iio d.use) :=
      fun z hz => by
        have hzl : z < l₁.length := lt_of_lt_of_le (Set.mem_Iio.1 hz) huse
        simp [List.getElem?_append_left hzl]
    have hmono := evaln_mono (k₂ := (l₁ ++ t).length) (by simp) (evaln_eq_some_of_eqOn hl heq)
    rw [h] at hmono
    cases hmono

/-- **Evaluation through finite oracle sets.** For a set oracle `A`, the values of a program
relative to `A` are exactly the outputs of its successful runs against finite sets `F` agreeing
with `A` below the run's use. -/
theorem mem_eval_oracle_iff_exists_evaln_finset {A : Set ℕ} {c : Code} {n y : ℕ} :
    y ∈ eval A.oracle c n ↔
      ∃ (k : ℕ) (F : Finset ℕ) (d : Halt),
        evaln (setAnswers F) k c n = some d ∧
          d.output = y ∧ ∀ z < d.use, z ∈ F ↔ z ∈ A := by
  classical
  have hanswers : ∀ z y, setAnswers A z = some y ↔ y ∈ A.oracle z := by
    simp [eq_comm]
  constructor
  · intro hy
    obtain ⟨k, d, hd, rfl⟩ := (mem_eval_iff_exists_evaln hanswers).1 hy
    let F : Finset ℕ := (Finset.range d.use).filter (· ∈ A)
    have hdF : evaln (setAnswers F) k c n = some d :=
      evaln_eq_some_of_eqOn hd <| eqOn_setAnswers_iff.2 fun z hz => by
        simp [F, Set.mem_Iio.1 hz]
    exact ⟨k, F, d, hdF, rfl, fun z hz => by simp [F, hz]⟩
  · rintro ⟨k, F, d, hd, rfl, hagree⟩
    have hdA : evaln (setAnswers A) k c n = some d :=
      evaln_eq_some_of_eqOn hd <| eqOn_setAnswers_iff.2 fun z hz => hagree z (Set.mem_Iio.1 hz)
    exact evaln_sound hdA fun z _ y hy => (hanswers z y).1 hy

/-- **Halting through finite oracle sets.** A program halts relative to a set oracle `A` if and
only if it succeeds at some fuel against a finite set `F` agreeing with `A` below the run's stage
use. -/
theorem dom_eval_oracle_iff_exists_evaln_finset {A : Set ℕ} {c : Code} {n : ℕ} :
    (eval A.oracle c n).Dom ↔
      ∃ (k : ℕ) (F : Finset ℕ),
        (evaln (setAnswers F) k c n).isSome ∧
          ∀ z < stageUse (setAnswers F) k c n, z ∈ F ↔ z ∈ A := by
  constructor
  · intro hdom
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hdom
    obtain ⟨k, F, d, hd, -, hagree⟩ := mem_eval_oracle_iff_exists_evaln_finset.1 hy
    exact ⟨k, F, by simp [hd], by simpa [stageUse_eq_of_evaln_eq_some hd] using hagree⟩
  · rintro ⟨k, F, hsome, hagree⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hsome
    rw [stageUse_eq_of_evaln_eq_some hd] at hagree
    exact Part.dom_iff_mem.2 ⟨d.output, mem_eval_oracle_iff_exists_evaln_finset.2
      ⟨k, F, d, hd, rfl, hagree⟩⟩

end TauCeti.Oracle.Single.Code
