/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.Computability.TuringDegree
-- Proving soundness and completeness needs the private equations of `encodeCode` and `ofNatCode`.
import all TauCeti.Computability.SingleOracle.Code

/-!
# Arithmetic computation traces for single-oracle programs

This file defines finite computation traces `TauCeti.Oracle.Single.Code.TraceEntry` and
`TauCeti.Oracle.Single.Code.ValidTrace` for single-oracle programs `TauCeti.Oracle.Single.Code`.
A trace is a finite tuple `τ : Fin l → TraceEntry` of triples `(code, input, output)` where every
index `t : Fin l` satisfies the local step condition `TauCeti.Oracle.Single.Code.TraceStep O τ t`.
Every clause of `TraceStep` uses only basic arithmetic (`0..8`, `+`, `*`, `<`, `=`, `Nat.pair`),
bounded quantifiers (`r ≤ x`, `ef ≤ e`, `t₁ < t`, etc.), and oracle membership `y ∈ O x`, making
`ValidTrace` directly translatable into a bounded (`Σ⁰₀`) formula of second-order arithmetic.

The main results establish soundness and completeness of `ValidTrace` against
`TauCeti.Oracle.Single.Code.eval`, yielding trace characterizations of halting (`dom_eval_iff_*`),
relative recursiveness (`recursiveIn_iff_exists_validTrace`), and Turing reducibility
(`turingReducible_iff_exists_validTrace`, `turingReducible_oracle_iff_exists_validTrace`).

## Main definitions

* `TauCeti.Oracle.Single.Code.TraceEntry`: a single triple `(code, input, output)` in a trace.
* `TauCeti.Oracle.Single.Code.TraceStep`: the bounded-arithmetic local validation condition at an
  index of a trace relative to an oracle `O : ℕ →. ℕ`.
* `TauCeti.Oracle.Single.Code.ValidTrace`: a trace valid at every index.

## Main results

* `TauCeti.Oracle.Single.Code.traceStep_zero_iff` and its eight siblings: per-constructor
  characterizations of `TraceStep`.
* `TauCeti.Oracle.Single.Code.ValidTrace.append`, `snoc`, `take`, `congr_oracle`, `congr_set`:
  structural combinators and oracle invariance for valid traces.
* `TauCeti.Oracle.Single.Code.ValidTrace.mem_eval`: soundness of valid traces against `eval`.
* `TauCeti.Oracle.Single.Code.mem_eval_iff_exists_validTrace_last`,
  `TauCeti.Oracle.Single.Code.mem_eval_iff_exists_validTrace`,
  `TauCeti.Oracle.Single.Code.dom_eval_iff_exists_validTrace_last`,
  `TauCeti.Oracle.Single.Code.dom_eval_iff_exists_validTrace`: exact trace characterizations of
  evaluation and halting.
* `TauCeti.Oracle.Single.Code.recursiveIn_iff_exists_validTrace`,
  `TauCeti.Oracle.Single.Code.turingReducible_iff_exists_validTrace`,
  `TauCeti.Oracle.Single.Code.turingReducible_oracle_iff_exists_validTrace`: trace
  characterizations of `Nat.RecursiveIn` and `TuringReducible`.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press,
  2009, §II.1.6.
* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter III.1.
-/

public section

open Encodable Denumerable

namespace TauCeti.Oracle.Single.Code

/-- An entry `(code, input, output)` of a finite computation trace for `TauCeti.Oracle.Single.Code`,
recording the program number `code`, argument `input`, and computed result `output`. -/
@[ext]
structure TraceEntry where
  /-- The program number (`encode c`). -/
  code : ℕ
  /-- The input argument. -/
  input : ℕ
  /-- The output value. -/
  output : ℕ
  deriving DecidableEq

/-- Local arithmetic validation condition at index `t` of a trace `τ` relative to oracle `O`:
the entry `τ t = ⟨e, x, y⟩` matches one of the nine `encodeCode` constructors, with all
subcomputations appearing strictly earlier (`t₁ < t`, `t₂ < t`) in `τ` and all intermediate numeric
witnesses explicitly bounded. -/
def TraceStep (O : ℕ →. ℕ) {l : ℕ} (τ : Fin l → TraceEntry) (t : Fin l) : Prop :=
  let e := (τ t).code
  let x := (τ t).input
  let y := (τ t).output
  (e = 0 ∧ y = 0) ∨
  (e = 1 ∧ y = x + 1) ∨
  (e = 2 ∧ ∃ r ≤ x, Nat.pair y r = x) ∨
  (e = 3 ∧ ∃ a ≤ x, Nat.pair a y = x) ∨
  (e = 4 ∧ y ∈ O x) ∨
  (∃ ef ≤ e, ∃ eg ≤ e, e = 4 * Nat.pair ef eg + 5 ∧
    ∃ t₁ < t, ∃ t₂ < t,
      (τ t₁).code = ef ∧ (τ t₁).input = x ∧
      (τ t₂).code = eg ∧ (τ t₂).input = x ∧
      Nat.pair (τ t₁).output (τ t₂).output = y) ∨
  (∃ ef ≤ e, ∃ eg ≤ e, e = 4 * Nat.pair ef eg + 6 ∧
    ∃ t₁ < t, ∃ t₂ < t,
      (τ t₁).code = eg ∧ (τ t₁).input = x ∧
      (τ t₂).code = ef ∧ (τ t₂).input = (τ t₁).output ∧
      (τ t₂).output = y) ∨
  (∃ ef ≤ e, ∃ eg ≤ e, e = 4 * Nat.pair ef eg + 7 ∧
    ∃ a ≤ x, ∃ b ≤ x, Nat.pair a b = x ∧
      ((b = 0 ∧ ∃ t₁ < t, (τ t₁).code = ef ∧ (τ t₁).input = a ∧ (τ t₁).output = y) ∨
       (∃ b' < b, b = b' + 1 ∧ ∃ t₁ < t, ∃ t₂ < t,
         (τ t₁).code = e ∧ (τ t₁).input = Nat.pair a b' ∧
         (τ t₂).code = eg ∧ (τ t₂).input = Nat.pair a (Nat.pair b' (τ t₁).output) ∧
         (τ t₂).output = y))) ∨
  (∃ ef ≤ e, e = 4 * ef + 8 ∧
    ∃ a ≤ x, ∃ m ≤ x, Nat.pair a m = x ∧
      ((y = m ∧ ∃ t₁ < t, (τ t₁).code = ef ∧ (τ t₁).input = x ∧ (τ t₁).output = 0) ∨
       (∃ t₁ < t, ∃ t₂ < t,
         (τ t₁).code = ef ∧ (τ t₁).input = x ∧ 0 < (τ t₁).output ∧
         (τ t₂).code = e ∧ (τ t₂).input = Nat.pair a (m + 1) ∧
         (τ t₂).output = y)))

/-- A finite trace `τ : Fin l → TraceEntry` is **valid** relative to `O` when every entry
satisfies `TraceStep O τ t`. -/
def ValidTrace (O : ℕ →. ℕ) {l : ℕ} (τ : Fin l → TraceEntry) : Prop :=
  ∀ t : Fin l, TraceStep O τ t

/-- Unfolding characterization of `TraceStep`. -/
theorem traceStep_def (O : ℕ →. ℕ) {l : ℕ} (τ : Fin l → TraceEntry) (t : Fin l) :
    TraceStep O τ t ↔
      let e := (τ t).code
      let x := (τ t).input
      let y := (τ t).output
      (e = 0 ∧ y = 0) ∨
      (e = 1 ∧ y = x + 1) ∨
      (e = 2 ∧ ∃ r ≤ x, Nat.pair y r = x) ∨
      (e = 3 ∧ ∃ a ≤ x, Nat.pair a y = x) ∨
      (e = 4 ∧ y ∈ O x) ∨
      (∃ ef ≤ e, ∃ eg ≤ e, e = 4 * Nat.pair ef eg + 5 ∧
        ∃ t₁ < t, ∃ t₂ < t,
          (τ t₁).code = ef ∧ (τ t₁).input = x ∧
          (τ t₂).code = eg ∧ (τ t₂).input = x ∧
          Nat.pair (τ t₁).output (τ t₂).output = y) ∨
      (∃ ef ≤ e, ∃ eg ≤ e, e = 4 * Nat.pair ef eg + 6 ∧
        ∃ t₁ < t, ∃ t₂ < t,
          (τ t₁).code = eg ∧ (τ t₁).input = x ∧
          (τ t₂).code = ef ∧ (τ t₂).input = (τ t₁).output ∧
          (τ t₂).output = y) ∨
      (∃ ef ≤ e, ∃ eg ≤ e, e = 4 * Nat.pair ef eg + 7 ∧
        ∃ a ≤ x, ∃ b ≤ x, Nat.pair a b = x ∧
          ((b = 0 ∧ ∃ t₁ < t, (τ t₁).code = ef ∧ (τ t₁).input = a ∧ (τ t₁).output = y) ∨
           (∃ b' < b, b = b' + 1 ∧ ∃ t₁ < t, ∃ t₂ < t,
             (τ t₁).code = e ∧ (τ t₁).input = Nat.pair a b' ∧
             (τ t₂).code = eg ∧ (τ t₂).input = Nat.pair a (Nat.pair b' (τ t₁).output) ∧
             (τ t₂).output = y))) ∨
      (∃ ef ≤ e, e = 4 * ef + 8 ∧
        ∃ a ≤ x, ∃ m ≤ x, Nat.pair a m = x ∧
          ((y = m ∧ ∃ t₁ < t, (τ t₁).code = ef ∧ (τ t₁).input = x ∧ (τ t₁).output = 0) ∨
           (∃ t₁ < t, ∃ t₂ < t,
             (τ t₁).code = ef ∧ (τ t₁).input = x ∧ 0 < (τ t₁).output ∧
             (τ t₂).code = e ∧ (τ t₂).input = Nat.pair a (m + 1) ∧
             (τ t₂).output = y))) :=
  Iff.rfl

/-- Unfolding characterization of `ValidTrace`. -/
theorem validTrace_def (O : ℕ →. ℕ) {l : ℕ} (τ : Fin l → TraceEntry) :
    ValidTrace O τ ↔ ∀ t : Fin l, TraceStep O τ t :=
  Iff.rfl

/-- Every index of a valid trace satisfies `TraceStep`. -/
theorem ValidTrace.step {O : ℕ →. ℕ} {l : ℕ} {τ : Fin l → TraceEntry}
    (h : ValidTrace O τ) (t : Fin l) : TraceStep O τ t :=
  h t

/-- The empty trace is valid relative to every oracle. -/
@[simp]
theorem validTrace_empty (O : ℕ →. ℕ) : ValidTrace O Fin.elim0 :=
  fun t => Fin.elim0 t

/-! ### Per-constructor characterizations of `TraceStep` -/

/-- `TraceStep` at a `zero` instruction (`code = 0`). -/
theorem traceStep_zero_iff {O : ℕ →. ℕ} {l : ℕ} {τ : Fin l → TraceEntry} {t : Fin l}
    (he : (τ t).code = 0) : TraceStep O τ t ↔ (τ t).output = 0 := by
  unfold TraceStep
  constructor
  · rintro (⟨_, hy⟩ | ⟨hcode, _⟩ | ⟨hcode, _⟩ | ⟨hcode, _⟩ | ⟨hcode, _⟩ |
      ⟨_, _, _, _, hcode, _⟩ | ⟨_, _, _, _, hcode, _⟩ | ⟨_, _, _, _, hcode, _⟩ |
      ⟨_, _, hcode, _⟩) <;> first | exact hy | omega
  · intro hy
    exact Or.inl ⟨he, hy⟩

/-- `TraceStep` at a `succ` instruction (`code = 1`). -/
theorem traceStep_succ_iff {O : ℕ →. ℕ} {l : ℕ} {τ : Fin l → TraceEntry} {t : Fin l}
    (he : (τ t).code = 1) : TraceStep O τ t ↔ (τ t).output = (τ t).input + 1 := by
  unfold TraceStep
  constructor
  · rintro (⟨hcode, _⟩ | ⟨_, hy⟩ | ⟨hcode, _⟩ | ⟨hcode, _⟩ | ⟨hcode, _⟩ |
      ⟨_, _, _, _, hcode, _⟩ | ⟨_, _, _, _, hcode, _⟩ | ⟨_, _, _, _, hcode, _⟩ |
      ⟨_, _, hcode, _⟩) <;> first | exact hy | omega
  · intro hy
    exact Or.inr <| Or.inl ⟨he, hy⟩

/-- `TraceStep` at a `left` instruction (`code = 2`). -/
theorem traceStep_left_iff {O : ℕ →. ℕ} {l : ℕ} {τ : Fin l → TraceEntry} {t : Fin l}
    (he : (τ t).code = 2) : TraceStep O τ t ↔ (τ t).output = (τ t).input.unpair.1 := by
  unfold TraceStep
  constructor
  · rintro (⟨hcode, _⟩ | ⟨hcode, _⟩ | ⟨_, r, _, hpair⟩ | ⟨hcode, _⟩ | ⟨hcode, _⟩ |
      ⟨_, _, _, _, hcode, _⟩ | ⟨_, _, _, _, hcode, _⟩ | ⟨_, _, _, _, hcode, _⟩ |
      ⟨_, _, hcode, _⟩)
    · omega
    · omega
    · have hu := congrArg Nat.unpair hpair
      simpa using congrArg Prod.fst hu
    all_goals omega
  · intro hy
    refine Or.inr <| Or.inr <| Or.inl ⟨he, (τ t).input.unpair.2, Nat.unpair_right_le _, ?_⟩
    rw [hy, Nat.pair_unpair]

/-- `TraceStep` at a `right` instruction (`code = 3`). -/
theorem traceStep_right_iff {O : ℕ →. ℕ} {l : ℕ} {τ : Fin l → TraceEntry} {t : Fin l}
    (he : (τ t).code = 3) : TraceStep O τ t ↔ (τ t).output = (τ t).input.unpair.2 := by
  unfold TraceStep
  constructor
  · rintro (⟨hcode, _⟩ | ⟨hcode, _⟩ | ⟨hcode, _⟩ | ⟨_, a, _, hpair⟩ | ⟨hcode, _⟩ |
      ⟨_, _, _, _, hcode, _⟩ | ⟨_, _, _, _, hcode, _⟩ | ⟨_, _, _, _, hcode, _⟩ |
      ⟨_, _, hcode, _⟩)
    · omega
    · omega
    · omega
    · have hu := congrArg Nat.unpair hpair
      simpa using congrArg Prod.snd hu
    all_goals omega
  · intro hy
    refine Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨he, (τ t).input.unpair.1, Nat.unpair_left_le _, ?_⟩
    rw [hy, Nat.pair_unpair]

/-- `TraceStep` at an `oracle` instruction (`code = 4`). -/
theorem traceStep_oracle_iff {O : ℕ →. ℕ} {l : ℕ} {τ : Fin l → TraceEntry} {t : Fin l}
    (he : (τ t).code = 4) : TraceStep O τ t ↔ (τ t).output ∈ O (τ t).input := by
  unfold TraceStep
  constructor
  · rintro (⟨hcode, _⟩ | ⟨hcode, _⟩ | ⟨hcode, _⟩ | ⟨hcode, _⟩ | ⟨_, hy⟩ |
      ⟨_, _, _, _, hcode, _⟩ | ⟨_, _, _, _, hcode, _⟩ | ⟨_, _, _, _, hcode, _⟩ |
      ⟨_, _, hcode, _⟩) <;> first | exact hy | omega
  · intro hy
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨he, hy⟩

/-- `TraceStep` at a `pair` instruction (`code = 4 * Nat.pair ef eg + 5`). -/
theorem traceStep_pair_iff {O : ℕ →. ℕ} {l : ℕ} {τ : Fin l → TraceEntry} {t : Fin l} {ef eg : ℕ}
    (he : (τ t).code = 4 * Nat.pair ef eg + 5) :
    TraceStep O τ t ↔
      ∃ t₁ < t, ∃ t₂ < t,
        (τ t₁).code = ef ∧ (τ t₁).input = (τ t).input ∧
        (τ t₂).code = eg ∧ (τ t₂).input = (τ t).input ∧
        Nat.pair (τ t₁).output (τ t₂).output = (τ t).output := by
  unfold TraceStep
  constructor
  · rintro (h | h | h | h | h | h | h | h | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases h with ⟨ef', _, eg', _, hcode, hrest⟩
      have hpair : Nat.pair ef' eg' = Nat.pair ef eg := by omega
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 hpair
      exact hrest
    · rcases h with ⟨_, _, _, _, hcode, _⟩; omega
    · rcases h with ⟨_, _, _, _, hcode, _⟩; omega
    · rcases h with ⟨_, _, hcode, _⟩; omega
  · intro hrest
    have hef : ef ≤ (τ t).code := by
      have := Nat.left_le_pair ef eg; omega
    have heg : eg ≤ (τ t).code := by
      have := Nat.right_le_pair ef eg; omega
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨ef, hef, eg, heg, he, hrest⟩

/-- `TraceStep` at a `comp` instruction (`code = 4 * Nat.pair ef eg + 6`). -/
theorem traceStep_comp_iff {O : ℕ →. ℕ} {l : ℕ} {τ : Fin l → TraceEntry} {t : Fin l} {ef eg : ℕ}
    (he : (τ t).code = 4 * Nat.pair ef eg + 6) :
    TraceStep O τ t ↔
      ∃ t₁ < t, ∃ t₂ < t,
        (τ t₁).code = eg ∧ (τ t₁).input = (τ t).input ∧
        (τ t₂).code = ef ∧ (τ t₂).input = (τ t₁).output ∧
        (τ t₂).output = (τ t).output := by
  unfold TraceStep
  constructor
  · rintro (h | h | h | h | h | h | h | h | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases h with ⟨_, _, _, _, hcode, _⟩; omega
    · rcases h with ⟨ef', _, eg', _, hcode, hrest⟩
      have hpair : Nat.pair ef' eg' = Nat.pair ef eg := by omega
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 hpair
      exact hrest
    · rcases h with ⟨_, _, _, _, hcode, _⟩; omega
    · rcases h with ⟨_, _, hcode, _⟩; omega
  · intro hrest
    have hef : ef ≤ (τ t).code := by
      have := Nat.left_le_pair ef eg; omega
    have heg : eg ≤ (τ t).code := by
      have := Nat.right_le_pair ef eg; omega
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨ef, hef, eg, heg, he, hrest⟩

/-- `TraceStep` at a `prec` instruction (`code = 4 * Nat.pair ef eg + 7`). -/
theorem traceStep_prec_iff {O : ℕ →. ℕ} {l : ℕ} {τ : Fin l → TraceEntry} {t : Fin l} {ef eg : ℕ}
    (he : (τ t).code = 4 * Nat.pair ef eg + 7) :
    TraceStep O τ t ↔
      ∃ a b, Nat.pair a b = (τ t).input ∧
        ((b = 0 ∧ ∃ t₁ < t, (τ t₁).code = ef ∧ (τ t₁).input = a ∧
            (τ t₁).output = (τ t).output) ∨
         (∃ b', b = b' + 1 ∧ ∃ t₁ < t, ∃ t₂ < t,
           (τ t₁).code = (τ t).code ∧ (τ t₁).input = Nat.pair a b' ∧
           (τ t₂).code = eg ∧ (τ t₂).input = Nat.pair a (Nat.pair b' (τ t₁).output) ∧
           (τ t₂).output = (τ t).output)) := by
  unfold TraceStep
  constructor
  · rintro (h | h | h | h | h | h | h | h | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases h with ⟨_, _, _, _, hcode, _⟩; omega
    · rcases h with ⟨_, _, _, _, hcode, _⟩; omega
    · rcases h with ⟨ef', _, eg', _, hcode, a, _, b, _, hpair, hbr⟩
      have hpeq : Nat.pair ef' eg' = Nat.pair ef eg := by omega
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 hpeq
      refine ⟨a, b, hpair, ?_⟩
      rcases hbr with h0 | ⟨b', _, hb', hrest⟩
      · exact Or.inl h0
      · exact Or.inr ⟨b', hb', hrest⟩
    · rcases h with ⟨_, _, hcode, _⟩; omega
  · rintro ⟨a, b, hpair, hbr⟩
    have hef : ef ≤ (τ t).code := by
      have := Nat.left_le_pair ef eg; omega
    have heg : eg ≤ (τ t).code := by
      have := Nat.right_le_pair ef eg; omega
    have ha : a ≤ (τ t).input := hpair ▸ Nat.left_le_pair a b
    have hb : b ≤ (τ t).input := hpair ▸ Nat.right_le_pair a b
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨ef, hef, eg, heg, he, a, ha, b, hb, hpair, ?_⟩
    rcases hbr with h0 | ⟨b', hb', hrest⟩
    · exact Or.inl h0
    · exact Or.inr ⟨b', by omega, hb', hrest⟩

/-- `TraceStep` at an `rfind'` instruction (`code = 4 * ef + 8`). -/
theorem traceStep_rfind'_iff {O : ℕ →. ℕ} {l : ℕ} {τ : Fin l → TraceEntry} {t : Fin l} {ef : ℕ}
    (he : (τ t).code = 4 * ef + 8) :
    TraceStep O τ t ↔
      ∃ a m, Nat.pair a m = (τ t).input ∧
        (((τ t).output = m ∧ ∃ t₁ < t, (τ t₁).code = ef ∧ (τ t₁).input = (τ t).input ∧
            (τ t₁).output = 0) ∨
         (∃ t₁ < t, ∃ t₂ < t,
           (τ t₁).code = ef ∧ (τ t₁).input = (τ t).input ∧ 0 < (τ t₁).output ∧
           (τ t₂).code = (τ t).code ∧ (τ t₂).input = Nat.pair a (m + 1) ∧
           (τ t₂).output = (τ t).output)) := by
  unfold TraceStep
  constructor
  · rintro (h | h | h | h | h | h | h | h | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases h with ⟨_, _, _, _, hcode, _⟩; omega
    · rcases h with ⟨_, _, _, _, hcode, _⟩; omega
    · rcases h with ⟨_, _, _, _, hcode, _⟩; omega
    · rcases h with ⟨ef', _, hcode, a, _, m, _, hpair, hbr⟩
      have rfl_ef : ef' = ef := by omega
      subst rfl_ef
      exact ⟨a, m, hpair, hbr⟩
  · rintro ⟨a, m, hpair, hbr⟩
    have hef : ef ≤ (τ t).code := by omega
    have ha : a ≤ (τ t).input := hpair ▸ Nat.left_le_pair a m
    have hm : m ≤ (τ t).input := hpair ▸ Nat.right_le_pair a m
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨ef, hef, he, a, ha, m, hm, hpair, hbr⟩

/-! ### Structural combinators and oracle invariance -/

/-- Monotonicity of `TraceStep` along an order-preserving embedding of trace indices. -/
theorem TraceStep.of_strictMono {O : ℕ →. ℕ} {l₁ l₂ : ℕ} {τ₁ : Fin l₁ → TraceEntry}
    {τ₂ : Fin l₂ → TraceEntry} {ι : Fin l₁ → Fin l₂} (hι : StrictMono ι)
    (hτ : ∀ i, τ₂ (ι i) = τ₁ i) {t : Fin l₁} (ht : TraceStep O τ₁ t) :
    TraceStep O τ₂ (ι t) := by
  rcases ht with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact Or.inl (by simpa [hτ] using h0)
  · exact Or.inr <| Or.inl (by simpa [hτ] using h1)
  · exact Or.inr <| Or.inr <| Or.inl (by simpa [hτ] using h2)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl (by simpa [hτ] using h3)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (by simpa [hτ] using h4)
  · rcases h5 with ⟨ef, hef, eg, heg, hcode, t₁, ht₁, t₂, ht₂, hrest⟩
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨ef, by simpa [hτ] using hef, eg, by simpa [hτ] using heg, by simpa [hτ] using hcode,
        ι t₁, hι ht₁, ι t₂, hι ht₂, by simpa [hτ] using hrest⟩
  · rcases h6 with ⟨ef, hef, eg, heg, hcode, t₁, ht₁, t₂, ht₂, hrest⟩
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨ef, by simpa [hτ] using hef, eg, by simpa [hτ] using heg, by simpa [hτ] using hcode,
        ι t₁, hι ht₁, ι t₂, hι ht₂, by simpa [hτ] using hrest⟩
  · rcases h7 with ⟨ef, hef, eg, heg, hcode, a, ha, b, hb, hpair, hbr⟩
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨ef, by simpa [hτ] using hef, eg, by simpa [hτ] using heg, by simpa [hτ] using hcode,
        a, by simpa [hτ] using ha, b, by simpa [hτ] using hb, by simpa [hτ] using hpair, ?_⟩
    rcases hbr with ⟨hb0, t₁, ht₁, hrest⟩ | ⟨b', hb', hb1, t₁, ht₁, t₂, ht₂, hrest⟩
    · exact Or.inl ⟨hb0, ι t₁, hι ht₁, by simpa [hτ] using hrest⟩
    · exact Or.inr ⟨b', hb', hb1, ι t₁, hι ht₁, ι t₂, hι ht₂, by simpa [hτ] using hrest⟩
  · rcases h8 with ⟨ef, hef, hcode, a, ha, m, hm, hpair, hbr⟩
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨ef, by simpa [hτ] using hef, by simpa [hτ] using hcode,
        a, by simpa [hτ] using ha, m, by simpa [hτ] using hm, by simpa [hτ] using hpair, ?_⟩
    rcases hbr with ⟨hym, t₁, ht₁, hrest⟩ | ⟨t₁, ht₁, t₂, ht₂, hrest⟩
    · exact Or.inl ⟨by simpa [hτ] using hym, ι t₁, hι ht₁, by simpa [hτ] using hrest⟩
    · exact Or.inr ⟨ι t₁, hι ht₁, ι t₂, hι ht₂, by simpa [hτ] using hrest⟩

/-- Concatenation of two valid traces is valid. -/
theorem ValidTrace.append {O : ℕ →. ℕ} {l₁ l₂ : ℕ} {τ₁ : Fin l₁ → TraceEntry}
    {τ₂ : Fin l₂ → TraceEntry} (h₁ : ValidTrace O τ₁) (h₂ : ValidTrace O τ₂) :
    ValidTrace O (Fin.append τ₁ τ₂) := by
  intro t
  refine Fin.addCases (fun i => ?_) (fun j => ?_) t
  · exact (h₁ i).of_strictMono (ι := Fin.castAdd l₂) (fun _ _ hab => hab)
      (Fin.append_left τ₁ τ₂)
  · exact (h₂ j).of_strictMono (ι := Fin.natAdd l₁)
      (fun _ _ hab => Nat.add_lt_add_left hab l₁) (Fin.append_right τ₁ τ₂)

/-- Extending a valid trace with a valid final step produces a valid trace. -/
theorem ValidTrace.snoc {O : ℕ →. ℕ} {l : ℕ} {τ : Fin l → TraceEntry} {entry : TraceEntry}
    (h : ValidTrace O τ) (hlast : TraceStep O (Fin.snoc τ entry) (Fin.last l)) :
    ValidTrace O (Fin.snoc τ entry) :=
  Fin.lastCases hlast fun i =>
    (h i).of_strictMono (ι := Fin.castSucc) (fun _ _ hab => Fin.castSucc_lt_castSucc_iff.2 hab)
      (fun k => by simp [Fin.snoc_castSucc])

/-- Taking an initial prefix of a valid trace preserves validity. -/
theorem ValidTrace.take {O : ℕ →. ℕ} {l m : ℕ} {τ : Fin l → TraceEntry}
    (h : ValidTrace O τ) (hm : m ≤ l) :
    ValidTrace O (fun i : Fin m => τ (Fin.castLE hm i)) := by
  intro i
  have hcast : ∀ s : Fin l, s < Fin.castLE hm i →
      ∃ s' : Fin m, s' < i ∧ Fin.castLE hm s' = s := fun s hs =>
    ⟨⟨s.val, Nat.lt_trans hs i.isLt⟩, hs, Fin.ext rfl⟩
  rcases h (Fin.castLE hm i) with h0 | h1 | h2 | h3 | h4 |
      ⟨ef, hef, eg, heg, hcode, t₁, ht₁, t₂, ht₂, hrest⟩ |
      ⟨ef, hef, eg, heg, hcode, t₁, ht₁, t₂, ht₂, hrest⟩ |
      ⟨ef, hef, eg, heg, hcode, a, ha, b, hb, hpair, hbr⟩ |
      ⟨ef, hef, hcode, a, ha, m₀, hm₀, hpair, hbr⟩
  · exact Or.inl h0
  · exact Or.inr <| Or.inl h1
  · exact Or.inr <| Or.inr <| Or.inl h2
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl h3
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h4
  · obtain ⟨s₁, hs₁, rfl⟩ := hcast t₁ ht₁
    obtain ⟨s₂, hs₂, rfl⟩ := hcast t₂ ht₂
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨ef, hef, eg, heg, hcode, s₁, hs₁, s₂, hs₂, hrest⟩
  · obtain ⟨s₁, hs₁, rfl⟩ := hcast t₁ ht₁
    obtain ⟨s₂, hs₂, rfl⟩ := hcast t₂ ht₂
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨ef, hef, eg, heg, hcode, s₁, hs₁, s₂, hs₂, hrest⟩
  · refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨ef, hef, eg, heg, hcode, a, ha, b, hb, hpair, ?_⟩
    rcases hbr with ⟨hb0, t₁, ht₁, hrest⟩ | ⟨b', hb', hb1, t₁, ht₁, t₂, ht₂, hrest⟩
    · obtain ⟨s₁, hs₁, rfl⟩ := hcast t₁ ht₁
      exact Or.inl ⟨hb0, s₁, hs₁, hrest⟩
    · obtain ⟨s₁, hs₁, rfl⟩ := hcast t₁ ht₁
      obtain ⟨s₂, hs₂, rfl⟩ := hcast t₂ ht₂
      exact Or.inr ⟨b', hb', hb1, s₁, hs₁, s₂, hs₂, hrest⟩
  · refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨ef, hef, hcode, a, ha, m₀, hm₀, hpair, ?_⟩
    rcases hbr with ⟨hym, t₁, ht₁, hrest⟩ | ⟨t₁, ht₁, t₂, ht₂, hrest⟩
    · obtain ⟨s₁, hs₁, rfl⟩ := hcast t₁ ht₁
      exact Or.inl ⟨hym, s₁, hs₁, hrest⟩
    · obtain ⟨s₁, hs₁, rfl⟩ := hcast t₁ ht₁
      obtain ⟨s₂, hs₂, rfl⟩ := hcast t₂ ht₂
      exact Or.inr ⟨s₁, hs₁, s₂, hs₂, hrest⟩

/-- Pointwise equal traces have the same validity. -/
theorem ValidTrace.congr {O : ℕ →. ℕ} {l : ℕ} {τ₁ τ₂ : Fin l → TraceEntry}
    (h : ∀ t, τ₁ t = τ₂ t) : ValidTrace O τ₁ ↔ ValidTrace O τ₂ := by
  have heq : τ₁ = τ₂ := funext h
  rw [heq]

/-- Monotonicity of `TraceStep` with respect to oracle extension. -/
theorem TraceStep.mono_oracle {O₁ O₂ : ℕ →. ℕ} (hO : ∀ x y, y ∈ O₁ x → y ∈ O₂ x)
    {l : ℕ} {τ : Fin l → TraceEntry} {t : Fin l} (ht : TraceStep O₁ τ t) :
    TraceStep O₂ τ t := by
  rcases ht with h0 | h1 | h2 | h3 | ⟨hcode, hy⟩ | h5 | h6 | h7 | h8
  · exact Or.inl h0
  · exact Or.inr <| Or.inl h1
  · exact Or.inr <| Or.inr <| Or.inl h2
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl h3
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hcode, hO _ _ hy⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h5
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h6
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h7
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr h8

/-- Monotonicity of `ValidTrace` with respect to oracle extension. -/
theorem ValidTrace.mono_oracle {O₁ O₂ : ℕ →. ℕ} (hO : ∀ x y, y ∈ O₁ x → y ∈ O₂ x)
    {l : ℕ} {τ : Fin l → TraceEntry} (h : ValidTrace O₁ τ) : ValidTrace O₂ τ :=
  fun t => (h t).mono_oracle hO

/-- A trace step depends on the oracle only at `(τ t).input` when `(τ t).code = 4`. -/
theorem TraceStep.congr_oracle {O₁ O₂ : ℕ →. ℕ} {l : ℕ} {τ : Fin l → TraceEntry} {t : Fin l}
    (hO : (τ t).code = 4 → ((τ t).output ∈ O₁ (τ t).input ↔ (τ t).output ∈ O₂ (τ t).input)) :
    TraceStep O₁ τ t ↔ TraceStep O₂ τ t := by
  by_cases h4 : (τ t).code = 4
  · simp [traceStep_oracle_iff h4, hO h4]
  · constructor <;>
    · intro ht
      rcases ht with h0 | h1 | h2 | h3 | ⟨hcode, _⟩ | h5 | h6 | h7 | h8
      · exact Or.inl h0
      · exact Or.inr <| Or.inl h1
      · exact Or.inr <| Or.inr <| Or.inl h2
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inl h3
      · exact absurd hcode h4
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h5
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h6
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h7
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr h8

/-- A valid trace depends on the oracle only at the queried inputs of its `oracle` entries. -/
theorem ValidTrace.congr_oracle {O₁ O₂ : ℕ →. ℕ} {l : ℕ} {τ : Fin l → TraceEntry}
    (hO : ∀ t, (τ t).code = 4 → ((τ t).output ∈ O₁ (τ t).input ↔ (τ t).output ∈ O₂ (τ t).input)) :
    ValidTrace O₁ τ ↔ ValidTrace O₂ τ :=
  forall_congr' fun t => TraceStep.congr_oracle (hO t)

/-- A valid trace relative to a set oracle depends on the oracle set only at the queried inputs of
its `oracle` entries. -/
theorem ValidTrace.congr_set {A B : Set ℕ} {l : ℕ} {τ : Fin l → TraceEntry}
    (hAB : ∀ t, (τ t).code = 4 → ((τ t).input ∈ A ↔ (τ t).input ∈ B)) :
    ValidTrace A.oracle τ ↔ ValidTrace B.oracle τ :=
  ValidTrace.congr_oracle fun t h4 => by simp only [Set.mem_oracle_iff, hAB t h4]

/-! ### Private code-decoding helpers -/

private theorem ofNat_four_mul_pair_add_five (ef eg : ℕ) :
    ofNat Code (4 * Nat.pair ef eg + 5) = pair (ofNat Code ef) (ofNat Code eg) := by
  have henc : encode (pair (ofNat Code ef) (ofNat Code eg)) = 4 * Nat.pair ef eg + 5 := by
    simp [encodeCode_eq, encodeCode, ofNatCode_eq]
  rw [← henc, ofNat_encode]

private theorem ofNat_four_mul_pair_add_six (ef eg : ℕ) :
    ofNat Code (4 * Nat.pair ef eg + 6) = comp (ofNat Code ef) (ofNat Code eg) := by
  have henc : encode (comp (ofNat Code ef) (ofNat Code eg)) = 4 * Nat.pair ef eg + 6 := by
    simp [encodeCode_eq, encodeCode, ofNatCode_eq]
  rw [← henc, ofNat_encode]

private theorem ofNat_four_mul_pair_add_seven (ef eg : ℕ) :
    ofNat Code (4 * Nat.pair ef eg + 7) = prec (ofNat Code ef) (ofNat Code eg) := by
  have henc : encode (prec (ofNat Code ef) (ofNat Code eg)) = 4 * Nat.pair ef eg + 7 := by
    simp [encodeCode_eq, encodeCode, ofNatCode_eq]
  rw [← henc, ofNat_encode]

private theorem ofNat_four_mul_add_eight (ef : ℕ) :
    ofNat Code (4 * ef + 8) = rfind' (ofNat Code ef) := by
  have henc : encode (rfind' (ofNat Code ef)) = 4 * ef + 8 := by
    simp [encodeCode_eq, encodeCode, ofNatCode_eq]
  rw [← henc, ofNat_encode]

/-! ### Soundness and determinism -/

private theorem mem_eval_prec_of_step {O : ℕ →. ℕ} {l : ℕ} {τ : Fin l → TraceEntry} {t : Fin l}
    {ef eg : ℕ} (hcode : (τ t).code = 4 * Nat.pair ef eg + 7)
    (ht : TraceStep O τ t)
    (ih : ∀ s : Fin l, s < t →
      (τ s).output ∈ eval O (ofNat Code (τ s).code) (τ s).input) :
    (τ t).output ∈ eval O (ofNat Code (τ t).code) (τ t).input := by
  rw [hcode, ofNat_four_mul_pair_add_seven]
  obtain ⟨a, b, hpair, hbr⟩ := (traceStep_prec_iff hcode).1 ht
  rw [← hpair]
  rcases hbr with ⟨rfl, t₁, ht₁, hc₁, hi₁, ho₁⟩ |
      ⟨b', rfl, t₁, ht₁, t₂, ht₂, hc₁, hi₁, hc₂, hi₂, ho₂⟩
  · rw [eval_prec_zero, ← ho₁, ← hc₁, ← hi₁]
    exact ih t₁ ht₁
  · rw [eval_prec_succ]
    refine Part.mem_bind_iff.2 ⟨(τ t₁).output, ?_, ?_⟩
    · have ih₁ := ih t₁ ht₁
      rwa [hc₁, hcode, ofNat_four_mul_pair_add_seven, hi₁] at ih₁
    · have ih₂ := ih t₂ ht₂
      rwa [hc₂, hi₂, ho₂] at ih₂

private theorem mem_eval_rfind'_of_step {O : ℕ →. ℕ} {l : ℕ} {τ : Fin l → TraceEntry} {t : Fin l}
    {ef : ℕ} (hcode : (τ t).code = 4 * ef + 8)
    (ht : TraceStep O τ t)
    (ih : ∀ s : Fin l, s < t → (τ s).output ∈ eval O (ofNat Code (τ s).code) (τ s).input) :
    (τ t).output ∈ eval O (ofNat Code (τ t).code) (τ t).input := by
  rw [hcode, ofNat_four_mul_add_eight]
  obtain ⟨a, m, hpair, hbr⟩ := (traceStep_rfind'_iff hcode).1 ht
  rw [← hpair, mem_eval_rfind']
  rcases hbr with ⟨hy, t₁, ht₁, hc₁, hi₁, ho₁⟩ | ⟨t₁, ht₁, t₂, ht₂, hc₁, hi₁, hpos, hc₂, hi₂, ho₂⟩
  · refine ⟨(τ t₁).output, ?_, Or.inl ⟨ho₁, hy⟩⟩
    have ih₁ := ih t₁ ht₁
    rwa [hc₁, hi₁, ← hpair] at ih₁
  · refine ⟨(τ t₁).output, ?_, Or.inr ⟨Nat.ne_of_gt hpos, ?_⟩⟩
    · have ih₁ := ih t₁ ht₁
      rwa [hc₁, hi₁, ← hpair] at ih₁
    · have ih₂ := ih t₂ ht₂
      rwa [hc₂, hcode, ofNat_four_mul_add_eight, hi₂, ho₂] at ih₂

/-- **Soundness of valid traces.** Every entry of a valid trace relative to `O` realizes
`eval O (ofNat Code e) x = y`. -/
theorem ValidTrace.mem_eval {O : ℕ →. ℕ} {l : ℕ} {τ : Fin l → TraceEntry}
    (h : ValidTrace O τ) :
    ∀ t : Fin l, (τ t).output ∈ eval O (ofNat Code (τ t).code) (τ t).input := by
  intro t
  induction hn : t.val using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    have ih' : ∀ s : Fin l, s < t →
        (τ s).output ∈ eval O (ofNat Code (τ s).code) (τ s).input :=
      fun s hs => ih s.val (hn ▸ hs) s rfl
    rcases h t with ⟨h0, hy⟩ | ⟨h1, hy⟩ | ⟨h2, r, _, hpair⟩ | ⟨h3, a, _, hpair⟩ | ⟨h4, hy⟩ |
        ⟨ef, _, eg, _, hcode, t₁, ht₁, t₂, ht₂, hc₁, hi₁, hc₂, hi₂, hpair⟩ |
        ⟨ef, _, eg, _, hcode, t₁, ht₁, t₂, ht₂, hc₁, hi₁, hc₂, hi₂, ho₂⟩ |
        ⟨ef, _, eg, _, hcode, _⟩ | ⟨ef, _, hcode, _⟩
    · rw [h0, hy]; simp [ofNatCode_eq, ofNatCode]
    · rw [h1, hy]; simp [ofNatCode_eq, ofNatCode]
    · rw [h2, ofNatCode_eq, ofNatCode, eval_left, Part.mem_some_iff]
      have hu := congrArg Nat.unpair hpair
      simpa using congrArg Prod.fst hu
    · rw [h3, ofNatCode_eq, ofNatCode, eval_right, Part.mem_some_iff]
      have hu := congrArg Nat.unpair hpair
      simpa using congrArg Prod.snd hu
    · rw [h4, ofNatCode_eq, ofNatCode, eval_oracle]; exact hy
    · rw [hcode, ofNat_four_mul_pair_add_five, mem_eval_pair]
      exact ⟨(τ t₁).output, hc₁ ▸ hi₁ ▸ ih' t₁ ht₁,
        (τ t₂).output, hc₂ ▸ hi₂ ▸ ih' t₂ ht₂, hpair⟩
    · rw [hcode, ofNat_four_mul_pair_add_six, eval_comp]
      exact Part.mem_bind_iff.2
        ⟨(τ t₁).output, hc₁ ▸ hi₁ ▸ ih' t₁ ht₁, hc₂ ▸ hi₂ ▸ ho₂ ▸ ih' t₂ ht₂⟩
    · exact mem_eval_prec_of_step hcode (h t) ih'
    · exact mem_eval_rfind'_of_step hcode (h t) ih'

/-- Soundness specialized to an entry whose triple is `⟨encode c, x, y⟩`. -/
theorem ValidTrace.mem_eval_of_eq {O : ℕ →. ℕ} {l : ℕ} {τ : Fin l → TraceEntry}
    (h : ValidTrace O τ) {t : Fin l} {c : Code} {x y : ℕ}
    (ht : τ t = ⟨encode c, x, y⟩) : y ∈ eval O c x := by
  have hm := h.mem_eval t
  rwa [ht, ofNat_encode] at hm

/-- **Determinism of valid traces.** Any two valid-trace entries for the same program number and
input have the same output. -/
theorem ValidTrace.output_eq_of_eq {O : ℕ →. ℕ} {l₁ l₂ : ℕ} {τ₁ : Fin l₁ → TraceEntry}
    {τ₂ : Fin l₂ → TraceEntry} (h₁ : ValidTrace O τ₁) (h₂ : ValidTrace O τ₂)
    {t₁ : Fin l₁} {t₂ : Fin l₂} (hc : (τ₁ t₁).code = (τ₂ t₂).code)
    (hi : (τ₁ t₁).input = (τ₂ t₂).input) : (τ₁ t₁).output = (τ₂ t₂).output :=
  Part.mem_unique (h₁.mem_eval t₁) (hc ▸ hi ▸ h₂.mem_eval t₂)

/-! ### Completeness -/

private theorem exists_validTrace_last_pair {O : ℕ →. ℕ} {l₁ l₂ : ℕ}
    {τ₁ : Fin (l₁ + 1) → TraceEntry} {τ₂ : Fin (l₂ + 1) → TraceEntry}
    (h₁ : ValidTrace O τ₁) (h₂ : ValidTrace O τ₂) {cf cg : Code} {x y₁ y₂ : ℕ}
    (ht₁ : τ₁ (Fin.last l₁) = ⟨encode cf, x, y₁⟩)
    (ht₂ : τ₂ (Fin.last l₂) = ⟨encode cg, x, y₂⟩) :
    ∃ (l : ℕ) (τ : Fin (l + 1) → TraceEntry), ValidTrace O τ ∧
      τ (Fin.last l) = ⟨encode (pair cf cg), x, Nat.pair y₁ y₂⟩ := by
  let τ : Fin ((l₁ + 1) + (l₂ + 1) + 1) → TraceEntry :=
    Fin.snoc (Fin.append τ₁ τ₂) ⟨encode (pair cf cg), x, Nat.pair y₁ y₂⟩
  refine ⟨(l₁ + 1) + (l₂ + 1), τ, (h₁.append h₂).snoc ?_, Fin.snoc_last _ _⟩
  have hcode : (τ (Fin.last ((l₁ + 1) + (l₂ + 1)))).code =
      4 * Nat.pair (encode cf) (encode cg) + 5 := by
    simp [τ, encodeCode_eq, encodeCode]
  rw [traceStep_pair_iff hcode]
  refine ⟨(Fin.castAdd (l₂ + 1) (Fin.last l₁)).castSucc, Fin.castSucc_lt_last _,
    (Fin.natAdd (l₁ + 1) (Fin.last l₂)).castSucc, Fin.castSucc_lt_last _, ?_⟩
  simp only [τ, Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left, Fin.append_right, ht₁, ht₂,
    and_self]

private theorem exists_validTrace_last_comp {O : ℕ →. ℕ} {l₁ l₂ : ℕ}
    {τ₁ : Fin (l₁ + 1) → TraceEntry} {τ₂ : Fin (l₂ + 1) → TraceEntry}
    (h₁ : ValidTrace O τ₁) (h₂ : ValidTrace O τ₂) {cf cg : Code} {x y₁ y₂ : ℕ}
    (ht₁ : τ₁ (Fin.last l₁) = ⟨encode cg, x, y₁⟩)
    (ht₂ : τ₂ (Fin.last l₂) = ⟨encode cf, y₁, y₂⟩) :
    ∃ (l : ℕ) (τ : Fin (l + 1) → TraceEntry), ValidTrace O τ ∧
      τ (Fin.last l) = ⟨encode (comp cf cg), x, y₂⟩ := by
  let τ : Fin ((l₁ + 1) + (l₂ + 1) + 1) → TraceEntry :=
    Fin.snoc (Fin.append τ₁ τ₂) ⟨encode (comp cf cg), x, y₂⟩
  refine ⟨(l₁ + 1) + (l₂ + 1), τ, (h₁.append h₂).snoc ?_, Fin.snoc_last _ _⟩
  have hcode : (τ (Fin.last ((l₁ + 1) + (l₂ + 1)))).code =
      4 * Nat.pair (encode cf) (encode cg) + 6 := by
    simp [τ, encodeCode_eq, encodeCode]
  rw [traceStep_comp_iff hcode]
  refine ⟨(Fin.castAdd (l₂ + 1) (Fin.last l₁)).castSucc, Fin.castSucc_lt_last _,
    (Fin.natAdd (l₁ + 1) (Fin.last l₂)).castSucc, Fin.castSucc_lt_last _, ?_⟩
  simp only [τ, Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left, Fin.append_right, ht₁, ht₂,
    and_self]

private theorem exists_validTrace_last_prec {O : ℕ →. ℕ} {cf cg : Code}
    (ihf : ∀ {x y : ℕ}, y ∈ eval O cf x →
      ∃ (l : ℕ) (τ : Fin (l + 1) → TraceEntry), ValidTrace O τ ∧
        τ (Fin.last l) = ⟨encode cf, x, y⟩)
    (ihg : ∀ {x y : ℕ}, y ∈ eval O cg x →
      ∃ (l : ℕ) (τ : Fin (l + 1) → TraceEntry), ValidTrace O τ ∧
        τ (Fin.last l) = ⟨encode cg, x, y⟩)
    (a b : ℕ) : ∀ {y : ℕ}, y ∈ eval O (prec cf cg) (Nat.pair a b) →
      ∃ (l : ℕ) (τ : Fin (l + 1) → TraceEntry), ValidTrace O τ ∧
        τ (Fin.last l) = ⟨encode (prec cf cg), Nat.pair a b, y⟩ := by
  induction b with
  | zero =>
    intro y hy
    rw [eval_prec_zero] at hy
    obtain ⟨l₁, τ₁, h₁, ht₁⟩ := ihf hy
    let τ : Fin (l₁ + 1 + 1) → TraceEntry :=
      Fin.snoc τ₁ ⟨encode (prec cf cg), Nat.pair a 0, y⟩
    refine ⟨l₁ + 1, τ, h₁.snoc ?_, Fin.snoc_last _ _⟩
    have hcode : (τ (Fin.last (l₁ + 1))).code = 4 * Nat.pair (encode cf) (encode cg) + 7 := by
      simp [τ, encodeCode_eq, encodeCode]
    rw [traceStep_prec_iff hcode]
    refine ⟨a, 0, by simp [τ], Or.inl ⟨rfl, (Fin.last l₁).castSucc, Fin.castSucc_lt_last _, ?_⟩⟩
    simp [τ, Fin.snoc_castSucc, ht₁]
  | succ b' ihb =>
    intro y hy
    rw [eval_prec_succ, Part.bind_eq_bind, Part.mem_bind_iff] at hy
    obtain ⟨i, hi, hy⟩ := hy
    obtain ⟨l₁, τ₁, h₁, ht₁⟩ := ihb hi
    obtain ⟨l₂, τ₂, h₂, ht₂⟩ := ihg hy
    let τ : Fin ((l₁ + 1) + (l₂ + 1) + 1) → TraceEntry :=
      Fin.snoc (Fin.append τ₁ τ₂) ⟨encode (prec cf cg), Nat.pair a (b' + 1), y⟩
    refine ⟨(l₁ + 1) + (l₂ + 1), τ, (h₁.append h₂).snoc ?_, Fin.snoc_last _ _⟩
    have hcode : (τ (Fin.last ((l₁ + 1) + (l₂ + 1)))).code =
        4 * Nat.pair (encode cf) (encode cg) + 7 := by
      simp [τ, encodeCode_eq, encodeCode]
    rw [traceStep_prec_iff hcode]
    refine ⟨a, b' + 1, by simp [τ], Or.inr ⟨b', rfl,
      (Fin.castAdd (l₂ + 1) (Fin.last l₁)).castSucc, Fin.castSucc_lt_last _,
      (Fin.natAdd (l₁ + 1) (Fin.last l₂)).castSucc, Fin.castSucc_lt_last _, ?_⟩⟩
    simp only [τ, Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left, Fin.append_right, ht₁, ht₂,
      and_self]

private theorem exists_validTrace_last_rfind' {O : ℕ →. ℕ} {cf : Code}
    (ihf : ∀ {x y : ℕ}, y ∈ eval O cf x →
      ∃ (l : ℕ) (τ : Fin (l + 1) → TraceEntry), ValidTrace O τ ∧
        τ (Fin.last l) = ⟨encode cf, x, y⟩)
    (a : ℕ) : ∀ d m y : ℕ, y - m = d → y ∈ eval O (rfind' cf) (Nat.pair a m) →
      ∃ (l : ℕ) (τ : Fin (l + 1) → TraceEntry), ValidTrace O τ ∧
        τ (Fin.last l) = ⟨encode (rfind' cf), Nat.pair a m, y⟩ := by
  intro d
  induction d with
  | zero =>
    intro m y hdiff hy
    have hmy : m ≤ y := le_of_mem_eval_rfind' hy
    have hym : y = m := by omega
    rw [hym] at hy ⊢
    rw [mem_eval_rfind'] at hy
    obtain ⟨w, hw, ⟨hw0, _⟩ | ⟨_, hy'⟩⟩ := hy
    · obtain ⟨l₁, τ₁, h₁, ht₁⟩ := ihf hw
      let τ : Fin (l₁ + 1 + 1) → TraceEntry :=
        Fin.snoc τ₁ ⟨encode (rfind' cf), Nat.pair a m, m⟩
      refine ⟨l₁ + 1, τ, h₁.snoc ?_, Fin.snoc_last _ _⟩
      have hcode : (τ (Fin.last (l₁ + 1))).code = 4 * encode cf + 8 := by
        simp [τ, encodeCode_eq, encodeCode]
      rw [traceStep_rfind'_iff hcode]
      refine ⟨a, m, by simp [τ],
        Or.inl ⟨by simp [τ], (Fin.last l₁).castSucc, Fin.castSucc_lt_last _, ?_⟩⟩
      simp [τ, Fin.snoc_castSucc, ht₁, hw0]
    · exact absurd (le_of_mem_eval_rfind' hy') (by omega)
  | succ d ihd =>
    intro m y hdiff hy
    rw [mem_eval_rfind'] at hy
    obtain ⟨w, hw, ⟨_, hmy⟩ | ⟨hw0, hy'⟩⟩ := hy
    · exact absurd hmy (by omega)
    · obtain ⟨l₁, τ₁, h₁, ht₁⟩ := ihf hw
      obtain ⟨l₂, τ₂, h₂, ht₂⟩ := ihd (m + 1) y (by omega) hy'
      let τ : Fin ((l₁ + 1) + (l₂ + 1) + 1) → TraceEntry :=
        Fin.snoc (Fin.append τ₁ τ₂) ⟨encode (rfind' cf), Nat.pair a m, y⟩
      refine ⟨(l₁ + 1) + (l₂ + 1), τ, (h₁.append h₂).snoc ?_, Fin.snoc_last _ _⟩
      have hcode : (τ (Fin.last ((l₁ + 1) + (l₂ + 1)))).code = 4 * encode cf + 8 := by
        simp [τ, encodeCode_eq, encodeCode]
      rw [traceStep_rfind'_iff hcode]
      refine ⟨a, m, by simp [τ], Or.inr ⟨(Fin.castAdd (l₂ + 1) (Fin.last l₁)).castSucc,
        Fin.castSucc_lt_last _, (Fin.natAdd (l₁ + 1) (Fin.last l₂)).castSucc,
        Fin.castSucc_lt_last _, ?_⟩⟩
      simp only [τ, Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left, Fin.append_right, ht₁, ht₂,
        Nat.pos_of_ne_zero hw0, and_self]

/-- **Completeness of valid traces.** Every successful computation `y ∈ eval O c x` is witnessed
at the last entry of a nonempty valid trace relative to `O`. -/
theorem exists_validTrace_last_of_mem_eval {O : ℕ →. ℕ} {c : Code} {x y : ℕ}
    (h : y ∈ eval O c x) :
    ∃ (l : ℕ) (τ : Fin (l + 1) → TraceEntry), ValidTrace O τ ∧
      τ (Fin.last l) = ⟨encode c, x, y⟩ := by
  induction c generalizing x y with
  | zero =>
    obtain rfl : y = 0 := by simpa using h
    refine ⟨0, fun _ => ⟨0, x, 0⟩, fun _ => Or.inl ⟨rfl, rfl⟩, by simp [encodeCode_eq, encodeCode]⟩
  | succ =>
    obtain rfl : y = x + 1 := by simpa using h
    refine ⟨0, fun _ => ⟨1, x, x + 1⟩, fun _ => Or.inr <| Or.inl ⟨rfl, rfl⟩,
      by simp [encodeCode_eq, encodeCode]⟩
  | left =>
    obtain rfl : y = x.unpair.1 := by simpa using h
    refine ⟨0, fun _ => ⟨2, x, x.unpair.1⟩, fun _ => ?_, by simp [encodeCode_eq, encodeCode]⟩
    exact (traceStep_left_iff (by simp)).2 rfl
  | right =>
    obtain rfl : y = x.unpair.2 := by simpa using h
    refine ⟨0, fun _ => ⟨3, x, x.unpair.2⟩, fun _ => ?_, by simp [encodeCode_eq, encodeCode]⟩
    exact (traceStep_right_iff (by simp)).2 rfl
  | oracle =>
    refine ⟨0, fun _ => ⟨4, x, y⟩, fun _ => ?_, by simp [encodeCode_eq, encodeCode]⟩
    exact (traceStep_oracle_iff (by simp)).2 (by simpa using h)
  | pair cf cg ihf ihg =>
    rw [mem_eval_pair] at h
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := h
    obtain ⟨_, _, h₁, ht₁⟩ := ihf hy₁
    obtain ⟨_, _, h₂, ht₂⟩ := ihg hy₂
    exact exists_validTrace_last_pair h₁ h₂ ht₁ ht₂
  | comp cf cg ihf ihg =>
    rw [eval_comp] at h
    obtain ⟨y₁, hy₁, hy₂⟩ := Part.mem_bind_iff.1 h
    obtain ⟨_, _, h₁, ht₁⟩ := ihg hy₁
    obtain ⟨_, _, h₂, ht₂⟩ := ihf hy₂
    exact exists_validTrace_last_comp h₁ h₂ ht₁ ht₂
  | prec cf cg ihf ihg =>
    rw [← Nat.pair_unpair x] at h ⊢
    exact exists_validTrace_last_prec (fun hw => ihf hw) (fun hw => ihg hw)
      x.unpair.1 x.unpair.2 h
  | rfind' cf ihf =>
    rw [← Nat.pair_unpair x] at h ⊢
    exact exists_validTrace_last_rfind' (fun hw => ihf hw) x.unpair.1
      (y - x.unpair.2) x.unpair.2 y rfl h

/-! ### Main characterization theorems -/

/-- Evaluation of a program relative to `O` is equivalent to the existence of a nonempty valid
trace ending in `⟨encode c, x, y⟩`. -/
theorem mem_eval_iff_exists_validTrace_last {O : ℕ →. ℕ} {c : Code} {x y : ℕ} :
    y ∈ eval O c x ↔
      ∃ (l : ℕ) (τ : Fin (l + 1) → TraceEntry), ValidTrace O τ ∧
        τ (Fin.last l) = ⟨encode c, x, y⟩ :=
  ⟨exists_validTrace_last_of_mem_eval, fun ⟨_, _, hτ, ht⟩ => hτ.mem_eval_of_eq ht⟩

/-- Evaluation of a program relative to `O` is equivalent to the existence of a valid trace
containing `⟨encode c, x, y⟩`. -/
theorem mem_eval_iff_exists_validTrace {O : ℕ →. ℕ} {c : Code} {x y : ℕ} :
    y ∈ eval O c x ↔
      ∃ (l : ℕ) (τ : Fin l → TraceEntry), ValidTrace O τ ∧
        ∃ t : Fin l, τ t = ⟨encode c, x, y⟩ := by
  constructor
  · intro h
    obtain ⟨l, τ, hτ, ht⟩ := exists_validTrace_last_of_mem_eval h
    exact ⟨l + 1, τ, hτ, Fin.last l, ht⟩
  · rintro ⟨_, _, hτ, t, ht⟩
    exact hτ.mem_eval_of_eq ht

/-- Halting of a program relative to `O` is equivalent to the existence of a nonempty valid trace
whose last entry has code `encode c` and input `x`. -/
theorem dom_eval_iff_exists_validTrace_last {O : ℕ →. ℕ} {c : Code} {x : ℕ} :
    (eval O c x).Dom ↔
      ∃ (l : ℕ) (τ : Fin (l + 1) → TraceEntry), ValidTrace O τ ∧
        (τ (Fin.last l)).code = encode c ∧ (τ (Fin.last l)).input = x := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨l, τ, hτ, ht⟩ := exists_validTrace_last_of_mem_eval hy
    exact ⟨l, τ, hτ, by simp [ht], by simp [ht]⟩
  · rintro ⟨l, τ, hτ, hc, hi⟩
    exact ⟨(τ (Fin.last l)).output, hτ.mem_eval_of_eq (TraceEntry.ext hc hi rfl)⟩

/-- Halting of a program relative to `O` is equivalent to the existence of a valid trace
containing an entry with code `encode c` and input `x`. -/
theorem dom_eval_iff_exists_validTrace {O : ℕ →. ℕ} {c : Code} {x : ℕ} :
    (eval O c x).Dom ↔
      ∃ (l : ℕ) (τ : Fin l → TraceEntry), ValidTrace O τ ∧
        ∃ t : Fin l, (τ t).code = encode c ∧ (τ t).input = x := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨l, τ, hτ, t, ht⟩ := mem_eval_iff_exists_validTrace.1 hy
    exact ⟨l, τ, hτ, t, by simp [ht], by simp [ht]⟩
  · rintro ⟨l, τ, hτ, t, hc, hi⟩
    exact ⟨(τ t).output, hτ.mem_eval_of_eq (TraceEntry.ext hc hi rfl)⟩

/-- A partial function `ℕ →. ℕ` is `Nat.RecursiveIn {O}` if and only if some program number
admits valid traces relative to `O` matching its graph. -/
theorem recursiveIn_iff_exists_validTrace {f O : ℕ →. ℕ} :
    Nat.RecursiveIn {O} f ↔
      ∃ e : ℕ, ∀ x y, y ∈ f x ↔
        ∃ (l : ℕ) (τ : Fin (l + 1) → TraceEntry), ValidTrace O τ ∧
          τ (Fin.last l) = ⟨e, x, y⟩ := by
  rw [exists_code]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨encode c, fun _ _ => mem_eval_iff_exists_validTrace_last⟩
  · rintro ⟨e, he⟩
    refine ⟨ofNat Code e, funext fun x => Part.ext fun y => ?_⟩
    rw [mem_eval_iff_exists_validTrace_last, encode_ofNat]
    exact (he x y).symm

/-- A partial function `f : ℕ →. ℕ` is Turing reducible to `O` if and only if some program number
admits valid traces relative to `O` matching its graph. -/
theorem turingReducible_iff_exists_validTrace {f O : ℕ →. ℕ} :
    TuringReducible f O ↔
      ∃ e : ℕ, ∀ x y, y ∈ f x ↔
        ∃ (l : ℕ) (τ : Fin (l + 1) → TraceEntry), ValidTrace O τ ∧
          τ (Fin.last l) = ⟨e, x, y⟩ := by
  rw [TuringReducible, RecursiveIn.iff_nat]
  exact recursiveIn_iff_exists_validTrace

/-- **Arithmetic trace characterization of Turing reducibility between sets.** A set `X` is Turing
reducible to `Y` if and only if some program number `e` admits valid traces relative to `Y.oracle`
producing `1` on `X` and `0` outside `X`. -/
theorem turingReducible_oracle_iff_exists_validTrace {X Y : Set ℕ} :
    TuringReducible X.oracle Y.oracle ↔
      ∃ e : ℕ,
        (∀ x, x ∈ X ↔ ∃ (l : ℕ) (τ : Fin (l + 1) → TraceEntry), ValidTrace Y.oracle τ ∧
          τ (Fin.last l) = ⟨e, x, 1⟩) ∧
        (∀ x, x ∉ X ↔ ∃ (l : ℕ) (τ : Fin (l + 1) → TraceEntry), ValidTrace Y.oracle τ ∧
          τ (Fin.last l) = ⟨e, x, 0⟩) := by
  rw [turingReducible_iff_exists_validTrace]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · exact (he x 1).1 (Set.mem_oracle_iff.2 (Or.inl ⟨hx, rfl⟩))
    · rcases Set.mem_oracle_iff.1 ((he x 1).2 hx) with ⟨hx', _⟩ | ⟨_, h0⟩
      · exact hx'
      · exact absurd h0 (by decide)
    · exact (he x 0).1 (Set.mem_oracle_iff.2 (Or.inr ⟨hx, rfl⟩))
    · rcases Set.mem_oracle_iff.1 ((he x 0).2 hx) with ⟨_, h1⟩ | ⟨hx', _⟩
      · exact absurd h1 (by decide)
      · exact hx'
  · rintro ⟨e, h1, h0⟩
    refine ⟨e, fun x y => ?_⟩
    rw [Set.mem_oracle_iff]
    constructor
    · rintro (⟨hx, rfl⟩ | ⟨hx, rfl⟩)
      · exact (h1 x).1 hx
      · exact (h0 x).1 hx
    · intro hy
      by_cases hx : x ∈ X
      · obtain ⟨l₁, τ₁, hτ₁, ht₁⟩ := (h1 x).1 hx
        obtain ⟨l, τ, hτ, ht⟩ := hy
        have hout := hτ.output_eq_of_eq hτ₁ (by rw [ht, ht₁]) (by rw [ht, ht₁])
        rw [ht, ht₁] at hout
        exact Or.inl ⟨hx, hout⟩
      · obtain ⟨l₀, τ₀, hτ₀, ht₀⟩ := (h0 x).1 hx
        obtain ⟨l, τ, hτ, ht⟩ := hy
        have hout := hτ.output_eq_of_eq hτ₀ (by rw [ht, ht₀]) (by rw [ht, ht₀])
        rw [ht, ht₀] at hout
        exact Or.inr ⟨hx, hout⟩

end TauCeti.Oracle.Single.Code
