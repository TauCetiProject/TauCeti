/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import TauCeti.Computability.SingleOracle.Evaln
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Data.List.Range

/-!
# Bounded Boolean evaluation of oracle programs

This file wraps `TauCeti.Oracle.Single.Code.evaln` into `evalBit`, which decodes the output of a
bounded run as a Boolean (`0` to `false`, `1` to `true`, and all other outputs or non-halting runs
to `none`). It provides primitive-recursiveness, agreement, monotonicity, soundness, eventual
stabilization along finite oracle prefixes of total oracles, and oracle-independence for zero-use
computations.

## Main definitions

* `TauCeti.Oracle.Single.Code.evalBit`: bounded evaluation decoding `{0, 1}` outputs as
  `Option Bool`.

## Main results

* `TauCeti.Oracle.Single.Code.evalBit_def`,
  `TauCeti.Oracle.Single.Code.evalBit_eq_some_iff`,
  `TauCeti.Oracle.Single.Code.evalBit_eq_none_iff`: definitional unfolding and success/failure
  characterizations.
* `TauCeti.Oracle.Single.Code.primrec_evalBit`,
  `TauCeti.Oracle.Single.Code.primrec_evalBit_list`,
  `TauCeti.Oracle.Single.Code.primrec_evalBit_beq_some_true`: primitive recursiveness of bounded
  Boolean evaluation and its equality test against `some true`.
* `TauCeti.Oracle.Single.Code.evalBit_eq_of_eqOn`,
  `TauCeti.Oracle.Single.Code.evalBit_mono`,
  `TauCeti.Oracle.Single.Code.evalBit_mono_range`: agreement and persistence.
* `TauCeti.Oracle.Single.Code.evalBit_range_map_eq_some_iff`,
  `TauCeti.Oracle.Single.Code.evalBit_range_map_sound`: correspondence with `evaln` and soundness
  against finite prefixes of total oracles.
* `TauCeti.Oracle.Single.Code.eventually_evalBit_range_map`,
  `TauCeti.Oracle.Single.Code.eventually_evalBit_range_map_decide`: eventual stabilization along
  finite prefixes of total oracles.
* `TauCeti.Oracle.Single.Code.evalBit_eq_of_use_zero`: oracle independence for zero-use runs.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter III.1.
-/

public section

open Encodable

namespace TauCeti.Oracle.Single.Code

/-- Run program `c` on `n` with fuel `s` against oracle answers `σ`, returning `some false` on
output `0`, `some true` on output `1`, and `none` otherwise. -/
def evalBit (σ : ℕ → Option ℕ) (s : ℕ) (c : Code) (n : ℕ) : Option Bool :=
  (evaln σ s c n).bind fun d => Encodable.decode₂ Bool d.output

/-- Definitional unfolding of `evalBit` in terms of `evaln` and `Encodable.decode₂ Bool`. -/
theorem evalBit_def (σ : ℕ → Option ℕ) (s : ℕ) (c : Code) (n : ℕ) :
    evalBit σ s c n = (evaln σ s c n).bind fun d => Encodable.decode₂ Bool d.output := by
  rw [evalBit]

/-- Bounded Boolean evaluation is primitive recursive, uniformly in a parameter on which the
oracle answers depend primitive recursively. -/
theorem primrec_evalBit {α : Type*} [Primcodable α] {σ : α → ℕ → Option ℕ} (hσ : Primrec₂ σ) :
    Primrec fun p : α × ℕ × Code × ℕ => evalBit (σ p.1) p.2.1 p.2.2.1 p.2.2.2 :=
  (Primrec.option_bind (primrec_evaln hσ)
    (Primrec.decode₂.comp (Halt.primrec_output.comp Primrec.snd)).to₂).of_eq fun _ => rfl

/-- Bounded Boolean evaluation against a finite oracle string `l`, answering `l[z]?`, is
primitive recursive. -/
theorem primrec_evalBit_list :
    Primrec fun p : List ℕ × ℕ × Code × ℕ => evalBit (fun z => p.1[z]?) p.2.1 p.2.2.1 p.2.2.2 :=
  primrec_evalBit Primrec.list_getElem?

/-- Testing whether bounded Boolean evaluation returns `some true` is primitive recursive,
uniformly in a parameter on which the oracle answers depend primitive recursively. -/
theorem primrec_evalBit_beq_some_true {α : Type*} [Primcodable α] {σ : α → ℕ → Option ℕ}
    (hσ : Primrec₂ σ) :
    Primrec fun p : α × ℕ × Code × ℕ => evalBit (σ p.1) p.2.1 p.2.2.1 p.2.2.2 == some true :=
  (Primrec.eq.decide.comp (primrec_evalBit hσ) (Primrec.const (some true))).of_eq fun _ =>
    (Bool.beq_eq_decide_eq _ _).symm

/-- Nothing succeeds in bounded Boolean evaluation without fuel. -/
@[simp]
theorem evalBit_zero (σ : ℕ → Option ℕ) (c : Code) (n : ℕ) : evalBit σ 0 c n = none := by
  simp [evalBit]

/-- `evalBit` returns `some b` iff bounded evaluation halts with output `encode b`. -/
theorem evalBit_eq_some_iff {σ : ℕ → Option ℕ} {s : ℕ} {c : Code} {n : ℕ} {b : Bool} :
    evalBit σ s c n = some b ↔
      ∃ d, evaln σ s c n = some d ∧ d.output = encode b := by
  rw [evalBit, Option.bind_eq_some_iff]
  simp [Encodable.decode₂_eq_some, eq_comm]

/-- `evalBit` returns `none` iff bounded evaluation fails or produces an output outside
`{0, 1}`. -/
@[simp]
theorem evalBit_eq_none_iff {σ : ℕ → Option ℕ} {s : ℕ} {c : Code} {n : ℕ} :
    evalBit σ s c n = none ↔
      evaln σ s c n = none ∨ ∃ d, evaln σ s c n = some d ∧ d.output ≠ 0 ∧ d.output ≠ 1 := by
  cases h : evaln σ s c n with
  | none => simp [evalBit, h]
  | some d =>
    simp only [evalBit, h, Option.bind_some, reduceCtorEq, Option.some.injEq,
      exists_eq_left', false_or]
    rw [← not_iff_not, not_and_or, not_not, not_not, ← Ne, Encodable.decode₂_ne_none_iff]
    simp only [Set.mem_range, Bool.exists_bool, encode_false, encode_true, eq_comm]

/-- Oracle answers agreeing below the fuel produce the same bounded Boolean run. -/
theorem evalBit_eq_of_eqOn {σ τ : ℕ → Option ℕ} {s : ℕ} {c : Code} {n : ℕ}
    (h : Set.EqOn σ τ (Set.Iio s)) :
    evalBit σ s c n = evalBit τ s c n := by
  simp only [evalBit, evaln_eq_of_eqOn h]

/-- A successful bounded Boolean run persists at larger fuel. -/
theorem evalBit_mono {σ : ℕ → Option ℕ} {s₁ s₂ : ℕ} {c : Code} {n : ℕ} {b : Bool}
    (hs : s₁ ≤ s₂) (hb : evalBit σ s₁ c n = some b) :
    evalBit σ s₂ c n = some b := by
  obtain ⟨d, hd, hout⟩ := evalBit_eq_some_iff.1 hb
  exact evalBit_eq_some_iff.2 ⟨d, evaln_mono hs hd, hout⟩

/-- Against a prefix of a total oracle `O` of length `k ≥ s`, `evalBit` returns `some b` iff
bounded evaluation against `fun z => some (O z)` halts with output `encode b`. -/
theorem evalBit_range_map_eq_some_iff {O : ℕ → ℕ} {k s : ℕ} {c : Code} {n : ℕ} {b : Bool}
    (hsk : s ≤ k) :
    evalBit (fun z => ((List.range k).map O)[z]?) s c n = some b ↔
      ∃ d, evaln (fun z => some (O z)) s c n = some d ∧ d.output = encode b := by
  have heq : evalBit (fun z => ((List.range k).map O)[z]?) s c n =
      evalBit (fun z => ((List.range s).map O)[z]?) s c n :=
    evalBit_eq_of_eqOn fun z hz => (List.getElem?_map_range_eq_of_le O hsk (Set.mem_Iio.1 hz)).symm
  rw [heq, evalBit_eq_some_iff, evaln_range_map]

/-- Soundness of `evalBit` against any finite prefix of a total oracle `O`. -/
theorem evalBit_range_map_sound {O : ℕ → ℕ} {k s : ℕ} {c : Code} {n : ℕ} {b : Bool}
    (hb : evalBit (fun z => ((List.range k).map O)[z]?) s c n = some b) :
    encode b ∈ eval (O : ℕ →. ℕ) c n := by
  obtain ⟨d, hd, hout⟩ := evalBit_eq_some_iff.1 hb
  refine hout ▸ evaln_sound hd fun z _ y hy => ?_
  rw [List.getElem?_map, Option.map_eq_some_iff] at hy
  obtain ⟨a, ha, rfl⟩ := hy
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  simp [PFun.coe_val]

/-- A successful bounded Boolean run against a prefix of a total oracle `O` persists as both
fuel and prefix length grow together. -/
theorem evalBit_mono_range {O : ℕ → ℕ} {s₁ s₂ : ℕ} {c : Code} {n : ℕ} {b : Bool}
    (hs : s₁ ≤ s₂) (hb : evalBit (fun z => ((List.range s₁).map O)[z]?) s₁ c n = some b) :
    evalBit (fun z => ((List.range s₂).map O)[z]?) s₂ c n = some b := by
  have heq : evalBit (fun z => ((List.range s₁).map O)[z]?) s₁ c n =
      evalBit (fun z => ((List.range s₂).map O)[z]?) s₁ c n :=
    evalBit_eq_of_eqOn fun z hz => List.getElem?_map_range_eq_of_le O hs (Set.mem_Iio.1 hz)
  exact evalBit_mono hs (heq ▸ hb)

/-- A Boolean output of `c` on `n` relative to a total oracle `O` eventually stabilizes under
bounded Boolean evaluation against prefixes of `O`. -/
theorem eventually_evalBit_range_map {O : ℕ → ℕ} {c : Code} {n : ℕ} {b : Bool}
    (hb : encode b ∈ eval (O : ℕ →. ℕ) c n) :
    ∀ᶠ s in Filter.atTop, evalBit (fun z => ((List.range s).map O)[z]?) s c n = some b := by
  obtain ⟨s, d, hd, hout⟩ := mem_eval_iff_exists_evaln_range_map.1 hb
  have hs : evalBit (fun z => ((List.range s).map O)[z]?) s c n = some b :=
    evalBit_eq_some_iff.2 ⟨d, hd, hout⟩
  exact Filter.eventually_atTop.2 ⟨s, fun t ht => evalBit_mono_range ht hs⟩

/-- If `c` returns a Boolean output on `n` relative to a total oracle `O`, then bounded Boolean
evaluation against prefixes of `O` eventually agrees with `decide (1 ∈ eval O c n)`. -/
theorem eventually_evalBit_range_map_decide {O : ℕ → ℕ} {c : Code} {n : ℕ}
    [Decidable (1 ∈ eval (O : ℕ →. ℕ) c n)]
    (htot : ∃ b : Bool, encode b ∈ eval (O : ℕ →. ℕ) c n) :
    ∀ᶠ s in Filter.atTop,
      evalBit (fun z => ((List.range s).map O)[z]?) s c n =
        some (decide (1 ∈ eval (O : ℕ →. ℕ) c n)) := by
  obtain ⟨b, hb⟩ := htot
  have hdec : decide (1 ∈ eval (O : ℕ →. ℕ) c n) = b := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Part.eq_some_iff.2 hb, Part.mem_some_iff,
      ← encode_true, encode_inj, eq_comm]
  exact hdec ▸ eventually_evalBit_range_map hb

/-- If `c` halts on `n` with use `0` against every answer table, then `evalBit` does not depend
on the oracle answers. -/
theorem evalBit_eq_of_use_zero {c : Code} {n y : ℕ}
    (hc : ∃ k, ∀ σ, evaln σ k c n = some ⟨y, 0⟩) (σ τ : ℕ → Option ℕ) (s : ℕ) :
    evalBit σ s c n = evalBit τ s c n := by
  obtain ⟨k, hk⟩ := hc
  have huse : ∀ ρ d, evaln ρ s c n = some d → d.use = 0 := fun ρ d hd =>
    congrArg Halt.use (evaln_unique hd (hk ρ))
  have hsame : evaln σ s c n = evaln τ s c n :=
    Option.ext fun d =>
      ⟨fun hd => evaln_eq_some_of_use_eq_zero τ hd (huse σ d hd),
       fun hd => evaln_eq_some_of_use_eq_zero σ hd (huse τ d hd)⟩
  simp only [evalBit, hsame]

end TauCeti.Oracle.Single.Code
