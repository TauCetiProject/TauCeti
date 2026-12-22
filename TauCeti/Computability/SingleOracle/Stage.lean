/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Primrec
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Stage-bounded oracle evaluation

`TauCeti.Oracle.Single.Code.evalStage` normalizes raw bounded evaluation to the stage convention
of Soare, III.1.7: a successful computation at stage `s` has program index, input and output
strictly below `s`, and use at most `s`. Stage zero has no successful computations.

Raw fuel and normalized stages are different: an oracle can return an arbitrarily large number
even at small fuel. Normalization delays such a result until the output and program index fit
inside the stage bound. It does not alter the output or use. Every successful raw run appears at
an explicitly bounded later stage, and successful stage computations persist with the same use
when the oracle is fixed. Agreement below the recorded use also permits changing the oracle.

For a finite family of successful raw runs, one stage works for all runs and all replacement
tables agreeing with the starting table below the largest recorded use. For a family of partial
evaluation outputs, the starting table must supply every defined value of the partial oracle.

The primitive-recursive certificates include both finite strings (unanswered beyond their length)
and binary-coded finite sets (answering zero outside the set). This supplies effective finite
stage observations for constructions using oracle computations and restraints.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, III.1.7–9.
* [PR #44791](https://github.com/TauCetiProject/TauCeti/pull/44791) gave the common-fuel
  construction for finite families of raw runs that the common-stage result extends.
-/

public section

namespace TauCeti.Oracle.Single.Code

open Encodable

/-- Keep a bounded run only if its program index and output are below the stage. -/
def normalizeStage (s : ℕ) (c : Code) (run : Option Halt) : Option Halt :=
  if encode c < s then
    run.bind fun d => if d.output < s then some d else none
  else none

/-- Oracle evaluation at stage `s` runs with fuel `s` and retains computations whose program
index and output are below `s`. Raw evaluation already bounds the input and the use.
Failure is `none`, distinct from a successful computation with use zero. -/
def evalStage (σ : ℕ → Option ℕ) (s : ℕ) (c : Code) (n : ℕ) : Option Halt :=
  normalizeStage s c (evaln σ s c n)

variable {σ τ : ℕ → Option ℕ} {s t k n : ℕ} {c : Code} {d : Halt}

/-- Normalized stage evaluation applies the stage bounds to the raw run with fuel `s`. -/
theorem evalStage_def :
    evalStage σ s c n = normalizeStage s c (evaln σ s c n) := (rfl)

/-- Normalization keeps exactly the raw runs whose program index and output fit the stage. -/
@[simp]
theorem evalStage_eq_some_iff :
    evalStage σ s c n = some d ↔
      encode c < s ∧ evaln σ s c n = some d ∧ d.output < s := by
  by_cases hc : encode c < s
  · simp only [evalStage, normalizeStage, hc, ↓reduceIte, true_and, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨d', hd', h⟩
      split_ifs at h with hd
      grind
    · rintro ⟨h, hd⟩
      exact ⟨d, h, by simp [hd]⟩
  · simp [evalStage, normalizeStage, hc]

/-- Stage zero has no successful computations. -/
@[simp]
theorem evalStage_zero (σ : ℕ → Option ℕ) (c : Code) (n : ℕ) :
    evalStage σ 0 c n = none := by
  simp [evalStage, normalizeStage]

/-- Programs whose indices are at least the stage have no successful stage computations. This
bounds the program indices that a finite-priority search needs to inspect. -/
theorem evalStage_eq_none_of_le_encode (hs : s ≤ encode c) : evalStage σ s c n = none := by
  simp [evalStage, normalizeStage, not_lt.mpr hs]

/-- A successful stage computation has program index below the stage. -/
theorem evalStage_index_lt (h : evalStage σ s c n = some d) : encode c < s :=
  (evalStage_eq_some_iff.1 h).1

/-- A successful stage computation has input below the stage. -/
theorem evalStage_input_lt (h : evalStage σ s c n = some d) : n < s :=
  evaln_bound (evalStage_eq_some_iff.1 h).2.1

/-- A successful stage computation has output below the stage. -/
theorem evalStage_output_lt (h : evalStage σ s c n = some d) : d.output < s :=
  (evalStage_eq_some_iff.1 h).2.2

/-- A successful stage computation queries only addresses below the stage. -/
theorem evalStage_use_le (h : evalStage σ s c n = some d) : d.use ≤ s :=
  evaln_use_le (evalStage_eq_some_iff.1 h).2.1

/-- A raw run is retained at any later stage large enough for its program index and output. -/
theorem evalStage_eq_some_of_evaln (h : evaln σ k c n = some d) (hks : k ≤ s)
    (hc : encode c < s) (hd : d.output < s) : evalStage σ s c n = some d :=
  evalStage_eq_some_iff.2 ⟨hc, evaln_mono hks h, hd⟩

/-- An explicit raw-fuel to stage comparison, preserving both output and use. -/
theorem evalStage_max_eq_some (h : evaln σ k c n = some d) :
    evalStage σ (max k (max (encode c) d.output + 1)) c n = some d :=
  evalStage_eq_some_of_evaln h (by omega) (by omega) (by omega)

/-- Successful stage computations persist, with unchanged output and use, for a fixed oracle. -/
theorem evalStage_mono (hst : s ≤ t) (h : evalStage σ s c n = some d) :
    evalStage σ t c n = some d := by
  obtain ⟨hc, h, hd⟩ := evalStage_eq_some_iff.1 h
  exact evalStage_eq_some_of_evaln h hst (hc.trans_le hst) (hd.trans_le hst)

/-- Failure at a later stage implies failure at every earlier stage for a fixed oracle. -/
theorem evalStage_eq_none_of_le (hts : t ≤ s) (h : evalStage σ s c n = none) :
    evalStage σ t c n = none := by
  cases ht : evalStage σ t c n with
  | none => rfl
  | some a => have := evalStage_mono hts ht; simp [h] at this

/-- Two successful stage computations against the same oracle have the same output and use. -/
theorem evalStage_unique {d' : Halt} (h : evalStage σ s c n = some d)
    (h' : evalStage σ t c n = some d') : d = d' :=
  evaln_unique (evalStage_eq_some_iff.1 h).2.1 (evalStage_eq_some_iff.1 h').2.1

/-- Stage-to-stage use principle: agreement below the recorded use and an increased stage bound
preserve both output and use. No persistence is asserted for arbitrary moving oracles. -/
theorem evalStage_eq_some_of_eqOn (h : evalStage σ s c n = some d)
    (hστ : Set.EqOn σ τ (Set.Iio d.use)) (hst : s ≤ t) :
    evalStage τ t c n = some d := by
  obtain ⟨hc, h, hd⟩ := evalStage_eq_some_iff.1 h
  exact evalStage_eq_some_of_evaln (evaln_eq_some_of_eqOn h hστ) hst
    (hc.trans_le hst) (hd.trans_le hst)

/-- Agreement of oracle answers below `s` preserves stage evaluation at stage `s`, including
failure as well as output and use. -/
theorem evalStage_eq_of_eqOn (hστ : Set.EqOn σ τ (Set.Iio s)) :
    evalStage σ s c n = evalStage τ s c n := by
  apply Option.ext
  intro d
  constructor <;> intro hd
  · exact evalStage_eq_some_of_eqOn hd
      (hστ.mono fun _ hz => hz.trans_le (evalStage_use_le hd)) le_rfl
  · exact evalStage_eq_some_of_eqOn hd
      (hστ.symm.mono fun _ hz => hz.trans_le (evalStage_use_le hd)) le_rfl

/-- Stage evaluation at stage `s` against a total oracle depends only on its first `s` answers. -/
theorem evalStage_range_map (O : ℕ → ℕ) (s : ℕ) (c : Code) (n : ℕ) :
    evalStage (fun z => ((List.range s).map O)[z]?) s c n =
      evalStage (fun z => some (O z)) s c n := by
  simp only [evalStage_def, evaln_range_map]

/-- Every successful raw run is eventually retained at all normalized stages. The output and
recorded use are those of the original run, not merely some run with the same output. -/
theorem exists_forall_evalStage_eq_some (h : evaln σ k c n = some d) :
    ∃ s₀, ∀ s ≥ s₀, evalStage σ s c n = some d :=
  ⟨_, fun _ hs => evalStage_mono hs (evalStage_max_eq_some h)⟩

/-- A successful normalized computation is sound for every partial oracle containing the supplied
answers below its use. -/
theorem evalStage_sound {O : ℕ →. ℕ} (h : evalStage σ s c n = some d)
    (hσ : ∀ z < d.use, ∀ y, σ z = some y → y ∈ O z) : d.output ∈ eval O c n :=
  evaln_sound (evalStage_eq_some_iff.1 h).2.1 hσ

/-- Completeness at normalized stages: if all values of an oracle are supplied, every output
appears at all sufficiently large stages, with one fixed recorded use. -/
theorem exists_eventually_evalStage_eq_some_of_mem_eval {O : ℕ →. ℕ}
    (hσ : ∀ z y, y ∈ O z → σ z = some y) {y : ℕ} (h : y ∈ eval O c n) :
    ∃ d, d.output = y ∧ ∃ s₀, ∀ s ≥ s₀, evalStage σ s c n = some d := by
  obtain ⟨k, d, hd, hy⟩ := exists_evaln_eq_some_of_mem_eval hσ h
  exact ⟨d, hy, exists_forall_evalStage_eq_some hd⟩

/-- Normalized stages present exactly the partial evaluation when the supplied answers are exactly
the values of the oracle. -/
theorem mem_eval_iff_exists_evalStage {O : ℕ →. ℕ}
    (hσ : ∀ z y, σ z = some y ↔ y ∈ O z) {y : ℕ} :
    y ∈ eval O c n ↔ ∃ s d, evalStage σ s c n = some d ∧ d.output = y := by
  constructor
  · intro h
    obtain ⟨d, hy, s, hs⟩ := exists_eventually_evalStage_eq_some_of_mem_eval
      (fun z y => (hσ z y).2) h
    exact ⟨s, d, hs s le_rfl, hy⟩
  · rintro ⟨s, d, hd, rfl⟩
    exact evalStage_sound hd fun z _ y hy => (hσ z y).1 hy

section

open Filter

variable {ι : Type*} {I : Finset ι} {c : ι → Code} {x k y : ι → ℕ} {d : ι → Halt}

/-- A finite family of normalized stage computations persists with the same outputs and
uses when the stage bounds increase and the answers agree below the largest use. -/
theorem forall_evalStage_eq_some_of_eqOn_sup_use
    (hrun : ∀ i ∈ I, evalStage σ (k i) (c i) (x i) = some (d i))
    (hστ : Set.EqOn σ τ (Set.Iio (I.sup fun i => (d i).use))) :
    ∀ i ∈ I, ∀ t ≥ k i, evalStage τ t (c i) (x i) = some (d i) := by
  have hraw := forall_evaln_eq_some_of_eqOn_sup_use
    (fun i hi => (evalStage_eq_some_iff.1 (hrun i hi)).2.1) hστ
  intro i hi t ht
  obtain ⟨hc, _, hd⟩ := evalStage_eq_some_iff.1 (hrun i hi)
  exact evalStage_eq_some_iff.2 ⟨hc.trans_le ht, hraw i hi t ht, hd.trans_le ht⟩

/-- If each output is witnessed by a successful raw run against the starting table, there is
a common stage from which all runs persist. Every replacement table agreeing below the largest
recorded use preserves all the outputs and uses. -/
theorem exists_forall_evalStage_eq_some_of_forall_exists_evaln
    (h : ∀ i ∈ I, ∃ k u, evaln σ k (c i) (x i) = some ⟨y i, u⟩) :
    ∃ (u : ι → ℕ) (s : ℕ), ∀ τ, Set.EqOn σ τ (Set.Iio (I.sup u)) →
      ∀ t ≥ s, ∀ i ∈ I, evalStage τ t (c i) (x i) = some ⟨y i, u i⟩ := by
  have hevent (i) (hi : i ∈ I) :
      ∃ u, ∀ᶠ s in atTop, evalStage σ s (c i) (x i) = some ⟨y i, u⟩ := by
    obtain ⟨k, u, hr⟩ := h i hi
    exact ⟨u, eventually_atTop.2 (exists_forall_evalStage_eq_some hr)⟩
  choose! u hu using hevent
  obtain ⟨s, hs⟩ := ((eventually_all_finset I).2 hu).exists
  exact ⟨u, s, fun _ hστ t ht i hi =>
    forall_evalStage_eq_some_of_eqOn_sup_use (d := fun j => ⟨y j, u j⟩) hs hστ i hi t ht⟩

/-- If the starting table supplies every defined value of the partial oracle, finitely many
partial evaluation outputs persist from one common stage onward. Replacement tables must agree
with the starting table below the largest recorded use. -/
theorem exists_forall_evalStage_eq_some_of_forall_mem_eval {O : ℕ →. ℕ}
    (hσ : ∀ z v, v ∈ O z → σ z = some v) (h : ∀ i ∈ I, y i ∈ eval O (c i) (x i)) :
    ∃ (u : ι → ℕ) (s : ℕ), ∀ τ, Set.EqOn σ τ (Set.Iio (I.sup u)) →
      ∀ t ≥ s, ∀ i ∈ I, evalStage τ t (c i) (x i) = some ⟨y i, u i⟩ := by
  apply exists_forall_evalStage_eq_some_of_forall_exists_evaln
  intro i hi
  obtain ⟨k, ⟨v, u⟩, hr, rfl⟩ := exists_evaln_eq_some_of_mem_eval hσ (h i hi)
  exact ⟨k, u, hr⟩

end

section Primrec

open Primrec

variable {α : Type*} [Primcodable α]

/-- Filtering a bounded run by the stage bounds is primitive recursive. -/
theorem primrec_normalizeStage :
    Primrec fun p : (ℕ × Code) × Option Halt => normalizeStage p.1.1 p.1.2 p.2 :=
  Primrec.ite (nat_lt.comp (Primrec.encode.comp (snd.comp fst)) (fst.comp fst))
    (option_bind snd <| Primrec₂.mk <|
      Primrec.ite (nat_lt.comp (Halt.primrec_output.comp snd) (fst.comp (fst.comp fst)))
        (option_some.comp snd) (const none)) (const none)

/-- Stage evaluation is primitive recursive uniformly in any primitive-recursive family of finite
oracle answers. The normalization tests require no unbounded search. -/
theorem primrec_evalStage {σ : α → ℕ → Option ℕ} (hσ : Primrec₂ σ) :
    Primrec fun p : α × ℕ × Code × ℕ => evalStage (σ p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  simpa only [evalStage] using primrec_normalizeStage.comp
    (((fst.comp snd).pair (fst.comp (snd.comp snd))).pair (primrec_evaln hσ))

/-- Halting of bounded oracle simulation is primitive recursive in any primitive-recursive family
of oracle answers, the program, the stage, and the input. -/
theorem primrec₂_evalStage_isSome {σ : α → ℕ → Option ℕ} (hσ : Primrec₂ σ) :
    Primrec₂ fun (p : α × Code × ℕ) x => (evalStage (σ p.1) p.2.2 p.2.1 x).isSome :=
  option_isSome.comp <| (primrec_evalStage hσ).comp <|
    (fst.comp fst).pair <| (snd.comp (snd.comp fst)).pair <|
      (fst.comp (snd.comp fst)).pair snd

/-- Normalized evaluation on finite strings is primitive recursive. Missing answers are not
replaced by zero. -/
theorem primrec_evalStage_list :
    Primrec fun p : List ℕ × ℕ × Code × ℕ =>
      evalStage (fun z => p.1[z]?) p.2.1 p.2.2.1 p.2.2.2 :=
  primrec_evalStage list_getElem?

/-- Normalized evaluation on binary-coded finite sets, answering zero outside the set, is
primitive recursive in the code, the stage, the program and the input. -/
theorem primrec_evalStage_equivBitIndices :
    Primrec fun p : ℕ × ℕ × Code × ℕ =>
      evalStage (fun z => some (if z ∈ Finset.equivBitIndices p.1 then 1 else 0))
        p.2.1 p.2.2.1 p.2.2.2 :=
  primrec_evalStage <| (option_some.comp
    (Primrec.ite mem_equivBitIndices (const 1) (const 0))).to₂

end Primrec

end TauCeti.Oracle.Single.Code
