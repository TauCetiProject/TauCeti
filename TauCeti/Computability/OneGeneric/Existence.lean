/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Computability.Jump.Basic
public import TauCeti.Computability.OneGeneric.Basic
import TauCeti.Computability.Jump.Decide
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn

/-!
# Constructing `1`-generic sets

A `1`-generic set is built by finite extensions. At stage `s` the current string is extended to a
string in the `s`-th c.e. set of strings, if it has an extension there, and is kept otherwise. The
jump of the empty set decides which case holds, so an oracle computing `(∅ : Set ℕ).jump` computes
the construction.

Other finite-extension requirements can be interleaved with this one. If `ext n` is a further step,
sending each string to an extension of it, and `ext` is computable from the same oracle, then the
construction can be arranged to apply `ext n` at stage `n`. In this form
(`Set.exists_isOneGeneric_turingReducible_of_prefix`) the theorem produces `1`-generic sets that
also satisfy the requirements met by the steps `ext n`, such as avoiding a cone of degrees.

If instead stage `s` appends the bit `s ∈ D` for a fixed set `D`, then the construction codes `D`
into the `1`-generic set `G`. From `G` and `∅′` one can run it again, reading each appended bit from
`G`, and so recover `D`.

## Main results

* `Set.exists_isOneGeneric_turingReducible_of_prefix`: an oracle `g` computing `∅′`, and
  computing a sequence of extension steps `ext n`, computes a `1`-generic set `G`
  such that, for each `n`, `G` extends `ext n σ` for some string `σ`.
* `Set.exists_isOneGeneric_turingReducible_jump_empty`: there is a `1`-generic set Turing reducible
  to `∅′`.
* `Set.exists_isOneGeneric_turingJoin_jump_empty_turingEquivalent`: if `D` computes `∅′`, then there
  is a `1`-generic set `G` such that `G ⊕ ∅′` is Turing equivalent to `D`.

## References

* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft, 2015, Theorem 5.3.1 and
  Proposition 6.2.13.
-/

public section

open Encodable Denumerable
open Nat.Partrec (Code)

namespace Set

/-- **One step of the construction.** There are extension steps `meet s` for `s : ℕ`, computable
from the jump of the empty set, that together deal with all c.e. sets `W` of strings: for some `s`,
the step `meet s` sends each string to an element of `W`, unless the string has no extension in
`W`. -/
private theorem exists_computableIn_jump_meet :
    ∃ meet : ℕ → List Bool → List Bool, ComputableIn₂ {(∅ : Set ℕ).jump.oracle} meet ∧
      (∀ s σ, σ <+: meet s σ) ∧ ∀ W : Set (List Bool), REPred (· ∈ W) →
        ∃ s, ∀ σ, meet s σ ∈ W ∨ ∀ τ ∈ W, ¬σ <+: τ := by
  classical
  -- a partial computable search that extends `σ` to a string in the domain of the program `c`
  have hr : REPred fun p : (Code × List Bool) × List Bool =>
      p.1.2 <+: p.2 ∧ (p.1.1.eval (encode p.2)).Dom :=
    REPred.and
      (List.primrecRel_isPrefix.comp (Primrec.snd.comp Primrec.fst)
        Primrec.snd).computablePred.to_re
      (Code.eval_part.comp (Computable.fst.comp Computable.fst)
        (Computable.encode.comp Computable.snd)).dom_re
  obtain ⟨f, hf, hdom, hmem⟩ := hr.exists_partrec_choice
  refine ⟨fun s σ => (f (ofNat Code s, σ)).toOption.getD σ, ?_, fun s σ => ?_, fun W hW => ?_⟩
  · exact Primrec.option_getD.computableIn.comp <|
      ((hf.computableIn_jump_toOption ∅).comp
        (((Primrec.ofNat Code).comp Primrec.fst).pair Primrec.snd).computableIn).pair
          ComputableIn.snd
  · by_cases h : (f (ofNat Code s, σ)).Dom
    · obtain ⟨τ, hτ⟩ := Part.dom_iff_mem.1 h
      simpa [Part.toOption_eq_some_iff.2 hτ] using (hmem _ τ hτ).1
    · simp [Part.toOption_eq_none_iff.2 h]
  · -- `W` is the domain of a program `c`, and is dealt with by the step numbered by `c`
    obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.map hW (Computable.const 0).to₂)
    have hWc : ∀ τ, τ ∈ W ↔ (c.eval (encode τ)).Dom := fun τ => by simp [hc, Part.assert]
    refine ⟨encode c, fun σ => ?_⟩
    by_cases h : (f (c, σ)).Dom
    · obtain ⟨τ, hτ⟩ := Part.dom_iff_mem.1 h
      exact Or.inl (by simpa [Part.toOption_eq_some_iff.2 hτ] using (hWc τ).2 (hmem _ τ hτ).2)
    · exact Or.inr fun τ hτ hpre => h ((hdom _).2 ⟨τ, hpre, (hWc τ).1 hτ⟩)

/-- Appending to a string the answer to a membership question is computable from any oracle that
computes the set. -/
private theorem computableIn_concat_decide_mem {A : Set ℕ} [DecidablePred (· ∈ A)] {g : ℕ →. ℕ}
    (hA : TuringReducible A.oracle g) {f : ℕ × List Bool → ℕ} {u : ℕ × List Bool → List Bool}
    (hf : ComputableIn {g} f) (hu : ComputableIn {g} u) :
    ComputableIn₂ {g} fun (_ : ℕ) q => u q ++ [decide (f q ∈ A)] := by
  have hbit : ComputableIn {g} fun z => decide (z ∈ A) :=
    ((Primrec.beq.comp Primrec.id (Primrec.const 1)).computableIn.comp <|
      (A.turingReducible_iff_computableIn_indicator g).1 hA).of_eq fun z => by
        by_cases hz : z ∈ A <;> simp [hz]
  exact Primrec.list_concat.computableIn.comp ((hu.pair (hbit.comp hf)).comp ComputableIn.snd)

/-- **The construction meets every c.e. set of strings.** Let the steps `meet s` deal with all c.e.
sets of strings, as in `exists_computableIn_jump_meet`. If stage `s + 1` of a sequence of strings
extends `meet s` of stage `s`, then the limit of the sequence is `1`-generic. -/
private theorem isOneGeneric_bitLimit {meet : ℕ → List Bool → List Bool}
    (hmeet : ∀ s σ, σ <+: meet s σ)
    (hW : ∀ W : Set (List Bool), REPred (· ∈ W) → ∃ s, ∀ σ, meet s σ ∈ W ∨ ∀ τ ∈ W, ¬σ <+: τ)
    {stage : ℕ → List Bool} (hstage : ∀ s, meet s (stage s) <+: stage (s + 1)) :
    (TauCeti.bitLimit stage).IsOneGeneric := by
  have hlimit : ∀ s, (TauCeti.bitLimit stage).ExtendsBits (stage s) :=
    TauCeti.extendsBits_bitLimit fun s => (hmeet s _).trans (hstage s)
  refine isOneGeneric_def.2 fun W hWre => ?_
  obtain ⟨s, hs⟩ := hW W hWre
  rcases hs (stage s) with h | h
  · exact ⟨_, (hlimit (s + 1)).of_prefix (hstage s), Or.inl h⟩
  · exact ⟨_, hlimit s, Or.inr h⟩

/-- **Finite-extension construction of a `1`-generic set.** Let `g` be an oracle computing the jump
of the empty set, and let `ext n`, for `n : ℕ`, be steps computable from `g`, each sending every
string to an extension of it. Then `g` computes a `1`-generic set `G` such that every step `ext n`
has been applied to a string `σ` along `G`: the set `G` extends `ext n σ`. -/
theorem exists_isOneGeneric_turingReducible_of_prefix {g : ℕ →. ℕ}
    (hg : TuringReducible (∅ : Set ℕ).jump.oracle g) {ext : ℕ → List Bool → List Bool}
    (hext : ∀ n σ, σ <+: ext n σ) (hcomp : ComputableIn₂ {g} ext) :
    ∃ G : Set ℕ, G.IsOneGeneric ∧ TuringReducible G.oracle g ∧
      ∀ n, ∃ σ, G.ExtendsBits (ext n σ) := by
  obtain ⟨meet, hmeetc, hmeet, hW⟩ := exists_computableIn_jump_meet
  -- stage `s` moves into the `s`-th c.e. set if possible, applies `ext s`, and adds one bit
  let stage (s : ℕ) : List Bool :=
    Nat.rec (motive := fun _ => List Bool) [] (fun s σ => ext s (meet s σ) ++ [false]) s
  have hext_stage : ∀ s, ext s (meet s (stage s)) <+: stage (s + 1) := fun s =>
    List.prefix_append _ _
  have hpref : ∀ s, stage s <+: stage (s + 1) := fun s =>
    ((hmeet s _).trans (hext s _)).trans (hext_stage s)
  have hlen : ∀ s, (stage s).length < (stage (s + 1)).length := fun s =>
    (((hmeet s _).trans (hext s _)).length_le).trans_lt (by simp [stage])
  have hcovers : ∀ x, ∃ s, x < (stage s).length := fun x =>
    ⟨x + 1, (Nat.lt_succ_self x).trans_le ((strictMono_nat_of_lt_succ hlen).id_le (x + 1))⟩
  have hlimit : ∀ s, (TauCeti.bitLimit stage).ExtendsBits (stage s) :=
    TauCeti.extendsBits_bitLimit hpref
  refine ⟨TauCeti.bitLimit stage,
    isOneGeneric_bitLimit hmeet hW fun s => (hext s _).trans (hext_stage s), ?_,
    fun n => ⟨_, (hlimit (n + 1)).of_prefix (hext_stage n)⟩⟩
  refine TauCeti.turingReducible_bitLimit_of_computableIn hpref hcovers ?_
  have hmeetg : ComputableIn₂ {g} meet :=
    RecursiveIn.subst hmeetc fun _ h => (mem_singleton_iff.1 h) ▸ hg
  have hstep : ComputableIn₂ {g} fun (_ : ℕ) (q : ℕ × List Bool) =>
      ext q.1 (meet q.1 q.2) ++ [false] :=
    (Primrec.list_concat.comp Primrec.id (Primrec.const false)).computableIn.comp <|
      hcomp.comp ((ComputableIn.fst.pair hmeetg).comp ComputableIn.snd)
  exact ComputableIn.nat_rec ComputableIn.id (ComputableIn.const []) hstep

/-- **There is a `1`-generic set computable from the jump of the empty set.** -/
theorem exists_isOneGeneric_turingReducible_jump_empty :
    ∃ G : Set ℕ, G.IsOneGeneric ∧ TuringReducible G.oracle (∅ : Set ℕ).jump.oracle := by
  obtain ⟨G, hG, hGj, -⟩ := exists_isOneGeneric_turingReducible_of_prefix (.refl _)
    (ext := fun _ σ => σ) (fun _ _ => List.prefix_rfl) ComputableIn.snd
  exact ⟨G, hG, hGj⟩

/-- **Coding a set into a `1`-generic set.** If `D` computes the jump of the empty set, then there
is a `1`-generic set `G` whose join with the jump of the empty set is Turing equivalent to `D`. -/
theorem exists_isOneGeneric_turingJoin_jump_empty_turingEquivalent {D : Set ℕ}
    (hD : TuringReducible (∅ : Set ℕ).jump.oracle D.oracle) :
    ∃ G : Set ℕ, G.IsOneGeneric ∧
      TuringEquivalent (G.turingJoin (∅ : Set ℕ).jump).oracle D.oracle := by
  classical
  obtain ⟨meet, hmeetc, hmeet, hW⟩ := exists_computableIn_jump_meet
  -- stage `s` moves into the `s`-th c.e. set if possible, and then adds the bit `s ∈ D`
  let stage (s : ℕ) : List Bool :=
    Nat.rec (motive := fun _ => List Bool) [] (fun s σ => meet s σ ++ [decide (s ∈ D)]) s
  have hstage : ∀ s, meet s (stage s) <+: stage (s + 1) := fun s => List.prefix_append _ _
  have hpref : ∀ s, stage s <+: stage (s + 1) := fun s => (hmeet s _).trans (hstage s)
  have hlen : ∀ s, (stage s).length < (stage (s + 1)).length := fun s =>
    (hmeet s _).length_le.trans_lt (by simp [stage])
  have hcovers : ∀ x, ∃ s, x < (stage s).length := fun x =>
    ⟨x + 1, (Nat.lt_succ_self x).trans_le ((strictMono_nat_of_lt_succ hlen).id_le (x + 1))⟩
  set G := TauCeti.bitLimit stage
  -- the bit added at stage `s` can be read off from `G`, given the string it was added to
  have hcode : ∀ s, (meet s (stage s)).length ∈ G ↔ s ∈ D := fun s => by
    rw [(extendsBits_concat.1 (TauCeti.extendsBits_bitLimit hpref (s + 1))).2, decide_eq_true_iff]
  refine ⟨G, isOneGeneric_bitLimit hmeet hW hstage,
    oracle_turingJoin_turingReducible_iff.2 ⟨?_, hD⟩, ?_⟩
  · refine TauCeti.turingReducible_bitLimit_of_computableIn hpref hcovers ?_
    have hmeetD : ComputableIn₂ {D.oracle} meet :=
      RecursiveIn.subst hmeetc fun _ h => (mem_singleton_iff.1 h) ▸ hD
    exact ComputableIn.nat_rec ComputableIn.id (ComputableIn.const [])
      (computableIn_concat_decide_mem (.refl _) ComputableIn.fst hmeetD)
  · -- the join runs the construction again, reading each added bit from `G` instead of `D`
    set O := (G.turingJoin (∅ : Set ℕ).jump).oracle
    have hmeetO : ComputableIn₂ {O} meet := RecursiveIn.subst hmeetc fun _ h =>
      (mem_singleton_iff.1 h) ▸ oracle_turingReducible_turingJoin_right _ _
    have hstageO : ComputableIn {O} stage := by
      refine (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const [])
        (computableIn_concat_decide_mem (oracle_turingReducible_turingJoin_left _ _)
          (Primrec.list_length.computableIn.comp hmeetO) hmeetO)).of_eq fun s =>
        congrArg Part.some ?_
      induction s with
      | zero => rfl
      | succ s ih =>
        simp only [id_eq] at ih ⊢
        simp only [ih, hcode]
        rfl
    refine (D.turingReducible_iff_computableIn_indicator O).2 <|
      (((G.turingReducible_iff_computableIn_indicator O).1
        (oracle_turingReducible_turingJoin_left _ _)).comp <| Primrec.list_length.computableIn.comp
          (hmeetO.comp (ComputableIn.id.pair hstageO))).of_eq fun s => ?_
    simp only [indicator_apply, id_eq, hcode, Pi.one_apply]

end Set
