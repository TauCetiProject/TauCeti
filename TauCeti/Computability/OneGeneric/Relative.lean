/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Basic
public import TauCeti.Computability.OneGeneric.Basic
import TauCeti.Computability.Enumeration.Relative.Code
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Jump.Decide
import TauCeti.Computability.Partrec.FiniteSet
import TauCeti.Computability.Primrec.List

/-!
# Relative `1`-generic sets

A set `G` is **`1`-generic relative to an oracle `Z`** (`Set.IsOneGenericRelative G Z`) when, for
every `Σ⁰₁(Z)` set `W` of finite binary strings, some initial segment of `G` lies in `W` or has no
extension in `W`. When `Z = ∅`, this specializes to ordinary `1`-genericity
(`Set.isOneGenericRelative_empty_iff`).

This file generalizes the finite-extension construction of
`TauCeti.Computability.OneGeneric.Existence` (whose public theorems
`Set.exists_isOneGeneric_turingReducible_of_prefix`,
`Set.exists_isOneGeneric_turingReducible_jump_empty`, and
`Set.exists_isOneGeneric_turingJoin_jump_empty_turingEquivalent` now specialize this module at
`Z = ∅`) from c.e. sets of strings to `Σ⁰₁(Z)` sets of strings. At stage `s`, the current string is
extended to a string in the domain of the `s`-th `Z`-oracle program (found via
`TauCeti.Oracle.Single.Code.domStage`) if one exists, and is kept otherwise. The jump `Z′` decides
which case holds, so any oracle computing `Z′` computes the construction.

A set `G` that is `1`-generic relative to `Z` is not computable from `Z`
(`Set.IsOneGenericRelative.not_turingReducible`), and every `Σ⁰₁(Z)` set computable from `G ⊕ Z` is
already computable from `Z` (`Set.IsOneGenericRelative.turingReducible_of_isSigma_one`). Taking `G`
computable from `Z′` produces a `Σ⁰₁(Z)`-avoiding set `G ⊕ Z` strictly between `Z` and `Z′`
(relativized Shore Exercise 5.3.4).

## Main definitions

* `Set.IsOneGenericRelative`: the sets `1`-generic relative to an oracle `Z`.

## Main results

* `Set.isOneGenericRelative_def`, `Set.isOneGenericRelative_empty_iff`: unfolding and
  specialization to `Set.IsOneGeneric` at `Z = ∅`.
* `Set.IsOneGenericRelative.antimono_oracle`, `Set.IsOneGenericRelative.isOneGeneric`:
  oracle-weakening along Turing reducibility and implication to ordinary `1`-genericity.
* `Set.exists_isOneGenericRelative_turingReducible_of_prefix`: an oracle `g` computing `Z′` and a
  sequence of extension steps `ext n` computes a `Z`-relative `1`-generic set `G` extending
  `ext n σ` for each `n` and some `σ`.
* `Set.exists_isOneGenericRelative_turingReducible_jump`: there is a set `1`-generic relative to
  `Z` and Turing reducible to `Z′`.
* `Set.exists_isOneGenericRelative_turingJoin_jump_turingEquivalent`: if `D` computes `Z′`, then
  there is a set `G` that is `1`-generic relative to `Z` with `G ⊕ Z′ ≡ᵀ D`.
* `Set.IsOneGenericRelative.not_turingReducible`: no `Z`-relative `1`-generic set is computable
  from `Z`.
* `Set.IsOneGenericRelative.turingReducible_of_isSigma_one`: every `Σ⁰₁(Z)` set computable from
  `G ⊕ Z` is computable from `Z`.
* `Set.exists_turingReducible_jump_forall_isSigma_one_turingReducible`: existence of a
  `Σ⁰₁(Z)`-avoiding set strictly between `Z` and `Z′`.

## References

* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft, 2015, Theorem 5.3.1,
  Exercise 5.3.4, and Proposition 6.2.13.
* C. G. Jockusch, *Degrees of generic sets*, in: Recursion Theory: its Generalisations and
  Applications, London Math. Soc. Lecture Note Ser. 45, Cambridge University Press, 1980, 110–139.
-/

public section

open Encodable Denumerable TauCeti.ArithmeticalHierarchy TauCeti.Oracle.Single

namespace Set

/-- A set `G` is **`1`-generic relative to `Z`** when, for every `Σ⁰₁(Z)` set `W` of binary
strings, some initial segment of `G` lies in `W` or has no extension in `W`. -/
def IsOneGenericRelative (G Z : Set ℕ) : Prop :=
  ∀ ⦃W : Set (List Bool)⦄, IsSigma Z 1 (· ∈ W) →
    ∃ σ, G.ExtendsBits σ ∧ (σ ∈ W ∨ ∀ τ ∈ W, ¬σ <+: τ)

/-- Unfolding `Set.IsOneGenericRelative`. -/
theorem isOneGenericRelative_def {G Z : Set ℕ} :
    G.IsOneGenericRelative Z ↔ ∀ ⦃W : Set (List Bool)⦄, IsSigma Z 1 (· ∈ W) →
      ∃ σ, G.ExtendsBits σ ∧ (σ ∈ W ∨ ∀ τ ∈ W, ¬σ <+: τ) :=
  Iff.rfl

/-- Relative `1`-genericity over `∅` is ordinary `1`-genericity. -/
@[simp]
theorem isOneGenericRelative_empty_iff {G : Set ℕ} :
    G.IsOneGenericRelative ∅ ↔ G.IsOneGeneric := by
  rw [isOneGenericRelative_def, isOneGeneric_def]
  exact forall_congr' fun W => imp_congr_left (isSigma_one_empty_iff_rePred (p := (· ∈ W)))

/-- Relative `1`-genericity is antitone in the oracle under Turing reducibility: if `A ≤ᵀ B`
and `G` is `1`-generic relative to `B`, then `G` is `1`-generic relative to `A`. -/
theorem IsOneGenericRelative.antimono_oracle {G A B : Set ℕ}
    (hG : G.IsOneGenericRelative B) (hAB : TuringReducible A.oracle B.oracle) :
    G.IsOneGenericRelative A :=
  fun _ hW => hG (hW.mono_oracle hAB)

/-- Every set `1`-generic relative to any oracle `Z` is `1`-generic. -/
theorem IsOneGenericRelative.isOneGeneric {G Z : Set ℕ} (hG : G.IsOneGenericRelative Z) :
    G.IsOneGeneric :=
  isOneGenericRelative_empty_iff.1 (hG.antimono_oracle (Set.empty_turingReducible Z.oracle))

/-! ### Finite-extension construction -/

/-- Candidate test for extending `σ` into the domain of `c` relative to `Z`, decoding a pair of
candidate string and stage bound from `n`. -/
private noncomputable def domExtTest (Z : Set ℕ) (q : Code × List Bool) (n : ℕ) :
    Option (List Bool) :=
  (decode (α := List Bool) n.unpair.1).bind fun τ =>
    if decide (q.2 <+: τ) && decide (encode τ ∈ q.1.domStage (Code.setAnswers Z) n.unpair.2) then
      some τ
    else none

private theorem domExtTest_eq_some_iff {Z : Set ℕ} {q : Code × List Bool} {n : ℕ}
    {τ : List Bool} :
    domExtTest Z q n = some τ ↔
      decode (α := List Bool) n.unpair.1 = some τ ∧
        q.2 <+: τ ∧ encode τ ∈ q.1.domStage (Code.setAnswers Z) n.unpair.2 := by
  simp only [domExtTest, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨τ', hdec, hcond⟩
    split_ifs at hcond with hc
    · obtain ⟨rfl⟩ := Option.some.inj hcond
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
      exact ⟨hdec, hc.1, hc.2⟩
  · rintro ⟨hdec, hpre, hmem⟩
    exact ⟨τ, hdec, by simp [hpre, hmem]⟩

private theorem computableIn₂_domExtTest (Z : Set ℕ) :
    ComputableIn₂ {Z.oracle} (domExtTest Z) := by
  have hmemStage : ComputableIn {Z.oracle} fun q : (Code × ℕ) × ℕ =>
      decide (q.2 ∈ q.1.1.domStage (Code.setAnswers Z) q.1.2) :=
    TauCeti.computableIn_mem_of_computableIn_equivBitIndices
      (ι := Code × ℕ) (A := fun p => p.1.domStage (Code.setAnswers Z) p.2)
      (Code.computableIn_domStage_setAnswers Z)
  have hdec : ComputableIn {Z.oracle} fun p : (Code × List Bool) × ℕ =>
      decode (α := List Bool) p.2.unpair.1 :=
    (Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).computableIn
  have hmemArgs : Primrec fun r : ((Code × List Bool) × ℕ) × List Bool =>
      ((r.1.1.1, r.1.2.unpair.2), encode r.2) :=
    ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))).pair
      (Primrec.encode.comp Primrec.snd)
  have hmem : ComputableIn {Z.oracle} fun r : ((Code × List Bool) × ℕ) × List Bool =>
      decide (encode r.2 ∈ r.1.1.1.domStage (Code.setAnswers Z) r.1.2.unpair.2) :=
    RecursiveIn.of_eq (hmemStage.comp hmemArgs.computableIn)
      fun _ => congrArg Part.some (Bool.eq_iff_iff.2 Iff.rfl)
  have hpre : ComputableIn {Z.oracle} fun r : ((Code × List Bool) × ℕ) × List Bool =>
      decide (r.1.1.2 <+: r.2) :=
    (List.primrecRel_isPrefix.decide.comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).computableIn
  have hcond : ComputableIn₂ {Z.oracle} fun (p : (Code × List Bool) × ℕ) (τ : List Bool) =>
      if decide (p.1.2 <+: τ) && decide (encode τ ∈ p.1.1.domStage (Code.setAnswers Z) p.2.unpair.2)
      then some τ else none :=
    RecursiveIn.of_eq
      ((Primrec.cond
          (Primrec.and.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
        (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).computableIn.comp
        ((hpre.pair hmem).pair ComputableIn.snd))
      fun r => congrArg Part.some <| by
        dsimp only
        rw [Bool.cond_eq_ite]
  exact RecursiveIn.of_eq (hdec.option_bind hcond) fun _ => by simp only [domExtTest]

private theorem findDomExt_spec {Z : Set ℕ} {q : Code × List Bool} {τ : List Bool}
    (hτ : τ ∈ Nat.rfindOpt (domExtTest Z q)) :
    q.2 <+: τ ∧ (Code.eval Z.oracle q.1 (encode τ)).Dom := by
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hτ
  obtain ⟨-, hpre, hmem⟩ := domExtTest_eq_some_iff.1 hn
  exact ⟨hpre, Code.exists_mem_domStage_setAnswers_iff.1 ⟨n.unpair.2, hmem⟩⟩

private theorem findDomExt_dom_iff {Z : Set ℕ} {q : Code × List Bool} :
    (Nat.rfindOpt (domExtTest Z q)).Dom ↔
      ∃ τ, q.2 <+: τ ∧ (Code.eval Z.oracle q.1 (encode τ)).Dom := by
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, τ, hn⟩
    obtain ⟨-, hpre, hmem⟩ := domExtTest_eq_some_iff.1 hn
    exact ⟨τ, hpre, Code.exists_mem_domStage_setAnswers_iff.1 ⟨n.unpair.2, hmem⟩⟩
  · rintro ⟨τ, hpre, hdom⟩
    obtain ⟨s, hs⟩ := Code.exists_mem_domStage_setAnswers_iff.2 hdom
    refine ⟨Nat.pair (encode τ) s, τ, domExtTest_eq_some_iff.2 ?_⟩
    simp [encodek, hpre, hs]

/-- **One step of the relativized construction.** There are extension steps `meet s` for `s : ℕ`,
computable from `Z′`, that together deal with all `Σ⁰₁(Z)` sets `W` of strings: for some `s`, the
step `meet s` sends each string to an element of `W`, unless the string has no extension in `W`. -/
private theorem exists_computableIn_jump_meet (Z : Set ℕ) :
    ∃ meet : ℕ → List Bool → List Bool, ComputableIn₂ {Z.jump.oracle} meet ∧
      (∀ s σ, σ <+: meet s σ) ∧ ∀ W : Set (List Bool), IsSigma Z 1 (· ∈ W) →
        ∃ s, ∀ σ, meet s σ ∈ W ∨ ∀ τ ∈ W, ¬σ <+: τ := by
  classical
  let f (q : Code × List Bool) : Part (List Bool) := Nat.rfindOpt (domExtTest Z q)
  have hf : RecursiveIn {Z.oracle} f := RecursiveIn.rfindOpt (computableIn₂_domExtTest Z)
  refine ⟨fun s σ => (f (ofNat Code s, σ)).toOption.getD σ, ?_, fun s σ => ?_, fun W hW => ?_⟩
  · exact Primrec.option_getD.computableIn.comp <|
      (hf.computableIn_jump_toOption.comp
        (((Primrec.ofNat Code).comp Primrec.fst).pair Primrec.snd).computableIn).pair
          ComputableIn.snd
  · by_cases h : (f (ofNat Code s, σ)).Dom
    · obtain ⟨τ, hτ⟩ := Part.dom_iff_mem.1 h
      simpa [Part.toOption_eq_some_iff.2 hτ] using (findDomExt_spec hτ).1
    · simp [Part.toOption_eq_none_iff.2 h]
  · obtain ⟨c, hc⟩ := isSigma_one_iff_exists_code.1 hW
    refine ⟨encode c, fun σ => ?_⟩
    by_cases h : (f (c, σ)).Dom
    · obtain ⟨τ, hτ⟩ := Part.dom_iff_mem.1 h
      exact Or.inl (by
        simpa [Part.toOption_eq_some_iff.2 hτ] using (hc τ).2 (findDomExt_spec hτ).2)
    · exact Or.inr fun τ hτ hpre => h (findDomExt_dom_iff.2 ⟨τ, hpre, (hc τ).1 hτ⟩)

/-- Appending to a string the answer to a membership question is computable from any oracle that
computes the set. -/
private theorem computableIn_concat_decide_mem {A : Set ℕ} [DecidablePred (· ∈ A)] {g : ℕ →. ℕ}
    (hA : TuringReducible A.oracle g) {f : ℕ × List Bool → ℕ} {u : ℕ × List Bool → List Bool}
    (hf : ComputableIn {g} f) (hu : ComputableIn {g} u) :
    ComputableIn₂ {g} fun (_ : ℕ) q => u q ++ [decide (f q ∈ A)] :=
  Primrec.list_concat.computableIn.comp <|
    (hu.pair (((A.turingReducible_iff_computableIn_decide_mem g).1 hA).comp hf)).comp
      ComputableIn.snd

/-- **The construction meets or avoids every `Σ⁰₁(Z)` set of strings.** Assuming `meet` supplies
the extension property `hmeet` and decision property `hW`, if stage `s + 1` of a sequence of
strings extends `meet s` of stage `s`, then the limit of the sequence is `1`-generic relative to
`Z`. -/
private theorem isOneGenericRelative_bitLimit {Z : Set ℕ} {meet : ℕ → List Bool → List Bool}
    (hmeet : ∀ s σ, σ <+: meet s σ)
    (hW : ∀ W : Set (List Bool), IsSigma Z 1 (· ∈ W) →
      ∃ s, ∀ σ, meet s σ ∈ W ∨ ∀ τ ∈ W, ¬σ <+: τ)
    {stage : ℕ → List Bool} (hstage : ∀ s, meet s (stage s) <+: stage (s + 1)) :
    (TauCeti.bitLimit stage).IsOneGenericRelative Z := by
  have hlimit : ∀ s, (TauCeti.bitLimit stage).ExtendsBits (stage s) :=
    TauCeti.extendsBits_bitLimit fun s => (hmeet s _).trans (hstage s)
  refine isOneGenericRelative_def.2 fun W hWs => ?_
  obtain ⟨s, hs⟩ := hW W hWs
  rcases hs (stage s) with h | h
  · exact ⟨_, (hlimit (s + 1)).of_prefix (hstage s), Or.inl h⟩
  · exact ⟨_, hlimit s, Or.inr h⟩

/-- **Relativized finite-extension construction of a `1`-generic set.** Let `g` be an oracle
computing `Z′`, and let `ext n`, for `n : ℕ`, be steps computable from `g`, each sending every
string to an extension of it. Then `g` computes a set `G` that is `1`-generic relative to `Z` such
that every step `ext n` has been applied to a string `σ` along `G`. -/
theorem exists_isOneGenericRelative_turingReducible_of_prefix {Z : Set ℕ} {g : ℕ →. ℕ}
    (hg : TuringReducible Z.jump.oracle g) {ext : ℕ → List Bool → List Bool}
    (hext : ∀ n σ, σ <+: ext n σ) (hcomp : ComputableIn₂ {g} ext) :
    ∃ G : Set ℕ, G.IsOneGenericRelative Z ∧ TuringReducible G.oracle g ∧
      ∀ n, ∃ σ, G.ExtendsBits (ext n σ) := by
  obtain ⟨meet, hmeetc, hmeet, hW⟩ := exists_computableIn_jump_meet Z
  let stage (s : ℕ) : List Bool :=
    Nat.rec (motive := fun _ => List Bool) [] (fun s σ => ext s (meet s σ) ++ [false]) s
  have hext_stage : ∀ s, ext s (meet s (stage s)) <+: stage (s + 1) := fun s =>
    List.prefix_append _ _
  have hpref : ∀ s, stage s <+: stage (s + 1) := fun s =>
    ((hmeet s _).trans (hext s _)).trans (hext_stage s)
  have hcovers := TauCeti.exists_lt_length_of_lt_succ (σs := stage) fun s =>
    ((hmeet s _).trans (hext s _)).length_le.trans_lt (by simp [stage])
  have hlimit := TauCeti.extendsBits_bitLimit hpref
  refine ⟨TauCeti.bitLimit stage,
    isOneGenericRelative_bitLimit hmeet hW fun s => (hext s _).trans (hext_stage s), ?_,
    fun n => ⟨_, (hlimit (n + 1)).of_prefix (hext_stage n)⟩⟩
  refine TauCeti.turingReducible_bitLimit_of_computableIn hpref hcovers ?_
  have hmeetg : ComputableIn₂ {g} meet :=
    RecursiveIn.subst hmeetc fun _ h => (mem_singleton_iff.1 h) ▸ hg
  have hstep : ComputableIn₂ {g} fun (_ : ℕ) (q : ℕ × List Bool) =>
      ext q.1 (meet q.1 q.2) ++ [false] :=
    (Primrec.list_concat.comp Primrec.id (Primrec.const false)).computableIn.comp <|
      hcomp.comp ((ComputableIn.fst.pair hmeetg).comp ComputableIn.snd)
  exact ComputableIn.nat_rec ComputableIn.id (ComputableIn.const []) hstep

/-- **There is a set `1`-generic relative to `Z` and computable from `Z′`.** -/
theorem exists_isOneGenericRelative_turingReducible_jump (Z : Set ℕ) :
    ∃ G : Set ℕ, G.IsOneGenericRelative Z ∧ TuringReducible G.oracle Z.jump.oracle := by
  obtain ⟨G, hG, hGj, -⟩ := exists_isOneGenericRelative_turingReducible_of_prefix (.refl _)
    (ext := fun _ σ => σ) (fun _ _ => List.prefix_rfl) ComputableIn.snd
  exact ⟨G, hG, hGj⟩

/-- **Coding a set into a `Z`-relative `1`-generic set.** If `D` computes `Z′`, then there is a set
`G` that is `1`-generic relative to `Z` whose join with `Z′` is Turing equivalent to `D`. -/
theorem exists_isOneGenericRelative_turingJoin_jump_turingEquivalent {Z D : Set ℕ}
    (hD : TuringReducible Z.jump.oracle D.oracle) :
    ∃ G : Set ℕ, G.IsOneGenericRelative Z ∧
      TuringEquivalent (G.turingJoin Z.jump).oracle D.oracle := by
  classical
  obtain ⟨meet, hmeetc, hmeet, hW⟩ := exists_computableIn_jump_meet Z
  let stage (s : ℕ) : List Bool :=
    Nat.rec (motive := fun _ => List Bool) [] (fun s σ => meet s σ ++ [decide (s ∈ D)]) s
  have hstage_succ : ∀ s, stage (s + 1) = meet s (stage s) ++ [decide (s ∈ D)] := fun _ => rfl
  have hstage : ∀ s, meet s (stage s) <+: stage (s + 1) := fun s =>
    hstage_succ s ▸ List.prefix_append _ _
  have hpref : ∀ s, stage s <+: stage (s + 1) := fun s => (hmeet s _).trans (hstage s)
  have hcovers := TauCeti.exists_lt_length_of_lt_succ (σs := stage) fun s =>
    (hmeet s _).length_le.trans_lt (by simp [hstage_succ])
  set G := TauCeti.bitLimit stage
  have hcode : ∀ s, (meet s (stage s)).length ∈ G ↔ s ∈ D := fun s => by
    have h := TauCeti.extendsBits_bitLimit hpref (s + 1)
    rw [hstage_succ] at h
    rw [(extendsBits_concat.1 h).2, decide_eq_true_iff]
  refine ⟨G, isOneGenericRelative_bitLimit hmeet hW hstage,
    oracle_turingJoin_turingReducible_iff.2 ⟨?_, hD⟩, ?_⟩
  · refine TauCeti.turingReducible_bitLimit_of_computableIn hpref hcovers ?_
    have hmeetD : ComputableIn₂ {D.oracle} meet :=
      RecursiveIn.subst hmeetc fun _ h => (mem_singleton_iff.1 h) ▸ hD
    exact ComputableIn.nat_rec ComputableIn.id (ComputableIn.const [])
      (computableIn_concat_decide_mem (.refl _) ComputableIn.fst hmeetD)
  · set O := (G.turingJoin Z.jump).oracle
    have hmeetO : ComputableIn₂ {O} meet := RecursiveIn.subst hmeetc fun _ h =>
      (mem_singleton_iff.1 h) ▸ oracle_turingReducible_turingJoin_right _ _
    have hstageO : ComputableIn {O} stage := by
      refine (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const [])
        (computableIn_concat_decide_mem (oracle_turingReducible_turingJoin_left _ _)
          (Primrec.list_length.computableIn.comp hmeetO) hmeetO)).of_eq fun s =>
        congrArg Part.some ?_
      induction s with
      | zero => rfl
      | succ s ih => simp only [id_eq] at ih ⊢; simp only [ih, hcode, hstage_succ]
    refine (D.turingReducible_iff_computableIn_indicator O).2 <|
      (((G.turingReducible_iff_computableIn_indicator O).1
        (oracle_turingReducible_turingJoin_left _ _)).comp <| Primrec.list_length.computableIn.comp
          (hmeetO.comp (ComputableIn.id.pair hstageO))).of_eq fun s => by
      simp only [indicator_apply, id_eq, hcode, Pi.one_apply]

/-! ### Noncomputability and `Σ⁰₁(Z)` avoidance -/

private theorem isSigma_zero_agreesAt_joinBits_zero (Z : Set ℕ) (c : Code) :
    IsSigma Z 0 fun p : List Bool × ℕ × ℕ =>
      Code.AgreesAt (Code.bitAnswers (Z.joinBits p.1)) p.2.1 c (fun _ => 0) p.2.2 := by
  have hdec : PrimrecPred fun q : (List Bool × ℕ × Code) × ℕ =>
      Code.AgreesAt (Code.bitAnswers q.1.1) q.1.2.1 q.1.2.2 (fun _ => 0) q.2 :=
    Code.primrecPred_agreesAt Code.primrec₂_bitAnswers (Primrec.const 0).to₂
  have hargs : ComputableIn {Z.oracle} fun p : List Bool × ℕ × ℕ =>
      ((Z.joinBits p.1, p.2.1, c), p.2.2) :=
    ((Z.computableIn_joinBits.comp ComputableIn.fst).pair
      ((ComputableIn.fst.comp ComputableIn.snd).pair (ComputableIn.const c))).pair
      (ComputableIn.snd.comp ComputableIn.snd)
  exact isSigma_zero_iff.2 ⟨_, hdec.decide.computableIn.comp hargs, fun _ => decide_eq_true_iff⟩

private theorem isSigma_one_disagree_evaln (Z : Set ℕ) (c : Code) (W : Set ℕ)
    (hW : IsSigma Z 1 (· ∈ W)) :
    IsSigma Z 1 fun σ : List Bool => ∃ y k, y ∈ W ∧
      Code.AgreesAt (Code.bitAnswers (Z.joinBits σ)) k c (fun _ => 0) y := by
  have hag := (isSigma_zero_agreesAt_joinBits_zero Z c).of_le (Nat.zero_le 1)
  have hmemW : IsSigma Z 1 fun p : List Bool × ℕ × ℕ => p.2.1 ∈ W :=
    hW.preimage (ComputableIn.fst.comp ComputableIn.snd)
  have hbody := hmemW.and (hag.preimage
    (ComputableIn.fst.pair
      ((ComputableIn.snd.comp ComputableIn.snd).pair (ComputableIn.fst.comp ComputableIn.snd))))
  exact hbody.exists.of_eq fun _ => by simp

private theorem isSigma_one_zero_output_above (Z : Set ℕ) (c : Code) (τ : List Bool) :
    IsSigma Z 1 fun y : ℕ => ∃ σ k, τ <+: σ ∧
      Code.AgreesAt (Code.bitAnswers (Z.joinBits σ)) k c (fun _ => 0) y := by
  have hpre : IsSigma Z 0 fun p : ℕ × List Bool × ℕ => τ <+: p.2.1 :=
    (isSigma_zero_empty_iff_computablePred.2
      (List.primrecRel_isPrefix.comp (Primrec.const τ)
        (Primrec.fst.comp Primrec.snd)).computablePred).of_empty
  have hag := (isSigma_zero_agreesAt_joinBits_zero Z c).preimage
    ((ComputableIn.fst.comp ComputableIn.snd).pair
      ((ComputableIn.snd.comp ComputableIn.snd).pair ComputableIn.fst))
  exact ((hpre.and hag).of_le (Nat.zero_le 1)).exists.of_eq fun _ => by simp

/-- No set `1`-generic relative to `Z` is computable from `Z`. -/
theorem IsOneGenericRelative.not_turingReducible {G Z : Set ℕ}
    (hG : G.IsOneGenericRelative Z) : ¬TuringReducible G.oracle Z.oracle := by
  classical
  intro hle
  have hW : IsSigma Z 1 (· ∈ {σ : List Bool | ∃ x, σ[x]? = some (!decide (x ∈ G))}) := by
    have hGdec : ComputableIn {Z.oracle} fun p : List Bool × ℕ => !decide (p.2 ∈ G) :=
      Primrec.not.computableIn.comp
        (((G.turingReducible_iff_computableIn_decide_mem Z.oracle).1 hle).comp ComputableIn.snd)
    have hmat : IsSigma Z 0 fun p : List Bool × ℕ => p.1[p.2]? = some (!decide (p.2 ∈ G)) :=
      isSigma_zero_iff.2 ⟨_,
        Primrec.beq.computableIn.comp
          (Primrec.list_getElem?.computableIn.pair (Primrec.option_some.computableIn.comp hGdec)),
        fun _ => by simp⟩
    exact (hmat.of_le (Nat.zero_le 1)).exists_nat
  obtain ⟨σ, hσ, hmem | hno⟩ := hG hW
  · obtain ⟨x, hx⟩ := hmem
    have := hσ.mem_iff hx
    by_cases hxG : x ∈ G <;> simp [hxG] at this
  · exact hno (σ ++ [!decide (σ.length ∈ G)]) ⟨σ.length, by simp⟩ (List.prefix_append _ _)

/-- Every `Σ⁰₁(Z)` set computable from `G ⊕ Z`, where `G` is `1`-generic relative to `Z`, is
already computable from `Z`. -/
theorem IsOneGenericRelative.turingReducible_of_isSigma_one {G Z W : Set ℕ}
    (hG : G.IsOneGenericRelative Z) (hW : IsSigma Z 1 (· ∈ W))
    (hWD : TuringReducible W.oracle (G.join Z).oracle) :
    TuringReducible W.oracle Z.oracle := by
  classical
  obtain ⟨c, hc⟩ := Code.exists_code.1 (RecursiveIn.iff_nat.1 hWD)
  set S : Set (List Bool) := {σ | ∃ y k, y ∈ W ∧
    Code.AgreesAt (Code.bitAnswers (Z.joinBits σ)) k c (fun _ => 0) y}
  have hno_G : ∀ σ, G.ExtendsBits σ → σ ∉ S := by
    rintro σ hσ ⟨y, k, hyW, hag⟩
    obtain ⟨d, hd, ho⟩ := Code.agreesAt_iff.1 hag
    have hval : d.output = W.indicator 1 y :=
      Part.mem_some_iff.1 (by
        simpa [hc, Set.oracle_apply] using
          Code.mem_eval_oracle_of_evaln_bitAnswers hσ.join_joinBits hd)
    simp [ho, hyW] at hval
  obtain ⟨τ, hτ, hτS⟩ := hG (W := S) (isSigma_one_disagree_evaln Z c W hW)
  have hcompl : IsSigma Z 1 fun y => y ∉ W := by
    refine (isSigma_one_zero_output_above Z c τ).of_eq fun y => ⟨?_, fun hyW => ?_⟩
    · rintro ⟨σ, k, hpre, hag⟩ hyW
      exact hτS.resolve_left (hno_G τ hτ) σ ⟨y, k, hyW, hag⟩ hpre
    · have hy : 0 ∈ Code.eval (G.join Z).oracle c y := by rw [hc]; simp [Set.oracle_apply, hyW]
      obtain ⟨k, d, ho, hrun⟩ := Code.exists_evaln_bitAnswers_of_mem_eval_oracle hy
      set m := max τ.length k
      set σ := (List.range m).map fun z => decide (z ∈ G)
      exact ⟨σ, k, hτ.prefix_map_range (le_max_left _ _), Code.agreesAt_iff.2 ⟨d,
        hrun (Set.extendsBits_map_range G m).join_joinBits (by simp [σ, m]; omega), ho⟩⟩
  exact isSigma_zero_mem_iff_turingReducible.1
    (isDelta_one_iff_isSigma_zero.1 (isDelta_iff.2 ⟨hW, isSigma_not_iff.1 hcompl⟩))

/-- **Existence of a `Σ⁰₁(Z)`-avoiding degree strictly between `Z` and `Z′`** (relativized Shore
Exercise 5.3.4). -/
theorem exists_turingReducible_jump_forall_isSigma_one_turingReducible (Z : Set ℕ) :
    ∃ D : Set ℕ, TuringReducible Z.oracle D.oracle ∧
      TuringReducible D.oracle Z.jump.oracle ∧ ¬TuringReducible D.oracle Z.oracle ∧
      ∀ W : Set ℕ, IsSigma Z 1 (· ∈ W) → TuringReducible W.oracle D.oracle →
        TuringReducible W.oracle Z.oracle := by
  obtain ⟨G, hG, hG_le⟩ := exists_isOneGenericRelative_turingReducible_jump Z
  exact ⟨G.join Z, Set.turingReducible_join_right,
    Set.join_turingReducible hG_le Z.turingReducible_jump,
    fun h => hG.not_turingReducible (Set.turingReducible_join_left.trans h),
    fun _ hW hWD => hG.turingReducible_of_isSigma_one hW hWD⟩

end Set
