/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.OneGeneric.Jump
import TauCeti.Computability.Jump.Decide
import TauCeti.Computability.OneGeneric.Existence
import TauCeti.Computability.SingleOracle.Relative

/-!
# Cone avoidance and low minimal pairs

Every noncomputable set `A` has a `1`-generic minimal-pair partner `B` computable from `A′`.
In particular the two sets are incomparable. Starting with a low noncomputable `A` makes
`B` low as well, since every `1`-generic set below `0′` is low.

We interleave the genericity requirements of `Set.exists_isOneGeneric_turingReducible_of_prefix`
with one requirement for each pair of programs `c, d`. Given the current string `σ`, search for
an extension on which `d` disagrees with `c` running against `A` at some input. This search is
partial computable in `A`, so `A′` can tell us when to leave `σ` unchanged. If the two programs
compute the same set from `A` and `B`, the search must have failed. In that case
`Code.findConvergentExt` computes the common set without an oracle, since every convergent
extension of `σ` gives the right answer.

## References

* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft, 2015,
  Theorems 5.2.2 and 5.2.9 and Exercise 5.2.11.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single

namespace TauCeti.SetDegree

section Search

open Code

/-- Check a proposed suffix, input and two fuel bounds. Return the suffix only if both
simulations halt with different outputs. -/
private noncomputable def test (A : Set ℕ) (c d : Code) (σ : List Bool)
    (w : List Bool × ℕ × ℕ × ℕ) : Option (List Bool) :=
  (evaln (setAnswers A) w.2.2.1 c w.2.1).bind fun a =>
    (evaln (bitAnswers (σ ++ w.1)) w.2.2.2 d w.2.1).bind fun b =>
      if a.output = b.output then none else some w.1

private theorem computableIn_test (A : Set ℕ) :
    ComputableIn {A.oracle} fun p : ((Code × Code) × List Bool) × List Bool × ℕ × ℕ × ℕ =>
      test A p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  have hans : ComputableIn₂ {A.oracle} (fun (_ : ℕ) z => A.indicator 1 z) :=
    A.computableIn_indicator.comp ComputableIn.snd
  let P := ((Code × Code) × List Bool) × List Bool × ℕ × ℕ × ℕ
  have hargs : Primrec fun p : P => (0, p.2.2.2.1, p.1.1.1, p.2.2.1) := by
    open Primrec in
    exact (Primrec.const 0).pair <| (fst.comp (snd.comp (snd.comp snd))).pair <|
      (fst.comp (fst.comp fst)).pair (fst.comp (snd.comp snd))
  have hleft : ComputableIn {A.oracle} fun p : P =>
      evaln (setAnswers A) p.2.2.2.1 p.1.1.1 p.2.2.1 := by
    rw [funext (setAnswers_apply A)]
    have hrun := (computableIn_evaln (σ := fun (_ : ℕ) z => A.indicator 1 z) hans).comp
      hargs.computableIn
    exact hrun
  have hright : Primrec fun p : P =>
      evaln (bitAnswers (p.1.2 ++ p.2.1)) p.2.2.2.2 p.1.1.2 p.2.2.1 := by
    open Primrec in
    exact primrec_evaln_bitAnswers.comp <|
      (list_append.comp (snd.comp fst) (fst.comp snd)).pair <|
        (snd.comp (snd.comp (snd.comp snd))).pair <|
          (snd.comp (fst.comp fst)).pair (fst.comp (snd.comp snd))
  have hcompare : Primrec fun q : (P × Halt) × Halt =>
      if q.1.2.output = q.2.output then none else some q.1.1.2.1 := by
    open Primrec in
    exact Primrec.ite (Primrec.eq.comp (Halt.primrec_output.comp (snd.comp fst))
      (Halt.primrec_output.comp snd)) (Primrec.const none)
        (option_some.comp (fst.comp (snd.comp (fst.comp fst))))
  have hbody := Primrec.option_bind (hright.comp (Primrec.fst (β := Halt))) hcompare.to₂
  exact hleft.option_bind hbody.to₂.computableIn₂

/-- Search for a suffix forcing a disagreement. -/
private noncomputable def findDisagreement (A : Set ℕ) (c d : Code) (σ : List Bool) :
    Part (List Bool) :=
  Nat.rfindOpt fun n => test A c d σ ((decode n).getD ([], 0, 0, 0))

private theorem recursiveIn_findDisagreement (A : Set ℕ) :
    RecursiveIn {A.oracle} fun p : (Code × Code) × List Bool =>
      findDisagreement A p.1.1 p.1.2 p.2 := by
  -- Invalid codes repeat a fixed trial. Every potential witness has a valid code.
  let candidate (n : ℕ) : List Bool × ℕ × ℕ × ℕ := (decode n).getD ([], 0, 0, 0)
  unfold findDisagreement
  refine RecursiveIn.rfindOpt (f := fun (p : (Code × Code) × List Bool) n =>
    test A p.1.1 p.1.2 p.2 (candidate n)) ?_
  have hcan : Primrec candidate :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const ([], 0, 0, 0))
  have hargs : Primrec fun p : ((Code × Code) × List Bool) × ℕ => (p.1, candidate p.2) :=
    Primrec.fst.pair (hcan.comp Primrec.snd)
  have hcheck := (computableIn_test A).comp hargs.computableIn
  exact hcheck

variable {A B X : Set ℕ} {c d : Code} {σ δ : List Bool}

private theorem eval_ne_of_mem_findDisagreement (h : δ ∈ findDisagreement A c d σ)
    (hB : B.ExtendsBits (σ ++ δ)) : eval A.oracle c ≠ eval B.oracle d := by
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec h
  generalize (decode (α := List Bool × ℕ × ℕ × ℕ) n).getD ([], 0, 0, 0) = w at hn
  obtain ⟨τ, x, k, j⟩ := w
  simp only [Option.mem_def, Option.bind_eq_some_iff, test] at hn
  obtain ⟨a, ha, b, hb, hδ⟩ := hn
  split at hδ
  · contradiction
  · obtain rfl := Option.some.inj hδ
    have hleft : a.output ∈ eval A.oracle c x := evaln_sound ha (by simp)
    have hright := mem_eval_oracle_of_evaln_bitAnswers hB hb
    intro heq
    rw [heq] at hleft
    exact absurd (Part.mem_unique hleft hright) ‹a.output ≠ b.output›

private theorem computablePred_of_not_dom_findDisagreement
    (h : ¬(findDisagreement A c d σ).Dom) (hB : B.ExtendsBits σ)
    (hc : eval A.oracle c = X.oracle) (hd : eval B.oracle d = X.oracle) :
    ComputablePred (· ∈ X) := by
  have hf : Partrec fun x : ℕ => findConvergentExt d x σ :=
    partrec_findConvergentExt.comp ((Computable.const d).pair
      (Computable.id.pair (Computable.const σ)))
  refine X.partrec_oracle_iff.1 <| (hf.map
    (Halt.primrec_output.comp (Primrec.snd.comp Primrec.snd)).to_comp.to₂).of_eq fun x => ?_
  rw [Set.oracle_apply, Part.eq_some_iff, Part.mem_map_iff]
  -- The run on B witnesses convergence, even though the search need not follow B.
  have hdom : (findConvergentExt d x σ).Dom :=
    dom_findConvergentExt_iff.2 <| hasConvergentExt_iff_exists_extendsBits_dom.2
      ⟨B, hB, by simp [hd]⟩
  obtain ⟨⟨τ, b⟩, hw⟩ := Part.dom_iff_mem.1 hdom
  refine ⟨_, hw, ?_⟩
  obtain ⟨j, hb⟩ := exists_evaln_of_mem_findConvergentExt hw
  obtain ⟨k, a, ha, hout⟩ := exists_evaln_eq_some_of_mem_eval (σ := setAnswers A)
    (O := A.oracle) (c := c) (n := x) (y := X.indicator 1 x) (by simp) (by simp [hc])
  -- A wrong answer would have supplied a witness to the failed search.
  by_contra hne
  apply h
  refine Nat.rfindOpt_dom.2 ⟨encode (τ, x, k, j), τ, ?_⟩
  simp [test, ha, hb, hout, Ne.symm hne]

/-- Take the suffix found by the search, or the empty suffix if the search diverges. -/
private noncomputable def extend (A : Set ℕ) (p : Code × Code) (σ : List Bool) : List Bool := by
  classical
  exact σ ++ (findDisagreement A p.1 p.2 σ).toOption.getD []

private theorem computableIn₂_extend (A : Set ℕ) :
    ComputableIn₂ {A.jump.oracle} (extend A) := by
  classical
  have happ : Primrec fun p : List Bool × Option (List Bool) => p.1 ++ p.2.getD [] :=
    Primrec.list_append.comp Primrec.fst (Primrec.option_getD.comp Primrec.snd (Primrec.const []))
  exact happ.computableIn.comp <| ComputableIn.snd.pair
    (recursiveIn_findDisagreement A).computableIn_jump_toOption

private theorem computablePred_of_extendsBits_extend (hB : B.ExtendsBits (extend A (c, d) σ))
    (hc : eval A.oracle c = X.oracle) (hd : eval B.oracle d = X.oracle) :
    ComputablePred (· ∈ X) := by
  classical
  by_cases h : (findDisagreement A c d σ).Dom
  · obtain ⟨τ, hτ⟩ := Part.dom_iff_mem.1 h
    have hext : B.ExtendsBits (σ ++ τ) := by
      simpa [extend, Part.toOption_eq_some_iff.2 hτ] using hB
    exact (eval_ne_of_mem_findDisagreement hτ hext (hc.trans hd.symm)).elim
  · exact computablePred_of_not_dom_findDisagreement h
      (hB.of_prefix (List.prefix_append _ _)) hc hd

end Search

/-- Every nonzero set degree `a` forms a minimal pair with the degree of a `1`-generic set
computable from the jump of `a`. -/
theorem exists_isOneGeneric_isMinimalPair_le_jump {a : SetDegree} (ha : a ≠ ⊥) :
    ∃ B : Set ℕ, B.IsOneGeneric ∧ IsMinimalPair a (of B) ∧ of B ≤ jump a := by
  obtain ⟨A, rfl⟩ := of_surjective a
  have hcomp : ComputableIn₂ {A.jump.oracle} fun n σ => extend A (ofNat (Code × Code) n) σ :=
    (computableIn₂_extend A).comp
      (((Primrec.ofNat (Code × Code)).comp Primrec.fst).pair Primrec.snd).computableIn
  obtain ⟨B, hB, hred, hsteps⟩ := Set.exists_isOneGeneric_turingReducible_of_prefix
    (Set.turingReducible_jump_jump (Set.empty_turingReducible A.oracle))
    (ext := fun n σ => extend A (ofNat (Code × Code) n) σ)
    (fun _ _ => List.prefix_append _ _) hcomp
  refine ⟨B, hB, isMinimalPair_of_iff.2 ⟨mt of_eq_bot_iff.2 ha, hB.not_computablePred, ?_⟩,
    by rw [jump_of, of_le_of]; exact hred⟩
  intro X hXA hXB
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.1 hXA
  obtain ⟨d, hd⟩ := Code.turingReducible_iff_exists_code.1 hXB
  obtain ⟨σ, hσ⟩ := hsteps (encode (c, d))
  rw [ofNat_encode] at hσ
  exact computablePred_of_extendsBits_extend hσ hc hd

/-- **Cone avoidance** (Shore, Theorem 5.2.2). Every noncomputable set has a Turing
incomparable `1`-generic set computable from its jump. -/
theorem exists_isOneGeneric_incompRel_le_jump {A : Set ℕ} (hA : ¬ComputablePred (· ∈ A)) :
    ∃ B : Set ℕ, B.IsOneGeneric ∧ IncompRel (· ≤ ·) (of A) (of B) ∧ of B ≤ of A.jump := by
  obtain ⟨B, hB, hpair, hle⟩ := exists_isOneGeneric_isMinimalPair_le_jump (mt of_eq_bot_iff.1 hA)
  exact ⟨B, hB, ⟨hpair.not_le, hpair.not_ge⟩, (jump_of A) ▸ hle⟩

/-- **A minimal pair of low degrees** (Shore, Theorem 5.2.9 and Exercise 5.2.11). -/
theorem exists_isMinimalPair_low :
    ∃ a b, IsMinimalPair a b ∧ jump a = zeroJump ∧ jump b = zeroJump := by
  obtain ⟨A, hA, hlow⟩ := Set.exists_isOneGeneric_low
  obtain ⟨B, hB, hpair, hle⟩ :=
    exists_isOneGeneric_isMinimalPair_le_jump (mt of_eq_bot_iff.1 hA.not_computablePred)
  have ha : jump (of A) = zeroJump := by
    rw [jump_of, ← of_jump_empty, of_eq_of]
    exact (Set.low_def A).1 hlow
  exact ⟨_, _, hpair, ha, hB.jump_setDegreeOf_eq_sup.trans (sup_eq_right.2 (hle.trans_eq ha))⟩

/-- There is a minimal pair strictly below `0′`. -/
theorem exists_isMinimalPair_lt_zeroJump :
    ∃ a b, IsMinimalPair a b ∧ a < zeroJump ∧ b < zeroJump := by
  obtain ⟨a, b, h, ha, hb⟩ := exists_isMinimalPair_low
  exact ⟨a, b, h, (lt_jump a).trans_eq ha, (lt_jump b).trans_eq hb⟩

end TauCeti.SetDegree
