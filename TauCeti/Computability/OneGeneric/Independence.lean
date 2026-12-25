/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Computability.OneGeneric.Basic
public import TauCeti.Computability.VeryIndependent
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE
import TauCeti.Computability.SingleOracle.Substitution.Basic

/-!
# Independence of the parts of a `1`-generic set

The part of a `1`-generic set `G` inside an infinite computable set `S` is not computable from the
part of `G` outside `S`. Indeed, suppose a program computes `G ∩ S` from `G \ S`. Every initial
segment of `G` can be extended by changing the bit of `G` at a large `x ∈ S`; this does not change
`G \ S`, so the program still returns the old bit, and is wrong at `x`. The strings that show the
program to be wrong at some point of `S` form a c.e. set, so an initial segment of `G` is among
them, contrary to the assumption.

Cutting `ℕ` into infinitely many infinite computable sets, the columns of the pairing function,
turns one `1`-generic set into a very independent sequence of sets: no column of `G` is computable
from all the others together.

## Main results

* `Set.IsOneGeneric.not_inter_turingReducible_diff`: `G ∩ S ≰_T G \ S` for `1`-generic `G` and
  infinite computable `S`.
* `Set.IsOneGeneric.not_inter_turingReducible_inter`: `G ∩ S ≰_T G ∩ T` for `1`-generic `G` and
  disjoint computable `S` and `T`, with `S` infinite.
* `Set.IsOneGeneric.isVeryIndependent_preimage_pair`: the columns of a `1`-generic set are very
  independent.

## References

* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft, 2015, Proposition 6.2.23.
-/

public section

open TauCeti TauCeti.Oracle.Single

namespace Set

variable {G S T : Set ℕ}

/-- One program computes `X \ S` from every set `X`, for computable `S`. -/
private theorem exists_code_eval_eq_oracle_diff (hS : ComputablePred (· ∈ S)) :
    ∃ d : Code, ∀ X : Set ℕ, Code.eval X.oracle d = (X \ S).oracle := by
  classical
  have hg : Computable fun p : ℕ => bif decide (p.unpair.1 ∈ S) then 0 else p.unpair.2 :=
    Computable.cond (hS.decide.comp (Computable.fst.comp Computable.unpair))
      (Computable.const 0) (Computable.snd.comp Computable.unpair)
  obtain ⟨m, hm⟩ := Code.exists_code_of_computable hg
  refine ⟨Code.comp m (Code.pair (Code.pair Code.left Code.right) Code.oracle), fun X => ?_⟩
  funext n
  rw [Code.eval_comp_pair (a := n) (b := X.indicator 1 n) (by simp) (by simp), hm]
  by_cases hn : n ∈ S <;> simp [hn, indicator_apply]

/-- The strings `σ` against which the program `e` halts at some point of `S` below `σ.length` with
an output differing from the bit of `σ` there. The witness is the point and the number of steps. -/
private def refuting (S : Set ℕ) (e : Code) : Set (List Bool) :=
  {σ | ∃ p : ℕ × ℕ, p.1 ∈ S ∧ p.1 < σ.length ∧
    ∃ h, Code.evaln (Code.bitAnswers σ) p.2 e p.1 = some h ∧
      Code.bitAnswers σ p.1 ≠ some h.output}

private theorem rePred_mem_refuting (hS : ComputablePred (· ∈ S)) (e : Code) :
    REPred (· ∈ refuting S e) := by
  have hrun : Primrec fun q : List Bool × ℕ × ℕ =>
      (Code.evaln (Code.bitAnswers q.1) q.2.2 e q.2.1).map Code.Halt.output :=
    Primrec.option_map (Code.primrec_evaln_bitAnswers.comp <| Primrec.fst.pair <|
      (Primrec.snd.comp Primrec.snd).pair <|
        (Primrec.const e).pair (Primrec.fst.comp Primrec.snd))
      (Code.Halt.primrec_output.comp Primrec.snd).to₂
  have hans : Primrec fun q : List Bool × ℕ × ℕ => Code.bitAnswers q.1 q.2.1 :=
    Code.primrec₂_bitAnswers.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have htest : PrimrecPred fun q : List Bool × ℕ × ℕ => q.2.1 < q.1.length ∧
      ((Code.evaln (Code.bitAnswers q.1) q.2.2 e q.2.1).map Code.Halt.output).isSome = true ∧
      ¬Code.bitAnswers q.1 q.2.1 =
        (Code.evaln (Code.bitAnswers q.1) q.2.2 e q.2.1).map Code.Halt.output :=
    (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.list_length.comp Primrec.fst)).and
      ((Primrec.eq.comp (Primrec.option_isSome.comp hrun) (Primrec.const true)).and
        (Primrec.eq.comp hans hrun).not)
  refine (REPred.exists (r := fun q : List Bool × ℕ × ℕ => q.2.1 ∈ S ∧ _) <|
    REPred.and (hS.to_re.comp (Computable.fst.comp Computable.snd))
      htest.computablePred.to_re).of_eq fun σ => exists_congr fun p => ?_
  cases Code.evaln (Code.bitAnswers σ) p.2 e p.1 <;> simp

namespace IsOneGeneric

/-- **The part of a `1`-generic set inside an infinite computable set is not computable from the
part outside it.** -/
theorem not_inter_turingReducible_diff (hG : G.IsOneGeneric) (hS : ComputablePred (· ∈ S))
    (hinf : S.Infinite) : ¬TuringReducible (G ∩ S).oracle (G \ S).oracle := by
  classical
  intro hred
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.1 hred
  obtain ⟨d, hd⟩ := exists_code_eval_eq_oracle_diff hS
  -- the program `c.subst d` computes `G ∩ S` from every set agreeing with `G` outside `S`
  have heval : ∀ Y : Set ℕ, Y \ S = G \ S → Code.eval Y.oracle (c.subst d) = (G ∩ S).oracle :=
    fun Y hY => by rw [Code.eval_subst, hd, hY, hc]
  obtain ⟨σ, ⟨⟨x, k⟩, hxS, hxσ, h, hrun, hne⟩, hσ⟩ :=
    hG.exists_mem_extendsBits (rePred_mem_refuting hS (c.subst d)) fun σ hσ => by
      obtain ⟨x, hxS, hx⟩ := hinf.exists_gt σ.length
      -- change `G` at `x`, and let a longer initial segment of the result run the program at `x`
      let Y : Set ℕ := symmDiff G {x}
      have hY : Y \ S = G \ S := by
        ext z
        by_cases hz : z = x <;> simp [Y, mem_symmDiff, hz, hxS]
      have hYσ : Y.ExtendsBits σ := extendsBits_iff_getElem.2 fun z hz => by
        rw [← hσ.mem_iff_getElem hz]
        simp [Y, mem_symmDiff, (hz.trans hx).ne]
      obtain ⟨δ, k, h, hYδ, hrun, hout⟩ := Code.exists_append_evaln_bitAnswers_of_mem_eval_oracle
        (Y.extendsBits_map_range (x + 1)) (c := c.subst d) (n := x)
        (y := (G ∩ S).indicator 1 x) (by simp [heval Y hY])
      have hlen : x < ((List.range (x + 1)).map (fun z => decide (z ∈ Y)) ++ δ).length := by
        simp only [List.length_append, List.length_map, List.length_range]; omega
      refine ⟨_, ⟨(x, k), hxS, hlen, h, hrun, ?_⟩,
        (hYσ.prefix_map_range (by omega)).trans (List.prefix_append _ δ)⟩
      rw [← Code.setAnswers_eq_bitAnswers_of_extendsBits hYδ hlen, Code.setAnswers_apply, hout]
      by_cases hxG : x ∈ G <;> simp [Y, mem_symmDiff, hxG, hxS]
  refine hne ?_
  have hout := Code.mem_eval_oracle_of_evaln_bitAnswers hσ hrun
  rw [heval G rfl, mem_oracle_iff] at hout
  rw [← Code.setAnswers_eq_bitAnswers_of_extendsBits hσ hxσ, Code.setAnswers_apply]
  by_cases hxG : x ∈ G <;> simp_all

/-- For disjoint computable sets `S` and `T`, with `S` infinite, the part of a `1`-generic set
inside `S` is not computable from its part inside `T`. -/
theorem not_inter_turingReducible_inter (hG : G.IsOneGeneric) (hS : ComputablePred (· ∈ S))
    (hT : ComputablePred (· ∈ T)) (hinf : S.Infinite) (hST : Disjoint S T) :
    ¬TuringReducible (G ∩ S).oracle (G ∩ T).oracle := fun h =>
  hG.not_inter_turingReducible_diff hS hinf <| h.trans <| by
    have : G ∩ T = (G \ S) ∩ T := by
      rw [sdiff_eq, inter_assoc, inter_eq_right.2 (subset_compl_iff_disjoint_left.2 hST)]
    rw [this]
    exact TuringReducible.inter_oracle (.refl _) (hT.oracle_turingReducible _)

/-- **The columns of a `1`-generic set are very independent**: no column `{x | ⟨x, i⟩ ∈ G}` is
computable from the join of all the others. -/
theorem isVeryIndependent_preimage_pair (hG : G.IsOneGeneric) :
    IsVeryIndependent fun i => (Nat.pair · i) ⁻¹' G :=
  isVeryIndependent_def.2 fun i h =>
    hG.not_inter_turingReducible_diff i.computablePred_mem_pairColumn i.infinite_pairColumn <|
      (G.oracle_inter_pairColumn_turingEquivalent i).1.trans <|
        joinExcept_preimage_pair G i ▸ h

end IsOneGeneric

end Set
