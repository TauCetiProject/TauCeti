/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Computability.Jump.Low
public import TauCeti.Computability.OneGeneric.Basic
public import TauCeti.Computability.SetDegree
import TauCeti.Computability.Jump.Decide
import TauCeti.Computability.OneGeneric.Existence
import TauCeti.Computability.RecursiveIn

/-!
# The jump of a `1`-generic set

Halting of a program relative to a `1`-generic set `G` is decided by an initial segment of `G`:
either the program already halts using only the answers of that segment, or it halts relative to no
set extending the segment. Which of the two holds is a question to `∅′`, so `G` and `∅′` together
compute the jump of `G`. Hence `G′ ≡_T G ⊕ ∅′`, the least possible value of the jump, and every
`1`-generic set computable from `∅′` is low.

## Main results

* `Set.IsOneGeneric.exists_extendsBits_isSome_evaln_or_not_hasConvergentExt`: an initial segment of
  `G` decides whether a given program halts on a given input relative to `G`.
* `Set.IsOneGeneric.jump_turingEquivalent`: `G′ ≡_T G ⊕ ∅′` for `1`-generic `G`; in the set degrees,
  `Set.IsOneGeneric.jump_setDegreeOf_eq_sup`.
* `Set.IsOneGeneric.low_of_turingReducible_jump_empty`: a `1`-generic set computable from `∅′` is
  low.
* `Set.exists_isOneGeneric_low`: there is a low `1`-generic set.

## References

* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft, 2015, Corollary 6.2.19.
-/

public section

open Encodable Denumerable TauCeti TauCeti.Oracle.Single

namespace Set

variable {G : Set ℕ}

namespace IsOneGeneric

/-- **A `1`-generic set decides halting by a finite part.** For every program `c` and input `x`,
some initial segment `σ` of a `1`-generic set `G` either makes `c` halt on `x` with the answers of
`σ` alone, or has no extension on which `c` halts on `x`. -/
theorem exists_extendsBits_isSome_evaln_or_not_hasConvergentExt (hG : G.IsOneGeneric)
    (c : Code) (x : ℕ) : ∃ σ, G.ExtendsBits σ ∧
      ((∃ k, (Code.evaln (Code.bitAnswers σ) k c x).isSome) ∨ ¬Code.HasConvergentExt c x σ) := by
  have hW : REPred (· ∈ {σ | ∃ k, (Code.evaln (Code.bitAnswers σ) k c x).isSome}) :=
    Code.rePred_exists_isSome_evaln_bitAnswers.comp
      ((Computable.const c).pair ((Computable.const x).pair Computable.id))
  obtain ⟨σ, hσ, h⟩ := isOneGeneric_def.1 hG hW
  refine ⟨σ, hσ, h.imp_right fun h hext => ?_⟩
  obtain ⟨δ, hδ⟩ := (Code.hasConvergentExt_def c x σ).1 hext
  exact h (σ ++ δ) hδ (List.prefix_append σ δ)

/-- The jump of a `1`-generic set `G` is computable from `G` and the jump of the empty set. -/
theorem jump_turingReducible (hG : G.IsOneGeneric) :
    TuringReducible G.jump.oracle (G.turingJoin (∅ : Set ℕ).jump).oracle := by
  classical
  set O : ℕ →. ℕ := (G.turingJoin (∅ : Set ℕ).jump).oracle
  let init (n : ℕ) : List Bool := (List.range n).map fun z => decide (z ∈ G)
  have hinit : ComputableIn {O} init := by
    have hbit : ComputableIn {O} fun z => decide (z ∈ G) :=
      ((Primrec.beq.comp Primrec.id (Primrec.const 1)).computableIn.comp <|
        (G.turingReducible_iff_computableIn_indicator O).1
          (oracle_turingReducible_turingJoin_left _ _)).of_eq fun z => by
            by_cases hz : z ∈ G <;> simp [hz]
    exact (ComputableIn₂.list_range_map (f := fun (_ : ℕ) z => decide (z ∈ G))
      (hbit.comp ComputableIn.snd)).comp (ComputableIn.id.pair ComputableIn.id)
  -- `∅′` decides the two c.e. halting predicates for finite strings
  have hdec : ∀ {p : Code × ℕ × List Bool → Prop}, REPred p →
      ComputableIn₂ {O} fun e n => decide (p (ofNat Code e, e, init n)) := fun {p} hp =>
    (RecursiveIn.subst (hp.computableIn_jump ∅) fun _ h =>
      (mem_singleton_iff.1 h) ▸ oracle_turingReducible_turingJoin_right _ _).comp <|
        ((Primrec.ofNat Code).computableIn.comp ComputableIn.fst).pair
          (ComputableIn.fst.pair (hinit.comp ComputableIn.snd))
  let P (e n : ℕ) : Prop :=
    (∃ k, (Code.evaln (Code.bitAnswers (init n)) k (ofNat Code e) e).isSome) ∨
      ¬Code.HasConvergentExt (ofNat Code e) e (init n)
  have hP : ComputableIn₂ {O} fun e n => decide (P e n) :=
    ((Primrec.or.comp Primrec.fst (Primrec.not.comp Primrec.snd)).computableIn.comp
      ((hdec Code.rePred_exists_isSome_evaln_bitAnswers).pair
        (hdec Code.rePred_hasConvergentExt))).of_eq fun q => by simp [P]
  have hex : ∀ e, ∃ n, P e n := fun e => by
    obtain ⟨σ, hσ, h⟩ :=
      hG.exists_extendsBits_isSome_evaln_or_not_hasConvergentExt (ofNat Code e) e
    have : init σ.length = σ := ((hσ.prefix_map_range le_rfl).eq_of_length (by simp)).symm
    exact ⟨σ.length, by simpa only [P, this] using h⟩
  -- the decisive initial segment has a convergent extension exactly when `e` is in the jump
  have hiff : ∀ e, e ∈ G.jump ↔ Code.HasConvergentExt (ofNat Code e) e (init (Nat.find (hex e))) :=
    fun e => by
      have hext := G.extendsBits_map_range (Nat.find (hex e))
      refine ⟨fun he => Code.hasConvergentExt_iff_exists_extendsBits_dom.2 ⟨G, hext, mem_jump.1 he⟩,
        fun he => ?_⟩
      obtain ⟨k, hk⟩ := (Nat.find_spec (hex e)).resolve_right (not_not.2 he)
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hk
      exact mem_jump.2 <| Part.dom_iff_mem.2 ⟨_, Code.mem_eval_oracle_of_evaln_bitAnswers hext hd⟩
  refine (G.jump.turingReducible_iff_computableIn_indicator O).2 ?_
  refine (Primrec.dom_bool Bool.toNat).computableIn.comp ((hdec Code.rePred_hasConvergentExt).comp
    (ComputableIn.id.pair (ComputableIn.find hP hex))) |>.of_eq fun e => ?_
  by_cases he : e ∈ G.jump
  · simp [indicator_of_mem he, (hiff e).1 he]
  · simp [indicator_of_notMem he, mt (hiff e).2 he]

/-- **The jump of a `1`-generic set.** If `G` is `1`-generic, then `G′` is Turing equivalent to
`G ⊕ ∅′`. -/
theorem jump_turingEquivalent (hG : G.IsOneGeneric) :
    TuringEquivalent G.jump.oracle (G.turingJoin (∅ : Set ℕ).jump).oracle :=
  ⟨hG.jump_turingReducible, oracle_turingJoin_turingReducible_iff.2
    ⟨G.turingReducible_jump, turingReducible_jump_jump (empty_turingReducible _)⟩⟩

/-- The jump of the degree of a `1`-generic set `G` is the join of the degree of `G` with `0′`. -/
theorem jump_setDegreeOf_eq_sup (hG : G.IsOneGeneric) :
    (SetDegree.of G).jump = SetDegree.of G ⊔ SetDegree.zeroJump := by
  rw [SetDegree.jump_of, ← SetDegree.of_jump_empty, ← SetDegree.of_turingJoin,
    SetDegree.of_eq_of]
  exact hG.jump_turingEquivalent

/-- **A `1`-generic set computable from `∅′` is low.** -/
theorem low_of_turingReducible_jump_empty (hG : G.IsOneGeneric)
    (h : TuringReducible G.oracle (∅ : Set ℕ).jump.oracle) : G.Low :=
  low_iff_jump_turingReducible.2 <| hG.jump_turingReducible.trans <|
    oracle_turingJoin_turingReducible_iff.2 ⟨h, .refl _⟩

end IsOneGeneric

/-- **There is a low `1`-generic set.** -/
theorem exists_isOneGeneric_low : ∃ G : Set ℕ, G.IsOneGeneric ∧ G.Low := by
  obtain ⟨G, hG, h⟩ := exists_isOneGeneric_turingReducible_jump_empty
  exact ⟨G, hG, hG.low_of_turingReducible_jump_empty h⟩

end Set
