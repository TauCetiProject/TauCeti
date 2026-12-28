/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Join
public import TauCeti.Computability.Jump.Basic
import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn
import Mathlib.Computability.Halting

/-!
# Reading a bit from an index of a noncomputable c.e. set

The agreement test for lowness in Sacks splitting uses a probe with the fixed output bit
`C(0)` of the target set. Knowing that `C` is noncomputable does not make this parameter
computable from a c.e. index for `C`. In fact an oracle can supply the bit on all such indices
exactly when it computes the halting set. This concerns only the choice of probe parameter.

For a c.e. set `A`, put a copy of `A` on the odd numbers and include zero exactly when
`e ∈ A`. The resulting sets have indices primitive recursive in `e`. With `A = ∅′`, the odd
part guarantees noncomputability for every `e`, while the bit at zero decides `∅′`.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Theorem VII.3.2,
  pp. 125–126, for the agreement test used in `TauCeti.SacksSplitting.low_splitHalf`.
-/

public section

open Nat.Partrec Denumerable

/-- A uniform family of c.e. indices encoding membership of `e` in `A` at zero and retaining
a copy of `A` on the odd inputs. All positive even inputs are omitted. -/
theorem REPred.exists_primrec_dom_eval_join {A : Set ℕ} (hA : REPred (· ∈ A)) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e,
      (ofNat Code (f e)).eval.Dom = {x : ℕ | x = 0 ∧ e ∈ A}.join A := by
  have hz : REPred fun n : ℕ => n.unpair.2 = 0 :=
    (Set.finite_singleton 0).computablePred.to_re.comp
      (Computable.snd.comp Computable.unpair)
  have he : REPred fun n : ℕ => n.unpair.1 ∈ A :=
    hA.comp (Computable.fst.comp Computable.unpair)
  have ho : REPred fun n : ℕ => n.unpair.2 ∈ (2 * · + 1) '' A :=
    (Primrec.nat_double_succ.to_comp.rePred_mem_image hA).comp
      (Computable.snd.comp Computable.unpair)
  obtain ⟨c, hc⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp ((hz.and he).or ho)
  refine ⟨fun e => Encodable.encode (c.curry e),
    Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id), fun e => ?_⟩
  ext x
  rw [ofNat_encode, PFun.Dom, Set.mem_ofPred_eq, Code.eval_curry, ← hc]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' x <;> simp [Nat.unpair_pair]
  grind

namespace TauCeti.Enumeration

/-- An oracle can recover the bit at zero from every index of a noncomputable c.e. set
if and only if it computes the halting set. The procedure may diverge or answer arbitrarily
on indices of computable sets. -/
theorem exists_turingReducible_dom_eval_oracle_zero_iff {O : ℕ →. ℕ} :
    (∃ g : ℕ →. ℕ, TuringReducible g O ∧ ∀ e,
      let C := (ofNat Code e).eval.Dom
      ¬ComputablePred (· ∈ C) → g e = C.oracle 0) ↔
    TuringReducible (∅ : Set ℕ).jump.oracle O := by
  constructor
  · rintro ⟨g, hg, hbit⟩
    obtain ⟨f, hf, hdom⟩ := Set.rePred_mem_jump_empty.exists_primrec_dom_eval_join
    refine (RecursiveIn.comp hg hf.computableIn).of_eq fun e => ?_
    have hnc : ¬ComputablePred (· ∈ (ofNat Code (f e)).eval.Dom) := by
      rw [hdom]
      exact fun h => Set.not_computablePred_mem_jump ∅
        (ComputablePred.computable_of_oneOneReducible Set.oneOneReducible_join_right h)
    rw [hbit (f e) hnc, hdom]
    by_cases he : e ∈ (∅ : Set ℕ).jump <;> simp [Set.mem_join, he]
  · intro h
    let H := {e : ℕ | ((ofNat Code e).eval 0).Dom}
    have hH : REPred (· ∈ H) :=
      (ComputablePred.halting_problem_re 0).comp (Primrec.ofNat Code).to_comp
    refine ⟨H.oracle, (Set.turingReducible_jump_of_rePred ∅ hH).trans h, fun e _ => ?_⟩
    by_cases he : ((ofNat Code e).eval 0).Dom <;> simp [H, PFun.Dom, he]

/-- No partial computable procedure supplies the target bit used by the diagonal probe
on every index of a noncomputable c.e. target. -/
theorem not_exists_partrec_dom_eval_oracle_zero :
    ¬∃ g : ℕ →. ℕ, Partrec g ∧ ∀ e,
      let C := (ofNat Code e).eval.Dom
      ¬ComputablePred (· ∈ C) → g e = C.oracle 0 := by
  rintro ⟨g, hg, hbit⟩
  exact Set.not_jump_turingReducible ∅
    (exists_turingReducible_dom_eval_oracle_zero_iff.mp ⟨g, hg.turingReducible, hbit⟩)

end TauCeti.Enumeration
