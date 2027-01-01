/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Computability.Simple.Lowness

/-!
# Regression examples: Soare's low simple set

These examples exercise the public interface of the finite-injury construction of
`TauCeti.lowSimpleSet` [S, VII.1.1] from a downstream module, without unfolding the stage machine:

* the reservoir: every entry of the set was enumerated by some `P_i` and exceeds `2 * i`, so `0`
  never enters, and at most `n` of the numbers `0, …, 2 * n` enter, which keeps the complement
  infinite;
* a positive requirement `P_i` whose `W_i` has no element above `2 * i`, for instance an empty
  `W_i`, never acts; the set is nevertheless simple, since simplicity only concerns infinite `W_i`;
* finite injury: every number injuring `N_e` is the witness of an action of some `P_i` with
  `i < e`, each `P_i` acts at most once, and so `N_e` is injured by at most `e` numbers;
* the restraints are eventually constant, with no effective stabilization stage supplied;
* the convergence bits `g(e, s)` that approximate the jump: if program `e` makes no query and
  halts on input `e`, then `g(e, s) = 1` from some stage on, whatever the stages of the
  construction; if program `e` halts on input `e` against no set, then `g(e, s) = 0` at every
  stage; and the approximation converges to the characteristic function of the jump with no
  computable modulus, since one would make the jump computable.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Theorem VII.1.1.
-/

open Filter TauCeti TauCeti.LowSimple TauCeti.RestrainedSimple TauCeti.Priority

/-! ### The reservoir -/

-- Every entry of the low simple set was enumerated by some `P_i`, and exceeds `2 * i`.
example {x : ℕ} (hx : x ∈ lowSimpleSet) : ∃ i, x ∈ enumeratedBy diagUse i ∧ 2 * i < x := by
  rw [lowSimpleSet_eq_stageLimit, mem_stageLimit_stage] at hx
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, hi, lt_of_mem_enumeratedBy hi⟩

-- The number `0` never enters the low simple set.
example : 0 ∉ lowSimpleSet := by
  rw [lowSimpleSet_eq_stageLimit, mem_stageLimit_stage]
  rintro ⟨i, hi⟩
  exact Nat.not_lt_zero _ (lt_of_mem_enumeratedBy hi)

-- At most `n` of the numbers `0, …, 2 * n` enter, so the complement is infinite.
example (n : ℕ) : (lowSimpleSet ∩ Set.Iic (2 * n)).ncard ≤ n ∧ lowSimpleSetᶜ.Infinite := by
  rw [lowSimpleSet_eq_stageLimit]
  exact ⟨ncard_stageLimit_stage_inter_Iic_le n, infinite_compl_stageLimit_stage⟩

/-! ### Requirements with few elements -/

-- A positive requirement `P_i` none of whose elements exceeds `2 * i` never acts, for instance
-- one with empty `W_i`. This is no obstacle to simplicity, which only concerns infinite `W_i`.
example {i : ℕ}
    (h : ∀ x, (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code i) x).Dom → x ≤ 2 * i) :
    enumeratedBy diagUse i = ∅ ∧ lowSimpleSet.Simple := by
  refine ⟨?_, simple_lowSimpleSet⟩
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨s, hs⟩ := mem_enumeratedBy.1 hx
  have hreq := (attention_eq_some_iff.1 hs).1
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Nat.Partrec.Code.mem_domStage.1 hreq.mem_domStage)
  exact absurd (h x (Part.dom_iff_mem.2 ⟨y, Nat.Partrec.Code.evaln_sound hy⟩))
    hreq.two_mul_lt.not_ge

/-! ### Finite injury -/

-- Every number injuring `N_e` is the witness of an action of some `P_i` with `i < e`, and each
-- positive requirement acts at most once.
example {e s x : ℕ} (hx : x ∈ injuriesAt (stage diagUse) (restraint diagUse) e s) :
    ∃ i < e, attention diagUse (stage diagUse s) s = some (i, x) ∧
      ∀ t y, attention diagUse (stage diagUse t) t = some (i, y) → t = s ∧ y = x := by
  obtain ⟨i, hi, h⟩ := exists_lt_of_mem_injuriesAt hx
  exact ⟨i, hi, h, fun _ _ ht => eq_of_attention_eq_some ht h⟩

-- Hence `N_e` is injured by at most `e` numbers; `N_0` is never injured.
example (e : ℕ) :
    (injurySet (stage diagUse) (restraint diagUse) e).ncard ≤ e ∧
      injurySet (stage diagUse) (restraint diagUse) 0 = ∅ := by
  refine ⟨(finite_injurySet_and_ncard_le e).2, ?_⟩
  obtain ⟨hfin, hle⟩ := finite_injurySet_and_ncard_le (R := diagUse) 0
  exact (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hle)

-- Each restraint is eventually constant. The statement supplies no stage from which on it is
-- constant, let alone a computable one.
example (e : ℕ) : ∃ b, ∀ᶠ s in atTop, restraint diagUse e s = some b :=
  exists_eventually_restraint_eq e

/-! ### The approximation to the jump -/

-- If program `e` makes no query and halts on input `e`, its diagonal stage computation converges
-- from some stage on against every finite set, with use `0`; so `g(e, s) = 1` for all
-- sufficiently large `s`, whatever the stages of the construction.
example {e y : ℕ}
    (h : y ∈ Oracle.Single.Code.eval (fun _ => Part.none) (Denumerable.ofNat Oracle.Single.Code e)
      e) :
    ∃ k, (∀ (D : Finset ℕ) (s : ℕ), k ≤ s → diagRun D s e = some ⟨y, 0⟩) ∧
      ∀ s, k ≤ s → jumpApproximation s e = 1 := by
  obtain ⟨k, hk⟩ := Oracle.Single.Code.exists_forall_evaln_eq_some_of_mem_eval_none h
  have hrun (D : Finset ℕ) (s : ℕ) (hs : k ≤ s) : diagRun D s e = some ⟨y, 0⟩ := by
    rw [diagRun_def]
    exact Oracle.Single.Code.evaln_mono hs (hk _)
  exact ⟨k, hrun, fun s hs => jumpApproximation_eq_one_iff.2 (by simp [hrun _ s hs])⟩

-- If program `e` halts on input `e` against no set, then `g(e, s) = 0` at every stage.
example {e : ℕ}
    (h : ∀ A : Set ℕ,
      ¬(Oracle.Single.Code.eval A.oracle (Denumerable.ofNat Oracle.Single.Code e) e).Dom)
    (s : ℕ) : jumpApproximation s e = 0 := by
  classical
  refine jumpApproximation_eq_zero_iff.2 (Option.eq_none_iff_forall_ne_some.2 fun d hd => ?_)
  rw [diagRun_def] at hd
  refine h (stage diagUse s : Set ℕ) (Part.dom_iff_mem.2 ⟨d.output,
    Oracle.Single.Code.evaln_sound hd fun z _ y hy => ?_⟩)
  obtain rfl := Option.some.inj hy
  by_cases hz : z ∈ stage diagUse s <;> simp [Set.oracle_apply, hz]

-- The approximation converges to the characteristic function of the jump of the low simple set,
-- but no modulus of this convergence is computable: one would make the jump computable.
example :
    Approximation.Converges jumpApproximation (lowSimpleSet.jump.indicator 1) ∧
      ∀ m : ℕ → ℕ, Approximation.IsModulus jumpApproximation (lowSimpleSet.jump.indicator 1) m →
        ¬Computable m := by
  refine ⟨converges_jumpApproximation, fun m hm hmc =>
    Set.not_computablePred_mem_jump (Z := lowSimpleSet) ?_⟩
  have hg := hm.computable primrec₂_jumpApproximation.to_comp hmc
  exact (Set.partrec_oracle_iff _).1 (hg.partrec.of_eq fun n => (Set.oracle_apply _ n).symm)
