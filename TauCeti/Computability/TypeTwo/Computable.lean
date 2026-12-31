/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.Computability.TypeTwo.Basic
import TauCeti.Computability.SingleOracle.FiniteUse
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Computability.TuringDegree

/-!
# Type-2 computability and the continuity of computable maps

A map `F : (ℕ → ℕ) → ℕ → ℕ` on Baire space is **Type-2 computable relative to an advice stream**
`p` when one oracle program, run on the join `join p x` of the advice and the input, returns
`F x n` on every input `x` and every output coordinate `n`. The program is fixed before the input,
and the advice before both. The map is **Type-2 computable** when one program computes it from
the oracle `x` alone.

A halting run reads only finitely many oracle values, so its output persists on a cylinder around
the oracle. Hence a map computable relative to some advice is continuous. A Type-2 computable map
is computable relative to every advice: substitute for each query at `z` the query at the odd
address `2 z + 1`, which reads the input inside the join.

Each output stream `F x` of a map computable relative to `p` is Turing reducible to the join of
`p` and `x`, and that of a Type-2 computable map to `x` alone. So a Type-2 computable map sends
computable streams to computable streams, and a constant map is Type-2 computable exactly when its
value is computable: the advice is needed to compute a constant map at a stream that is not
computable.

## Main definitions

* `TauCeti.TypeTwo.ComputesIn p e F`: the program `e` computes `F` from the advice `p`.
* `TauCeti.TypeTwo.Type2ComputableIn p F`: some program computes `F` from the advice `p`.
* `TauCeti.TypeTwo.Type2Computable F`: some program computes `F` from the input alone.

## Main statements

* `TauCeti.TypeTwo.type2Computable_comp_computable`: precomposing the oracle with any computable
  reindexing is Type-2 computable (with `type2Computable_id`, `type2Computable_even`, and
  `type2Computable_odd`).
* `TauCeti.TypeTwo.exists_forall_computesIn_id`: one program computes the identity relative to
  every advice.
* `TauCeti.TypeTwo.exists_forall_computesIn_const`: one program computes every constant map
  relative to its own value.
* `TauCeti.TypeTwo.exists_code_eval_join_left`, `TauCeti.TypeTwo.exists_code_eval_join_right`:
  uniform programs projecting the left and right components of a join.
* `TauCeti.TypeTwo.Type2Computable.type2ComputableIn`: relativization, a Type-2 computable map is
  computable relative to every advice.
* `TauCeti.TypeTwo.join_turingReducible_iff`: the join of two streams is Turing reducible to an
  oracle exactly when both streams are.
* `TauCeti.TypeTwo.Type2ComputableIn.turingReducible_apply`: for a map `F` computable relative to
  `p`, the stream `F x` is Turing reducible to the join of `p` and `x`.
* `TauCeti.TypeTwo.Type2ComputableIn.turingReducible`: a map computable relative to `p` sends
  streams reducible to `p` to streams reducible to `p`.
* `TauCeti.TypeTwo.Type2ComputableIn.continuous`: a map computable relative to some advice is
  continuous.
* `TauCeti.TypeTwo.Type2Computable.computable_apply`: a Type-2 computable map sends computable
  streams to computable streams.
* `TauCeti.TypeTwo.type2ComputableIn_const_iff`: a constant map is computable relative to `p`
  exactly when its value is Turing reducible to `p`.
* `TauCeti.TypeTwo.type2Computable_const_iff`: a constant map is Type-2 computable exactly when
  its value is a computable stream.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, second edition, Mathematical Surveys and
  Monographs 155, American Mathematical Society, 2009, Exercise 3D.21.
* C. Freer, `computable-analysis`, commit `8e75bb7`,
  <https://github.com/cameronfreer/computable-analysis/tree/8e75bb7b52>,
  `ComputableAnalysis/TypeTwo/Continuity.lean`: related work with its own oracle programs,
  `Type2Computable` and `type2Computable_continuous`.
-/

public section

open TauCeti.Oracle.Single
open scoped Computability

namespace TauCeti.TypeTwo

/-- The program `e` computes `F` from the advice `p`: on the oracle `join p x` and the input `n`
it halts with output `F x n`, for every `x` and `n`. -/
def ComputesIn (p : ℕ → ℕ) (e : Code) (F : (ℕ → ℕ) → ℕ → ℕ) : Prop :=
  ∀ x n, Code.eval (join p x : ℕ →. ℕ) e n = Part.some (F x n)

/-- `F` is Type-2 computable relative to the advice `p`: one program computes `F` from `p` on
every input. -/
def Type2ComputableIn (p : ℕ → ℕ) (F : (ℕ → ℕ) → ℕ → ℕ) : Prop :=
  ∃ e : Code, ComputesIn p e F

/-- `F` is Type-2 computable: one program computes `F x n` from the oracle `x`, for every `x` and
`n`. -/
def Type2Computable (F : (ℕ → ℕ) → ℕ → ℕ) : Prop :=
  ∃ e : Code, ∀ (x : ℕ → ℕ) n, Code.eval (x : ℕ →. ℕ) e n = Part.some (F x n)

/-- The defining property of `ComputesIn`: on the oracle `join p x`, the program `e` returns
`F x n` on the input `n`. -/
theorem computesIn_iff {p : ℕ → ℕ} {e : Code} {F : (ℕ → ℕ) → ℕ → ℕ} :
    ComputesIn p e F ↔ ∀ x n, Code.eval (join p x : ℕ →. ℕ) e n = Part.some (F x n) :=
  Iff.rfl

/-- The defining property of `Type2ComputableIn`: some program computes `F` from `p`. -/
theorem type2ComputableIn_iff {p : ℕ → ℕ} {F : (ℕ → ℕ) → ℕ → ℕ} :
    Type2ComputableIn p F ↔ ∃ e : Code, ComputesIn p e F :=
  Iff.rfl

/-- The defining property of `Type2Computable`: some program computes `F x n` from the oracle
`x`. -/
theorem type2Computable_iff {F : (ℕ → ℕ) → ℕ → ℕ} :
    Type2Computable F ↔
      ∃ e : Code, ∀ (x : ℕ → ℕ) n, Code.eval (x : ℕ →. ℕ) e n = Part.some (F x n) :=
  Iff.rfl

/-- Precomposing the oracle with any computable reindexing `f : ℕ → ℕ` is Type-2 computable. -/
theorem type2Computable_comp_computable {f : ℕ → ℕ} (hf : Computable f) :
    Type2Computable (fun (x : ℕ → ℕ) n => x (f n)) := by
  obtain ⟨c, hc⟩ := Code.exists_code_of_computable hf
  exact type2Computable_iff.2 ⟨Code.comp Code.oracle c, fun x n => by
    rw [Code.eval_comp_oracle (hc _ n), PFun.coe_val]⟩

/-- The identity map on Baire space is Type-2 computable. -/
theorem type2Computable_id : Type2Computable (fun x : ℕ → ℕ => x) :=
  type2Computable_iff.2 ⟨Code.oracle, fun x n => by simp [PFun.coe_val]⟩

/-- Taking even addresses is Type-2 computable. -/
theorem type2Computable_even : Type2Computable (fun (x : ℕ → ℕ) k => x (2 * k)) :=
  type2Computable_comp_computable Primrec.nat_double.to_comp

/-- Taking odd addresses is Type-2 computable. -/
theorem type2Computable_odd : Type2Computable (fun (x : ℕ → ℕ) k => x (2 * k + 1)) :=
  type2Computable_comp_computable Primrec.nat_double_succ.to_comp

/-- One program computes the identity relative to every advice: on the input `n` it reads the
join at the odd address `2 n + 1`, which holds the input entry `x n`. -/
theorem exists_forall_computesIn_id : ∃ e : Code, ∀ p, ComputesIn p e fun x => x := by
  obtain ⟨e, he⟩ := type2Computable_iff.1 type2Computable_odd
  exact ⟨e, fun p => computesIn_iff.2 fun x n => by
    rw [he (join p x) n, join_two_mul_add_one]⟩

/-- One program computes every constant map relative to its own value: on the input `n` it reads the
join at the even address `2 n`, which holds the advice entry `a n`. -/
theorem exists_forall_computesIn_const : ∃ e : Code, ∀ a : ℕ → ℕ, ComputesIn a e fun _ => a := by
  obtain ⟨e, he⟩ := type2Computable_iff.1 type2Computable_even
  exact ⟨e, fun a => computesIn_iff.2 fun x n => by
    rw [he (join a x) n, join_two_mul]⟩

/-- One program projects the left stream `a` out of every join `join a x`. -/
theorem exists_code_eval_join_left :
    ∃ e : Code, ∀ a x : ℕ → ℕ, Code.eval (join a x : ℕ →. ℕ) e = (a : ℕ →. ℕ) := by
  obtain ⟨e, he⟩ := exists_forall_computesIn_const
  exact ⟨e, fun a x => funext fun n => (computesIn_iff.1 (he a) x n).trans (PFun.coe_val a n).symm⟩

/-- One program projects the right stream `x` out of every join `join p x`. -/
theorem exists_code_eval_join_right :
    ∃ e : Code, ∀ p x : ℕ → ℕ, Code.eval (join p x : ℕ →. ℕ) e = (x : ℕ →. ℕ) := by
  obtain ⟨e, he⟩ := exists_forall_computesIn_id
  exact ⟨e, fun p x => funext fun n => (computesIn_iff.1 (he p) x n).trans (PFun.coe_val x n).symm⟩

/-- **Relativization.** A Type-2 computable map is computable relative to every advice stream. -/
theorem Type2Computable.type2ComputableIn {F : (ℕ → ℕ) → ℕ → ℕ} (hF : Type2Computable F)
    (p : ℕ → ℕ) : Type2ComputableIn p F := by
  obtain ⟨e, he⟩ := type2Computable_iff.1 hF
  obtain ⟨d, hd⟩ := exists_code_eval_join_right
  exact type2ComputableIn_iff.2
    ⟨e.subst d, computesIn_iff.2 fun x n => by rw [Code.eval_subst, hd p x, he x n]⟩

/-- The first stream of a join is Turing reducible to it: read the join at `2 n`. -/
theorem turingReducible_join_left {p x : ℕ → ℕ} : (p : ℕ →. ℕ) ≤ᵀ (join p x : ℕ →. ℕ) :=
  let ⟨e, he⟩ := exists_code_eval_join_left
  Code.turingReducible_iff_exists_code.2 ⟨e, he p x⟩

/-- The second stream of a join is Turing reducible to it: read the join at `2 n + 1`. -/
theorem turingReducible_join_right {p x : ℕ → ℕ} : (x : ℕ →. ℕ) ≤ᵀ (join p x : ℕ →. ℕ) :=
  let ⟨e, he⟩ := exists_code_eval_join_right
  Code.turingReducible_iff_exists_code.2 ⟨e, he p x⟩

/-- The join of two streams reducible to `f` is reducible to `f`. -/
theorem join_turingReducible {p x : ℕ → ℕ} {f : ℕ →. ℕ} (hp : (p : ℕ →. ℕ) ≤ᵀ f)
    (hx : (x : ℕ →. ℕ) ≤ᵀ f) : (join p x : ℕ →. ℕ) ≤ᵀ f := by
  -- halving the values of `PFun.turingJoin` forgets the side that it records
  refine RecursiveIn.iff_nat.2 <|
    ((RecursiveIn.iff_nat.1 (PFun.turingJoin_turingReducible hp hx)).map_primrec
      (Primrec.nat_iff.1 Primrec.nat_div2)).of_eq fun z => ?_
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' z <;> simp [PFun.coe_val]

/-- The join of two streams is Turing reducible to `f` exactly when both streams are. -/
theorem join_turingReducible_iff {p x : ℕ → ℕ} {f : ℕ →. ℕ} :
    (join p x : ℕ →. ℕ) ≤ᵀ f ↔ (p : ℕ →. ℕ) ≤ᵀ f ∧ (x : ℕ →. ℕ) ≤ᵀ f :=
  ⟨fun h => ⟨turingReducible_join_left.trans h, turingReducible_join_right.trans h⟩,
    fun h => join_turingReducible h.1 h.2⟩

/-- **Computable maps are continuous.** A map computable relative to some advice is continuous. -/
theorem Type2ComputableIn.continuous {p : ℕ → ℕ} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : Type2ComputableIn p F) : Continuous F := by
  obtain ⟨e, he⟩ := type2ComputableIn_iff.1 hF
  rw [computesIn_iff] at he
  refine continuous_iff_forall_exists_cylinder.2 fun x n => ?_
  obtain ⟨m, hm⟩ := Code.exists_cylinder_mem_eval (O := join p x) (e := e) (n := n)
    (by rw [he x n]; exact Part.mem_some _)
  refine ⟨m, fun y hy => ?_⟩
  have := hm (join p y) (PiNat.cylinder_anti _ (by omega) (join_mem_cylinder hy))
  rw [he y n] at this
  exact (Part.mem_some_iff.1 this).symm

/-- Relative to the advice `p`, each output stream `F x` is Turing reducible to the join of `p`
and the input `x`. -/
theorem Type2ComputableIn.turingReducible_apply {p : ℕ → ℕ} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : Type2ComputableIn p F) (x : ℕ → ℕ) :
    TuringReducible (F x : ℕ →. ℕ) (join p x : ℕ →. ℕ) := by
  obtain ⟨e, he⟩ := type2ComputableIn_iff.1 hF
  exact Code.turingReducible_iff_exists_code.2
    ⟨e, funext fun n => (computesIn_iff.1 he x n).trans (PFun.coe_val _ n).symm⟩

/-- **Computable maps preserve reducibility to the advice.** A map computable relative to `p` sends
each stream reducible to `p`, in particular each computable stream, to a stream reducible to `p`. -/
theorem Type2ComputableIn.turingReducible {p : ℕ → ℕ} {F : (ℕ → ℕ) → ℕ → ℕ} {x : ℕ → ℕ}
    (hF : Type2ComputableIn p F) (hx : (x : ℕ →. ℕ) ≤ᵀ (p : ℕ →. ℕ)) :
    (F x : ℕ →. ℕ) ≤ᵀ (p : ℕ →. ℕ) :=
  (hF.turingReducible_apply x).trans (join_turingReducible .rfl hx)

/-- Each output stream `F x` of a Type-2 computable map is Turing reducible to the input `x`. -/
theorem Type2Computable.turingReducible_apply {F : (ℕ → ℕ) → ℕ → ℕ} (hF : Type2Computable F)
    (x : ℕ → ℕ) : TuringReducible (F x : ℕ →. ℕ) (x : ℕ →. ℕ) := by
  obtain ⟨e, he⟩ := type2Computable_iff.1 hF
  exact Code.turingReducible_iff_exists_code.2
    ⟨e, funext fun n => (he x n).trans (PFun.coe_val _ n).symm⟩

/-- A Type-2 computable map sends computable streams to computable streams. -/
theorem Type2Computable.computable_apply {F : (ℕ → ℕ) → ℕ → ℕ} (hF : Type2Computable F)
    {x : ℕ → ℕ} (hx : Computable x) : Computable (F x) :=
  RecursiveIn.partrec_of_oracle (by simpa only [Set.mem_singleton_iff, forall_eq] using hx.partrec)
    (hF.turingReducible_apply x)

/-- The constant map at `a` is computable relative to `p` exactly when `a` is Turing reducible to
`p`. -/
@[simp]
theorem type2ComputableIn_const_iff {p a : ℕ → ℕ} :
    Type2ComputableIn p (fun _ => a) ↔ (a : ℕ →. ℕ) ≤ᵀ (p : ℕ →. ℕ) := by
  refine ⟨fun h => h.turingReducible .rfl, fun h => ?_⟩
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.1 h
  obtain ⟨d, hd⟩ := exists_code_eval_join_left
  exact type2ComputableIn_iff.2
    ⟨c.subst d, computesIn_iff.2 fun x n => by rw [Code.eval_subst, hd p x, hc, PFun.coe_val]⟩

/-- A constant map at the stream `a` is Type-2 computable exactly when `a` is computable. -/
@[simp]
theorem type2Computable_const_iff {a : ℕ → ℕ} :
    Type2Computable (fun _ => a) ↔ Computable a := by
  refine ⟨fun h => h.computable_apply (x := 0) (Computable.const 0), fun ha => ?_⟩
  obtain ⟨c, hc⟩ := Code.exists_code_of_computable ha
  exact type2Computable_iff.2 ⟨c, fun x n => hc _ n⟩

end TauCeti.TypeTwo
