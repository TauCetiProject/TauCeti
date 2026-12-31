/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Code
import TauCeti.Data.PFun.Basic

/-!
# Substitution of an oracle program

`c.subst d` replaces every oracle instruction in `c` with the program `d`. Relative to an
oracle `O`, it computes what `c` computes relative to the partial function computed by `d`
in `O`. `c.substParam d` generalizes this to a parameterized query program `d` taking
`Nat.pair p k`, computing on `Nat.pair p n` what `c` computes on `n` relative to `d.curry p`.
Both compilers preserve divergence for arbitrary partial oracles, and both `subst` and `substParam`
are primitive recursive in both programs.

The semantic closure under substitution is the indexed counterpart of
`Nat.RecursiveIn.subst`. See R. I. Soare, *Recursively Enumerable Sets and Degrees*,
Springer, 1987, Chapter III.1.
-/

public section

open Encodable Denumerable Primrec

namespace TauCeti.Oracle.Single.Code

/-- Replace each oracle instruction in the source program by the supplied query program. -/
def subst : Code → Code → Code
  | zero, _ => zero
  | succ, _ => succ
  | left, _ => left
  | right, _ => right
  | oracle, d => d
  | pair cf cg, d => pair (cf.subst d) (cg.subst d)
  | comp cf cg, d => comp (cf.subst d) (cg.subst d)
  | prec cf cg, d => prec (cf.subst d) (cg.subst d)
  | rfind' cf, d => rfind' (cf.subst d)

@[simp]
theorem zero_subst (d : Code) : zero.subst d = zero := (rfl)
@[simp]
theorem succ_subst (d : Code) : succ.subst d = succ := (rfl)
@[simp]
theorem left_subst (d : Code) : left.subst d = left := (rfl)
@[simp]
theorem right_subst (d : Code) : right.subst d = right := (rfl)
@[simp]
theorem oracle_subst (d : Code) : oracle.subst d = d := (rfl)
@[simp]
theorem pair_subst (cf cg d : Code) :
    (pair cf cg).subst d = pair (cf.subst d) (cg.subst d) := (rfl)

@[simp]
theorem comp_subst (cf cg d : Code) :
    (comp cf cg).subst d = comp (cf.subst d) (cg.subst d) := (rfl)

@[simp]
theorem prec_subst (cf cg d : Code) :
    (prec cf cg).subst d = prec (cf.subst d) (cg.subst d) := (rfl)

@[simp]
theorem rfind'_subst (cf d : Code) : (rfind' cf).subst d = rfind' (cf.subst d) := (rfl)

/-- The oracle instruction is the identity for substitution on the right. -/
@[simp]
theorem subst_oracle (c : Code) : c.subst oracle = c := by
  induction c <;> simp_all

/-- Substituting into the replacement before inserting it gives the same program as
substituting afterward. -/
theorem subst_assoc (c d e : Code) : (c.subst d).subst e = c.subst (d.subst e) := by
  induction c <;> simp_all

/-- Evaluation of a substituted program interprets the source oracle by the query program.
The equality includes divergence, even when the intermediate oracle is partial. -/
@[simp]
theorem eval_subst (O : ℕ →. ℕ) (c d : Code) :
    eval O (c.subst d) = eval (eval O d) c := by
  induction c with
  | zero | succ | left | right | oracle =>
    funext n
    simp
  | pair cf cg hf hg | comp cf cg hf hg =>
    funext n
    simp [hf, hg]
  | prec cf cg hf hg =>
    funext n
    obtain ⟨a, k, rfl⟩ : ∃ a k, n = Nat.pair a k := ⟨_, _, (Nat.pair_unpair n).symm⟩
    simp only [prec_subst]
    induction k with
    | zero => simp only [eval_prec_zero, hf]
    | succ k ih => simp only [eval_prec_succ, ih, hg]
  | rfind' cf hf =>
    funext n
    obtain ⟨a, m, rfl⟩ : ∃ a m, n = Nat.pair a m := ⟨_, _, (Nat.pair_unpair n).symm⟩
    simp only [rfind'_subst, eval_rfind', hf]

private def repackAssocLeft : Code :=
  pair (pair left (comp left right)) (comp right right)

private theorem eval_repackAssocLeft (O : ℕ →. ℕ) (p a k : ℕ) :
    eval O repackAssocLeft (Nat.pair p (Nat.pair a k)) = Part.some (Nat.pair (Nat.pair p a) k) := by
  simp [repackAssocLeft, eval_pair, eval_comp, eval_left, eval_right, Seq.seq, PFun.some_bind]

private def repackAssocRight : Code :=
  pair (comp left left) (pair (comp right left) right)

private theorem eval_repackAssocRight (O : ℕ →. ℕ) (p a k : ℕ) :
    eval O repackAssocRight (Nat.pair (Nat.pair p a) k) =
      Part.some (Nat.pair p (Nat.pair a k)) := by
  simp [repackAssocRight, eval_pair, eval_comp, eval_left, eval_right, Seq.seq, PFun.some_bind]

/-- Parameterized oracle substitution: `c.substParam d` evaluates `c` on input `n` against the
parameterized query program `d.curry p`, taking the paired input `Nat.pair p n`. -/
def substParam : Code → Code → Code
  | zero, _ => zero
  | succ, _ => comp succ right
  | left, _ => comp left right
  | right, _ => comp right right
  | oracle, d => d
  | pair cf cg, d => pair (cf.substParam d) (cg.substParam d)
  | comp cf cg, d => comp (cf.substParam d) (pair left (cg.substParam d))
  | prec cf cg, d =>
    comp (prec (cf.substParam d) (comp (cg.substParam d) repackAssocRight)) repackAssocLeft
  | rfind' cf, d =>
    comp (rfind' (comp (cf.substParam d) repackAssocRight)) repackAssocLeft

/-- `substParam` maps `zero` to `zero`. -/
@[simp]
theorem zero_substParam (d : Code) : zero.substParam d = zero := (rfl)

/-- `substParam` maps `succ` to `comp succ right`. -/
@[simp]
theorem succ_substParam (d : Code) : succ.substParam d = comp succ right := (rfl)

/-- `substParam` maps `left` to `comp left right`. -/
@[simp]
theorem left_substParam (d : Code) : left.substParam d = comp left right := (rfl)

/-- `substParam` maps `right` to `comp right right`. -/
@[simp]
theorem right_substParam (d : Code) : right.substParam d = comp right right := (rfl)

/-- `substParam` replaces `oracle` by the parameterized query program `d`. -/
@[simp]
theorem oracle_substParam (d : Code) : oracle.substParam d = d := (rfl)

/-- `substParam` distributes over `pair`. -/
@[simp]
theorem pair_substParam (cf cg d : Code) :
    (pair cf cg).substParam d = pair (cf.substParam d) (cg.substParam d) := (rfl)

/-- `substParam` preserves the parameter across composition. -/
@[simp]
theorem comp_substParam (cf cg d : Code) :
    (comp cf cg).substParam d = comp (cf.substParam d) (pair left (cg.substParam d)) := (rfl)

/-- `substParam` reassociates arguments around primitive recursion. -/
@[simp]
theorem prec_substParam (cf cg d : Code) :
    (prec cf cg).substParam d =
      comp (prec (cf.substParam d)
        (comp (cg.substParam d) (pair (comp left left) (pair (comp right left) right))))
        (pair (pair left (comp left right)) (comp right right)) := (rfl)

/-- `substParam` reassociates arguments around unbounded search. -/
@[simp]
theorem rfind'_substParam (cf d : Code) :
    (rfind' cf).substParam d =
      comp (rfind' (comp (cf.substParam d)
        (pair (comp left left) (pair (comp right left) right))))
        (pair (pair left (comp left right)) (comp right right)) := (rfl)

/-- Evaluating a parameterized substitution `c.substParam d` on `Nat.pair p n` runs `c` on `n`
against the curried query program `d.curry p`. The equality includes divergence for arbitrary
partial oracles `O`. -/
@[simp]
theorem eval_substParam (O : ℕ →. ℕ) (c d : Code) (p n : ℕ) :
    eval O (c.substParam d) (Nat.pair p n) = eval (eval O (d.curry p)) c n := by
  induction c generalizing n with
  | zero | succ | left | right => simp [substParam, PFun.some_bind]
  | oracle => simp [substParam, eval_curry]
  | pair cf cg hf hg => simp [substParam, hf, hg]
  | comp cf cg hf hg =>
    ext y
    rw [substParam, eval_comp, eval_comp]
    refine Part.mem_bind_iff.trans (Iff.trans ?_ Part.mem_bind_iff.symm)
    simp only [mem_eval_pair, eval_left, Nat.unpair_pair, Part.mem_some_iff, exists_eq_left, hg]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hy⟩ => ⟨a, ha, (hf a) ▸ hy⟩,
      fun ⟨a, ha, hy⟩ => ⟨Nat.pair p a, ⟨a, ha, rfl⟩, (hf a).symm ▸ hy⟩⟩
  | prec cf cg hf hg =>
    obtain ⟨a, k, rfl⟩ : ∃ a k, n = Nat.pair a k := ⟨_, _, (Nat.pair_unpair n).symm⟩
    rw [substParam, eval_comp, eval_repackAssocLeft, PFun.some_bind]
    induction k with
    | zero => rw [eval_prec_zero, eval_prec_zero, hf a]
    | succ k ih =>
      rw [eval_prec_succ, eval_prec_succ, ih]
      simp only [Part.bind_eq_bind]
      congr 1
      funext y
      rw [eval_comp, eval_repackAssocRight, PFun.some_bind, hg]
  | rfind' cf hf =>
    obtain ⟨a, m, rfl⟩ : ∃ a m, n = Nat.pair a m := ⟨_, _, (Nat.pair_unpair n).symm⟩
    rw [substParam, eval_comp, eval_repackAssocLeft, PFun.some_bind, eval_rfind', eval_rfind']
    congr 2
    funext k
    rw [eval_comp, eval_repackAssocRight, PFun.some_bind, hf]

/-- Query substitution is primitive recursive jointly in the source and query programs. -/
theorem primrec₂_subst : Primrec₂ subst := by
  have hbin {f : Code → Code → Code} (hf : Primrec₂ f) :
      Primrec₂ fun (_ : Code × Code) (p : Code × Code × Code × Code) => f p.2.2.1 p.2.2.2 :=
    (hf.comp (fst.comp (snd.comp (snd.comp snd))) (snd.comp (snd.comp (snd.comp snd)))).to₂
  refine (primrec_recOn (c := Prod.fst) fst
    (const zero) (const succ) (const left) (const right) snd
    (hbin primrec₂_pair) (hbin primrec₂_comp) (hbin primrec₂_prec)
    (primrec_rfind'.comp (snd.comp snd)).to₂).to₂.of_eq fun c d => ?_
  induction c <;> simp_all

/-- Parameterized query substitution is primitive recursive jointly in the source and query
programs. -/
theorem primrec₂_substParam : Primrec₂ substParam := by
  let aL : Code := pair (pair left (comp left right)) (comp right right)
  let aR : Code := pair (comp left left) (pair (comp right left) right)
  have hrf : Primrec fun p : (Code × Code) × (Code × Code × Code × Code) => p.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp snd))
  have hrg : Primrec fun p : (Code × Code) × (Code × Code × Code × Code) => p.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp snd))
  refine (primrec_recOn (c := Prod.fst) fst
    (const zero) (const (comp succ right)) (const (comp left right)) (const (comp right right)) snd
    (primrec₂_pair.comp hrf hrg).to₂
    (primrec₂_comp.comp hrf (primrec₂_pair.comp (const left) hrg)).to₂
    (primrec₂_comp.comp (primrec₂_prec.comp hrf (primrec₂_comp.comp hrg (const aR)))
      (const aL)).to₂
    (primrec₂_comp.comp (primrec_rfind'.comp (primrec₂_comp.comp (snd.comp snd) (const aR)))
      (const aL)).to₂).to₂.of_eq fun c d => ?_
  induction c <;> simp_all [aL, aR]

end TauCeti.Oracle.Single.Code

namespace Nat.Partrec.Code

/-- An ordinary program contains no oracle instruction for substitution to replace. -/
@[simp]
theorem toSingleOracleCode_subst (c : Nat.Partrec.Code) (d : TauCeti.Oracle.Single.Code) :
    c.toSingleOracleCode.subst d = c.toSingleOracleCode := by
  induction c <;> rw [toSingleOracleCode_def] <;> simp_all

end Nat.Partrec.Code

namespace TauCeti.Oracle.Single.Code

/-- Substitution commutes with fixing an input, since the constant program makes no query. -/
@[simp]
theorem fixInput_subst (c d : Code) (x : ℕ) :
    (c.fixInput x).subst d = (c.subst d).fixInput x := by
  simp [fixInput_def]

/-- Substitution commutes with parameter specialization, since the program supplying the
parameter makes no query. -/
@[simp]
theorem curry_subst (c d : Code) (a : ℕ) : (c.curry a).subst d = (c.subst d).curry a := by
  simp [curry_def]

end TauCeti.Oracle.Single.Code
