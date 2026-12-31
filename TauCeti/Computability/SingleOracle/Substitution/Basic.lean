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

private theorem primrec_lookup_subst (ctor : Code → Code → Code) (hctor : Primrec₂ ctor) :
    Primrec₂ fun (p : Code × List Code) (cs : Code × Code) =>
      Option.map₂ ctor p.2[encode cs.1]? p.2[encode cs.2]? := by
  have hl : Primrec fun p : (Code × List Code) × (Code × Code) => p.1.2 :=
    snd.comp fst
  have hf := list_getElem?.comp hl (Primrec.encode.comp (fst.comp snd))
  have hg := list_getElem?.comp hl (Primrec.encode.comp (snd.comp snd))
  unfold Option.map₂
  exact (option_bind hf (option_map (hg.comp fst) (hctor.comp (snd.comp fst) snd).to₂).to₂).to₂

-- The proof uses Mathlib's `Primrec.nat_strong_rec`. The recursion table is analogous to the
-- one in `Nat.Partrec.Code.primrec_recOn'` for ordinary programs.
private theorem primrec₂_codeRec
    (f : Code → Code → Code)
    (c0 c1 c2 c3 : Code)
    (bPair bComp bPrec : Code → Code → Code) (uRfind : Code → Code)
    (hbPair : Primrec₂ bPair) (hbComp : Primrec₂ bComp) (hbPrec : Primrec₂ bPrec)
    (huRfind : Primrec uRfind)
    (h0 : ∀ d, f zero d = c0) (h1 : ∀ d, f succ d = c1)
    (h2 : ∀ d, f left d = c2) (h3 : ∀ d, f right d = c3)
    (ho : ∀ d, f oracle d = d)
    (hp : ∀ cf cg d, f (pair cf cg) d = bPair (f cf d) (f cg d))
    (hc : ∀ cf cg d, f (comp cf cg) d = bComp (f cf d) (f cg d))
    (hpr : ∀ cf cg d, f (prec cf cg) d = bPrec (f cf d) (f cg d))
    (hr : ∀ cf d, f (rfind' cf) d = uRfind (f cf d)) :
    Primrec₂ f := by
  let step (p : Code × List Code) : Option Code :=
    Code.casesOn (ofNat Code p.2.length) (some c0) (some c1) (some c2) (some c3) (some p.1)
      (fun cf cg => Option.map₂ bPair p.2[encode cf]? p.2[encode cg]?)
      (fun cf cg => Option.map₂ bComp p.2[encode cf]? p.2[encode cg]?)
      (fun cf cg => Option.map₂ bPrec p.2[encode cf]? p.2[encode cg]?)
      (fun cf => p.2[encode cf]?.map uRfind)
  have hstep : Primrec step :=
    primrec_casesOn ((Primrec.ofNat _).comp (list_length.comp snd))
      (const _) (const _) (const _) (const _) (option_some.comp fst)
      (primrec_lookup_subst _ hbPair) (primrec_lookup_subst _ hbComp)
      (primrec_lookup_subst _ hbPrec)
      (option_map (list_getElem?.comp (snd.comp fst) (Primrec.encode.comp snd))
        (huRfind.comp snd).to₂).to₂
  have h := nat_strong_rec (fun d n => f (ofNat Code n) d) hstep.to₂ ?_
  · exact (h.comp snd (Primrec.encode.comp fst)).to₂.of_eq fun c d => by simp
  · intro d n
    have hencode : Function.Surjective (encode : Code → ℕ) := (Denumerable.eqv Code).surjective
    obtain ⟨c, rfl⟩ := hencode n
    cases c with
    | zero => simp [step, h0]
    | succ => simp [step, h1]
    | left => simp [step, h2]
    | right => simp [step, h3]
    | oracle => simp [step, ho]
    | pair cf cg => simp [step, hp, (encode_lt_pair cf cg).1, (encode_lt_pair cf cg).2]
    | comp cf cg => simp [step, hc, (encode_lt_comp cf cg).1, (encode_lt_comp cf cg).2]
    | prec cf cg => simp [step, hpr, (encode_lt_prec cf cg).1, (encode_lt_prec cf cg).2]
    | rfind' cf => simp [step, hr, encode_lt_rfind']

/-- Query substitution is primitive recursive jointly in the source and query programs. -/
theorem primrec₂_subst : Primrec₂ subst :=
  primrec₂_codeRec subst zero succ left right pair comp prec rfind'
    primrec₂_pair primrec₂_comp primrec₂_prec primrec_rfind'
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)

/-- Parameterized query substitution is primitive recursive jointly in the source and query
programs. -/
theorem primrec₂_substParam : Primrec₂ substParam :=
  primrec₂_codeRec substParam zero (comp succ right) (comp left right) (comp right right)
    pair
    (fun rf rg => comp rf (pair left rg))
    (fun rf rg => comp (prec rf (comp rg repackAssocRight)) repackAssocLeft)
    (fun rf => comp (rfind' (comp rf repackAssocRight)) repackAssocLeft)
    primrec₂_pair
    (primrec₂_comp.comp fst (primrec₂_pair.comp (const left) snd)).to₂
    (primrec₂_comp.comp
      (primrec₂_prec.comp fst (primrec₂_comp.comp snd (const repackAssocRight)))
      (const repackAssocLeft)).to₂
    (primrec₂_comp.comp
      (primrec_rfind'.comp (primrec₂_comp.comp Primrec.id (const repackAssocRight)))
      (const repackAssocLeft))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)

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
