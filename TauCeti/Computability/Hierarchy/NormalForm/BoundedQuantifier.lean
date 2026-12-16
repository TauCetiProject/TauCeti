/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.NormalForm.Substitution
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.GetD
import TauCeti.Data.PFun.Basic

/-!
# Effective bounded quantifiers on arithmetical normal-form codes

This file implements primitive recursive, oracle-independent bounded-quantifier closure operations
on displayed arithmetical normal-form codes (`NormalFormCode`), preserving the quantifier prefix
and semantic validity for every oracle `Z`:

* `NormalFormCode.forallLt`, `NormalFormCode.existsLt`: bind `y < b` in place of the first free
  variable `b`, preserving the quantifier prefix and arity `nf.arity`;
* `NormalFormCode.forallLe`, `NormalFormCode.existsLe`: bind `y ≤ b` in place of the first free
  variable `b`, preserving the quantifier prefix and arity `nf.arity`;
* `NormalFormCode.forallLtBound`, `NormalFormCode.existsLtBound`,
  `NormalFormCode.forallLeBound`, `NormalFormCode.existsLeBound`: bind `y < b xs` and `y ≤ b xs`
  for an arbitrary single-oracle bounding program `b`, preserving the quantifier prefix and
  lowering the arity to `nf.arity - 1`.

Pushing a bounded quantifier inward past an alternating quantifier prefix `p` uses bounded
sequence coding (`ofNat (List ℕ) w`) on the same-polarity quantifier blocks of `p`:
`QuantifierPrefix.adaptForall` replaces each existential witness `w` by `(ofNat (List ℕ) w).getI y`
while leaving universal variables untouched, and dually for `QuantifierPrefix.adaptExists`.

## Main results

* `QuantifierPrefix.eval_forall_lt_iff`, `QuantifierPrefix.eval_exists_lt_iff`: pushing bounded
  quantifiers past any alternating quantifier prefix.
* `QuantifierPrefix.IsClass.exists_lt`, `QuantifierPrefix.IsClass.forall_lt`,
  `QuantifierPrefix.IsClass.exists_le`, `QuantifierPrefix.IsClass.forall_le`: closure of prefix
  pointclasses under bounded quantification.
* `NormalFormCode.primrec_forallLt`, `NormalFormCode.primrec_existsLt`,
  `NormalFormCode.primrec_forallLe`, `NormalFormCode.primrec_existsLe`,
  `NormalFormCode.primrec₂_forallLtBound`, `NormalFormCode.primrec₂_existsLtBound`,
  `NormalFormCode.primrec₂_forallLeBound`, `NormalFormCode.primrec₂_existsLeBound`: primitive
  recursiveness on codes.
* `NormalFormCode.IsValid.*`, `NormalFormCode.evalList_*`, `NormalFormCode.holds_*`: validity
  preservation and semantic equations for all eight operations, valid for every oracle.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter IV.1.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single

namespace TauCeti.ArithmeticalHierarchy

namespace QuantifierPrefix

/-! ### Adapting bound variables for bounded quantifiers -/

/-- Adapt a bound-variable prefix `bs` for pushing `∀ y < b` inward past `p`. Bound variables at
existential positions of `p` (where `(n - i) % 2 = 0` for `p = .sigma n`, `(n - i) % 2 = 1` for
`p = .pi n`) encode finite sequences indexed by `y` via `(ofNat (List ℕ) (bs.getI i)).getI y`,
while universal positions are kept unchanged. -/
def adaptForall (p : QuantifierPrefix) (y : ℕ) (bs : List ℕ) : List ℕ :=
  match p with
  | .zero => bs
  | .sigma n => (List.range bs.length).map fun i =>
      if (n - i) % 2 = 0 then (ofNat (List ℕ) (bs.getI i)).getI y else bs.getI i
  | .pi n => (List.range bs.length).map fun i =>
      if (n - i) % 2 = 1 then (ofNat (List ℕ) (bs.getI i)).getI y else bs.getI i

/-- Adapt a bound-variable prefix `bs` for pushing `∃ y < b` inward past `p`, dual to
`adaptForall`. -/
def adaptExists (p : QuantifierPrefix) (y : ℕ) (bs : List ℕ) : List ℕ :=
  p.dual.adaptForall y bs

/-- `adaptForall` leaves bound variables unchanged at depth zero. -/
@[simp]
theorem adaptForall_zero (y : ℕ) (bs : List ℕ) : adaptForall .zero y bs = bs := (rfl)

/-- `adaptExists` leaves bound variables unchanged at depth zero. -/
@[simp] theorem adaptExists_zero (y : ℕ) (bs : List ℕ) : adaptExists .zero y bs = bs := by
  rw [adaptExists, dual_zero, adaptForall_zero]

/-- Dualizing the prefix exchanges `adaptForall` with `adaptExists`. -/
@[simp] theorem adaptForall_dual (p : QuantifierPrefix) (y : ℕ) (bs : List ℕ) :
    p.dual.adaptForall y bs = p.adaptExists y bs := (rfl)

/-- Dualizing the prefix exchanges `adaptExists` with `adaptForall`. -/
@[simp] theorem adaptExists_dual (p : QuantifierPrefix) (y : ℕ) (bs : List ℕ) :
    p.dual.adaptExists y bs = p.adaptForall y bs := by rw [adaptExists, dual_dual]

/-- `adaptForall` preserves the length of the bound-variable list. -/
@[simp] theorem length_adaptForall (p : QuantifierPrefix) (y : ℕ) (bs : List ℕ) :
    (p.adaptForall y bs).length = bs.length := by cases p <;> simp [adaptForall]

/-- `adaptExists` preserves the length of the bound-variable list. -/
@[simp] theorem length_adaptExists (p : QuantifierPrefix) (y : ℕ) (bs : List ℕ) :
    (p.adaptExists y bs).length = bs.length := by rw [adaptExists, length_adaptForall]

/-- On a singleton bound variable under `sigma 0`, `adaptForall` indexes the coded sequence at `y`.
-/
@[simp] theorem adaptForall_sigma_zero_singleton (y w : ℕ) :
    adaptForall (.sigma 0) y [w] = [(ofNat (List ℕ) w).getI y] := by simp [adaptForall]

/-- On a singleton bound variable under `pi 0`, `adaptForall` keeps `w` unchanged. -/
@[simp] theorem adaptForall_pi_zero_singleton (y w : ℕ) :
    adaptForall (.pi 0) y [w] = [w] := by simp [adaptForall]

private theorem adaptForall_succ_branch {n y w r₁ r₂ : ℕ} {bs : List ℕ} (hbs : bs.length = n + 1)
    (hpar : ∀ i < n + 1, ((n + 1 - i) % 2 = r₁ ↔ (n - i) % 2 = r₂)) :
    (List.range (bs ++ [w]).length).map (fun i =>
        if (n + 1 - i) % 2 = r₁ then (ofNat (List ℕ) ((bs ++ [w]).getI i)).getI y
        else (bs ++ [w]).getI i) =
      (List.range bs.length).map (fun i =>
          if (n - i) % 2 = r₂ then (ofNat (List ℕ) (bs.getI i)).getI y else bs.getI i) ++
        [if 0 = r₁ then (ofNat (List ℕ) w).getI y else w] := by
  rw [List.length_append, List.length_cons, List.length_nil, hbs, List.range_succ, List.map_append]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have hi' : i < n + 1 := List.mem_range.1 hi
    rw [List.getI_append bs [w] i (by omega)]
    simp [hpar i hi']
  · simp [List.getI_append_right bs [w] (n + 1) (by omega), hbs]

/-- Inductive step of `adaptForall` for `sigma (n + 1)`: the outermost existential variable `w` is
indexed at `y`, and the remaining `n + 1` inner variables follow `pi n`. -/
theorem adaptForall_sigma_succ_append {n y w : ℕ} {bs : List ℕ} (hbs : bs.length = n + 1) :
    adaptForall (.sigma (n + 1)) y (bs ++ [w]) =
      adaptForall (.pi n) y bs ++ [(ofNat (List ℕ) w).getI y] := by
  simpa [adaptForall] using adaptForall_succ_branch (r₁ := 0) (r₂ := 1) hbs fun _ _ => by omega

/-- Inductive step of `adaptForall` for `pi (n + 1)`: the outermost universal variable `w` is
kept unchanged, and the remaining `n + 1` inner variables follow `sigma n`. -/
theorem adaptForall_pi_succ_append {n y w : ℕ} {bs : List ℕ} (hbs : bs.length = n + 1) :
    adaptForall (.pi (n + 1)) y (bs ++ [w]) =
      adaptForall (.sigma n) y bs ++ [w] := by
  simpa [adaptForall] using adaptForall_succ_branch (r₁ := 1) (r₂ := 0) hbs fun _ _ => by omega

private theorem primrec_adaptBranch (rem : ℕ) :
    Primrec₂ (fun t : ℕ × List ℕ => fun n : ℕ =>
      (List.range t.2.length).map fun i =>
        if (n - i) % 2 = rem then (ofNat (List ℕ) (t.2.getI i)).getI t.1 else t.2.getI i) := by
  have hcond : PrimrecRel fun (p : (ℕ × List ℕ) × ℕ) (i : ℕ) => (p.2 - i) % 2 = rem :=
    Primrec.eq.comp (Primrec.nat_mod.comp
      (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) (Primrec.const 2))
      (Primrec.const rem)
  have hthen : Primrec₂ fun (p : (ℕ × List ℕ) × ℕ) (i : ℕ) =>
      (ofNat (List ℕ) (p.1.2.getI i)).getI p.1.1 :=
    (Primrec.list_getI.comp ((Primrec.ofNat (List ℕ)).comp (Primrec.list_getI.comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to₂
  have helse : Primrec₂ fun (p : (ℕ × List ℕ) × ℕ) (i : ℕ) => p.1.2.getI i :=
    (Primrec.list_getI.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂
  exact (Primrec.list_map (Primrec.list_range.comp
    (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.ite hcond hthen helse).to₂).to₂

/-- `adaptForall` is primitive recursive in `(p, y, bs)`. -/
theorem primrec_adaptForall :
    Primrec fun t : QuantifierPrefix × ℕ × List ℕ => t.1.adaptForall t.2.1 t.2.2 :=
  (primrec_casesOn Primrec.fst (Primrec.snd.comp Primrec.snd)
    ((primrec_adaptBranch 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
    ((primrec_adaptBranch 1).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).of_eq fun t => by
    cases t.1 <;> rfl

/-- `adaptExists` is primitive recursive in `(p, y, bs)`. -/
theorem primrec_adaptExists :
    Primrec fun t : QuantifierPrefix × ℕ × List ℕ => t.1.adaptExists t.2.1 t.2.2 :=
  primrec_adaptForall.comp ((primrec_dual.comp Primrec.fst).pair Primrec.snd)

/-! ### Pushing bounded quantifiers past alternating prefixes -/

-- Finite-domain choice: exchanging `∀ y < b` and `∃ w` using `ofNat (List ℕ) w`.
private theorem forall_lt_exists_iff {b : ℕ} {P : ℕ → ℕ → Prop} :
    (∃ w : ℕ, ∀ y < b, P y ((ofNat (List ℕ) w).getI y)) ↔ ∀ y < b, ∃ w : ℕ, P y w := by
  classical
  refine ⟨fun ⟨w, hw⟩ y hy => ⟨(ofNat (List ℕ) w).getI y, hw y hy⟩, fun hP => ?_⟩
  let f : ℕ → ℕ := fun y => if hy : y < b then (hP y hy).choose else 0
  refine ⟨encode ((List.range b).map f), fun y hy => ?_⟩
  have hget : (ofNat (List ℕ) (encode ((List.range b).map f))).getI y = f y := by
    rw [ofNat_encode, List.getI_eq_getElem _ (by simp [hy])]
    simp
  rw [hget]
  simpa [f, hy] using (hP y hy).choose_spec

private theorem eval_forall_lt_step (p q : QuantifierPrefix) (b : ℕ)
    (R : ℕ → List ℕ → Prop) (ts : ℕ → List ℕ) (w : ℕ) (xs : List ℕ) (f : ℕ → ℕ)
    (hp : p.depth = q.depth + 1)
    (hadapt : ∀ y (bs : List ℕ), bs.length = q.depth →
      p.adaptForall y (bs ++ [w]) = q.adaptForall y bs ++ [f y])
    (ih : ∀ (ts' : ℕ → List ℕ) (xs' : List ℕ),
      q.Eval (fun l => ∀ y < b, R y (q.adaptForall y (l.take q.depth) ++ ts' y)) xs' ↔
        ∀ y < b, q.Eval (R y) (ts' y)) :
    q.Eval (fun l => ∀ y < b, R y (p.adaptForall y (l.take p.depth) ++ ts y)) (w :: xs) ↔
      ∀ y < b, q.Eval (R y) (f y :: ts y) := by
  refine (eval_congr_append fun bs hbs => ?_).trans (ih (fun y => f y :: ts y) (w :: xs))
  have htake : (bs ++ w :: xs).take p.depth = bs ++ [w] := by
    have h1 := List.take_append (i := p.depth) (l₁ := bs) (l₂ := w :: xs)
    rw [h1, hp, hbs, Nat.add_sub_cancel_left,
      List.take_of_length_le (Nat.le_succ_of_le hbs.le)]
    simp
  simp only [htake, hadapt _ bs hbs, List.take_left' hbs, List.append_assoc, List.cons_append,
    List.nil_append]

/-- Pushing a bounded universal quantifier `∀ y < b` inward past any alternating quantifier prefix
`p` using `p.adaptForall`. -/
theorem eval_forall_lt_iff (p : QuantifierPrefix) (b : ℕ) (R : ℕ → List ℕ → Prop)
    (ts : ℕ → List ℕ) (xs : List ℕ) :
    p.Eval (fun l => ∀ y < b, R y (p.adaptForall y (l.take p.depth) ++ ts y)) xs ↔
      ∀ y < b, p.Eval (R y) (ts y) := by
  induction p using eval_induction generalizing ts xs with
  | zero => simp
  | sigma_zero =>
    simp only [eval_sigma_zero, depth_sigma, Nat.zero_add, List.take_succ_cons, List.take_zero,
      adaptForall_sigma_zero_singleton, List.singleton_append]
    exact forall_lt_exists_iff (P := fun y x => R y (x :: ts y))
  | pi_zero =>
    simp only [eval_pi_zero, depth_pi, Nat.zero_add, List.take_succ_cons, List.take_zero,
      adaptForall_pi_zero_singleton, List.singleton_append]
    exact ⟨fun h y hy w => h w y hy, fun h w y hy => h y hy w⟩
  | sigma_succ n ih =>
    simp only [eval_sigma_succ]
    refine (exists_congr fun w => eval_forall_lt_step (.sigma (n + 1)) (.pi n) b R ts w xs
      (fun y => (ofNat (List ℕ) w).getI y) (by simp)
      (fun _ _ hbs => adaptForall_sigma_succ_append (by simpa [depth_pi] using hbs)) ih).trans
      (forall_lt_exists_iff (P := fun y x => Eval (.pi n) (R y) (x :: ts y)))
  | pi_succ n ih =>
    simp only [eval_pi_succ]
    refine (forall_congr' fun w => eval_forall_lt_step (.pi (n + 1)) (.sigma n) b R ts w xs
      (fun _ => w) (by simp)
      (fun _ _ hbs => adaptForall_pi_succ_append (by simpa [depth_sigma] using hbs)) ih).trans ?_
    exact ⟨fun h y hy w => h w y hy, fun h w y hy => h y hy w⟩

/-- Pushing a bounded existential quantifier `∃ y < b` inward past any alternating quantifier
prefix `p` using `p.adaptExists`. -/
theorem eval_exists_lt_iff (p : QuantifierPrefix) (b : ℕ) (R : ℕ → List ℕ → Prop)
    (ts : ℕ → List ℕ) (xs : List ℕ) :
    p.Eval (fun l => ∃ y < b, R y (p.adaptExists y (l.take p.depth) ++ ts y)) xs ↔
      ∃ y < b, p.Eval (R y) (ts y) := by
  classical
  have h := eval_forall_lt_iff p.dual b (fun y l => ¬R y l) ts xs
  have hlhs :
      p.dual.Eval (fun l => ∀ y < b, ¬R y (p.dual.adaptForall y (l.take p.dual.depth) ++ ts y))
        xs ↔ ¬p.Eval (fun l => ∃ y < b, R y (p.adaptExists y (l.take p.depth) ++ ts y)) xs :=
    (eval_congr fun l => by simp).trans (not_eval_iff _ _ _).symm
  have hrhs :
      (∀ y < b, p.dual.Eval (fun l => ¬R y l) (ts y)) ↔ ¬∃ y < b, p.Eval (R y) (ts y) := by
    simp only [← not_eval_iff]; push Not; rfl
  exact not_iff_not.1 (hlhs.symm.trans (h.trans hrhs))

/-! ### Bounded-quantifier closure for prefix pointclasses -/

private theorem IsClass.closure_lt_le {Z : Set ℕ} {p : QuantifierPrefix} {α : Type*} [Primcodable α]
    {r : α × ℕ → Prop} (q : α → Prop)
    (hz : IsSigma Z 0 r → IsSigma Z 0 q)
    (hs : ∀ n, IsSigma Z (n + 1) r → IsSigma Z (n + 1) q)
    (hp : ∀ n, IsPi Z (n + 1) r → IsPi Z (n + 1) q)
    (hr : p.IsClass Z r) : p.IsClass Z q := by
  cases p with
  | zero => exact isClass_zero.2 (hz (isClass_zero.1 hr))
  | sigma n => exact isClass_sigma.2 (hs n (isClass_sigma.1 hr))
  | pi n => exact isClass_pi.2 (hp n (isClass_pi.1 hr))

/-- Every prefix pointclass is closed under strict bounded existential quantification with an
oracle-computable bound. -/
theorem IsClass.exists_lt {Z : Set ℕ} {p : QuantifierPrefix} {α : Type*} [Primcodable α]
    {r : α × ℕ → Prop} (hr : p.IsClass Z r) {b : α → ℕ} (hb : ComputableIn {Z.oracle} b) :
    p.IsClass Z (fun x => ∃ y < b x, r (x, y)) :=
  hr.closure_lt_le _ (·.exists_lt hb) (fun _ h => h.exists_lt hb) (fun _ h => h.exists_lt hb)

/-- Every prefix pointclass is closed under strict bounded universal quantification with an
oracle-computable bound. -/
theorem IsClass.forall_lt {Z : Set ℕ} {p : QuantifierPrefix} {α : Type*} [Primcodable α]
    {r : α × ℕ → Prop} (hr : p.IsClass Z r) {b : α → ℕ} (hb : ComputableIn {Z.oracle} b) :
    p.IsClass Z (fun x => ∀ y < b x, r (x, y)) :=
  hr.closure_lt_le _ (·.forall_lt hb) (fun _ h => h.forall_lt hb) (fun _ h => h.forall_lt hb)

/-- Every prefix pointclass is closed under non-strict bounded existential quantification with an
oracle-computable bound. -/
theorem IsClass.exists_le {Z : Set ℕ} {p : QuantifierPrefix} {α : Type*} [Primcodable α]
    {r : α × ℕ → Prop} (hr : p.IsClass Z r) {b : α → ℕ} (hb : ComputableIn {Z.oracle} b) :
    p.IsClass Z (fun x => ∃ y ≤ b x, r (x, y)) :=
  hr.closure_lt_le _ (·.exists_le hb) (fun _ h => h.exists_le hb) (fun _ h => h.exists_le hb)

/-- Every prefix pointclass is closed under non-strict bounded universal quantification with an
oracle-computable bound. -/
theorem IsClass.forall_le {Z : Set ℕ} {p : QuantifierPrefix} {α : Type*} [Primcodable α]
    {r : α × ℕ → Prop} (hr : p.IsClass Z r) {b : α → ℕ} (hb : ComputableIn {Z.oracle} b) :
    p.IsClass Z (fun x => ∀ y ≤ b x, r (x, y)) :=
  hr.closure_lt_le _ (·.forall_le hb) (fun _ h => h.forall_le hb) (fun _ h => h.forall_le hb)

end QuantifierPrefix

namespace NormalFormCode

/-! ### Bounded matrix-loop combinators -/

private def adaptList (p : QuantifierPrefix) (l : List ℕ) (y : ℕ) : List ℕ :=
  p.adaptForall y (l.take p.depth) ++ y :: (l.drop p.depth).tail

private theorem length_adaptList {p : QuantifierPrefix} {l : List ℕ} {a y : ℕ}
    (hl : l.length = p.depth + a) (hy : y < (l.drop p.depth).headI) :
    (adaptList p l y).length = p.depth + a := by
  have hne : l.drop p.depth ≠ [] := fun hnil => by simp [hnil] at hy
  have hdrop : (l.drop p.depth).length = 1 + (l.drop p.depth).tail.length := by
    cases hd : l.drop p.depth with
    | nil => exact (hne hd).elim
    | cons _ tl => simp; omega
  have htake : (l.take p.depth).length = p.depth := by simp [hl]
  have hsum : (l.take p.depth).length + (l.drop p.depth).length = p.depth + a := by simp [hl]
  simp [adaptList, htake]
  omega

private theorem primrec_headDrop : Primrec₂ fun (d : ℕ) (l : List ℕ) => (l.drop d).headI :=
  (Primrec.list_headI.comp Primrec.list_drop).to₂

private theorem primrec_adaptList :
    Primrec₂ fun (p : QuantifierPrefix) (q : List ℕ × ℕ) => adaptList p q.1 q.2 :=
  (Primrec.list_append.comp
    (QuantifierPrefix.primrec_adaptForall.comp
      (Primrec.fst.pair
        ((Primrec.snd.comp Primrec.snd).pair
          (Primrec.list_take.comp (QuantifierPrefix.primrec_depth.comp Primrec.fst)
            (Primrec.fst.comp Primrec.snd)))))
    (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_tail.comp
        (Primrec.list_drop.comp (QuantifierPrefix.primrec_depth.comp Primrec.fst)
          (Primrec.fst.comp Primrec.snd))))).to₂

-- `Nat.pair d (encode l) ↦ (l.drop d).headI`.
private noncomputable def headDropBase : Code :=
  (Code.exists_code_of_computable₂ primrec_headDrop.to_comp).choose

-- `Nat.pair (encode p) (Nat.pair (encode l) y) ↦ encode (adaptList p l y)`.
private noncomputable def adaptListBase : Code :=
  (Code.exists_code_of_computable₂ primrec_adaptList.to_comp).choose

private theorem eval_headDropBase (O : ℕ →. ℕ) (d : ℕ) (l : List ℕ) :
    Code.eval O headDropBase (Nat.pair d (encode l)) = Part.some (l.drop d).headI := by
  simpa [headDropBase] using
    (Code.exists_code_of_computable₂ primrec_headDrop.to_comp).choose_spec O d l

private theorem eval_adaptListBase (O : ℕ →. ℕ) (p : QuantifierPrefix) (l : List ℕ) (y : ℕ) :
    Code.eval O adaptListBase (Nat.pair (encode p) (Nat.pair (encode l) y)) =
      Part.some (encode (adaptList p l y)) := by
  simpa [adaptListBase, encode_prod_val] using
    (Code.exists_code_of_computable₂ primrec_adaptList.to_comp).choose_spec O p (l, y)

private noncomputable def boundedLoopCode (init : Code) (combine : Code → Code → Code)
    (p : QuantifierPrefix) (c : Code) : Code :=
  let step := combine (Code.comp .right .right)
    (Code.comp c (Code.comp (Code.curry adaptListBase (encode p))
      (Code.pair .left (Code.comp .left .right))))
  Code.comp (Code.prec init step)
    (Code.pair (Code.pair .left .right) (Code.curry headDropBase p.depth))

private theorem primrec₂_boundedLoopCode {init : Code} {combine : Code → Code → Code}
    (hcomb : Primrec₂ combine) : Primrec₂ (boundedLoopCode init combine) := by
  have hstep : Primrec₂ fun (p : QuantifierPrefix) (c : Code) =>
      combine (Code.comp .right .right)
        (Code.comp c (Code.comp (Code.curry adaptListBase (encode p))
          (Code.pair .left (Code.comp .left .right)))) :=
    (hcomb.comp (Primrec.const (Code.comp .right .right))
      (Code.primrec₂_comp.comp Primrec.snd
        (Code.primrec₂_comp.comp
          ((Code.primrec₂_curry.comp (Primrec.const adaptListBase) Primrec.encode).comp Primrec.fst)
          (Primrec.const (Code.pair .left (Code.comp .left .right)))))).to₂
  exact (Code.primrec₂_comp.comp
    (Code.primrec₂_prec.comp (Primrec.const init) hstep)
    (Code.primrec₂_pair.comp (Primrec.const (Code.pair .left .right))
      ((Code.primrec₂_curry.comp (Primrec.const headDropBase) Primrec.id).comp
        (QuantifierPrefix.primrec_depth.comp Primrec.fst)))).to₂

private theorem eval_prec_boundedLoop {O : ℕ →. ℕ} {init : Code} {combine : Code → Code → Code}
    {initB : Bool} {fb : Bool → Bool → Bool}
    (hinit : ∀ O a, Code.eval O init a = Part.some (encode initB))
    (hcomb : ∀ (O : ℕ →. ℕ) (c₁ c₂ : Code) (n : ℕ) (b₁ b₂ : Bool),
      encode b₁ ∈ Code.eval O c₁ n → encode b₂ ∈ Code.eval O c₂ n →
      Code.eval O (combine c₁ c₂) n = Part.some (encode (fb b₁ b₂)))
    (p : QuantifierPrefix) (c : Code) (l : List ℕ) (v : ℕ → Bool) (acc : ℕ → Bool)
    (hacc0 : acc 0 = initB) (haccS : ∀ k, acc (k + 1) = fb (acc k) (v k)) (m : ℕ)
    (hv : ∀ y < m, encode (v y) ∈ Code.eval O c (encode (adaptList p l y))) :
    ∀ k ≤ m,
      Code.eval O (Code.prec init (combine (Code.comp .right .right)
        (Code.comp c (Code.comp (Code.curry adaptListBase (encode p))
          (Code.pair .left (Code.comp .left .right)))))) (Nat.pair (encode l) k) =
        Part.some (encode (acc k)) := by
  intro k hk
  induction k with
  | zero => simp [Code.eval_prec_zero, hinit, hacc0]
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    let arg := Nat.pair (encode l) (Nat.pair k (encode (acc k)))
    have hacc : encode (acc k) ∈ Code.eval O (Code.comp .right .right) arg := by
      simp [arg, Code.eval_comp, Code.eval_right]
    have hcur : encode (v k) ∈ Code.eval O (Code.comp c (Code.comp
        (Code.curry adaptListBase (encode p)) (Code.pair .left (Code.comp .left .right)))) arg := by
      have hleft : Code.eval O .left arg = Part.some (encode l) := by simp [arg, Code.eval_left]
      have hidx : Code.eval O (Code.comp .left .right) arg = Part.some k := by
        simp [arg, Code.eval_comp, Code.eval_right, Code.eval_left]
      rw [Code.eval_comp, Code.eval_comp, Code.eval_pair_of_left_eq_some hleft, hidx,
        Part.map_some, PFun.some_bind, Code.eval_curry, eval_adaptListBase, PFun.some_bind]
      exact hv k hk
    rw [Code.eval_prec_succ, hprev]
    simp [arg, hcomb O _ _ _ _ _ hacc hcur, haccS]

private theorem eval_boundedLoopCode {O : ℕ →. ℕ} {init : Code} {combine : Code → Code → Code}
    {initB : Bool} {fb : Bool → Bool → Bool}
    (hinit : ∀ O a, Code.eval O init a = Part.some (encode initB))
    (hcomb : ∀ (O : ℕ →. ℕ) (c₁ c₂ : Code) (n : ℕ) (b₁ b₂ : Bool),
      encode b₁ ∈ Code.eval O c₁ n → encode b₂ ∈ Code.eval O c₂ n →
      Code.eval O (combine c₁ c₂) n = Part.some (encode (fb b₁ b₂)))
    (p : QuantifierPrefix) (c : Code) (l : List ℕ) (v : ℕ → Bool) (acc : ℕ → Bool)
    (hacc0 : acc 0 = initB) (haccS : ∀ k, acc (k + 1) = fb (acc k) (v k))
    (hv : ∀ y < (l.drop p.depth).headI, encode (v y) ∈ Code.eval O c (encode (adaptList p l y))) :
    Code.eval O (boundedLoopCode init combine p c) (encode l) =
      Part.some (encode (acc (l.drop p.depth).headI)) := by
  rw [boundedLoopCode, Code.eval_comp,
    Code.eval_pair_of_left_eq_some (Code.eval_pair_left_right _), Code.eval_curry,
    eval_headDropBase, Part.map_some, PFun.some_bind]
  exact eval_prec_boundedLoop hinit hcomb p c l v acc hacc0 haccS _ hv _ le_rfl

private theorem holds_of_evalList_bound {Z : Set ℕ} {nf nf' : NormalFormCode}
    (har : nf'.arity = nf.arity) (ha : nf.arity ≠ 0) (x : Fin nf'.arity → ℕ)
    (P : ℕ → (ℕ → Prop) → Prop)
    (heval : ∀ (b : ℕ) (xs : List ℕ), (b :: xs).length = nf.arity →
      (nf'.EvalList Z (b :: xs) ↔ P b (fun y => nf.EvalList Z (y :: xs)))) :
    nf'.Holds Z x ↔
      P (x ⟨0, by rw [har]; exact Nat.pos_of_ne_zero ha⟩) fun y =>
        nf.Holds Z (Function.update (x ∘ Fin.cast har.symm) ⟨0, Nat.pos_of_ne_zero ha⟩ y) := by
  have hk : 0 < nf.arity := Nat.pos_of_ne_zero ha
  let x' : Fin nf.arity → ℕ := x ∘ Fin.cast har.symm
  have hcast : List.ofFn x = List.ofFn x' := List.ofFn_congr har x
  have hcons : List.ofFn x' = x' ⟨0, hk⟩ :: (List.ofFn x').tail := by
    cases h : List.ofFn x' with
    | nil => have hlen := congrArg List.length h; simp at hlen; omega
    | cons a tl =>
      have ha' : a = x' ⟨0, hk⟩ := by
        have := congrArg (fun l => l[0]?) h
        simpa [List.getElem?_ofFn, hk] using this.symm
      simp [ha']
  have hupd (y : ℕ) : List.ofFn (Function.update x' ⟨0, hk⟩ y) = y :: (List.ofFn x').tail := by
    refine List.ext_getElem (by simp; omega) fun i hi₁ _ => ?_
    cases i with
    | zero => simp
    | succ i =>
      have _hlt : i + 1 < nf.arity := by simpa using hi₁
      simp [List.getElem_tail, Fin.ext_iff]
  have hx' : x ∘ Fin.cast har.symm = x' := rfl
  rw [holds_iff, hcast, hcons, heval _ _ (by simp [← hcons])]
  simp only [holds_iff, hx', hupd]
  rfl

private theorem holds_of_evalList_codeBound {Z : Set ℕ} {nf nf' : NormalFormCode}
    (har : nf'.arity + 1 = nf.arity) (x : Fin nf'.arity → ℕ)
    (P : (ℕ → Prop) → Prop)
    (heval : nf'.EvalList Z (List.ofFn x) ↔ P fun y => nf.EvalList Z (y :: List.ofFn x)) :
    nf'.Holds Z x ↔ P fun y => nf.Holds Z (Fin.cons y x ∘ Fin.cast har.symm) := by
  rw [holds_iff, heval]
  simp only [holds_iff, Function.comp_def, ← List.ofFn_congr har (Fin.cons _ x), List.ofFn_cons]

/-! ### Variable-bound strict bounded quantifiers -/

/-- Effective strict bounded universal quantification `∀ y < b`: keeps the quantifier prefix and
arity of `nf`, replacing the first free variable `b` by the bound on `y`. -/
noncomputable def forallLt (nf : NormalFormCode) : NormalFormCode :=
  ⟨nf.quantifiers, nf.arity,
    boundedLoopCode (Code.comp .succ .zero) Code.boolAnd nf.quantifiers nf.matrix⟩

/-- Effective strict bounded existential quantification `∃ y < b`: keeps the quantifier prefix
and arity of `nf`, replacing the first free variable `b` by the bound on `y`. -/
noncomputable def existsLt (nf : NormalFormCode) : NormalFormCode :=
  ⟨nf.quantifiers, nf.arity,
    boundedLoopCode .zero Code.boolOr nf.quantifiers.dual nf.matrix⟩

/-- `forallLt` preserves the quantifier prefix. -/
@[simp] theorem quantifiers_forallLt (nf : NormalFormCode) :
    nf.forallLt.quantifiers = nf.quantifiers := (rfl)

/-- `forallLt` preserves the free-variable arity. -/
@[simp] theorem arity_forallLt (nf : NormalFormCode) : nf.forallLt.arity = nf.arity := (rfl)

/-- `existsLt` preserves the quantifier prefix. -/
@[simp] theorem quantifiers_existsLt (nf : NormalFormCode) :
    nf.existsLt.quantifiers = nf.quantifiers := (rfl)

/-- `existsLt` preserves the free-variable arity. -/
@[simp] theorem arity_existsLt (nf : NormalFormCode) : nf.existsLt.arity = nf.arity := (rfl)

/-- Strict bounded universal quantification is primitive recursive on normal-form codes. -/
theorem primrec_forallLt : Primrec forallLt :=
  primrec_mk.comp (primrec_quantifiers.pair (primrec_arity.pair
    ((primrec₂_boundedLoopCode Code.primrec₂_boolAnd).comp primrec_quantifiers primrec_matrix)))

/-- Strict bounded existential quantification is primitive recursive on normal-form codes. -/
theorem primrec_existsLt : Primrec existsLt :=
  primrec_mk.comp (primrec_quantifiers.pair (primrec_arity.pair
    ((primrec₂_boundedLoopCode Code.primrec₂_boolOr).comp
      (QuantifierPrefix.primrec_dual.comp primrec_quantifiers) primrec_matrix)))

-- Shared matrix evaluation for `forallLt` and `existsLt` via `eval_boundedLoopCode`.
private theorem IsValid.eval_loop_matrix {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    (init : Code) {combine : Code → Code → Code} (initB : Bool) {fb : Bool → Bool → Bool}
    (hinit : ∀ O a, Code.eval O init a = Part.some (encode initB))
    (hcomb : ∀ (O : ℕ →. ℕ) (c₁ c₂ : Code) (n : ℕ) (b₁ b₂ : Bool),
      encode b₁ ∈ Code.eval O c₁ n → encode b₂ ∈ Code.eval O c₂ n →
      Code.eval O (combine c₁ c₂) n = Part.some (encode (fb b₁ b₂)))
    (acc : (ℕ → Bool) → ℕ → Bool)
    (hacc0 : ∀ v, acc v 0 = initB) (haccS : ∀ v k, acc v (k + 1) = fb (acc v k) (v k))
    (p : QuantifierPrefix) (hp : p.depth = nf.quantifiers.depth)
    {l : List ℕ} (hl : l.length = nf.quantifiers.depth + nf.arity) :
    ∃ v : ℕ → Bool,
      (∀ y < (l.drop p.depth).headI,
        encode (v y) ∈ Code.eval Z.oracle nf.matrix (encode (adaptList p l y))) ∧
      Code.eval Z.oracle (boundedLoopCode init combine p nf.matrix) (encode l) =
        Part.some (encode (acc v (l.drop p.depth).headI)) := by
  classical
  have hmat : ∀ y < (l.drop p.depth).headI,
      ∃ b : Bool, encode b ∈ Code.eval Z.oracle nf.matrix (encode (adaptList p l y)) :=
    fun y hy => isValid_iff.1 h (adaptList p l y) (by rw [length_adaptList (hp.symm ▸ hl) hy, hp])
  let v : ℕ → Bool := fun y => if hy : y < (l.drop p.depth).headI then (hmat y hy).choose else false
  have hv : ∀ y < (l.drop p.depth).headI,
      encode (v y) ∈ Code.eval Z.oracle nf.matrix (encode (adaptList p l y)) :=
    fun y hy => by simpa [v, hy] using (hmat y hy).choose_spec
  exact ⟨v, hv, eval_boundedLoopCode hinit hcomb p nf.matrix l v (acc v) (hacc0 v) (haccS v) hv⟩

private theorem IsValid.eval_forallLt_matrix {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    {l : List ℕ} (hl : l.length = nf.quantifiers.depth + nf.arity) :
    ∃ v : ℕ → Bool,
      (∀ y < (l.drop nf.quantifiers.depth).headI,
        encode (v y) ∈ Code.eval Z.oracle nf.matrix (encode (adaptList nf.quantifiers l y))) ∧
      Code.eval Z.oracle nf.forallLt.matrix (encode l) =
        Part.some (encode ((List.range (l.drop nf.quantifiers.depth).headI).all v)) :=
  h.eval_loop_matrix (Code.comp .succ .zero) true
    (fun O a => by simp [Code.eval_comp, Code.eval_zero, Code.eval_succ]) Code.eval_boolAnd
    (fun v k => (List.range k).all v) (fun _ => by simp) (fun _ _ => by simp [List.range_succ])
    nf.quantifiers rfl hl

private theorem IsValid.eval_existsLt_matrix {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    {l : List ℕ} (hl : l.length = nf.quantifiers.depth + nf.arity) :
    ∃ v : ℕ → Bool,
      (∀ y < (l.drop nf.quantifiers.dual.depth).headI,
        encode (v y) ∈ Code.eval Z.oracle nf.matrix
          (encode (adaptList nf.quantifiers.dual l y))) ∧
      Code.eval Z.oracle nf.existsLt.matrix (encode l) =
        Part.some (encode ((List.range (l.drop nf.quantifiers.dual.depth).headI).any v)) :=
  h.eval_loop_matrix .zero false (fun O a => by simp [Code.eval_zero]) Code.eval_boolOr
    (fun v k => (List.range k).any v) (fun _ => by simp) (fun _ _ => by simp [List.range_succ])
    nf.quantifiers.dual (by simp) hl

/-- Strict bounded universal quantification preserves validity relative to every oracle. -/
theorem IsValid.forallLt {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z) :
    nf.forallLt.IsValid Z := isValid_iff.2 fun _ hl =>
  let ⟨_, _, heval⟩ := h.eval_forallLt_matrix (by simpa using hl)
  ⟨_, heval ▸ Part.mem_some _⟩

/-- Strict bounded existential quantification preserves validity relative to every oracle. -/
theorem IsValid.existsLt {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z) :
    nf.existsLt.IsValid Z := isValid_iff.2 fun _ hl =>
  let ⟨_, _, heval⟩ := h.eval_existsLt_matrix (by simpa using hl)
  ⟨_, heval ▸ Part.mem_some _⟩

/-- Matrix semantics for `forallLt` on variable lists of the expected length. -/
theorem IsValid.matrixHolds_forallLt {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    {l : List ℕ} (hl : l.length = nf.quantifiers.depth + nf.arity) :
    nf.forallLt.MatrixHolds Z l ↔
      ∀ y < (l.drop nf.quantifiers.depth).headI,
        nf.MatrixHolds Z
          (nf.quantifiers.adaptForall y (l.take nf.quantifiers.depth) ++
            y :: (l.drop nf.quantifiers.depth).tail) := by
  obtain ⟨v, hv, heval⟩ := h.eval_forallLt_matrix hl
  rw [matrixHolds_iff, heval, ← encode_true, Part.mem_some_iff, encode_inj, eq_comm,
    List.all_eq_true]
  simp only [List.mem_range]
  refine forall₂_congr fun y hy => ?_
  have hmem := hv y hy
  simp only [adaptList] at hmem
  rw [matrixHolds_iff, Part.eq_some_iff.2 hmem, Part.mem_some_iff, ← encode_true, encode_inj,
    eq_comm]

/-- Matrix semantics for `existsLt` on variable lists of the expected length. -/
theorem IsValid.matrixHolds_existsLt {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    {l : List ℕ} (hl : l.length = nf.quantifiers.depth + nf.arity) :
    nf.existsLt.MatrixHolds Z l ↔
      ∃ y < (l.drop nf.quantifiers.depth).headI,
        nf.MatrixHolds Z
          (nf.quantifiers.adaptExists y (l.take nf.quantifiers.depth) ++
            y :: (l.drop nf.quantifiers.depth).tail) := by
  obtain ⟨v, hv, heval⟩ := h.eval_existsLt_matrix hl
  rw [matrixHolds_iff, heval, ← encode_true, Part.mem_some_iff, encode_inj, eq_comm,
    List.any_eq_true]
  simp only [QuantifierPrefix.depth_dual, List.mem_range] at hv ⊢
  refine exists_congr fun y => and_congr_right fun hy => ?_
  have hmem := hv y hy
  simp only [adaptList, QuantifierPrefix.depth_dual, QuantifierPrefix.adaptForall_dual] at hmem
  rw [matrixHolds_iff, Part.eq_some_iff.2 hmem, Part.mem_some_iff, ← encode_true, encode_inj,
    eq_comm]

/-- Semantic equation for `forallLt` on variable lists with leading bound `b`. -/
theorem evalList_forallLt {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    {b : ℕ} {xs : List ℕ} (hxs : (b :: xs).length = nf.arity) :
    nf.forallLt.EvalList Z (b :: xs) ↔ ∀ y < b, nf.EvalList Z (y :: xs) := by
  simp only [evalList_iff, quantifiers_forallLt]
  refine (QuantifierPrefix.eval_congr_append fun bs hbs => ?_).trans
    (QuantifierPrefix.eval_forall_lt_iff nf.quantifiers b (fun _ l => nf.MatrixHolds Z l)
      (fun y => y :: xs) (b :: xs))
  rw [h.matrixHolds_forallLt (by simp [hbs, hxs]), List.take_left' hbs, List.drop_left' hbs]
  rfl

/-- Semantic equation for `existsLt` on variable lists with leading bound `b`. -/
theorem evalList_existsLt {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    {b : ℕ} {xs : List ℕ} (hxs : (b :: xs).length = nf.arity) :
    nf.existsLt.EvalList Z (b :: xs) ↔ ∃ y < b, nf.EvalList Z (y :: xs) := by
  simp only [evalList_iff, quantifiers_existsLt]
  refine (QuantifierPrefix.eval_congr_append fun bs hbs => ?_).trans
    (QuantifierPrefix.eval_exists_lt_iff nf.quantifiers b (fun _ l => nf.MatrixHolds Z l)
      (fun y => y :: xs) (b :: xs))
  rw [h.matrixHolds_existsLt (by simp [hbs, hxs]), List.take_left' hbs, List.drop_left' hbs]
  rfl

/-- Semantic equation for `forallLt` on tuples: the first coordinate bounds `y`. -/
theorem holds_forallLt {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    (ha : nf.arity ≠ 0) (x : Fin nf.forallLt.arity → ℕ) :
    nf.forallLt.Holds Z x ↔
      ∀ y < x ⟨0, by rw [arity_forallLt]; exact Nat.pos_of_ne_zero ha⟩,
        nf.Holds Z (Function.update (x ∘ Fin.cast (arity_forallLt nf).symm)
          ⟨0, Nat.pos_of_ne_zero ha⟩ y) :=
  holds_of_evalList_bound (arity_forallLt nf) ha x (fun b R => ∀ y < b, R y)
    fun _ _ hxs => evalList_forallLt h hxs

/-- Semantic equation for `existsLt` on tuples: the first coordinate bounds `y`. -/
theorem holds_existsLt {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    (ha : nf.arity ≠ 0) (x : Fin nf.existsLt.arity → ℕ) :
    nf.existsLt.Holds Z x ↔
      ∃ y < x ⟨0, by rw [arity_existsLt]; exact Nat.pos_of_ne_zero ha⟩,
        nf.Holds Z (Function.update (x ∘ Fin.cast (arity_existsLt nf).symm)
          ⟨0, Nat.pos_of_ne_zero ha⟩ y) :=
  holds_of_evalList_bound (arity_existsLt nf) ha x (fun b R => ∃ y < b, R y)
    fun _ _ hxs => evalList_existsLt h hxs

/-! ### Variable-bound non-strict bounded quantifiers -/

private def succHead (l : List ℕ) : List ℕ :=
  match l with
  | [] => []
  | b :: xs => (b + 1) :: xs

private theorem primrec_succHead : Primrec succHead :=
  (Primrec.list_casesOn Primrec.id (Primrec.const [])
    (Primrec.list_cons.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun l => by
    cases l <;> rfl

private noncomputable def succHeadCode : Code :=
  (Code.exists_code_of_computable
    (Primrec.encode.comp (primrec_succHead.comp (Primrec.ofNat (List ℕ)))).to_comp).choose

private theorem eval_succHeadCode (O : ℕ →. ℕ) (l : List ℕ) :
    Code.eval O succHeadCode (encode l) = Part.some (encode (succHead l)) := by
  simpa [succHeadCode] using
    (Code.exists_code_of_computable
      (Primrec.encode.comp (primrec_succHead.comp (Primrec.ofNat (List ℕ)))).to_comp).choose_spec
      O (encode l)

/-- Effective non-strict bounded universal quantification `∀ y ≤ b`: keeps the quantifier prefix
and arity of `nf`, replacing the first free variable `b` by the bound on `y`. -/
noncomputable def forallLe (nf : NormalFormCode) : NormalFormCode :=
  nf.forallLt.preimage nf.arity succHeadCode

/-- Effective non-strict bounded existential quantification `∃ y ≤ b`: keeps the quantifier prefix
and arity of `nf`, replacing the first free variable `b` by the bound on `y`. -/
noncomputable def existsLe (nf : NormalFormCode) : NormalFormCode :=
  nf.existsLt.preimage nf.arity succHeadCode

/-- `forallLe` preserves the quantifier prefix. -/
@[simp] theorem quantifiers_forallLe (nf : NormalFormCode) :
    nf.forallLe.quantifiers = nf.quantifiers := quantifiers_preimage _ _ _

/-- `forallLe` preserves the free-variable arity. -/
@[simp] theorem arity_forallLe (nf : NormalFormCode) :
    nf.forallLe.arity = nf.arity := arity_preimage _ _ _

/-- `existsLe` preserves the quantifier prefix. -/
@[simp] theorem quantifiers_existsLe (nf : NormalFormCode) :
    nf.existsLe.quantifiers = nf.quantifiers := quantifiers_preimage _ _ _

/-- `existsLe` preserves the free-variable arity. -/
@[simp] theorem arity_existsLe (nf : NormalFormCode) :
    nf.existsLe.arity = nf.arity := arity_preimage _ _ _

/-- Non-strict bounded universal quantification is primitive recursive on normal-form codes. -/
theorem primrec_forallLe : Primrec forallLe :=
  primrec_preimage.comp (primrec_forallLt.pair (primrec_arity.pair (Primrec.const succHeadCode)))

/-- Non-strict bounded existential quantification is primitive recursive on normal-form codes. -/
theorem primrec_existsLe : Primrec existsLe :=
  primrec_preimage.comp (primrec_existsLt.pair (primrec_arity.pair (Primrec.const succHeadCode)))

private theorem succHead_preimage_spec (Z : Set ℕ) (k : ℕ) (xs : List ℕ) (hxs : xs.length = k) :
    ∃ ys : List ℕ, ys.length = k ∧ encode ys ∈ Code.eval Z.oracle succHeadCode (encode xs) :=
  ⟨succHead xs, by cases xs <;> simp_all [succHead],
    by rw [eval_succHeadCode]; exact Part.mem_some _⟩

private theorem eval_succHeadCode_cons (O : ℕ →. ℕ) (b : ℕ) (xs : List ℕ) :
    encode ((b + 1) :: xs) ∈ Code.eval O succHeadCode (encode (b :: xs)) := by
  rw [eval_succHeadCode]; exact Part.mem_some _

/-- Non-strict bounded universal quantification preserves validity relative to every oracle. -/
theorem IsValid.forallLe {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z) :
    nf.forallLe.IsValid Z := h.forallLt.preimage (succHead_preimage_spec Z nf.arity)

/-- Non-strict bounded existential quantification preserves validity relative to every oracle. -/
theorem IsValid.existsLe {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z) :
    nf.existsLe.IsValid Z := h.existsLt.preimage (succHead_preimage_spec Z nf.arity)

/-- Semantic equation for `forallLe` on variable lists with leading bound `b`. -/
theorem evalList_forallLe {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    {b : ℕ} {xs : List ℕ} (hxs : (b :: xs).length = nf.arity) :
    nf.forallLe.EvalList Z (b :: xs) ↔ ∀ y ≤ b, nf.EvalList Z (y :: xs) := by
  rw [forallLe, evalList_preimage (eval_succHeadCode_cons Z.oracle b xs),
    evalList_forallLt h (by simpa using hxs)]; simp

/-- Semantic equation for `existsLe` on variable lists with leading bound `b`. -/
theorem evalList_existsLe {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    {b : ℕ} {xs : List ℕ} (hxs : (b :: xs).length = nf.arity) :
    nf.existsLe.EvalList Z (b :: xs) ↔ ∃ y ≤ b, nf.EvalList Z (y :: xs) := by
  rw [existsLe, evalList_preimage (eval_succHeadCode_cons Z.oracle b xs),
    evalList_existsLt h (by simpa using hxs)]; simp

/-- Semantic equation for `forallLe` on tuples: the first coordinate bounds `y`. -/
theorem holds_forallLe {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    (ha : nf.arity ≠ 0) (x : Fin nf.forallLe.arity → ℕ) :
    nf.forallLe.Holds Z x ↔
      ∀ y ≤ x ⟨0, by rw [arity_forallLe]; exact Nat.pos_of_ne_zero ha⟩,
        nf.Holds Z (Function.update (x ∘ Fin.cast (arity_forallLe nf).symm)
          ⟨0, Nat.pos_of_ne_zero ha⟩ y) :=
  holds_of_evalList_bound (arity_forallLe nf) ha x (fun b R => ∀ y ≤ b, R y)
    fun _ _ hxs => evalList_forallLe h hxs

/-- Semantic equation for `existsLe` on tuples: the first coordinate bounds `y`. -/
theorem holds_existsLe {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    (ha : nf.arity ≠ 0) (x : Fin nf.existsLe.arity → ℕ) :
    nf.existsLe.Holds Z x ↔
      ∃ y ≤ x ⟨0, by rw [arity_existsLe]; exact Nat.pos_of_ne_zero ha⟩,
        nf.Holds Z (Function.update (x ∘ Fin.cast (arity_existsLe nf).symm)
          ⟨0, Nat.pos_of_ne_zero ha⟩ y) :=
  holds_of_evalList_bound (arity_existsLe nf) ha x (fun b R => ∃ y ≤ b, R y)
    fun _ _ hxs => evalList_existsLe h hxs

/-! ### Bounded quantifiers with a computable bounding program -/

private noncomputable def consBase : Code :=
  (Code.exists_code_of_computable₂ (Primrec.list_cons (α := ℕ)).to_comp).choose

private theorem eval_consBase (O : ℕ →. ℕ) (v : ℕ) (xs : List ℕ) :
    Code.eval O consBase (Nat.pair v (encode xs)) = Part.some (encode (v :: xs)) := by
  simpa [consBase] using
    (Code.exists_code_of_computable₂ (Primrec.list_cons (α := ℕ)).to_comp).choose_spec O v xs

private noncomputable def consBoundCode (b : Code) : Code :=
  Code.comp consBase (Code.pair b (Code.pair .left .right))

private theorem primrec_consBoundCode : Primrec consBoundCode :=
  Code.primrec₂_comp.comp (Primrec.const consBase)
    (Code.primrec₂_pair.comp Primrec.id (Primrec.const (Code.pair .left .right)))

private theorem eval_consBoundCode {O : ℕ →. ℕ} {b : Code} {xs : List ℕ} {v : ℕ}
    (hv : v ∈ Code.eval O b (encode xs)) :
    encode (v :: xs) ∈ Code.eval O (consBoundCode b) (encode xs) := by
  rw [consBoundCode, Code.eval_comp, Code.eval_pair_of_left_eq_some (Part.eq_some_iff.2 hv),
    Code.eval_pair_left_right, Part.map_some, PFun.some_bind, eval_consBase]
  exact Part.mem_some _

private theorem eval_succ_comp {O : ℕ →. ℕ} {b : Code} {n v : ℕ}
    (hv : v ∈ Code.eval O b n) : v + 1 ∈ Code.eval O (Code.comp .succ b) n := by
  simp [Code.eval_comp, Code.eval_succ, Part.eq_some_iff.2 hv]

/-- Effective strict bounded universal quantification `∀ y < b xs` of the first free variable,
where `b` is a single-oracle program computing the bound from the remaining `nf.arity - 1` free
variables. -/
noncomputable def forallLtBound (nf : NormalFormCode) (b : Code) : NormalFormCode :=
  nf.forallLt.preimage (nf.arity - 1) (consBoundCode b)

/-- Effective strict bounded existential quantification `∃ y < b xs` of the first free variable,
where `b` is a single-oracle program computing the bound from the remaining `nf.arity - 1` free
variables. -/
noncomputable def existsLtBound (nf : NormalFormCode) (b : Code) : NormalFormCode :=
  nf.existsLt.preimage (nf.arity - 1) (consBoundCode b)

/-- Effective non-strict bounded universal quantification `∀ y ≤ b xs` of the first free variable,
where `b` is a single-oracle program computing the bound from the remaining `nf.arity - 1` free
variables. -/
noncomputable def forallLeBound (nf : NormalFormCode) (b : Code) : NormalFormCode :=
  nf.forallLtBound (Code.comp .succ b)

/-- Effective non-strict bounded existential quantification `∃ y ≤ b xs` of the first free
variable, where `b` is a single-oracle program computing the bound from the remaining
`nf.arity - 1` free variables. -/
noncomputable def existsLeBound (nf : NormalFormCode) (b : Code) : NormalFormCode :=
  nf.existsLtBound (Code.comp .succ b)

/-- `forallLtBound` preserves the quantifier prefix. -/
@[simp] theorem quantifiers_forallLtBound (nf : NormalFormCode) (b : Code) :
    (nf.forallLtBound b).quantifiers = nf.quantifiers := quantifiers_preimage _ _ _

/-- `forallLtBound` lowers the free-variable arity to `nf.arity - 1`. -/
@[simp] theorem arity_forallLtBound (nf : NormalFormCode) (b : Code) :
    (nf.forallLtBound b).arity = nf.arity - 1 := arity_preimage _ _ _

/-- `existsLtBound` preserves the quantifier prefix. -/
@[simp] theorem quantifiers_existsLtBound (nf : NormalFormCode) (b : Code) :
    (nf.existsLtBound b).quantifiers = nf.quantifiers := quantifiers_preimage _ _ _

/-- `existsLtBound` lowers the free-variable arity to `nf.arity - 1`. -/
@[simp] theorem arity_existsLtBound (nf : NormalFormCode) (b : Code) :
    (nf.existsLtBound b).arity = nf.arity - 1 := arity_preimage _ _ _

/-- `forallLeBound` preserves the quantifier prefix. -/
@[simp] theorem quantifiers_forallLeBound (nf : NormalFormCode) (b : Code) :
    (nf.forallLeBound b).quantifiers = nf.quantifiers := quantifiers_preimage _ _ _

/-- `forallLeBound` lowers the free-variable arity to `nf.arity - 1`. -/
@[simp] theorem arity_forallLeBound (nf : NormalFormCode) (b : Code) :
    (nf.forallLeBound b).arity = nf.arity - 1 := arity_preimage _ _ _

/-- `existsLeBound` preserves the quantifier prefix. -/
@[simp] theorem quantifiers_existsLeBound (nf : NormalFormCode) (b : Code) :
    (nf.existsLeBound b).quantifiers = nf.quantifiers := quantifiers_preimage _ _ _

/-- `existsLeBound` lowers the free-variable arity to `nf.arity - 1`. -/
@[simp] theorem arity_existsLeBound (nf : NormalFormCode) (b : Code) :
    (nf.existsLeBound b).arity = nf.arity - 1 := arity_preimage _ _ _

/-- Binding a bounded variable lowers a positive arity by one. -/
theorem arity_forallLtBound_add_one {nf : NormalFormCode} (ha : nf.arity ≠ 0) (b : Code) :
    (nf.forallLtBound b).arity + 1 = nf.arity := by rw [arity_forallLtBound]; omega

/-- Binding a bounded variable lowers a positive arity by one. -/
theorem arity_existsLtBound_add_one {nf : NormalFormCode} (ha : nf.arity ≠ 0) (b : Code) :
    (nf.existsLtBound b).arity + 1 = nf.arity := by rw [arity_existsLtBound]; omega

/-- Binding a bounded variable lowers a positive arity by one. -/
theorem arity_forallLeBound_add_one {nf : NormalFormCode} (ha : nf.arity ≠ 0) (b : Code) :
    (nf.forallLeBound b).arity + 1 = nf.arity := arity_forallLtBound_add_one ha _

/-- Binding a bounded variable lowers a positive arity by one. -/
theorem arity_existsLeBound_add_one {nf : NormalFormCode} (ha : nf.arity ≠ 0) (b : Code) :
    (nf.existsLeBound b).arity + 1 = nf.arity := arity_existsLtBound_add_one ha _

/-- `forallLtBound` is primitive recursive in both the code and the bounding program. -/
theorem primrec₂_forallLtBound : Primrec₂ forallLtBound :=
  (primrec_preimage.comp (primrec_forallLt.comp Primrec.fst |>.pair
    ((Primrec.nat_sub.comp (primrec_arity.comp Primrec.fst) (Primrec.const 1)).pair
      (primrec_consBoundCode.comp Primrec.snd)))).to₂

/-- `existsLtBound` is primitive recursive in both the code and the bounding program. -/
theorem primrec₂_existsLtBound : Primrec₂ existsLtBound :=
  (primrec_preimage.comp (primrec_existsLt.comp Primrec.fst |>.pair
    ((Primrec.nat_sub.comp (primrec_arity.comp Primrec.fst) (Primrec.const 1)).pair
      (primrec_consBoundCode.comp Primrec.snd)))).to₂

/-- `forallLeBound` is primitive recursive in both the code and the bounding program. -/
theorem primrec₂_forallLeBound : Primrec₂ forallLeBound :=
  (primrec₂_forallLtBound.comp Primrec.fst
    (Code.primrec₂_comp.comp (Primrec.const Code.succ) Primrec.snd)).to₂

/-- `existsLeBound` is primitive recursive in both the code and the bounding program. -/
theorem primrec₂_existsLeBound : Primrec₂ existsLeBound :=
  (primrec₂_existsLtBound.comp Primrec.fst
    (Code.primrec₂_comp.comp (Primrec.const Code.succ) Primrec.snd)).to₂

private theorem consBound_preimage_spec {Z : Set ℕ} {k : ℕ} (hk : k ≠ 0) {b : Code}
    (hb : ∀ xs : List ℕ, xs.length = k - 1 → (Code.eval Z.oracle b (encode xs)).Dom) :
    ∀ xs : List ℕ, xs.length = k - 1 → ∃ ys : List ℕ,
      ys.length = k ∧ encode ys ∈ Code.eval Z.oracle (consBoundCode b) (encode xs) := by
  intro xs hxs
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 (hb xs hxs)
  exact ⟨v :: xs, by simp [hxs]; omega, eval_consBoundCode hv⟩

private theorem consBound_succ_preimage_spec {Z : Set ℕ} {k : ℕ} {b : Code}
    (hb : ∀ xs : List ℕ, xs.length = k - 1 → (Code.eval Z.oracle b (encode xs)).Dom) :
    ∀ xs : List ℕ, xs.length = k - 1 →
      (Code.eval Z.oracle (Code.comp .succ b) (encode xs)).Dom := fun xs hxs =>
  let ⟨_, hv⟩ := Part.dom_iff_mem.1 (hb xs hxs)
  Part.dom_iff_mem.2 ⟨_, eval_succ_comp hv⟩

/-- `forallLtBound` preserves validity when `nf` has a free variable and `b` halts on lists of
length `nf.arity - 1`. -/
theorem IsValid.forallLtBound {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    (ha : nf.arity ≠ 0) {b : Code}
    (hb : ∀ xs : List ℕ, xs.length = nf.arity - 1 → (Code.eval Z.oracle b (encode xs)).Dom) :
    (nf.forallLtBound b).IsValid Z := h.forallLt.preimage (consBound_preimage_spec ha hb)

/-- `existsLtBound` preserves validity when `nf` has a free variable and `b` halts on lists of
length `nf.arity - 1`. -/
theorem IsValid.existsLtBound {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    (ha : nf.arity ≠ 0) {b : Code}
    (hb : ∀ xs : List ℕ, xs.length = nf.arity - 1 → (Code.eval Z.oracle b (encode xs)).Dom) :
    (nf.existsLtBound b).IsValid Z := h.existsLt.preimage (consBound_preimage_spec ha hb)

/-- `forallLeBound` preserves validity when `nf` has a free variable and `b` halts on lists of
length `nf.arity - 1`. -/
theorem IsValid.forallLeBound {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    (ha : nf.arity ≠ 0) {b : Code}
    (hb : ∀ xs : List ℕ, xs.length = nf.arity - 1 → (Code.eval Z.oracle b (encode xs)).Dom) :
    (nf.forallLeBound b).IsValid Z := h.forallLtBound ha (consBound_succ_preimage_spec hb)

/-- `existsLeBound` preserves validity when `nf` has a free variable and `b` halts on lists of
length `nf.arity - 1`. -/
theorem IsValid.existsLeBound {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    (ha : nf.arity ≠ 0) {b : Code}
    (hb : ∀ xs : List ℕ, xs.length = nf.arity - 1 → (Code.eval Z.oracle b (encode xs)).Dom) :
    (nf.existsLeBound b).IsValid Z := h.existsLtBound ha (consBound_succ_preimage_spec hb)

/-- Semantic equation for `forallLtBound` on variable lists. -/
theorem evalList_forallLtBound {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    {b : Code} {xs : List ℕ} (hxs : xs.length + 1 = nf.arity) {v : ℕ}
    (hv : v ∈ Code.eval Z.oracle b (encode xs)) :
    (nf.forallLtBound b).EvalList Z xs ↔ ∀ y < v, nf.EvalList Z (y :: xs) := by
  rw [forallLtBound, evalList_preimage (eval_consBoundCode hv),
    evalList_forallLt h (by simpa using hxs)]

/-- Semantic equation for `existsLtBound` on variable lists. -/
theorem evalList_existsLtBound {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    {b : Code} {xs : List ℕ} (hxs : xs.length + 1 = nf.arity) {v : ℕ}
    (hv : v ∈ Code.eval Z.oracle b (encode xs)) :
    (nf.existsLtBound b).EvalList Z xs ↔ ∃ y < v, nf.EvalList Z (y :: xs) := by
  rw [existsLtBound, evalList_preimage (eval_consBoundCode hv),
    evalList_existsLt h (by simpa using hxs)]

/-- Semantic equation for `forallLeBound` on variable lists. -/
theorem evalList_forallLeBound {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    {b : Code} {xs : List ℕ} (hxs : xs.length + 1 = nf.arity) {v : ℕ}
    (hv : v ∈ Code.eval Z.oracle b (encode xs)) :
    (nf.forallLeBound b).EvalList Z xs ↔ ∀ y ≤ v, nf.EvalList Z (y :: xs) := by
  rw [forallLeBound, evalList_forallLtBound h hxs (eval_succ_comp hv)]; simp

/-- Semantic equation for `existsLeBound` on variable lists. -/
theorem evalList_existsLeBound {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    {b : Code} {xs : List ℕ} (hxs : xs.length + 1 = nf.arity) {v : ℕ}
    (hv : v ∈ Code.eval Z.oracle b (encode xs)) :
    (nf.existsLeBound b).EvalList Z xs ↔ ∃ y ≤ v, nf.EvalList Z (y :: xs) := by
  rw [existsLeBound, evalList_existsLtBound h hxs (eval_succ_comp hv)]; simp

/-- Semantic equation for `forallLtBound` on tuples. -/
theorem holds_forallLtBound {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    (ha : nf.arity ≠ 0) {b : Code} {x : Fin (nf.forallLtBound b).arity → ℕ} {v : ℕ}
    (hv : v ∈ Code.eval Z.oracle b (encode (List.ofFn x))) :
    (nf.forallLtBound b).Holds Z x ↔
      ∀ y < v, nf.Holds Z (Fin.cons y x ∘ Fin.cast (arity_forallLtBound_add_one ha b).symm) :=
  holds_of_evalList_codeBound (arity_forallLtBound_add_one ha b) x (fun R => ∀ y < v, R y)
    (evalList_forallLtBound h (by rw [List.length_ofFn, arity_forallLtBound_add_one ha b]) hv)

/-- Semantic equation for `existsLtBound` on tuples. -/
theorem holds_existsLtBound {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    (ha : nf.arity ≠ 0) {b : Code} {x : Fin (nf.existsLtBound b).arity → ℕ} {v : ℕ}
    (hv : v ∈ Code.eval Z.oracle b (encode (List.ofFn x))) :
    (nf.existsLtBound b).Holds Z x ↔
      ∃ y < v, nf.Holds Z (Fin.cons y x ∘ Fin.cast (arity_existsLtBound_add_one ha b).symm) :=
  holds_of_evalList_codeBound (arity_existsLtBound_add_one ha b) x (fun R => ∃ y < v, R y)
    (evalList_existsLtBound h (by rw [List.length_ofFn, arity_existsLtBound_add_one ha b]) hv)

/-- Semantic equation for `forallLeBound` on tuples. -/
theorem holds_forallLeBound {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    (ha : nf.arity ≠ 0) {b : Code} {x : Fin (nf.forallLeBound b).arity → ℕ} {v : ℕ}
    (hv : v ∈ Code.eval Z.oracle b (encode (List.ofFn x))) :
    (nf.forallLeBound b).Holds Z x ↔
      ∀ y ≤ v, nf.Holds Z (Fin.cons y x ∘ Fin.cast (arity_forallLeBound_add_one ha b).symm) :=
  holds_of_evalList_codeBound (arity_forallLeBound_add_one ha b) x (fun R => ∀ y ≤ v, R y)
    (evalList_forallLeBound h (by rw [List.length_ofFn, arity_forallLeBound_add_one ha b]) hv)

/-- Semantic equation for `existsLeBound` on tuples. -/
theorem holds_existsLeBound {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    (ha : nf.arity ≠ 0) {b : Code} {x : Fin (nf.existsLeBound b).arity → ℕ} {v : ℕ}
    (hv : v ∈ Code.eval Z.oracle b (encode (List.ofFn x))) :
    (nf.existsLeBound b).Holds Z x ↔
      ∃ y ≤ v, nf.Holds Z (Fin.cons y x ∘ Fin.cast (arity_existsLeBound_add_one ha b).symm) :=
  holds_of_evalList_codeBound (arity_existsLeBound_add_one ha b) x (fun R => ∃ y ≤ v, R y)
    (evalList_existsLeBound h (by rw [List.length_ofFn, arity_existsLeBound_add_one ha b]) hv)

end NormalFormCode

end TauCeti.ArithmeticalHierarchy
