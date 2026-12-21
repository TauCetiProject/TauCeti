/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.NormalForm.Prefix.Basic
public import Mathlib.Data.List.Defs
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.GetD
import TauCeti.Logic.Equiv.List

/-!
# Bounded quantifiers on alternating quantifier prefixes

This file proves how bounded number quantifiers commute inward past an alternating quantifier
prefix (`QuantifierPrefix`), and packages bounded-quantifier closure for the associated
arithmetical pointclasses (`QuantifierPrefix.IsClass`).

Pushing a bounded quantifier inward past an alternating quantifier prefix `p` uses bounded
sequence coding (`ofNat (List ℕ) w`) on the opposite-polarity quantifier blocks of `p`:
`QuantifierPrefix.adaptForall` replaces each existential witness `w` by `(ofNat (List ℕ) w).getI y`
while leaving universal variables untouched, and dually `QuantifierPrefix.adaptExists` replaces
each universal variable `w` by `(ofNat (List ℕ) w).getI y` while leaving existential witnesses
untouched.

## Main results

* `QuantifierPrefix.primrec_adaptForall`, `QuantifierPrefix.primrec_adaptExists`: primitive
  recursiveness of the bound-variable adapters.
* `QuantifierPrefix.eval_forall_lt_iff`, `QuantifierPrefix.eval_exists_lt_iff`: pushing bounded
  quantifiers past any alternating quantifier prefix.
* `QuantifierPrefix.IsClass.exists_lt`, `QuantifierPrefix.IsClass.forall_lt`,
  `QuantifierPrefix.IsClass.exists_le`, `QuantifierPrefix.IsClass.forall_le`: closure of prefix
  pointclasses under bounded quantification.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter IV.1.
-/

public section

open Encodable Denumerable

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

/-- On a singleton bound variable under `sigma 0`, `adaptExists` keeps `w` unchanged. -/
@[simp] theorem adaptExists_sigma_zero_singleton (y w : ℕ) :
    adaptExists (.sigma 0) y [w] = [w] := by
  rw [adaptExists, dual_sigma, adaptForall_pi_zero_singleton]

/-- On a singleton bound variable under `pi 0`, `adaptExists` indexes the coded sequence at `y`.
-/
@[simp] theorem adaptExists_pi_zero_singleton (y w : ℕ) :
    adaptExists (.pi 0) y [w] = [(ofNat (List ℕ) w).getI y] := by
  rw [adaptExists, dual_pi, adaptForall_sigma_zero_singleton]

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

/-- Inductive step of `adaptExists` for `sigma (n + 1)`: the outermost existential variable `w` is
kept unchanged, and the remaining `n + 1` inner variables follow `pi n`. -/
theorem adaptExists_sigma_succ_append {n y w : ℕ} {bs : List ℕ} (hbs : bs.length = n + 1) :
    adaptExists (.sigma (n + 1)) y (bs ++ [w]) =
      adaptExists (.pi n) y bs ++ [w] := by
  rw [adaptExists, dual_sigma, adaptForall_pi_succ_append hbs, adaptExists, dual_pi]

/-- Inductive step of `adaptExists` for `pi (n + 1)`: the outermost universal variable `w` is
indexed at `y`, and the remaining `n + 1` inner variables follow `sigma n`. -/
theorem adaptExists_pi_succ_append {n y w : ℕ} {bs : List ℕ} (hbs : bs.length = n + 1) :
    adaptExists (.pi (n + 1)) y (bs ++ [w]) =
      adaptExists (.sigma n) y bs ++ [(ofNat (List ℕ) w).getI y] := by
  rw [adaptExists, dual_pi, adaptForall_sigma_succ_append hbs, adaptExists, dual_sigma]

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
    rw [hp, ← hbs, List.take_length_add_append]; simp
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
    exact exists_forall_lt_getI_ofNat_list_iff (P := fun y x => R y (x :: ts y))
  | pi_zero =>
    simp only [eval_pi_zero, depth_pi, Nat.zero_add, List.take_succ_cons, List.take_zero,
      adaptForall_pi_zero_singleton, List.singleton_append]
    exact ⟨fun h y hy w => h w y hy, fun h w y hy => h y hy w⟩
  | sigma_succ n ih =>
    simp only [eval_sigma_succ]
    refine (exists_congr fun w => eval_forall_lt_step (.sigma (n + 1)) (.pi n) b R ts w xs
      (fun y => (ofNat (List ℕ) w).getI y) (by simp)
      (fun _ _ hbs => adaptForall_sigma_succ_append (by simpa [depth_pi] using hbs)) ih).trans
      (exists_forall_lt_getI_ofNat_list_iff (P := fun y x => Eval (.pi n) (R y) (x :: ts y)))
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
    simp only [← not_eval_iff, not_exists, not_and]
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

end TauCeti.ArithmeticalHierarchy
