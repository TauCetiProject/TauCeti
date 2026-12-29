/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Semantics
public import TauCeti.ModelTheory.Term.Simplification
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The sum interpretation of terms

Read every function symbol of arity `n` as `(v₁, …, vₙ) ↦ v₁ + ⋯ + vₙ + 1` on the natural
numbers (`TauCeti.sumSuccStructure`). A term then takes a value `TauCeti.sumInterp v t` at every
assignment `v` of natural numbers to its variables. Placing `s` below `t` when the value of `s` is
smaller than that of `t` at every assignment of positive integers gives `TauCeti.SumInterpLT`, the
simplest polynomial interpretation (Lankford), as presented by Dershowitz.

This order is a strict order that is monotone, stable under substitution and has the subterm
property, so it is a stable simplification order, and Dershowitz's termination theorem
`TauCeti.wellFounded_rewrites_of_isSimplification` applies to it. At the assignment that is `1`
everywhere, the value of a term is the number of nodes of its tree (`TauCeti.sumInterp_one`), so
the order is also well-founded, and every set of rules, finite or not, whose rules decrease in it
terminates (`TauCeti.wellFounded_rewrites_of_sumInterpLT`).

Positivity of the assignments matters: with `g` unary and `f` binary, `f(x, x)` has the value
`2x + 1` and `g(x)` the value `x + 1`, so `g(x)` lies below `f(x, x)`, while the two values
agree when `x` is `0`.

## Main definitions

* `TauCeti.sumSuccStructure`: the natural numbers with each function symbol read as the sum of its
  arguments plus one.
* `TauCeti.sumInterp`: the value of a term in this structure at an assignment.
* `TauCeti.SumInterpLT`: comparison of values at every assignment of positive integers.

## Main statements

* `TauCeti.isMonotoneTermRel_sumInterpLT`, `TauCeti.hasSubtermProperty_sumInterpLT` and
  `TauCeti.isStableTermRel_sumInterpLT`: the order is monotone, has the subterm property and is
  stable; the instance `TauCeti.instIsStrictOrderSumInterpLT` makes it a strict order.
* `TauCeti.wellFounded_sumInterpLT`: the order is well-founded.
* `TauCeti.wellFounded_rewrites_of_sumInterpLT`: rules decreasing in the order terminate.

## References

* N. Dershowitz, *Termination of rewriting*, Journal of Symbolic Computation 3 (1987), 69-116:
  §3, pp. 78-79, polynomial interpretations.
* D. S. Lankford, *On proving term rewriting systems are Noetherian*, Memo MTP-3, Mathematics
  Department, Louisiana Tech University (1979): polynomial interpretations.
-/

public section

namespace TauCeti

open FirstOrder Language Term

variable {L : Language} {α β : Type*}

/-- The natural numbers as a structure in which a function symbol of arity `n` sends
`(v₁, …, vₙ)` to `v₁ + ⋯ + vₙ + 1`. Every relation symbol is read as the empty relation. -/
abbrev sumSuccStructure (L : Language) : L.Structure ℕ where
  funMap _ v := ∑ i, v i + 1
  RelMap _ _ := False

/-- The value of a term `t` in `TauCeti.sumSuccStructure` at the assignment `v` of natural numbers
to the variables: a variable `x` has the value `v x`, and `func f ts` has the sum of the values of
its arguments plus one. -/
def sumInterp (v : α → ℕ) (t : L.Term α) : ℕ :=
  letI := sumSuccStructure L
  t.realize v

/-- The value of a term is its realization in `TauCeti.sumSuccStructure`, so Mathlib's lemmas on
`FirstOrder.Language.Term.realize` apply to it. -/
theorem sumInterp_eq_realize (v : α → ℕ) (t : L.Term α) :
    sumInterp v t = letI := sumSuccStructure L; t.realize v :=
  (rfl)

/-- A variable takes its assigned value. -/
@[simp]
theorem sumInterp_var (v : α → ℕ) (x : α) : sumInterp v (var x : L.Term α) = v x :=
  letI := sumSuccStructure L
  realize_var v x

/-- An application takes the sum of the values of its arguments plus one. -/
@[simp]
theorem sumInterp_func (v : α → ℕ) {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    sumInterp v (func f ts) = ∑ i, sumInterp v (ts i) + 1 :=
  letI := sumSuccStructure L
  realize_func v f ts

/-- The value of a substitution instance is the value of the term at the assignment of the values
of the substituted terms. -/
@[simp]
theorem sumInterp_subst (v : β → ℕ) (t : L.Term α) (σ : α → L.Term β) :
    sumInterp v (t.subst σ) = sumInterp (fun x => sumInterp v (σ x)) t :=
  letI := sumSuccStructure L
  realize_subst

/-- A constant takes the value `1`. -/
@[simp]
theorem sumInterp_constants (v : α → ℕ) (c : L.Constants) :
    sumInterp v (c.term : L.Term α) = 1 := by
  simp [Constants.term]

/-- A unary application takes the value of its argument plus one. -/
@[simp]
theorem sumInterp_functions_apply₁ (v : α → ℕ) (f : L.Functions 1) (t : L.Term α) :
    sumInterp v (f.apply₁ t) = sumInterp v t + 1 := by
  simp [Functions.apply₁]

/-- A binary application takes the sum of the values of its arguments plus one. -/
@[simp]
theorem sumInterp_functions_apply₂ (v : α → ℕ) (f : L.Functions 2) (t₁ t₂ : L.Term α) :
    sumInterp v (f.apply₂ t₁ t₂) = sumInterp v t₁ + sumInterp v t₂ + 1 := by
  simp [Functions.apply₂, Fin.sum_univ_two]

/-- At an assignment of positive integers, every term has a positive value. -/
theorem sumInterp_pos {v : α → ℕ} (hv : ∀ x, 0 < v x) (t : L.Term α) : 0 < sumInterp v t := by
  cases t with
  | var x => simpa using hv x
  | func f ts => simp

/-- At the assignment that is `1` everywhere, the value of a term is the number of nodes of its
tree. -/
theorem sumInterp_one (t : L.Term α) : sumInterp (fun _ => 1) t = t.toPlaneTree.size := by
  induction t with
  | var x => simp
  | func f ts ih => simp [ih, List.sum_ofFn, Function.comp_def, Nat.add_comm]

/-- `s` lies below `t` in the sum interpretation order when the value of `s` in
`TauCeti.sumSuccStructure` is smaller than that of `t` at every assignment of positive integers to
the variables. -/
def SumInterpLT (s t : L.Term α) : Prop :=
  ∀ v : α → ℕ, (∀ x, 0 < v x) → sumInterp v s < sumInterp v t

/-- Unfolding lemma for `TauCeti.SumInterpLT`. -/
theorem sumInterpLT_iff {s t : L.Term α} :
    SumInterpLT s t ↔ ∀ v : α → ℕ, (∀ x, 0 < v x) → sumInterp v s < sumInterp v t := Iff.rfl

/-- A term below another has fewer nodes. -/
theorem SumInterpLT.size_toPlaneTree_lt {s t : L.Term α} (h : SumInterpLT s t) :
    s.toPlaneTree.size < t.toPlaneTree.size := by
  simpa only [sumInterp_one] using h _ fun _ => Nat.one_pos

/-- The sum interpretation order is a strict order. -/
instance instIsStrictOrderSumInterpLT : IsStrictOrder (L.Term α) SumInterpLT where
  irrefl _ h := (h.size_toPlaneTree_lt).false
  trans _ _ _ h₁ h₂ v hv := (h₁ v hv).trans (h₂ v hv)

/-- The sum interpretation order is monotone. -/
theorem isMonotoneTermRel_sumInterpLT : IsMonotoneTermRel (SumInterpLT (L := L) (α := α)) :=
  isMonotoneTermRel_iff.2 fun f ts i s h v hv =>
    -- At each assignment, compare the values through `TauCeti.isMonotoneTermRel_invImage_lt`.
    (isMonotoneTermRel_iff.1 <| isMonotoneTermRel_invImage_lt (w := sumInterp v)
      (fun _ u => ∑ j, u j + 1)
      (fun _ _ _ hu => Nat.add_lt_add_right (Fintype.sum_strictMono hu) 1)
      (fun f ts => sumInterp_func v f ts)) f ts i s (h v hv)

/-- The sum interpretation order has the subterm property. -/
theorem hasSubtermProperty_sumInterpLT : HasSubtermProperty (SumInterpLT (L := L) (α := α)) :=
  hasSubtermProperty_iff.2 fun _ ts i v _ => by
    rw [sumInterp_func]
    exact Nat.lt_succ_of_le
      (Finset.single_le_sum (fun j _ => Nat.zero_le (sumInterp v (ts j))) (Finset.mem_univ i))

/-- The sum interpretation order is stable under substitution. -/
theorem isStableTermRel_sumInterpLT : IsStableTermRel (SumInterpLT (L := L) (α := α)) :=
  isStableTermRel_iff.2 fun _ _ σ h v hv => by
    simpa only [sumInterp_subst] using h _ fun x => sumInterp_pos hv (σ x)

/-- The sum interpretation order is well-founded: the number of nodes decreases along it. -/
theorem wellFounded_sumInterpLT : WellFounded (SumInterpLT (L := L) (α := α)) :=
  Subrelation.wf (fun h => SumInterpLT.size_toPlaneTree_lt h)
    (measure fun t : L.Term α => t.toPlaneTree.size).wf

/-- A set of rules, finite or not, terminates if every rule decreases in the sum interpretation
order. -/
theorem wellFounded_rewrites_of_sumInterpLT {R : L.Term α → L.Term α → Prop}
    (hR : ∀ l r, R l r → SumInterpLT r l) : WellFounded (flip (Rewrites R)) :=
  wellFounded_rewrites_of_wellFounded wellFounded_sumInterpLT isMonotoneTermRel_sumInterpLT
    isStableTermRel_sumInterpLT hR

-- The order is a stable simplification order, so Dershowitz's termination theorem applies to it.
example {R : L.Term α → L.Term α → Prop} (hR : {p : L.Term α × L.Term α | R p.1 p.2}.Finite)
    (hdec : ∀ l r, R l r → SumInterpLT r l) : WellFounded (flip (Rewrites R)) :=
  wellFounded_rewrites_of_isSimplification hR SumInterpLT isMonotoneTermRel_sumInterpLT
    isStableTermRel_sumInterpLT hasSubtermProperty_sumInterpLT hdec

-- `g(x)` lies below `f(x, x)`, but only because assignments are positive: at `x = 0` both
-- values are `1`.
example (f : L.Functions 2) (g : L.Functions 1) (x : α) :
    SumInterpLT (g.apply₁ (var x)) (f.apply₂ (var x) (var x)) ∧
      sumInterp (fun _ => 0) (g.apply₁ (var x)) =
        sumInterp (fun _ => 0) (f.apply₂ (var x) (var x)) := by
  refine ⟨fun v hv => ?_, by simp⟩
  have := hv x
  simp
  omega

end TauCeti
