/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Basic.NNReal.Basic

/-!
# Margins and conditional independence of finite laws

The variables are indexed by a finite type `V`, the variable at `v` takes values in a finite type
`X v`, and a configuration is an element `x : ∀ v, X v`. A law is a function
`p : (∀ v, X v) → ℝ≥0`; no normalization is imposed. Sets of variables are `Finset V`.

The **margin** `margin p A x`, written `p(x_A)`, is the mass of the configurations that agree with
`x` on `A`. On `A = ∅` it is the total mass of `p`, and on `A = univ` it is `p x`.

The variables in `A` and in `B` are **conditionally independent given** those in `S`, written
`A ⊥ B | S`, when `p(x_S) p(x_{A ∪ B ∪ S}) = p(x_{A ∪ S}) p(x_{B ∪ S})` for every configuration
`x`. This identity between finite sums is the definition by conditional densities with the
denominators cleared: it needs no division, so it is also defined at configurations of mass
zero. The sets need not be disjoint, and `S = ∅` gives independence, scaled by the total mass.

## Main definitions

* `TauCeti.GraphicalModel.margin`: the margin `p(x_A)` of a law on a set of variables.
* `TauCeti.GraphicalModel.CondIndep`: the conditional independence `A ⊥ B | S` under a law.

## Main statements

* `TauCeti.GraphicalModel.margin_empty`, `TauCeti.GraphicalModel.margin_univ`: the margin on no
  variable is the total mass, and the margin on all variables is the law itself.
* `TauCeti.GraphicalModel.margin_univ_erase`: the margin on all variables but `i` sums the law over
  the values of variable `i`.
* `TauCeti.GraphicalModel.margin_update_of_notMem`: the margin on `A` does not see a change of a
  variable outside `A`.
* `TauCeti.GraphicalModel.margin_anti`: the margin does not increase when the set of variables
  grows.
* `TauCeti.GraphicalModel.margin_eq_zero_of_subset`: a margin that vanishes on `A` vanishes on
  every larger set of variables.
* `TauCeti.GraphicalModel.margin_union_eq_iff`: adding `A` to `T` does not change the margin at
  `x` exactly when, given the variables in `T`, those in `A` almost surely take their values at
  `x`.
* `TauCeti.GraphicalModel.sum_margin_eq_margin_sdiff`: summing the margin on `T` over the values
  of the variables in `A ⊆ T` gives the margin on `T \ A`.
* `TauCeti.GraphicalModel.condIndep_comm`: `A ⊥ B | S` if and only if `B ⊥ A | S`.
* `TauCeti.GraphicalModel.condIndep_sdiff_iff`: `A ⊥ B | S` only depends on the variables of `A`
  and `B` outside `S`.
* `TauCeti.GraphicalModel.condIndep_of_subset`: if `A ⊆ S`, then `A ⊥ B | S` for every `B`.
* `TauCeti.GraphicalModel.condIndep_of_forall_notMem`: to prove `A ⊥ B | S`, it suffices to
  treat the case of a variable of `A` and a variable of `B` outside `S`.
* `TauCeti.GraphicalModel.condIndep_of_subsingleton`: variables with at most one value are
  conditionally independent of all variables, given any set.
* `TauCeti.GraphicalModel.condIndep_of_determined`: variables that are almost surely functions
  of those in `S` are conditionally independent of all variables, given `S`.
* `TauCeti.GraphicalModel.condIndep_smul_iff`: conditional independence does not change when the
  law is multiplied by a nonzero constant.
* `TauCeti.GraphicalModel.condIndep_self_iff`: `A ⊥ A | S` holds if and only if at each
  configuration `p(x_{A ∪ S})` is `0` or `p(x_S)`, so that the variables in `A` are almost surely
  determined by those in `S`.

## References

* R. Evans, *Graphical Models*, lecture notes, University of Oxford, Michaelmas 2018, version of
  January 17, 2019: Definition 2.2, Theorem 2.4 (iv) and Theorem 2.6.
-/

public section

noncomputable section

open Finset
open scoped NNReal

namespace TauCeti.GraphicalModel

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-! ### Margins -/

/-- The margin of the law `p` on the set `A` of variables at the configuration `x`: the mass of
the configurations that agree with `x` on `A`. On `A = ∅` it is the total mass of `p`. -/
def margin (p : (∀ v, X v) → ℝ≥0) (A : Finset V) (x : ∀ v, X v) : ℝ≥0 :=
  ∑ y ∈ univ.filter (fun y => ∀ v ∈ A, y v = x v), p y

variable {p : (∀ v, X v) → ℝ≥0} {A B S T : Finset V} {x : ∀ v, X v}

/-- The margin as a sum over the configurations that agree with `x` on `A`. -/
theorem margin_def :
    margin p A x = ∑ y ∈ univ.filter (fun y => ∀ v ∈ A, y v = x v), p y := (rfl)

/-- The margin on no variable is the total mass. -/
@[simp]
theorem margin_empty : margin p ∅ x = ∑ y, p y := by
  simp [margin_def]

/-- The margin on all variables is the law itself. -/
@[simp]
theorem margin_univ : margin p univ x = p x := by
  simp [margin_def, ← funext_iff, filter_eq']

/-- The margin on all coordinates other than `i` is the sum over updates at `i`. -/
theorem margin_univ_erase (π : (∀ i, X i) → ℝ≥0) (i : V) (x : ∀ i, X i) :
    margin π (univ.erase i) x = ∑ y, π (Function.update x i y) := by
  rw [margin_def]
  symm
  refine sum_bij (fun y _ ↦ Function.update x i y) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro y _
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_imp]
    intro j hji _
    exact Function.update_of_ne hji _ _
  · intro y _ z _ h
    simpa using congrFun h i
  · intro z hz
    refine ⟨z i, mem_univ _, ?_⟩
    apply Function.update_eq_iff.2
    exact ⟨rfl, fun j hj ↦ ((mem_filter.1 hz).2 j (mem_erase.2 ⟨hj, mem_univ _⟩)).symm⟩

/-- The margin on `A` depends only on the values of the configuration on `A`. -/
theorem dependsOn_margin : DependsOn (margin p A) (A : Set V) := fun x x' h => by
  simp only [margin_def]
  congr 1
  exact filter_congr fun y _ => forall₂_congr fun v hv => by rw [h v hv]

/-- Changing the value of a variable outside `A` does not change the margin on `A`. -/
@[simp]
theorem margin_update_of_notMem {i : V} (hi : i ∉ A) (y : X i) :
    margin p A (Function.update x i y) = margin p A x :=
  dependsOn_margin fun _ hj ↦ Function.update_of_ne (ne_of_mem_of_not_mem (mem_coe.1 hj) hi) _ _

/-- The margin does not increase when the set of variables grows. -/
theorem margin_anti (h : A ⊆ B) : margin p B x ≤ margin p A x :=
  sum_le_sum_of_subset (monotone_filter_right _ fun _ _ hy v hv => hy v (h hv))

/-- A margin that vanishes on `A` vanishes on every larger set of variables. -/
theorem margin_eq_zero_of_subset (h : A ⊆ B) (h0 : margin p A x = 0) : margin p B x = 0 :=
  nonpos_iff_eq_zero.1 ((margin_anti h).trans_eq h0)

/-- The law at `x` is at most each of its margins at `x`. -/
theorem le_margin : p x ≤ margin p A x :=
  margin_univ (p := p) (x := x) ▸ margin_anti (subset_univ A)

/-- The margin of a multiple of the law is the multiple of the margin. -/
@[simp]
theorem margin_smul (c : ℝ≥0) : margin (c • p) A x = c * margin p A x := by
  simp [margin_def, mul_sum]

/-- A margin of the law of constant mass `c` is `c` times the number of configurations that
agree with `x` on `A`. -/
theorem margin_const (c : ℝ≥0) :
    margin (fun _ => c) A x = #(univ.filter fun y : ∀ v, X v => ∀ v ∈ A, y v = x v) * c := by
  rw [margin_def, sum_const, nsmul_eq_mul]

/-- Variables with at most one value do not change the margin. -/
theorem margin_union_of_subsingleton (h : ∀ v ∈ A, Subsingleton (X v)) :
    margin p (A ∪ T) x = margin p T x := by
  simp only [margin_def]
  congr 1
  refine filter_congr fun y _ => ?_
  simp only [mem_union, or_imp, forall_and]
  exact and_iff_right fun v hv => @Subsingleton.elim _ (h v hv) _ _

/-- The margin on `A ∪ T` is the margin on `T` exactly when every configuration of positive mass
that agrees with `x` on `T` also agrees with `x` on `A`: given the variables in `T`, those in `A`
almost surely take their values at `x`. -/
theorem margin_union_eq_iff : margin p (A ∪ T) x = margin p T x ↔
    ∀ y, (∀ v ∈ T, y v = x v) → p y ≠ 0 → ∀ v ∈ A, y v = x v := by
  have hunion : margin p (A ∪ T) x =
      ∑ y ∈ univ.filter (fun y => ∀ v ∈ T, y v = x v) with ∀ v ∈ A, y v = x v, p y := by
    rw [margin_def, filter_filter]
    simp only [forall_mem_union, and_comm]
  rw [margin_def (A := T), ← sum_filter_add_sum_filter_not _ fun y => ∀ v ∈ A, y v = x v,
    ← hunion, left_eq_add, sum_eq_zero_iff]
  simp only [mem_filter, mem_univ, true_and, and_imp]
  exact forall_congr' fun y => imp_congr_right fun _ => not_imp_comm

/-- Summing out the variables in `A ⊆ T`: the sum of the margins on `T` over the configurations
that agree with `x` outside `A` is the margin on `T \ A` at `x`. -/
theorem sum_margin_eq_margin_sdiff (h : A ⊆ T) (x : ∀ v, X v) :
    ∑ y ∈ univ.filter (fun y => ∀ v ∉ A, y v = x v), margin p T y = margin p (T \ A) x := by
  -- Group the configurations agreeing with `x` on `T \ A` by their values on `A`.
  rw [margin_def (A := T \ A), ← sum_fiberwise_of_maps_to
    (s := univ.filter fun y : ∀ v, X v => ∀ v ∈ T \ A, y v = x v)
    (t := univ.filter fun y : ∀ v, X v => ∀ v ∉ A, y v = x v)
    (g := fun z v => if v ∈ A then z v else x v) (fun z _ => by simp +contextual) p]
  refine sum_congr rfl fun y hy => ?_
  rw [margin_def]
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and, mem_sdiff, and_imp] at hy ⊢
  constructor
  · intro hz
    refine ⟨fun v hv _ => (hz v hv).trans (hy v ‹_›), funext fun v => ?_⟩
    split_ifs with hvA
    · exact hz v (h hvA)
    · exact (hy v hvA).symm
  · rintro ⟨hz, rfl⟩ v hv
    dsimp only
    split_ifs with hvA
    · rfl
    · exact hz v hv hvA

/-! ### Conditional independence -/

/-- The variables in `A` and in `B` are conditionally independent given those in `S` under the
law `p`: `p(x_S) p(x_{A ∪ B ∪ S}) = p(x_{A ∪ S}) p(x_{B ∪ S})` for every configuration `x`. -/
def CondIndep (p : (∀ v, X v) → ℝ≥0) (A B S : Finset V) : Prop :=
  ∀ x, margin p S x * margin p (A ∪ B ∪ S) x = margin p (A ∪ S) x * margin p (B ∪ S) x

/-- Conditional independence as the identity between margins at every configuration. -/
theorem condIndep_iff : CondIndep p A B S ↔
    ∀ x, margin p S x * margin p (A ∪ B ∪ S) x = margin p (A ∪ S) x * margin p (B ∪ S) x :=
  Iff.rfl

/-- Conditional independence is symmetric in the two sets of variables. -/
theorem CondIndep.symm (h : CondIndep p A B S) : CondIndep p B A S := fun x => by
  rw [union_comm B A, mul_comm (margin p (B ∪ S) x)]
  exact h x

/-- `A ⊥ B | S` if and only if `B ⊥ A | S`. -/
theorem condIndep_comm : CondIndep p A B S ↔ CondIndep p B A S :=
  ⟨CondIndep.symm, CondIndep.symm⟩

/-- Variables in the conditioning set are conditionally independent of all variables. -/
theorem condIndep_of_subset (h : A ⊆ S) : CondIndep p A B S := fun x => by
  rw [union_right_comm, union_eq_right.2 h, union_comm S B]

/-- To prove `A ⊥ B | S`, it suffices to treat the case of a variable `a ∈ A` and a variable
`b ∈ B` outside `S`. -/
theorem condIndep_of_forall_notMem
    (h : ∀ a ∈ A, a ∉ S → ∀ b ∈ B, b ∉ S → CondIndep p A B S) : CondIndep p A B S := by
  by_cases hA : A ⊆ S
  · exact condIndep_of_subset hA
  by_cases hB : B ⊆ S
  · exact (condIndep_of_subset hB).symm
  obtain ⟨a, ha, haS⟩ := not_subset.1 hA
  obtain ⟨b, hb, hbS⟩ := not_subset.1 hB
  exact h a ha haS b hb hbS

/-- Conditional independence given `S` only depends on the variables of `A` and `B` outside `S`. -/
@[simp]
theorem condIndep_sdiff_iff : CondIndep p (A \ S) (B \ S) S ↔ CondIndep p A B S := by
  have h : A \ S ∪ B \ S ∪ S = A ∪ B ∪ S := by
    ext v
    simp only [mem_union, mem_sdiff]
    tauto
  simp only [condIndep_iff, h, sdiff_union_self_eq_union]

/-- The empty set of variables is conditionally independent of every set, given any set. -/
@[simp]
theorem condIndep_empty_left : CondIndep p ∅ B S :=
  condIndep_of_subset (empty_subset S)

/-- Every set of variables is conditionally independent of the empty set, given any set. -/
@[simp]
theorem condIndep_empty_right : CondIndep p A ∅ S :=
  condIndep_empty_left.symm

/-- Variables with at most one value are conditionally independent of all variables, given any
set of variables. -/
theorem condIndep_of_subsingleton (h : ∀ v ∈ A, Subsingleton (X v)) : CondIndep p A B S :=
  fun x => by
    rw [union_assoc, margin_union_of_subsingleton h, margin_union_of_subsingleton h]

/-- If any two configurations of positive mass that agree on `S` agree on `A`, so that the
variables in `A` are almost surely functions of those in `S`, then `A ⊥ B | S` for every `B`. -/
theorem condIndep_of_determined
    (h : ∀ y z, p y ≠ 0 → p z ≠ 0 → (∀ v ∈ S, y v = z v) → ∀ v ∈ A, y v = z v) :
    CondIndep p A B S := fun x => by
  rcases eq_or_ne (margin p (A ∪ S) x) 0 with h0 | h0
  · rw [h0, margin_eq_zero_of_subset (union_subset_union_left subset_union_left) h0, mul_zero,
      zero_mul]
  · -- A configuration `z` of positive mass agreeing with `x` on `A ∪ S` pins down `x` on `A`.
    rw [margin_def] at h0
    obtain ⟨z, hz, hpz⟩ := exists_ne_zero_of_sum_ne_zero h0
    simp only [mem_filter, mem_univ, true_and, forall_mem_union] at hz
    have key : ∀ T, S ⊆ T → margin p (A ∪ T) x = margin p T x := fun T hST =>
      margin_union_eq_iff.2 fun y hy hpy v hv =>
        (h y z hpy hpz (fun w hw => (hy w (hST hw)).trans (hz.2 w hw).symm) v hv).trans
          (hz.1 v hv)
    rw [key S subset_rfl, union_assoc, key (B ∪ S) subset_union_right, mul_comm]

/-- Conditional independence does not change when the law is multiplied by a nonzero
constant. -/
theorem condIndep_smul_iff {c : ℝ≥0} (hc : c ≠ 0) : CondIndep (c • p) A B S ↔ CondIndep p A B S :=
  forall_congr' fun x => by
    simp only [margin_smul, mul_mul_mul_comm c]
    exact mul_right_inj' (mul_ne_zero hc hc)

/-- `A ⊥ A | S` holds if and only if at every configuration the margin on `A ∪ S` is the margin
on `S` or `0`: the variables in `A` are almost surely determined by those in `S`. -/
theorem condIndep_self_iff : CondIndep p A A S ↔
    ∀ x, margin p (A ∪ S) x = margin p S x ∨ margin p (A ∪ S) x = 0 :=
  forall_congr' fun x => by
    rw [union_self, mul_eq_mul_right_iff, eq_comm (a := margin p S x)]

end TauCeti.GraphicalModel
