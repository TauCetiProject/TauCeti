/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GraphicalModel.ChainRule

/-!
# The intersection property of conditional independence

For a *positive* law `p` on finitely many variables with finite state spaces, and sets of
variables `A`, `B`, `D`, `S` with `B` and `D` disjoint, the conditional independences
`A ⊥ B | S ∪ D` and `A ⊥ D | S ∪ B` give `A ⊥ (B ∪ D) | S`. This *intersection property* is the
axiom that, added to Dawid's semi-graphoid axioms (symmetry, decomposition, weak union and
contraction), makes conditional independence under a positive law a graphoid. It is what turns
the pairwise Markov property of an undirected graph into the global one for positive laws.

Neither hypothesis can be dropped: three copies of one bit satisfy both conditional
independences but not the conclusion, and on two dependent bits with a positive law the choice
`B = D` does the same.

## Main statements

* `TauCeti.GraphicalModel.CondIndep.subsingleton_of_pos`: under a positive law, a variable in
  `A ∩ B` outside `S` with `A ⊥ B | S` takes at most one value.
* `TauCeti.GraphicalModel.condIndep_union_of_pos`: the intersection property.
* `TauCeti.GraphicalModel.condIndep_union_iff_of_pos`: for a positive law and disjoint `B`, `D`,
  `A ⊥ (B ∪ D) | S` holds if and only if `A ⊥ B | S ∪ D` and `A ⊥ D | S ∪ B`.
* `TauCeti.GraphicalModel.exists_condIndep_and_not_condIndep_union`: positivity is needed.
* `TauCeti.GraphicalModel.exists_pos_condIndep_and_not_condIndep`: disjointness is needed.

## Implementation notes

The two hypotheses give, at every configuration `y`,
`p(y_{A ∪ S ∪ D}) p(y_{S ∪ B}) = p(y_{A ∪ S ∪ B}) p(y_{S ∪ D})`, after cancelling the positive
margin `p(y_{B ∪ S ∪ D})`. Summing over the values of the variables of `D` outside `A ∪ S` gives
`A ⊥ B | S`; the variables of `D` inside `A` but outside `S` take a single value under a positive
law, so they do not change the margin on `S`. Contraction then combines `A ⊥ B | S` with
`A ⊥ D | S ∪ B`.

## References

* R. Evans, *Graphical Models*, lecture notes, University of Oxford, Michaelmas 2018, version of
  January 17, 2019: Theorem 2.6, property 5, and its proof.
* J. Pearl, *Probabilistic Reasoning in Intelligent Systems*, Morgan Kaufmann, 1988, §3.1.
-/

public section

noncomputable section

open Finset Function
open scoped NNReal

namespace TauCeti.GraphicalModel

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {p : (∀ v, X v) → ℝ≥0} {A B D S : Finset V}

/-- Under a positive law, a variable shared by `A` and `B` but outside `S`, with `A ⊥ B | S`,
takes at most one value: it is almost surely a function of the variables in `S`, and every value
has positive mass. -/
theorem CondIndep.subsingleton_of_pos [Nonempty (∀ v, X v)] (h : CondIndep p A B S)
    (hp : ∀ x, 0 < p x) {v : V} (hvA : v ∈ A) (hvB : v ∈ B) (hvS : v ∉ S) :
    Subsingleton (X v) := by
  obtain ⟨x⟩ := ‹Nonempty (∀ v, X v)›
  have hv : CondIndep p {v} {v} S :=
    (h.mono_right (singleton_subset_iff.2 hvB)).mono_left (singleton_subset_iff.2 hvA)
  refine ⟨fun a b => ?_⟩
  have hpos : margin p ({v} ∪ S) (update x v a) ≠ 0 := ((hp _).trans_le le_margin).ne'
  have hS := (condIndep_self_iff.1 hv (update x v a)).resolve_right hpos
  have := margin_union_eq_iff.1 hS (update x v b)
    (fun w hw => by simp [ne_of_mem_of_not_mem hw hvS]) (hp _).ne' v (mem_singleton_self v)
  simpa using this.symm

/-- The first half of the intersection property: under a positive law with `B`, `D` disjoint,
`A ⊥ B | S ∪ D` and `A ⊥ D | S ∪ B` give `A ⊥ B | S`. -/
private theorem CondIndep.of_union_of_pos (hp : ∀ x, 0 < p x) (hBD : Disjoint B D)
    (hB : CondIndep p A B (S ∪ D)) (hD : CondIndep p A D (S ∪ B)) : CondIndep p A B S :=
  condIndep_iff.2 fun x => by
    have : Nonempty (∀ v, X v) := ⟨x⟩
    -- At every `y`: `p(y_{A ∪ S ∪ D}) p(y_{S ∪ B}) = p(y_{A ∪ S ∪ B}) p(y_{S ∪ D})`.
    have hy : ∀ y, margin p (A ∪ (S ∪ D)) y * margin p (S ∪ B) y =
        margin p (A ∪ (S ∪ B)) y * margin p (S ∪ D) y := fun y => by
      have h₁ := condIndep_iff.1 hB y
      have h₂ := condIndep_iff.1 hD y
      rw [show A ∪ D ∪ (S ∪ B) = A ∪ B ∪ (S ∪ D) by ac_rfl,
        show D ∪ (S ∪ B) = B ∪ (S ∪ D) by ac_rfl] at h₂
      refine mul_right_cancel₀ ((hp y).trans_le (le_margin (A := B ∪ (S ∪ D)))).ne' ?_
      calc _ = margin p (S ∪ B) y * (margin p (A ∪ (S ∪ D)) y * margin p (B ∪ (S ∪ D)) y) := by
            ring
        _ = _ := by rw [← h₁, mul_left_comm, h₂]; ring
    -- Sum over the values of the variables of `D` outside `A ∪ S`; this fixes `A ∪ S ∪ B`.
    set E := D \ (A ∪ S)
    set F := univ.filter fun y : ∀ v, X v => ∀ v ∉ E, y v = x v
    have hagree : ∀ y ∈ F, ∀ T ⊆ A ∪ (S ∪ B), margin p T y = margin p T x := fun y hy T hT =>
      dependsOn_margin fun v hv => (mem_filter.1 hy).2 v fun hvE => by
        have := hT hv
        simp only [E, mem_sdiff, mem_union] at hvE this
        rcases this with h | h | h
        · exact hvE.2 (.inl h)
        · exact hvE.2 (.inr h)
        · exact disjoint_left.1 hBD h hvE.1
    have hsum : ∑ y ∈ F, margin p (A ∪ (S ∪ D)) y * margin p (S ∪ B) x =
        ∑ y ∈ F, margin p (A ∪ (S ∪ B)) x * margin p (S ∪ D) y :=
      sum_congr rfl fun y hyF => by
        rw [← hagree y hyF _ subset_union_right, ← hagree y hyF _ subset_rfl]
        exact hy y
    rw [← sum_mul, ← mul_sum, sum_margin_eq_margin_sdiff (by grind),
      sum_margin_eq_margin_sdiff (by grind), show (A ∪ (S ∪ D)) \ E = A ∪ S by grind,
      show (S ∪ D) \ E = (D ∩ A) \ S ∪ S by grind] at hsum
    -- The variables of `D ∩ A` outside `S` take a single value.
    rw [margin_union_of_subsingleton (A := (D ∩ A) \ S) fun v hv => by
      simp only [mem_sdiff, mem_inter] at hv
      exact hD.subsingleton_of_pos hp hv.1.2 hv.1.1
        (by simp [hv.2, disjoint_right.1 hBD hv.1.1])] at hsum
    rw [union_right_comm A B S, union_assoc, union_comm B S, mul_comm, ← hsum]

/-- The intersection property of conditional independence: under a positive law, if `B` and `D`
are disjoint, then `A ⊥ B | S ∪ D` and `A ⊥ D | S ∪ B` give `A ⊥ (B ∪ D) | S`. -/
theorem condIndep_union_of_pos (hp : ∀ x, 0 < p x) (hBD : Disjoint B D)
    (hB : CondIndep p A B (S ∪ D)) (hD : CondIndep p A D (S ∪ B)) :
    CondIndep p A (B ∪ D) S :=
  condIndep_union_iff.2 ⟨hB.of_union_of_pos hp hBD hD, hD⟩

/-- Under a positive law, with `B` and `D` disjoint, `A ⊥ (B ∪ D) | S` holds if and only if
`A ⊥ B | S ∪ D` and `A ⊥ D | S ∪ B`. The forward direction is weak union and holds for every law;
the converse is the intersection property. -/
theorem condIndep_union_iff_of_pos (hp : ∀ x, 0 < p x) (hBD : Disjoint B D) :
    CondIndep p A (B ∪ D) S ↔ CondIndep p A B (S ∪ D) ∧ CondIndep p A D (S ∪ B) :=
  ⟨fun h => ⟨(condIndep_union_iff.1 (union_comm B D ▸ h)).2, (condIndep_union_iff.1 h).2⟩,
    fun ⟨hB, hD⟩ => condIndep_union_of_pos hp hBD hB hD⟩

/-! ### Positivity and disjointness are needed -/

/-- Positivity is needed in `condIndep_union_of_pos`: for three copies of one bit, with
`A = {0}`, `B = {1}`, `D = {2}` and `S = ∅`, each variable is determined by each other one, so
`{0} ⊥ {1} | {2}` and `{0} ⊥ {2} | {1}`, but `{0} ⊥ {1, 2} | ∅` fails. -/
theorem exists_condIndep_and_not_condIndep_union :
    ∃ p : (Fin 3 → Bool) → ℝ≥0, CondIndep p {0} {1} {2} ∧ CondIndep p {0} {2} {1} ∧
      ¬CondIndep p {0} ({1} ∪ {2}) ∅ := by
  set p : (Fin 3 → Bool) → ℝ≥0 := fun y => if y 0 = y 1 ∧ y 1 = y 2 then 1 else 0
  have hp : ∀ y, p y ≠ 0 ↔ y 0 = y 1 ∧ y 1 = y 2 := fun y => by simp [p]
  refine ⟨p, condIndep_of_determined fun y z hy hz h => ?_,
    condIndep_of_determined fun y z hy hz h => ?_, fun h => ?_⟩
  · simp only [mem_singleton, forall_eq, hp] at hy hz h ⊢
    grind
  · simp only [mem_singleton, forall_eq, hp] at hy hz h ⊢
    grind
  · -- At the configuration `000`: `p(x_∅) p(x) = 2 · 1`, but `p(x_0) p(x_{1,2}) = 1 · 1`.
    have hm : ∀ T, margin p T (fun _ => false) = ((∑ y ∈ univ.filter
        (fun y : Fin 3 → Bool => ∀ v ∈ T, y v = false),
        if y 0 = y 1 ∧ y 1 = y 2 then 1 else 0 : ℕ) : ℝ≥0) := fun T => by
      rw [margin_def, Nat.cast_sum]
      exact sum_congr (by ext; simp) fun y _ => by simp only [p]; split_ifs <;> simp
    have := condIndep_iff.1 h fun _ => false
    rw [hm, hm, hm, hm] at this
    exact absurd (by exact_mod_cast this) (by decide)

/-- Disjointness of `B` and `D` is needed in `condIndep_union_of_pos`: for the positive law on two
bits with mass `2` on `00` and `11` and mass `1` on `01` and `10`, with `A = {0}`,
`B = D = {1}` and `S = ∅`, both hypotheses read `{0} ⊥ {1} | {1}`, which holds, but
`{0} ⊥ {1} | ∅` fails. -/
theorem exists_pos_condIndep_and_not_condIndep :
    ∃ p : (Fin 2 → Bool) → ℝ≥0, (∀ x, 0 < p x) ∧ CondIndep p {0} {1} {1} ∧
      ¬CondIndep p {0} {1} ∅ := by
  set p : (Fin 2 → Bool) → ℝ≥0 := fun y => if y 0 = y 1 then 2 else 1
  refine ⟨p, fun y => by simp only [p]; split_ifs <;> norm_num,
    (condIndep_of_subset subset_rfl).symm, fun h => ?_⟩
  -- At the configuration `00`: `p(x_∅) p(x) = 6 · 2`, but `p(x_0) p(x_1) = 3 · 3`.
  have hm : ∀ T, margin p T (fun _ => false) = ((∑ y ∈ univ.filter
      (fun y : Fin 2 → Bool => ∀ v ∈ T, y v = false),
      if y 0 = y 1 then 2 else 1 : ℕ) : ℝ≥0) := fun T => by
    rw [margin_def, Nat.cast_sum]
    exact sum_congr (by ext; simp) fun y _ => by simp only [p]; split_ifs <;> simp
  have := condIndep_iff.1 h fun _ => false
  rw [hm, hm, hm, hm] at this
  exact absurd (by exact_mod_cast this) (by decide)

end TauCeti.GraphicalModel
