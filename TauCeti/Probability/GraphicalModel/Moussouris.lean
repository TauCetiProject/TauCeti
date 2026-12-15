/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Probability.GraphicalModel.Factorization
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Probability.GraphicalModel.ChainRule

/-!
# Moussouris' law on the four-cycle

Moussouris' law `TauCeti.GraphicalModel.moussourisLaw` is the law on binary configurations
`x : Fin 4 → Bool` of the four-cycle `0 - 1 - 2 - 3 - 0` with mass `1` on each of the eight
configurations with `x 0 ≤ x 1 ≤ x 2 ≤ x 3` or `x 0 ≥ x 1 ≥ x 2 ≥ x 3`, and mass `0` on the other
eight. It is globally Markov for the four-cycle, but it does not factorize according to the
four-cycle. So the positivity hypothesis of the Hammersley-Clifford theorem
(`SimpleGraph.IsPairwiseMarkov.factorizes_of_pos`) cannot be dropped even for globally Markov
laws.

## Main definitions

* `TauCeti.GraphicalModel.moussourisLaw`: Moussouris' law on the four-cycle.

## Main statements

* `SimpleGraph.IsVertexSetSeparator.eq_add_two_and_mem_of_cycleGraph_four`: in the four-cycle, if
  `S` separates `A` from `B`, then two vertices `a ∈ A` and `b ∈ B` outside `S` are opposite,
  `b = a + 2`, and the two other vertices `a + 1` and `a + 3` lie in `S`.
* `TauCeti.GraphicalModel.condIndep_moussourisLaw_of_one_mem_of_three_mem`,
  `TauCeti.GraphicalModel.condIndep_moussourisLaw_of_zero_mem_of_two_mem`: for Moussouris' law,
  `A ⊥ B | S` whenever `A ∩ B ⊆ S` and `S` contains two opposite vertices.
* `TauCeti.GraphicalModel.isGlobalMarkov_moussourisLaw`: Moussouris' law is globally Markov for
  the four-cycle.
* `TauCeti.GraphicalModel.not_factorizes_moussourisLaw`: Moussouris' law does not factorize
  according to the four-cycle.

## Implementation notes

If `S` separates `A` from `B` and neither `A` nor `B` is a subset of `S`, then a vertex `a ∈ A`
and the opposite vertex `a + 2 ∈ B` lie outside `S`, and `a + 1`, `a + 3 ∈ S`. Given `x 1` and
`x 3`, the law is the product of a function of `x 0`, `x 1`, `x 3` and a function of `x 1`, `x 2`,
`x 3`, so the factorization criterion `TauCeti.GraphicalModel.condIndep_of_eq_mul` gives
`A ⊥ B | S` whenever `1, 3 ∈ S` and `A ∩ B ⊆ S`; the case `0, 2 ∈ S` is the same. For the failure
of factorization, the configuration `0010` has mass `0`, so one factor `ψ C` vanishes there; `C` is
a complete set, and the values of `0010` on `C` are also those of a configuration of mass `1`.

## References

* R. Evans, *Graphical Models*, lecture notes, University of Oxford, Michaelmas 2018, version of
  January 17, 2019.
* J. Moussouris, the counterexample on the four-cycle, 1974.
-/

public section

noncomputable section

open Finset
open scoped NNReal

namespace SimpleGraph

/-- In the four-cycle, if `S` separates `A` from `B`, then a vertex `a ∈ A` and a vertex `b ∈ B`
outside `S` are opposite, `b = a + 2`, and the two other vertices `a + 1` and `a + 3` lie in
`S`. -/
theorem IsVertexSetSeparator.eq_add_two_and_mem_of_cycleGraph_four {S A B : Set (Fin 4)}
    {a b : Fin 4} (h : (cycleGraph 4).IsVertexSetSeparator S A B) (ha : a ∈ A) (hb : b ∈ B)
    (haS : a ∉ S) (hbS : b ∉ S) : b = a + 2 ∧ a + 1 ∈ S ∧ a + 3 ∈ S := by
  have hab : a ≠ b := by
    rintro rfl
    exact haS (h.inter_subset ⟨ha, hb⟩)
  -- The walk `a - b` along an edge avoids `S`.
  have hadj : ¬(cycleGraph 4).Adj a b := fun hadj => by
    obtain ⟨v, hv, hvS⟩ := h.exists_mem_support ha hb (.cons hadj .nil)
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | rfl
    exacts [haS hvS, hbS hvS]
  -- The middle vertex of a walk `a - c - b` lies in `S`.
  have hmid : ∀ c, (cycleGraph 4).Adj a c → (cycleGraph 4).Adj c b → c ∈ S := fun c hac hcb => by
    obtain ⟨v, hv, hvS⟩ := h.exists_mem_support ha hb (.cons hac (.cons hcb .nil))
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | rfl | rfl
    exacts [(haS hvS).elim, hvS, (hbS hvS).elim]
  -- Of the 16 pairs `(a, b)`, the four with `a = b` and the eight adjacent ones are impossible;
  -- in the four others `b = a + 2`.
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hab
    | exact absurd (by decide) hadj
    | exact ⟨by decide, hmid _ (by decide) (by decide), hmid _ (by decide) (by decide)⟩

end SimpleGraph

namespace TauCeti.GraphicalModel

open SimpleGraph

open Classical in
/-- Moussouris' law on the four-cycle `0 - 1 - 2 - 3 - 0` with binary variables: mass `1` on
each of the eight configurations `x` with `x 0 ≤ x 1 ≤ x 2 ≤ x 3` or `x 0 ≥ x 1 ≥ x 2 ≥ x 3`, and
mass `0` elsewhere. -/
def moussourisLaw : (Fin 4 → Bool) → ℝ≥0 :=
  fun x => if Monotone x ∨ Antitone x then 1 else 0

open Classical in
/-- The value of Moussouris' law at a configuration `x`. -/
theorem moussourisLaw_apply (x : Fin 4 → Bool) :
    moussourisLaw x = if Monotone x ∨ Antitone x then 1 else 0 :=
  (rfl)

/-- Moussouris' law as an explicit condition on the four values of a configuration. -/
theorem moussourisLaw_eq_ite (x : Fin 4 → Bool) : moussourisLaw x =
    if x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∨ x 1 ≤ x 0 ∧ x 2 ≤ x 1 ∧ x 3 ≤ x 2 then 1 else 0 := by
  have hm : Monotone x ↔ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 := by
    refine ⟨fun h => ⟨h (by decide), h (by decide), h (by decide)⟩, fun h => ?_⟩
    rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  have ha : Antitone x ↔ x 1 ≤ x 0 ∧ x 2 ≤ x 1 ∧ x 3 ≤ x 2 := by
    refine ⟨fun h => ⟨h (by decide), h (by decide), h (by decide)⟩, fun h => ?_⟩
    rw [Fin.antitone_iff_succ_le]
    intro i
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  rw [moussourisLaw_apply]
  exact if_congr (hm.or ha) rfl rfl

/-- Moussouris' law has total mass `8`: eight configurations have mass `1`, the other eight have
mass `0`. -/
theorem sum_moussourisLaw : ∑ x, moussourisLaw x = 8 := by
  simp only [moussourisLaw_eq_ite, sum_boole]
  norm_cast

/-- Given `x 1` and `x 3`, Moussouris' law is the product of a function of `x 0`, `x 1`, `x 3`
and a function of `x 1`, `x 2`, `x 3`. -/
private theorem condIndep_moussourisLaw_zero_two {A B S : Finset (Fin 4)}
    (hAB : A ∩ B ⊆ S) (h0 : 0 ∈ A) (h2 : 2 ∈ B) (h1 : 1 ∈ S) (h3 : 3 ∈ S) :
    CondIndep moussourisLaw A B S := by
  have key : ∀ a b c d : Bool, (a ≤ b ∧ b ≤ c ∧ c ≤ d ∨ b ≤ a ∧ c ≤ b ∧ d ≤ c) ↔
      (b = d ∨ a = b) ∧ (b ≠ d ∨ c = b) := by decide
  refine condIndep_of_eq_mul hAB (f := fun x => if x 1 = x 3 ∨ x 0 = x 1 then 1 else 0)
    (g := fun x => if x 1 ≠ x 3 ∨ x 2 = x 1 then 1 else 0) (fun x y h => ?_) (fun x y h => ?_)
    fun x => ?_
  · simp only [h 0 (Or.inl h0), h 1 (Or.inr h1), h 3 (Or.inr h3)]
  · simp only [h 1 (Or.inr h1), h 2 (Or.inl h2), h 3 (Or.inr h3)]
  · rw [moussourisLaw_eq_ite, ite_zero_mul_ite_zero, one_mul]
    exact if_congr (key _ _ _ _) rfl rfl

/-- Given `x 0` and `x 2`, Moussouris' law is the product of a function of `x 0`, `x 1`, `x 2`
and a function of `x 0`, `x 2`, `x 3`. -/
private theorem condIndep_moussourisLaw_one_three {A B S : Finset (Fin 4)}
    (hAB : A ∩ B ⊆ S) (h1 : 1 ∈ A) (h3 : 3 ∈ B) (h0 : 0 ∈ S) (h2 : 2 ∈ S) :
    CondIndep moussourisLaw A B S := by
  have key : ∀ a b c d : Bool, (a ≤ b ∧ b ≤ c ∧ c ≤ d ∨ b ≤ a ∧ c ≤ b ∧ d ≤ c) ↔
      (a ≠ c ∨ b = a) ∧ (a = c ∨ d = c) := by decide
  refine condIndep_of_eq_mul hAB (f := fun x => if x 0 ≠ x 2 ∨ x 1 = x 0 then 1 else 0)
    (g := fun x => if x 0 = x 2 ∨ x 3 = x 2 then 1 else 0) (fun x y h => ?_) (fun x y h => ?_)
    fun x => ?_
  · simp only [h 0 (Or.inr h0), h 1 (Or.inl h1), h 2 (Or.inr h2)]
  · simp only [h 0 (Or.inr h0), h 2 (Or.inr h2), h 3 (Or.inl h3)]
  · rw [moussourisLaw_eq_ite, ite_zero_mul_ite_zero, one_mul]
    exact if_congr (key _ _ _ _) rfl rfl

/-- For Moussouris' law, `A ⊥ B | S` whenever `1, 3 ∈ S` and `A ∩ B ⊆ S`; for example
`{0} ⊥ {2} | {1, 3}`. -/
theorem condIndep_moussourisLaw_of_one_mem_of_three_mem {A B S : Finset (Fin 4)}
    (hAB : A ∩ B ⊆ S) (h1 : 1 ∈ S) (h3 : 3 ∈ S) : CondIndep moussourisLaw A B S := by
  by_cases hA : A ⊆ S
  · exact condIndep_of_subset hA
  by_cases hB : B ⊆ S
  · exact (condIndep_of_subset hB).symm
  obtain ⟨a, ha, haS⟩ := not_subset.1 hA
  obtain ⟨b, hb, hbS⟩ := not_subset.1 hB
  have hBA : B ∩ A ⊆ S := by rwa [inter_comm]
  -- Both `a` and `b` lie in `{0, 2}`, and they are distinct: either `a = 0` and `b = 2`, or
  -- `a = 2` and `b = 0`; the other 14 pairs contradict `a, b ∉ S` or `A ∩ B ⊆ S`.
  fin_cases a <;> fin_cases b <;> first
    | exact (haS h1).elim | exact (haS h3).elim | exact (hbS h1).elim | exact (hbS h3).elim
    | exact (haS (hAB (mem_inter.2 ⟨ha, hb⟩))).elim
    | exact condIndep_moussourisLaw_zero_two hAB ha hb h1 h3
    | exact (condIndep_moussourisLaw_zero_two hBA hb ha h1 h3).symm

/-- For Moussouris' law, `A ⊥ B | S` whenever `0, 2 ∈ S` and `A ∩ B ⊆ S`; for example
`{1} ⊥ {3} | {0, 2}`. -/
theorem condIndep_moussourisLaw_of_zero_mem_of_two_mem {A B S : Finset (Fin 4)}
    (hAB : A ∩ B ⊆ S) (h0 : 0 ∈ S) (h2 : 2 ∈ S) : CondIndep moussourisLaw A B S := by
  by_cases hA : A ⊆ S
  · exact condIndep_of_subset hA
  by_cases hB : B ⊆ S
  · exact (condIndep_of_subset hB).symm
  obtain ⟨a, ha, haS⟩ := not_subset.1 hA
  obtain ⟨b, hb, hbS⟩ := not_subset.1 hB
  have hBA : B ∩ A ⊆ S := by rwa [inter_comm]
  -- Both `a` and `b` lie in `{1, 3}`, and they are distinct: either `a = 1` and `b = 3`, or
  -- `a = 3` and `b = 1`; the other 14 pairs contradict `a, b ∉ S` or `A ∩ B ⊆ S`.
  fin_cases a <;> fin_cases b <;> first
    | exact (haS h0).elim | exact (haS h2).elim | exact (hbS h0).elim | exact (hbS h2).elim
    | exact (haS (hAB (mem_inter.2 ⟨ha, hb⟩))).elim
    | exact condIndep_moussourisLaw_one_three hAB ha hb h0 h2
    | exact (condIndep_moussourisLaw_one_three hBA hb ha h0 h2).symm

/-- Moussouris' law is globally Markov for the four-cycle. -/
theorem isGlobalMarkov_moussourisLaw :
    IsGlobalMarkov (SimpleGraph.cycleGraph 4) moussourisLaw := by
  refine isGlobalMarkov_def.2 fun A B S hsep => ?_
  by_cases hA : A ⊆ S
  · exact condIndep_of_subset hA
  by_cases hB : B ⊆ S
  · exact (condIndep_of_subset hB).symm
  obtain ⟨a, ha, haS⟩ := not_subset.1 hA
  obtain ⟨b, hb, hbS⟩ := not_subset.1 hB
  -- The two neighbours `a + 1` and `a + 3` of `a` lie in `S`.
  obtain ⟨-, h1, h3⟩ := hsep.eq_add_two_and_mem_of_cycleGraph_four (mem_coe.2 ha)
    (mem_coe.2 hb) (fun h => haS (mem_coe.1 h)) fun h => hbS (mem_coe.1 h)
  have hAB : A ∩ B ⊆ S := by simpa only [← coe_inter, coe_subset] using hsep.inter_subset
  rw [mem_coe] at h1 h3
  -- In each case `a + 1` and `a + 3` evaluate to the numerals that the lemmas take.
  fin_cases a
  · exact condIndep_moussourisLaw_of_one_mem_of_three_mem hAB h1 h3
  · exact condIndep_moussourisLaw_of_zero_mem_of_two_mem hAB h3 h1
  · exact condIndep_moussourisLaw_of_one_mem_of_three_mem hAB h3 h1
  · exact condIndep_moussourisLaw_of_zero_mem_of_two_mem hAB h1 h3

/-- The values of the configuration `0010` on a complete set of the four-cycle are also those of
a configuration of mass `1` of Moussouris' law. -/
private theorem exists_moussourisLaw_eq_one_of_isClique {C : Finset (Fin 4)}
    (hC : (cycleGraph 4).IsClique (C : Set (Fin 4))) :
    ∃ y, moussourisLaw y = 1 ∧ ∀ v ∈ C, y v = ![false, false, true, false] v := by
  have h02 : ¬(0 ∈ C ∧ 2 ∈ C) := fun h =>
    (by decide : ¬(cycleGraph 4).Adj 0 2) (hC (mem_coe.2 h.1) (mem_coe.2 h.2) (by decide))
  have h13 : ¬(1 ∈ C ∧ 3 ∈ C) := fun h =>
    (by decide : ¬(cycleGraph 4).Adj 1 3) (hC (mem_coe.2 h.1) (mem_coe.2 h.2) (by decide))
  have hone : ∀ y : Fin 4 → Bool, y 0 ≤ y 1 ∧ y 1 ≤ y 2 ∧ y 2 ≤ y 3 → moussourisLaw y = 1 :=
    fun y hy => by
      rw [moussourisLaw_eq_ite]
      exact ite_eq_left_iff.2 fun h => absurd (Or.inl hy) h
  by_cases h2 : 2 ∈ C
  · by_cases h3 : 3 ∈ C
    · -- `C ⊆ {2, 3}`, and `1110` agrees with `0010` there.
      refine ⟨![true, true, true, false], ?_, fun v hv => ?_⟩
      · rw [moussourisLaw_eq_ite]
        exact ite_eq_left_iff.2 fun h => absurd (Or.inr (by decide)) h
      fin_cases v
      exacts [(h02 ⟨hv, h2⟩).elim, (h13 ⟨hv, h3⟩).elim, rfl, rfl]
    · -- `C ⊆ {1, 2}`, and `0011` agrees with `0010` there.
      refine ⟨![false, false, true, true], hone _ (by decide), fun v hv => ?_⟩
      fin_cases v
      exacts [(h02 ⟨hv, h2⟩).elim, rfl, rfl, (h3 hv).elim]
  · -- `2 ∉ C`, and `0000` agrees with `0010` off `2`.
    refine ⟨fun _ => false, hone _ (by decide), fun v hv => ?_⟩
    fin_cases v
    exacts [rfl, rfl, (h2 hv).elim, rfl]

/-- Moussouris' law does not factorize according to the four-cycle. -/
theorem not_factorizes_moussourisLaw :
    ¬Factorizes (SimpleGraph.cycleGraph 4) moussourisLaw := by
  rw [factorizes_iff_exists_prod_univ]
  rintro ⟨ψ, hψ, h1, hp⟩
  -- The configuration `0010` has mass `0`, so one factor `ψ C` vanishes there.
  have hx : ∏ C, ψ C ![false, false, true, false] = 0 := by
    rw [← hp, moussourisLaw_eq_ite]
    exact ite_eq_right_iff.2 fun h => absurd h (by decide)
  obtain ⟨C, -, hC⟩ := prod_eq_zero_iff.1 hx
  have hCl : (cycleGraph 4).IsClique (C : Set (Fin 4)) := by
    by_contra hn
    rw [h1 C hn, Pi.one_apply] at hC
    exact one_ne_zero hC
  -- The factor `ψ C` also vanishes at a configuration of mass `1`.
  obtain ⟨y, hy, hyC⟩ := exists_moussourisLaw_eq_one_of_isClique hCl
  have hψy : ψ C y = 0 := (hψ C fun v hv => hyC v (mem_coe.1 hv)).trans hC
  rw [hp, prod_eq_zero (mem_univ C) hψy] at hy
  exact zero_ne_one hy

/-- Moussouris' law is globally Markov but does not factorize for the four-cycle: positivity
cannot be dropped from the Hammersley-Clifford theorem, even for globally Markov laws. -/
example : ∃ (G : SimpleGraph (Fin 4)) (p : (Fin 4 → Bool) → ℝ≥0),
    G.IsGlobalMarkov p ∧ ¬G.Factorizes p :=
  ⟨_, _, isGlobalMarkov_moussourisLaw, not_factorizes_moussourisLaw⟩

/-- Given `x 0` and `x 2`, the variables `x 1` and `x 3` are independent. -/
example : CondIndep moussourisLaw {1} {3} {0, 2} :=
  condIndep_moussourisLaw_of_zero_mem_of_two_mem (by decide) (by decide) (by decide)

/-- Moussouris' law is locally Markov for the four-cycle. -/
example : (SimpleGraph.cycleGraph 4).IsLocalMarkov moussourisLaw :=
  isGlobalMarkov_moussourisLaw.isLocalMarkov

end TauCeti.GraphicalModel
