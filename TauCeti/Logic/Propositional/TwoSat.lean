/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
public import TauCeti.Logic.Propositional.Clause

import Mathlib.Order.Zorn

/-!
# The implication relation of a clause set and the 2-SAT criterion

A clause `{¬a, b}` is read as the implication from the literal `a` to the literal `b`. For a clause
set `S`, the relation `Implies S a b` holds when `{¬a, b} ∈ S`, and a chain from `a` to `b` is an
instance of `Relation.ReflTransGen (Implies S) a b`. A clause `{l, k}` with `l ≠ k` gives the two
pairs `(¬l, k)` and `(¬k, l)`, a unit clause `{l}` gives the single pair `(¬l, l)`, and clauses
with no literal or with more than two literals give none.

For a clause set of width at most two, that is, each of whose clauses has at most two literals,
the chains decide satisfiability: such a set, finite or infinite, is satisfiable exactly when it
does not contain the empty clause and no literal is joined to its negation by chains in both
directions. They also decide which clauses of width at most two a satisfiable set of width at
most two entails.

The proof of the criterion uses Zorn's lemma, which gives a maximal set `M` of literals that is
closed under chains and contains no literal together with its negation. Maximality forces `M` to
contain a literal of every variable, and the assignment that makes the literals of `M` true is
then a model.

## Main definitions

* `TauCeti.Propositional.Implies S a b`: the clause `{¬a, b}` belongs to `S`.

## Main statements

* `TauCeti.Propositional.implies_negate_negate_iff`,
  `TauCeti.Propositional.reflTransGen_implies_negate_negate_iff`: contraposition, for one
  implication and for chains.
* `TauCeti.Propositional.Models.apply_eq_of_reflTransGen_implies`: soundness of chains: a model
  that makes the start of a chain true makes its end true.
* `TauCeti.Propositional.exists_models_forall_apply_eq`: for a clause set of width at most two
  without the empty clause and without a literal joined to its negation in both directions, every
  set of literals that is closed under chains and contains no literal together with its negation
  is made true by a model.
* `TauCeti.Propositional.satisfiable_iff_not_reflTransGen_implies`: the criterion of Aspvall,
  Plass and Tarjan.
* `TauCeti.Propositional.entails_pair_of_reflTransGen_implies`: the chain conditions for a clause
  `{¬a, b}` imply its entailment, for every clause set.
* `TauCeti.Propositional.Satisfiable.entails_pair_iff`,
  `TauCeti.Propositional.Satisfiable.entails_singleton_iff`: the clauses `{¬a, b}` and `{l}`
  entailed by a satisfiable clause set of width at most two.

## References

* B. Aspvall, M. F. Plass and R. E. Tarjan, *A linear-time algorithm for testing the truth of
  certain quantified Boolean formulas*, Inform. Process. Lett. **8** (1979), 121–123.
-/

public section

open Std.Sat (Literal)
open Relation

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V] {S : Set (Clause V)} {C : Clause V} {τ : V → Bool}
  {a b x : Literal V}

/-- The **implication relation** of a clause set: `a` implies `b` when the clause `{¬a, b}`
belongs to `S`. A unit clause `{b}` gives the single pair `(¬b, b)`. -/
def Implies (S : Set (Clause V)) (a b : Literal V) : Prop :=
  ({a.negate, b} : Clause V) ∈ S

theorem implies_iff : Implies S a b ↔ ({a.negate, b} : Clause V) ∈ S := Iff.rfl

/-- The negation of `a` implies `b` exactly when the clause `{a, b}` belongs to `S`. -/
theorem implies_negate_left_iff : Implies S a.negate b ↔ ({a, b} : Clause V) ∈ S := by
  rw [implies_iff, Literal.negate_negate]

/-- Contraposition: `¬a` implies `¬b` exactly when `b` implies `a`. -/
@[simp]
theorem implies_negate_negate_iff : Implies S a.negate b.negate ↔ Implies S b a := by
  rw [implies_negate_left_iff, implies_iff, Finset.pair_comm]

/-- Contraposition for chains: there is a chain from `¬a` to `¬b` exactly when there is a chain
from `b` to `a`. -/
@[simp]
theorem reflTransGen_implies_negate_negate_iff :
    ReflTransGen (Implies S) a.negate b.negate ↔ ReflTransGen (Implies S) b a := by
  have key : ∀ {a b : Literal V}, ReflTransGen (Implies S) a b →
      ReflTransGen (Implies S) b.negate a.negate := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.head (implies_negate_negate_iff.2 hbc)
  exact ⟨fun h ↦ by simpa using key h, key⟩

/-- Soundness of an implication: if `a` implies `b`, a model of `S` that makes `a` true makes `b`
true. -/
theorem Models.apply_eq_of_implies (hτ : Models τ S) (h : Implies S a b) (ha : τ a.1 = a.2) :
    τ b.1 = b.2 := by
  rcases satisfies_insert.1 (hτ.satisfies (implies_iff.1 h)) with h' | h'
  · simp [ha] at h'
  · exact satisfies_singleton.1 h'

/-- Soundness of chains: if there is a chain from `a` to `b`, a model of `S` that makes `a` true
makes `b` true. -/
theorem Models.apply_eq_of_reflTransGen_implies (hτ : Models τ S)
    (h : ReflTransGen (Implies S) a b) (ha : τ a.1 = a.2) : τ b.1 = b.2 := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih => exact hτ.apply_eq_of_implies hbc ih

/-- In a satisfiable clause set no literal is joined to its negation by chains in both
directions. -/
theorem Satisfiable.not_reflTransGen_implies_negate (h : Satisfiable S) (l : Literal V) :
    ¬(ReflTransGen (Implies S) l l.negate ∧ ReflTransGen (Implies S) l.negate l) := by
  obtain ⟨τ, hτ⟩ := satisfiable_iff.1 h
  rintro ⟨h₁, h₂⟩
  by_cases hl : τ l.1 = l.2
  · have hn := hτ.apply_eq_of_reflTransGen_implies h₁ hl
    simp [hl] at hn
  · exact hl (hτ.apply_eq_of_reflTransGen_implies h₂ (by simpa using Bool.eq_not_of_ne hl))

/-- If a clause `C` of `S` has at most two literals, then for each literal `x` of `C` the
negation of `x` implies some literal of `C`: the other literal of `C`, or `x` itself when `C` is
the unit clause `{x}`. -/
theorem exists_mem_implies_negate_of_mem (hC : C ∈ S) (hC₂ : C.card ≤ 2) (hx : x ∈ C) :
    ∃ y ∈ C, Implies S x.negate y := by
  by_cases h : ∃ y ∈ C, y ≠ x
  · obtain ⟨y, hy, hyx⟩ := h
    have hxy : ({x, y} : Clause V) = C := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy))
      (by rwa [Finset.card_pair_eq_two_iff.2 hyx.symm])
    exact ⟨y, hy, implies_negate_left_iff.2 (by rwa [hxy])⟩
  · push Not at h
    have hCx : C = {x} := Finset.eq_singleton_iff_unique_mem.2 ⟨hx, h⟩
    refine ⟨x, hx, implies_negate_left_iff.2 ?_⟩
    rwa [Finset.pair_eq_singleton, ← hCx]

/-- The union of a nonempty chain of sets of literals that are closed under chains of `S` and
contain no literal together with its negation has the same two properties. -/
private theorem sUnion_closed_consistent {c : Set (Set (Literal V))}
    (hc : ∀ M ∈ c, (∀ a ∈ M, ∀ b, ReflTransGen (Implies S) a b → b ∈ M) ∧
      ∀ a ∈ M, a.negate ∉ M)
    (hchain : IsChain (· ⊆ ·) c) :
    (∀ a ∈ ⋃₀ c, ∀ b, ReflTransGen (Implies S) a b → b ∈ ⋃₀ c) ∧
      ∀ a ∈ ⋃₀ c, a.negate ∉ ⋃₀ c := by
  refine ⟨?_, ?_⟩
  · rintro a ⟨M, hM, ha⟩ b hab
    exact Set.mem_sUnion_of_mem ((hc M hM).1 a ha b hab) hM
  · rintro a ⟨M, hM, ha⟩ ⟨N, hN, hna⟩
    rcases hchain.total hM hN with hMN | hNM
    · exact (hc N hN).2 a (hMN ha) hna
    · exact (hc M hM).2 a ha (hNM hna)

/-- Adjoining to a set `M` of literals, closed under chains of `S` and without a literal together
with its negation, all the literals reached by a chain from `j` keeps both properties, provided
`j.negate ∉ M` and there is no chain from `j` to `j.negate`. -/
private theorem union_closed_consistent {M : Set (Literal V)}
    (hM : (∀ a ∈ M, ∀ b, ReflTransGen (Implies S) a b → b ∈ M) ∧ ∀ a ∈ M, a.negate ∉ M)
    {j : Literal V} (hj : j.negate ∉ M) (hjj : ¬ReflTransGen (Implies S) j j.negate) :
    (∀ a ∈ M ∪ {k | ReflTransGen (Implies S) j k}, ∀ b, ReflTransGen (Implies S) a b →
        b ∈ M ∪ {k | ReflTransGen (Implies S) j k}) ∧
      ∀ a ∈ M ∪ {k | ReflTransGen (Implies S) j k},
        a.negate ∉ M ∪ {k | ReflTransGen (Implies S) j k} := by
  obtain ⟨hMc, hMn⟩ := hM
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  -- No chain leads from `j` to the negation of a literal of `M`: by contraposition it would
  -- lead from that literal to `j.negate`, which would then belong to `M`.
  have hneg : ∀ a ∈ M, ¬ReflTransGen (Implies S) j a.negate := fun a ha hja ↦
    hj (hMc a ha _ (by simpa using reflTransGen_implies_negate_negate_iff.2 hja))
  refine ⟨?_, ?_⟩
  · rintro a (ha | ha) b hab
    · exact Or.inl (hMc a ha b hab)
    · exact Or.inr (ReflTransGen.trans ha hab)
  · rintro a (ha | ha) (hna | hna)
    · exact hMn a ha hna
    · exact hneg a ha hna
    · exact hneg a.negate hna (by simpa using ha)
    · exact hjj (ReflTransGen.trans ha
        (by simpa using reflTransGen_implies_negate_negate_iff.2 hna))

/-- A maximal set of literals that is closed under chains of `S` and contains no literal together
with its negation contains, for each literal, the literal or its negation, provided no literal is
joined to its negation by chains in both directions. -/
private theorem mem_or_negate_mem_of_maximal
    (hl : ∀ l : Literal V,
      ¬(ReflTransGen (Implies S) l l.negate ∧ ReflTransGen (Implies S) l.negate l))
    {M : Set (Literal V)}
    (hM : Maximal (fun M ↦ (∀ a ∈ M, ∀ b, ReflTransGen (Implies S) a b → b ∈ M) ∧
      ∀ a ∈ M, a.negate ∉ M) M) (k : Literal V) :
    k ∈ M ∨ k.negate ∈ M := by
  -- A literal `j` with `j, j.negate ∉ M` has a chain to `j.negate`: otherwise the literals
  -- reached from `j` could be adjoined to `M`.
  have hext : ∀ j, j ∉ M → j.negate ∉ M → ReflTransGen (Implies S) j j.negate := by
    intro j hj hjn
    by_contra hjj
    have hjM : j ∈ M ∪ {k | ReflTransGen (Implies S) j k} :=
      Set.mem_union_right M (Set.mem_ofPred_eq.mpr .refl)
    rw [← hM.eq_of_subset (union_closed_consistent hM.prop hjn hjj) Set.subset_union_left]
      at hjM
    exact hj hjM
  by_contra! hk
  exact hl k ⟨hext k hk.1 hk.2, by simpa using hext k.negate hk.2 (by simpa using hk.1)⟩

/-- Let `S` have width at most two, not contain the empty clause, and join no literal to its
negation by chains in both directions. Then every set `T` of literals that is closed under
chains of `S` and contains no literal together with its negation is made true by some model of
`S`. -/
theorem exists_models_forall_apply_eq (hS : ∀ C ∈ S, C.card ≤ 2) (h₀ : ∅ ∉ S)
    (hl : ∀ l : Literal V,
      ¬(ReflTransGen (Implies S) l l.negate ∧ ReflTransGen (Implies S) l.negate l))
    {T : Set (Literal V)}
    (hT : (∀ a ∈ T, ∀ b, ReflTransGen (Implies S) a b → b ∈ T) ∧ ∀ a ∈ T, a.negate ∉ T) :
    ∃ τ : V → Bool, Models τ S ∧ ∀ a ∈ T, τ a.1 = a.2 := by
  classical
  obtain ⟨M, hTM, hM⟩ := zorn_subset_nonempty
    {M : Set (Literal V) | (∀ a ∈ M, ∀ b, ReflTransGen (Implies S) a b → b ∈ M) ∧
      ∀ a ∈ M, a.negate ∉ M}
    (fun c hc hchain _ ↦ ⟨⋃₀ c, sUnion_closed_consistent (fun M hM ↦ hc hM) hchain,
      fun _ hM ↦ Set.subset_sUnion_of_mem hM⟩) T hT
  obtain ⟨hMc, hMn⟩ := hM.prop
  -- The assignment makes `v` true exactly when the positive literal of `v` belongs to `M`.
  have hlit : ∀ a ∈ M, decide ((a.1, true) ∈ M) = a.2 := by
    rintro ⟨v, _ | _⟩ ha
    · simpa using hMn _ ha
    · simpa using ha
  refine ⟨fun v ↦ decide ((v, true) ∈ M), models_iff.2 fun C hC ↦ ?_,
    fun a ha ↦ hlit a (hTM ha)⟩
  have hC₀ : C ≠ ∅ := by
    rintro rfl
    exact h₀ hC
  obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.1 hC₀
  by_cases hxM : x ∈ M
  · exact satisfies_of_mem hx (hlit x hxM)
  · obtain ⟨y, hy, hxy⟩ := exists_mem_implies_negate_of_mem hC (hS C hC) hx
    have hnx := (mem_or_negate_mem_of_maximal hl hM x).resolve_left hxM
    exact satisfies_of_mem hy (hlit y (hMc _ hnx _ (.single hxy)))

/-- **The theorem of Aspvall, Plass and Tarjan**: a set of clauses with at most two literals
each, finite or infinite, is satisfiable if and only if it does not contain the empty clause and
no literal is joined to its negation by chains of implications in both directions. -/
theorem satisfiable_iff_not_reflTransGen_implies (S : Set (Clause V))
    (hS : ∀ C ∈ S, C.card ≤ 2) :
    Satisfiable S ↔ ∅ ∉ S ∧ ∀ l : Literal V,
      ¬ (ReflTransGen (Implies S) l l.negate ∧ ReflTransGen (Implies S) l.negate l) := by
  refine ⟨fun h ↦ ⟨fun h₀ ↦ not_satisfiable_of_empty_mem h₀ h,
    h.not_reflTransGen_implies_negate⟩, fun ⟨h₀, hl⟩ ↦ ?_⟩
  obtain ⟨τ, hτ, -⟩ := exists_models_forall_apply_eq hS h₀ hl (T := ∅) (by simp)
  exact hτ.satisfiable

/-- Soundness of the chain conditions for a clause `{¬a, b}`: a clause set entails `{¬a, b}` when
there is a chain from `a` to `b`, from `a` to `¬a`, or from `¬b` to `b`. -/
theorem entails_pair_of_reflTransGen_implies
    (hab : ReflTransGen (Implies S) a b ∨ ReflTransGen (Implies S) a a.negate ∨
      ReflTransGen (Implies S) b.negate b) :
    Entails S {a.negate, b} := by
  refine entails_iff.2 fun τ hτ ↦ ?_
  by_cases ha : τ a.1 = a.2
  · refine satisfies_insert.2 (Or.inr (satisfies_singleton.2 ?_))
    rcases hab with hab | haa | hbb
    · exact hτ.apply_eq_of_reflTransGen_implies hab ha
    · have hn := hτ.apply_eq_of_reflTransGen_implies haa ha
      simp [ha] at hn
    · by_contra hb
      exact hb (hτ.apply_eq_of_reflTransGen_implies hbb (by simpa using Bool.eq_not_of_ne hb))
  · exact satisfies_insert.2 (Or.inl (by simpa using Bool.eq_not_of_ne ha))

/-- A satisfiable clause set `S` of width at most two entails the clause `{¬a, b}` exactly when
there is a chain from `a` to `b`, from `a` to `¬a`, or from `¬b` to `b`. -/
theorem Satisfiable.entails_pair_iff (h : Satisfiable S) (hS : ∀ C ∈ S, C.card ≤ 2)
    (a b : Literal V) :
    Entails S {a.negate, b} ↔ ReflTransGen (Implies S) a b ∨
      ReflTransGen (Implies S) a a.negate ∨ ReflTransGen (Implies S) b.negate b := by
  refine ⟨fun hab ↦ ?_, entails_pair_of_reflTransGen_implies⟩
  by_contra! hne
  obtain ⟨h₁, h₂, h₃⟩ := hne
  -- The literals reached from `a` or from `¬b` form a consistent set closed under chains, so
  -- some model makes `a` and `¬b` true and falsifies `{¬a, b}`.
  have hT := union_closed_consistent (union_closed_consistent (M := ∅) (j := a)
    ⟨by simp, by simp⟩ (Set.notMem_empty _) h₂) (j := b.negate)
    (by simpa using h₁) (by simpa using h₃)
  have hrefl : ∀ j : Literal V, j ∈ {k | ReflTransGen (Implies S) j k} := fun j ↦
    Set.mem_ofPred_eq.mpr .refl
  obtain ⟨τ, hτ, hτT⟩ := exists_models_forall_apply_eq hS
    (fun h₀ ↦ not_satisfiable_of_empty_mem h₀ h) h.not_reflTransGen_implies_negate hT
  have ha : τ a.1 = a.2 := hτT a (Set.mem_union_left _ (Set.mem_union_right _ (hrefl a)))
  have hb : τ b.negate.1 = b.negate.2 := hτT b.negate (Set.mem_union_right _ (hrefl b.negate))
  rcases satisfies_insert.1 (hab.satisfies hτ) with h' | h'
  · simp [ha] at h'
  · simp [satisfies_singleton.1 h'] at hb

/-- A satisfiable clause set `S` of width at most two entails the unit clause `{l}` exactly when
there is a chain from `¬l` to `l`. -/
theorem Satisfiable.entails_singleton_iff (h : Satisfiable S) (hS : ∀ C ∈ S, C.card ≤ 2)
    (l : Literal V) :
    Entails S {l} ↔ ReflTransGen (Implies S) l.negate l := by
  simpa [Finset.pair_eq_singleton] using h.entails_pair_iff hS l.negate l

/-! ### Examples -/

-- The unit convention: `{x}` gives the pair `(¬x, x)`.
example (x : Literal V) : Implies {{x}} x.negate x := by
  simp [implies_negate_left_iff]

-- `{{x}, {¬x}}` is unsatisfiable: `x` and `¬x` are joined by implications in both directions.
example (x : Literal V) : ¬Satisfiable ({{x}, {x.negate}} : Set (Clause V)) := by
  rw [satisfiable_iff_not_reflTransGen_implies _ (by simp)]
  rintro ⟨-, hl⟩
  refine hl x ⟨.single ?_, .single ?_⟩
  · simp [implies_iff]
  · simp [implies_negate_left_iff]

-- The condition `∅ ∉ S` is needed: `{∅}` gives no pairs at all and is unsatisfiable.
example (a b : Literal V) : ¬Implies {∅} a b := by
  simp [implies_iff]

-- The chains of `{{x, y}, {¬x, y}, {¬y}}`: `¬y → x → y` and `y → ¬y`; the set is unsatisfiable.
example (x y : Literal V) :
    ¬Satisfiable ({{x, y}, {x.negate, y}, {y.negate}} : Set (Clause V)) := by
  rw [satisfiable_iff_not_reflTransGen_implies _ (by simp [Finset.card_le_two])]
  rintro ⟨-, hl⟩
  refine hl y ⟨.single ?_, .head (b := x) ?_ (.single ?_)⟩
  · simp [implies_iff]
  · exact implies_negate_left_iff.2 (by rw [Finset.pair_comm]; simp)
  · simp [implies_iff]

-- A tautological clause `{x, ¬x}` gives the two loops `(x, x)` and `(¬x, ¬x)`.
example (x : Literal V) :
    Implies {{x, x.negate}} x x ∧ Implies {{x, x.negate}} x.negate x.negate :=
  ⟨implies_iff.2 (by rw [Finset.pair_comm]; simp), implies_negate_left_iff.2 (by simp)⟩

-- The width hypothesis is needed: clauses with three literals give no pairs.
example (S : Set (Clause V)) (hS : ∀ C ∈ S, C.card = 3) (a b : Literal V) : ¬Implies S a b :=
  fun h ↦ by
    have h₃ := hS _ (implies_iff.1 h)
    have h₂ : ({a.negate, b} : Clause V).card ≤ 2 := Finset.card_le_two
    omega

end TauCeti.Propositional
