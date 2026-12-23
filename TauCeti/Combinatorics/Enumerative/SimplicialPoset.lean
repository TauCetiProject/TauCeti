/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Grade
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Finset
import TauCeti.Order.Grade
import TauCeti.Order.Hom.Set

/-!
# Simplicial posets

A poset `P` with a least element `⊥` is **simplicial** if every interval `[⊥, t]` is isomorphic to
the lattice of subsets of a finite set. The face poset of a simplicial complex is an example, but
in a simplicial poset several faces may have the same vertices.

If `[⊥, t]` is isomorphic to the lattice of subsets of a `k`-element set, then `k` is the rank of
`t`: these numbers form a grading of `P` by `ℕ`, and they are the values of every such grading that
starts at `0`. If moreover `P` is finite and `W_i` is the number of `t` of rank `i`, then the
number of monotone maps `Fin m → P`, that is, of sequences `t₁ ≤ ⋯ ≤ t_m` in `P`, is `∑_i W_i m^i`
for every natural number `m`. Indeed, for `m ≥ 1` the sequences with last entry `t` are the `m`-step
multichains from `⊥` to `t` without their first entry `⊥`, and there are `m^k` of these if `t` has
rank `k`.

## Main definitions

* `TauCeti.IsSimplicialPoset P`: every interval `[⊥, t]` of `P` is isomorphic to `Finset (Fin k)`
  for some `k`.
* `TauCeti.IsSimplicialPoset.gradeMinOrder`: the grading of a simplicial poset by `ℕ`.

## Main results

* `TauCeti.isSimplicialPoset_finset`: the finite subsets of a type form a simplicial poset.
* `TauCeti.IsSimplicialPoset.grade_eq_iff`: in a simplicial poset, `t` has grade `k` if and only if
  `[⊥, t]` is isomorphic to `Finset (Fin k)`.
* `TauCeti.IsSimplicialPoset.natCard_monotone_fin_eq_sum_pow_grade` and
  `TauCeti.IsSimplicialPoset.natCard_monotone_fin_eq_sum`: the number of monotone maps
  `Fin m → P` is `∑_t m^(grade t) = ∑_i W_i m^i`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.16,
  Proposition 3.16.2.
* C. Defant, [*EnumerativeCombinatorics*](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`,
  `EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean` and
  `EnumerativeCombinatorics/Definitions.lean`, from which the definition and the proof of the
  counting formula are adapted.
-/

public section

open Finset

namespace TauCeti

variable {P : Type*} [PartialOrder P] [OrderBot P]

variable (P) in
/-- A poset `P` with a least element is **simplicial** if every interval `[⊥, t]` is isomorphic to
the lattice of subsets of a finite set. -/
def IsSimplicialPoset : Prop :=
  ∀ t : P, ∃ k : ℕ, Nonempty (Set.Icc ⊥ t ≃o Finset (Fin k))

/-- `P` is simplicial if and only if every `[⊥, t]` is isomorphic to `Finset (Fin k)` for some
`k`. -/
theorem isSimplicialPoset_iff :
    IsSimplicialPoset P ↔ ∀ t : P, ∃ k : ℕ, Nonempty (Set.Icc ⊥ t ≃o Finset (Fin k)) :=
  Iff.rfl

/-- The finite subsets of a type, ordered by inclusion, form a simplicial poset. -/
theorem isSimplicialPoset_finset (α : Type*) : IsSimplicialPoset (Finset α) := by
  intro t
  let g : Fin #t ↪ α := t.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hg : univ.map g = t := by
    rw [← map_map, map_univ_equiv, univ_eq_attach, attach_map_val]
  have hrange : Set.range (mapEmbedding g) = Set.Icc ⊥ (univ.map g) := by
    ext u
    simp [subset_map_iff, eq_comm]
  rw [hg] at hrange
  exact ⟨#t, ⟨((mapEmbedding g).orderIso.trans (Set.orderIsoOfEq _ _ hrange)).symm⟩⟩

namespace IsSimplicialPoset

/-- In a poset where `[⊥, t]` is the image of the lattice of finite subsets of `α`, the interval
below the image of `s` has `2 ^ #s` elements. -/
private theorem ncard_Icc_bot_apply {α : Type*} {t : P} (f : Finset α ↪o P)
    (hf : Set.range f = Set.Icc ⊥ t) (s : Finset α) : (Set.Icc ⊥ (f s)).ncard = 2 ^ #s := by
  classical
  have himage : Set.Icc ⊥ (f s) = f '' (Finset.Iic s : Set (Finset α)) := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨u, rfl⟩ : x ∈ Set.range f :=
        hf ▸ ⟨bot_le, hx.2.trans (hf.le (Set.mem_range_self s)).2⟩
      exact ⟨u, by simpa using hx.2, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨bot_le, f.monotone (by simpa using hu)⟩
  rw [himage, Set.ncard_image_of_injective _ f.injective, Set.ncard_coe_finset, card_Iic_finset]

/-- In a simplicial poset, each `s ≤ t` corresponds to a finite set `u` inside a `k`-element set
that corresponds to `t`, and `log₂ #[⊥, s] = #u` and `log₂ #[⊥, t] = k`. -/
private theorem exists_log_ncard_eq (hP : IsSimplicialPoset P) {s t : P} (hst : s ≤ t) :
    ∃ (k : ℕ) (f : Finset (Fin k) ↪o P) (u : Finset (Fin k)), f u = s ∧ f univ = t ∧
      Nat.log 2 (Set.Icc ⊥ s).ncard = #u ∧
      Nat.log 2 (Set.Icc ⊥ t).ncard = #(univ : Finset (Fin k)) := by
  obtain ⟨k, ⟨e⟩⟩ := hP t
  obtain ⟨f, hf, -, ht⟩ := e.exists_orderEmbedding_range_eq_Icc
  rw [top_eq_univ] at ht
  subst ht
  obtain ⟨u, rfl⟩ : s ∈ Set.range f := hf ▸ ⟨bot_le, hst⟩
  refine ⟨k, f, u, rfl, rfl, ?_, ?_⟩ <;>
    rw [ncard_Icc_bot_apply f hf, Nat.log_pow one_lt_two]

/-- The grading of a simplicial poset by `ℕ`: the grade of `t` is the number `k` for which `[⊥, t]`
is isomorphic to `Finset (Fin k)`; see `TauCeti.IsSimplicialPoset.grade_eq_iff`. -/
@[instance_reducible]
noncomputable def gradeMinOrder (hP : IsSimplicialPoset P) : GradeMinOrder ℕ P where
  grade t := Nat.log 2 (Set.Icc ⊥ t).ncard
  grade_strictMono s t hst := by
    obtain ⟨k, f, u, rfl, rfl, hs, ht⟩ := hP.exists_log_ncard_eq hst.le
    exact (hs.trans_lt (card_strictMono (f.lt_iff_lt.1 hst))).trans_eq ht.symm
  covBy_grade s t hst := by
    obtain ⟨k, f, u, rfl, rfl, hs, ht⟩ := hP.exists_log_ncard_eq hst.le
    rw [hs, ht]
    exact (CovBy.of_image f hst).card_finset
  isMin_grade t ht := by simp [ht.eq_bot]

/-- In a simplicial poset graded by `ℕ`, the grade of `t` is the number `k` for which `[⊥, t]` is
isomorphic to `Finset (Fin k)`. In particular, `k` is determined by `t`. -/
theorem grade_eq_iff [GradeMinOrder ℕ P] (hP : IsSimplicialPoset P) {t : P} {k : ℕ} :
    grade ℕ t = k ↔ Nonempty (Set.Icc ⊥ t ≃o Finset (Fin k)) := by
  have key {i : ℕ} (e : Set.Icc ⊥ t ≃o Finset (Fin i)) : grade ℕ t = i := by
    simpa using e.grade_eq_add_card
  refine ⟨?_, fun ⟨e⟩ => key e⟩
  rintro rfl
  obtain ⟨i, ⟨e⟩⟩ := hP t
  exact key e ▸ ⟨e⟩

/-- In a finite simplicial poset, the number of sequences `t₁ ≤ ⋯ ≤ t_m` is
`∑_t m^(grade t)`. -/
theorem natCard_monotone_fin_eq_sum_pow_grade [Fintype P] [GradeMinOrder ℕ P]
    (hP : IsSimplicialPoset P) (m : ℕ) :
    Nat.card {f : Fin m → P // Monotone f} = ∑ t : P, m ^ grade ℕ t := by
  rw [natCard_monotone_fin_eq_sum_numMultichains]
  refine sum_congr rfl fun t _ => ?_
  obtain ⟨e⟩ := hP.grade_eq_iff.1 (rfl : grade ℕ t = _)
  obtain ⟨f, hf, h0, h1⟩ := e.exists_orderEmbedding_range_eq_Icc
  calc numMultichains m ⊥ t = numMultichains m (f ⊥) (f ⊤) := by rw [h0, h1]
    _ = m ^ grade ℕ t := by
      rw [f.numMultichains_map (hf ▸ Set.ordConnected_Icc),
        numMultichains_eq_pow_card_sdiff bot_le]
      simp

/-- In a finite simplicial poset, the number of sequences `t₁ ≤ ⋯ ≤ t_m` is `∑_i W_i m^i`, where
`W_i` is the number of `t` such that `[⊥, t]` is isomorphic to `Finset (Fin i)`. The sum stops at
the cardinality of `P` because `W_i = 0` for every `i ≥ #P`. -/
theorem natCard_monotone_fin_eq_sum [Finite P] (hP : IsSimplicialPoset P) (m : ℕ) :
    Nat.card {f : Fin m → P // Monotone f} =
      ∑ i ∈ range (Nat.card P),
        Nat.card {t : P // Nonempty (Set.Icc ⊥ t ≃o Finset (Fin i))} * m ^ i := by
  classical
  have := Fintype.ofFinite P
  let := hP.gradeMinOrder
  have hlt (t : P) : grade ℕ t < Nat.card P := by
    obtain ⟨e⟩ := hP.grade_eq_iff.1 (rfl : grade ℕ t = _)
    calc grade ℕ t < 2 ^ grade ℕ t := Nat.lt_two_pow_self
      _ = Nat.card (Set.Icc ⊥ t) := by rw [Nat.card_congr e.toEquiv]; simp
      _ ≤ Nat.card P := Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [hP.natCard_monotone_fin_eq_sum_pow_grade,
    ← sum_fiberwise_of_maps_to (g := grade ℕ) fun t _ => mem_range.2 (hlt t)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], sum_const, smul_eq_mul]
  simp_rw [← hP.grade_eq_iff]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end IsSimplicialPoset

end TauCeti
