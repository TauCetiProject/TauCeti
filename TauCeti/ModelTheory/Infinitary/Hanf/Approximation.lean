/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.EM.Template
public import TauCeti.SetTheory.Cardinal.Partition.ErdosRado

import Mathlib.Data.Set.Finite.Lattice

/-!
# Approximation of truth assignments by homogeneous sets

Morley's proof that `ℶ_ω₁` bounds the Hanf number of `L_{ω₁ω}` builds an Ehrenfeucht–Mostowski
template one formula at a time. A *condition* is a pair `(pos, neg)` of sets of formulas in bound
positions, those to be declared true and those to be declared false of increasing tuples. The
template is not read off from an indiscernible sequence in a single model, which need not exist;
instead the construction keeps every condition *cofinally approximated*: for every `α < ω₁`, some
model of the ambient sentence `σ`, with an extra linear order on its carrier, contains a set of
cardinality at least `ℶ_ α` on whose increasing tuples every member of `pos` is true and every
member of `neg` is false.

The Erdős–Rado theorem keeps conditions cofinally approximated as formulas are decided. To decide
a formula of arity `n` at level `α`, approximate at `ℶ_ (α + n)`, colour the increasing `n`-tuples
of the approximating set, and pass to a homogeneous subset of cardinality `ℶ_ α`
(`Cardinal.partitionRel_beth_add`). The colour obtained depends on `α`, but there are only
countably many colours, so by the `ω₁`-pigeonhole principle
(`TauCeti.exists_isCofinal_fiber_Iio_omega_one`) one colour occurs at unboundedly many levels, and
approximation passes down to smaller levels.

Deciding the members of a countable set of formulas one at a time along an enumeration, and
choosing a witness for each disjunction declared true and each conjunction declared false at its own
stage, yields a total, `ω`-complete truth assignment on that set every finite part of which is
cofinally approximated. The Ehrenfeucht–Mostowski template of the Morley–Hanf theorem is read off
from this assignment.

## Main definitions

* `FirstOrder.Language.IsApproximatedOn pos neg H`: the members of `pos` hold and those of `neg`
  fail on the increasing tuples of a set `H` in a linearly ordered structure.
* `FirstOrder.Language.IsApproximatedAt σ pos neg κ`: some model of `σ`, linearly ordered, has a
  set of cardinality at least `κ` on whose increasing tuples the members of `pos` hold and those of
  `neg` fail.
* `FirstOrder.Language.IsCofinallyApproximated σ pos neg`: approximation at `ℶ_ α` for every
  `α < ω₁`.

## Main results

* `FirstOrder.Language.EMTemplate.exists_realizesOn_of_approximated`: approximation at `ℵ₀`
  yields an infinite injective sequence realizing the template on the given set of formulas.
* `FirstOrder.Language.isCofinallyApproximated_iff_forall_exists_le`: cofinal approximation is
  approximation at unboundedly many levels below `ω₁`.
* `FirstOrder.Language.isCofinallyApproximated_start`: if `σ ∧ ψ` has models of cardinality at
  least `ℶ_ α` for every `α < ω₁`, then the Morley seed of `ψ` (the sentence `ψ` and the formula
  `x₀ ≠ x₁`) is cofinally approximated in models of `σ`.
* `FirstOrder.Language.IsCofinallyApproximated.decide`: for every formula, adding it to `pos` or
  adding it to `neg` (at least one of the two) keeps a cofinally approximated condition cofinally
  approximated.
* `FirstOrder.Language.IsCofinallyApproximated.exists_iSup_witness`: if a countable disjunction is
  in `pos`, one of its disjuncts can be added to `pos`.
* `FirstOrder.Language.IsCofinallyApproximated.exists_iInf_witness`: if a countable conjunction is
  in `neg`, one of its conjuncts can be added to `neg`.
* `FirstOrder.Language.IsCofinallyApproximated.disjoint`: a cofinally approximated condition
  declares no formula both true and false.
* `FirstOrder.Language.IsCofinallyApproximated.exists_total`: a cofinally approximated condition
  extends to a total, `ω`-complete truth assignment on a countable set of formulas, all of whose
  finite parts are cofinally approximated.

## References

* D. Marker, *Lectures on Infinitary Model Theory*, Lecture Notes in Logic 46 (2016), proof of
  Theorem 5.2: the two claims on deciding formulas and choosing witnesses, there stated for a
  consistency property of finite sets of sentences with new constants for the indiscernibles, and
  the chain of conditions built from them.
* C. Freer, `cameronfreer/infinitary-logic` (Apache-2.0) at commit
  `518a366cba97b1ae8c4dc64a297a396939bc3e0b`: `InfinitaryLogic/Methods/MarkerStage.lean` treats the
  same step of the proof, with the Erdős–Rado re-homogenization and the `ω₁`-pigeonhole.
-/

public section

universe u v w

open Cardinal Ordinal Set TauCeti

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}} {σ : L.Sentenceω}
  {pos neg pos' neg' : Set (Σ n, L.BoundedFormulaω Empty n)} {κ κ' : Cardinal.{w}}

section IsApproximatedOn

variable {N : Type*} [L.Structure N] [LinearOrder N] {H H' : Set N}

/-- A set `H` in a linearly ordered `L`-structure *approximates* the condition `(pos, neg)` when
every member of `pos` holds, and every member of `neg` fails, at every increasing tuple from `H`. -/
def IsApproximatedOn (pos neg : Set (Σ n, L.BoundedFormulaω Empty n)) (H : Set N) : Prop :=
  ∀ (q : Σ n, L.BoundedFormulaω Empty n) (t : Fin q.1 ↪o N), (∀ i, t i ∈ H) →
    (q ∈ pos → q.2.Realize (Empty.elim : Empty → N) t) ∧
    (q ∈ neg → ¬q.2.Realize (Empty.elim : Empty → N) t)

theorem isApproximatedOn_iff :
    IsApproximatedOn pos neg H ↔
      ∀ (q : Σ n, L.BoundedFormulaω Empty n) (t : Fin q.1 ↪o N), (∀ i, t i ∈ H) →
        (q ∈ pos → q.2.Realize (Empty.elim : Empty → N) t) ∧
        (q ∈ neg → ¬q.2.Realize (Empty.elim : Empty → N) t) :=
  Iff.rfl

/-- Approximation by a set passes to smaller conditions and smaller sets. -/
theorem IsApproximatedOn.mono (h : IsApproximatedOn pos neg H) (hpos : pos' ⊆ pos)
    (hneg : neg' ⊆ neg) (hH : H' ⊆ H) : IsApproximatedOn pos' neg' H' := fun q t ht ↦
  ⟨fun hq ↦ (h q t fun i ↦ hH (ht i)).1 (hpos hq), fun hq ↦ (h q t fun i ↦ hH (ht i)).2 (hneg hq)⟩

/-- A formula that holds at every increasing tuple from `H` can be added to the true formulas. -/
theorem IsApproximatedOn.insert_pos (h : IsApproximatedOn pos neg H) {n : ℕ}
    {ψ : L.BoundedFormulaω Empty n}
    (hψ : ∀ t : Fin n ↪o N, (∀ i, t i ∈ H) → ψ.Realize (Empty.elim : Empty → N) t) :
    IsApproximatedOn (insert ⟨n, ψ⟩ pos) neg H := by
  refine fun q t ht ↦ ⟨?_, (h q t ht).2⟩
  rintro (rfl | hq)
  · exact hψ t ht
  · exact (h q t ht).1 hq

/-- A formula that fails at every increasing tuple from `H` can be added to the false formulas. -/
theorem IsApproximatedOn.insert_neg (h : IsApproximatedOn pos neg H) {n : ℕ}
    {ψ : L.BoundedFormulaω Empty n}
    (hψ : ∀ t : Fin n ↪o N, (∀ i, t i ∈ H) → ¬ψ.Realize (Empty.elim : Empty → N) t) :
    IsApproximatedOn pos (insert ⟨n, ψ⟩ neg) H := by
  refine fun q t ht ↦ ⟨(h q t ht).1, ?_⟩
  rintro (rfl | hq)
  · exact hψ t ht
  · exact (h q t ht).2 hq

/-- A set with infinitely many points cannot approximate a condition declaring some formula both
true and false: that formula would have to hold and fail at an increasing tuple from the set. -/
theorem IsApproximatedOn.disjoint (h : IsApproximatedOn pos neg H) (hH : H.Infinite) :
    Disjoint pos neg := by
  refine Set.disjoint_left.2 fun q hp hn ↦ ?_
  obtain ⟨s, hsH, hs⟩ := hH.exists_subset_card_eq q.1
  have ht (i : Fin q.1) : s.orderEmbOfFin hs i ∈ H := hsH (s.orderEmbOfFin_mem hs i)
  exact (h q _ ht).2 hn ((h q _ ht).1 hp)

end IsApproximatedOn

/-- A condition `(pos, neg)` is *approximated at `κ`* in models of `σ` when some model `N` of `σ`,
with a linear order on its carrier, has a set `H` of cardinality at least `κ` such that every
member of `pos` holds, and every member of `neg` fails, at every increasing tuple from `H`. The
linear order is extra data, not a symbol of `L`. -/
def IsApproximatedAt (σ : L.Sentenceω) (pos neg : Set (Σ n, L.BoundedFormulaω Empty n))
    (κ : Cardinal.{w}) : Prop :=
  ∃ (N : Type w) (_ : L.Structure N) (_ : LinearOrder N) (H : Set N),
    SentenceInf.Realize σ N ∧ κ ≤ #H ∧ IsApproximatedOn pos neg H

theorem isApproximatedAt_iff :
    IsApproximatedAt σ pos neg κ ↔
      ∃ (N : Type w) (_ : L.Structure N) (_ : LinearOrder N) (H : Set N),
        SentenceInf.Realize σ N ∧ κ ≤ #H ∧ IsApproximatedOn pos neg H :=
  Iff.rfl

/-- Approximation passes to smaller conditions and smaller cardinals. -/
theorem IsApproximatedAt.mono (h : IsApproximatedAt σ pos neg κ) (hpos : pos' ⊆ pos)
    (hneg : neg' ⊆ neg) (hκ : κ' ≤ κ) : IsApproximatedAt σ pos' neg' κ' := by
  obtain ⟨N, _, _, H, hσ, hH, hpn⟩ := h
  exact ⟨N, _, _, H, hσ, hκ.trans hH, hpn.mono hpos hneg subset_rfl⟩

/-- The empty condition is approximated at `κ` exactly when `σ` has a model of cardinality at
least `κ`. -/
theorem isApproximatedAt_empty_empty_iff :
    IsApproximatedAt σ ∅ ∅ κ ↔ ∃ (N : Type w) (_ : L.Structure N),
      SentenceInf.Realize σ N ∧ κ ≤ #N := by
  refine ⟨fun ⟨N, _, _, H, hσ, hH, _⟩ ↦ ⟨N, _, hσ, hH.trans (mk_set_le H)⟩, ?_⟩
  rintro ⟨N, _, hσ, hN⟩
  obtain ⟨_, -⟩ := exists_wellFoundedLT N
  exact ⟨N, _, inferInstance, Set.univ, hσ, by rwa [mk_univ], fun _ _ _ ↦ ⟨False.elim, False.elim⟩⟩

/-- An infinite approximation of the two parts of a template on `Δ` gives an injective
sequence realizing the template there, in a model of the ambient sentence. -/
theorem EMTemplate.exists_realizesOn_of_approximated
    {Φ : L.EMTemplate} {Δ : Set (Σ n, L.BoundedFormulaω Empty n)}
    (h : IsApproximatedAt σ {p ∈ Δ | p.2 ∈ Φ.formulas p.1}
      {p ∈ Δ | p.2 ∉ Φ.formulas p.1} (ℵ₀ : Cardinal.{w})) :
    ∃ (N : Type w) (_ : L.Structure N) (I : Type w) (_ : LinearOrder I) (_ : Infinite I)
      (a : I → N), SentenceInf.Realize σ N ∧ Function.Injective a ∧ Φ.RealizesOn a Δ := by
  obtain ⟨N, _, _, H, hσ, hH, ha⟩ := isApproximatedAt_iff.mp h
  refine ⟨N, _, H, inferInstance, infinite_iff.2 hH, Subtype.val, hσ, Subtype.val_injective, ?_⟩
  apply realizesOn_def.mpr
  intro p hp t
  obtain ⟨ht, hf⟩ := isApproximatedOn_iff.mp ha p
    (t.trans (OrderEmbedding.subtype (· ∈ H))) fun i ↦ (t i).property
  exact ⟨fun hr ↦ Classical.byContradiction fun hn ↦ hf ⟨hp, hn⟩ hr, fun hm ↦ ht ⟨hp, hm⟩⟩

variable (σ pos neg) in
/-- A condition `(pos, neg)` is *cofinally approximated* in models of `σ` when it is approximated
at `ℶ_ α` for every countable ordinal `α`. -/
def IsCofinallyApproximated : Prop :=
  ∀ α : Ordinal.{w}, α < ω₁ → IsApproximatedAt σ pos neg (ℶ_ α)

theorem isCofinallyApproximated_iff :
    IsCofinallyApproximated.{u, v, w} σ pos neg ↔
      ∀ α : Ordinal.{w}, α < ω₁ → IsApproximatedAt σ pos neg (ℶ_ α) :=
  Iff.rfl

/-- Cofinal approximation passes to smaller conditions. -/
theorem IsCofinallyApproximated.mono (h : IsCofinallyApproximated.{u, v, w} σ pos neg)
    (hpos : pos' ⊆ pos) (hneg : neg' ⊆ neg) : IsCofinallyApproximated.{u, v, w} σ pos' neg' :=
  fun α hα ↦ (h α hα).mono hpos hneg le_rfl

/-- **Cofinal approximation is approximation at unboundedly many levels.** Approximation at
`ℶ_ α` implies approximation at `ℶ_ β` for `β ≤ α`, so a condition approximated at `ℶ_ α` for
unboundedly many `α < ω₁` is approximated at all of them. -/
theorem isCofinallyApproximated_iff_forall_exists_le :
    IsCofinallyApproximated.{u, v, w} σ pos neg ↔
      ∀ β : Ordinal.{w}, β < ω₁ → ∃ α, β ≤ α ∧ α < ω₁ ∧ IsApproximatedAt σ pos neg (ℶ_ α) := by
  refine ⟨fun h β hβ ↦ ⟨β, le_rfl, hβ, h β hβ⟩, fun h β hβ ↦ ?_⟩
  obtain ⟨α, hβα, -, hα⟩ := h β hβ
  exact hα.mono subset_rfl subset_rfl (beth_le_beth.2 hβα)

/-- **The start condition.** If, for every `α < ω₁`, some model of `σ` that also satisfies `ψ` has
cardinality at least `ℶ_ α`, then the Morley seed of `ψ`, made of the sentence `ψ` and the formula
`x₀ ≠ x₁`, is cofinally approximated in models of `σ`: take the whole model, with any linear
order. -/
theorem isCofinallyApproximated_start {ψ : L.Sentenceω}
    (h : ∀ α : Ordinal.{w}, α < ω₁ → ∃ (N : Type w) (_ : L.Structure N),
      SentenceInf.Realize σ N ∧ SentenceInf.Realize ψ N ∧ ℶ_ α ≤ #N) :
    IsCofinallyApproximated.{u, v, w} σ (morleySeed ψ) ∅ := by
  intro α hα
  obtain ⟨N, _, hσ, hψ, hN⟩ := h α hα
  obtain ⟨_, -⟩ := exists_wellFoundedLT N
  refine ⟨N, _, inferInstance, Set.univ, hσ, by rwa [mk_univ], fun q t _ ↦ ⟨?_, False.elim⟩⟩
  rw [mem_morleySeed_iff]
  rintro (rfl | rfl)
  · rw [Subsingleton.elim (⇑t) default]
    simpa [SentenceInf.realize_def, FormulaInf.realize_def] using hψ
  · simp [t.injective.ne (by decide : (0 : Fin 2) ≠ 1)]

/-- **Re-homogenization along `ω₁`.** Let `c` colour the `n`-tuples of every structure by a
countable type. A cofinally approximated condition has a colour `d` such that, at every level
`ℶ_ β` with `β < ω₁`, it is approximated by a set on whose increasing `n`-tuples `c` is constantly
`d`. -/
private theorem IsCofinallyApproximated.exists_colour
    (h : IsCofinallyApproximated.{u, v, w} σ pos neg) {n : ℕ} {D : Type*} [Countable D]
    [Nonempty D] (c : ∀ (N : Type w) [L.Structure N], (Fin n → N) → D) :
    ∃ d : D, ∀ β : Ordinal.{w}, β < ω₁ →
      ∃ (N : Type w) (_ : L.Structure N) (_ : LinearOrder N) (H : Set N),
        SentenceInf.Realize σ N ∧ ℶ_ β ≤ #H ∧
        IsApproximatedOn pos neg H ∧
        ∀ t : Fin n ↪o N, (∀ i, t i ∈ H) → c N t = d := by
  -- At each level `α`, approximate at `ℶ_ (α + n)` and pass to a homogeneous subset.
  have key (α : Iio (ω₁ : Ordinal.{w})) : ∃ d : D,
      ∃ (N : Type w) (_ : L.Structure N) (_ : LinearOrder N) (H : Set N),
        SentenceInf.Realize σ N ∧ ℶ_ α.val ≤ #H ∧
        IsApproximatedOn pos neg H ∧
        ∀ t : Fin n ↪o N, (∀ i, t i ∈ H) → c N t = d := by
    obtain ⟨N, _, _, H, hσ, hH, hpn⟩ := h _ ((isSuccLimit_omega 1).add_natCast_lt α.property n)
    have hD : lift.{w} #D ≤ lift (ℶ_ α.val) :=
      (lift_le_aleph0.2 mk_le_aleph0).trans (aleph0_le_lift.2 (aleph0_le_beth _))
    obtain ⟨H', hH'H, hH', hc⟩ :=
      (partitionRel_beth_add α.val n).exists_subset_isHomogeneousOn hH hD fun t ↦ c N t
    have hpn' := hpn.mono subset_rfl subset_rfl hH'H
    by_cases ht : ∃ t : Fin n ↪o N, ∀ i, t i ∈ H'
    · obtain ⟨t₀, ht₀⟩ := ht
      exact ⟨c N t₀, N, _, _, H', hσ, hH', hpn', fun t ht ↦ isHomogeneousOn_def.1 hc t t₀ ht ht₀⟩
    · exact ⟨Classical.arbitrary D, N, _, _, H', hσ, hH', hpn', fun t ht' ↦ (ht ⟨t, ht'⟩).elim⟩
  -- One colour occurs at unboundedly many levels, and approximation passes down.
  choose f hf using key
  obtain ⟨d, hd⟩ := exists_isCofinal_fiber_Iio_omega_one f
  refine ⟨d, fun β hβ ↦ ?_⟩
  obtain ⟨α, hα, hβα⟩ := hd ⟨β, hβ⟩
  obtain ⟨N, _, _, H, hσ, hH, hpn, hc⟩ := hf α
  exact ⟨N, _, _, H, hσ, (beth_le_beth.2 hβα).trans hH, hpn, fun t ht ↦ (hc t ht).trans hα⟩

/-- **Deciding a formula.** If a condition is cofinally approximated, then for every formula `ψ`
in bound positions, at least one of the two (adding `ψ` to the true formulas, or adding it to the
false formulas) keeps the condition cofinally approximated; which one is not determined. -/
theorem IsCofinallyApproximated.decide (h : IsCofinallyApproximated.{u, v, w} σ pos neg)
    (ψ : Σ n, L.BoundedFormulaω Empty n) :
    IsCofinallyApproximated.{u, v, w} σ (insert ψ pos) neg ∨
      IsCofinallyApproximated.{u, v, w} σ pos (insert ψ neg) := by
  classical
  obtain ⟨n, φ⟩ := ψ
  obtain ⟨d, hd⟩ :=
    h.exists_colour fun N _ xs ↦ Decidable.decide (φ.Realize (Empty.elim : Empty → N) xs)
  cases d with
  | false =>
    refine .inr fun β hβ ↦ ?_
    obtain ⟨N, _, _, H, hσ, hH, hpn, hc⟩ := hd β hβ
    exact ⟨N, _, _, H, hσ, hH, hpn.insert_neg fun t ht ↦ by simpa using hc t ht⟩
  | true =>
    refine .inl fun β hβ ↦ ?_
    obtain ⟨N, _, _, H, hσ, hH, hpn, hc⟩ := hd β hβ
    exact ⟨N, _, _, H, hσ, hH, hpn.insert_pos fun t ht ↦ by simpa using hc t ht⟩

/-- **Witnesses for disjunctions.** If a cofinally approximated condition declares a countable
disjunction `iSup ψs` true, then adding one of its disjuncts `ψs i` to the true formulas keeps the
condition cofinally approximated. -/
theorem IsCofinallyApproximated.exists_iSup_witness
    (h : IsCofinallyApproximated.{u, v, w} σ pos neg) {n : ℕ} {ψs : ℕ → L.BoundedFormulaω Empty n}
    (hψ : ⟨n, BoundedFormulaInf.iSup ψs⟩ ∈ pos) :
    ∃ i, IsCofinallyApproximated.{u, v, w} σ (insert ⟨n, ψs i⟩ pos) neg := by
  classical
  -- Colour a tuple by a disjunct true at it.
  obtain ⟨i, hi⟩ := h.exists_colour fun N _ xs ↦
    Classical.epsilon fun i ↦ (ψs i).Realize (Empty.elim : Empty → N) xs
  refine ⟨i, fun β hβ ↦ ?_⟩
  obtain ⟨N, _, _, H, hσ, hH, hpn, hc⟩ := hi β hβ
  refine ⟨N, _, _, H, hσ, hH, hpn.insert_pos fun t ht ↦ ?_⟩
  have hx : ∃ i, (ψs i).Realize (Empty.elim : Empty → N) t := by
    simpa using (hpn ⟨n, .iSup ψs⟩ t ht).1 hψ
  exact hc t ht ▸ Classical.epsilon_spec hx

/-- **Witnesses for conjunctions.** If a cofinally approximated condition declares a countable
conjunction `iInf ψs` false, then adding one of its conjuncts `ψs i` to the false formulas keeps the
condition cofinally approximated. -/
theorem IsCofinallyApproximated.exists_iInf_witness
    (h : IsCofinallyApproximated.{u, v, w} σ pos neg) {n : ℕ} {ψs : ℕ → L.BoundedFormulaω Empty n}
    (hψ : ⟨n, BoundedFormulaInf.iInf ψs⟩ ∈ neg) :
    ∃ i, IsCofinallyApproximated.{u, v, w} σ pos (insert ⟨n, ψs i⟩ neg) := by
  classical
  -- Colour a tuple by a conjunct false at it.
  obtain ⟨i, hi⟩ := h.exists_colour fun N _ xs ↦
    Classical.epsilon fun i ↦ ¬(ψs i).Realize (Empty.elim : Empty → N) xs
  refine ⟨i, fun β hβ ↦ ?_⟩
  obtain ⟨N, _, _, H, hσ, hH, hpn, hc⟩ := hi β hβ
  refine ⟨N, _, _, H, hσ, hH, hpn.insert_neg fun t ht ↦ ?_⟩
  have hx : ∃ i, ¬(ψs i).Realize (Empty.elim : Empty → N) t := by
    simpa using (hpn ⟨n, .iInf ψs⟩ t ht).2 hψ
  exact hc t ht ▸ Classical.epsilon_spec hx

section Construction

/-- A cofinally approximated condition declares no formula both true and false. -/
theorem IsCofinallyApproximated.disjoint (h : IsCofinallyApproximated.{u, v, w} σ pos neg) :
    Disjoint pos neg := by
  obtain ⟨N, _, _, H, -, hH, hpn⟩ := h 0 (omega_pos 1)
  exact hpn.disjoint (infinite_coe_iff.1 (infinite_iff.2 (by simpa using hH)))

/-- One witness step: a cofinally approximated condition extends to one in which a disjunction
`ψ` declared true has a disjunct declared true, and a conjunction `ψ` declared false has a conjunct
declared false. -/
private theorem IsCofinallyApproximated.exists_witness
    (h : IsCofinallyApproximated.{u, v, w} σ pos neg) (ψ : Σ n, L.BoundedFormulaω Empty n) :
    ∃ pos' neg', pos ⊆ pos' ∧ neg ⊆ neg' ∧ IsCofinallyApproximated.{u, v, w} σ pos' neg' ∧
      (∀ n (ψs : ℕ → L.BoundedFormulaω Empty n), ψ = ⟨n, .iSup ψs⟩ → ψ ∈ pos →
        ∃ i, ⟨n, ψs i⟩ ∈ pos') ∧
      (∀ n (ψs : ℕ → L.BoundedFormulaω Empty n), ψ = ⟨n, .iInf ψs⟩ → ψ ∈ neg →
        ∃ i, ⟨n, ψs i⟩ ∈ neg') := by
  rcases ψ with ⟨n, _ | _ | _ | _ | _ | ψs | ψs⟩
  case iSup =>
    by_cases hψ : ⟨n, .iSup ψs⟩ ∈ pos
    · obtain ⟨i, hi⟩ := h.exists_iSup_witness hψ
      exact ⟨_, neg, subset_insert _ _, subset_rfl, hi,
        by rintro _ _ ⟨⟩ -; exact ⟨i, mem_insert _ _⟩, by rintro _ _ ⟨⟩⟩
    · exact ⟨pos, neg, subset_rfl, subset_rfl, h, by rintro _ _ ⟨⟩ h'; exact (hψ h').elim,
        by rintro _ _ ⟨⟩⟩
  case iInf =>
    by_cases hψ : ⟨n, .iInf ψs⟩ ∈ neg
    · obtain ⟨i, hi⟩ := h.exists_iInf_witness hψ
      exact ⟨pos, _, subset_rfl, subset_insert _ _, hi, by rintro _ _ ⟨⟩,
        by rintro _ _ ⟨⟩ -; exact ⟨i, mem_insert _ _⟩⟩
    · exact ⟨pos, neg, subset_rfl, subset_rfl, h, by rintro _ _ ⟨⟩,
        by rintro _ _ ⟨⟩ h'; exact (hψ h').elim⟩
  all_goals exact ⟨pos, neg, subset_rfl, subset_rfl, h, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩⟩

/-- One stage of the construction: a cofinally approximated condition extends to one that decides
`ψ` and, if `ψ` is a disjunction declared true or a conjunction declared false, supplies a
witness for it. -/
private theorem IsCofinallyApproximated.exists_stage
    (h : IsCofinallyApproximated.{u, v, w} σ pos neg) (ψ : Σ n, L.BoundedFormulaω Empty n) :
    ∃ pos' neg', pos ⊆ pos' ∧ neg ⊆ neg' ∧ IsCofinallyApproximated.{u, v, w} σ pos' neg' ∧
      (ψ ∈ pos' ∨ ψ ∈ neg') ∧
      (∀ n (ψs : ℕ → L.BoundedFormulaω Empty n), ψ = ⟨n, .iSup ψs⟩ → ψ ∈ pos' →
        ∃ i, ⟨n, ψs i⟩ ∈ pos') ∧
      (∀ n (ψs : ℕ → L.BoundedFormulaω Empty n), ψ = ⟨n, .iInf ψs⟩ → ψ ∈ neg' →
        ∃ i, ⟨n, ψs i⟩ ∈ neg') := by
  obtain ⟨pos₁, neg₁, hpos₁, hneg₁, h₁, hψ₁⟩ :
      ∃ pos₁ neg₁, pos ⊆ pos₁ ∧ neg ⊆ neg₁ ∧ IsCofinallyApproximated.{u, v, w} σ pos₁ neg₁ ∧
        (ψ ∈ pos₁ ∨ ψ ∈ neg₁) :=
    (h.decide ψ).elim (⟨_, _, subset_insert _ _, subset_rfl, ·, .inl (mem_insert _ _)⟩)
      (⟨_, _, subset_rfl, subset_insert _ _, ·, .inr (mem_insert _ _)⟩)
  obtain ⟨pos₂, neg₂, hpos₂, hneg₂, h₂, hsup, hinf⟩ := h₁.exists_witness ψ
  -- The decision made at the first step survives, since the final condition is consistent.
  have hd := Set.disjoint_left.1 h₂.disjoint
  refine ⟨pos₂, neg₂, hpos₁.trans hpos₂, hneg₁.trans hneg₂, h₂, hψ₁.imp (@hpos₂ _) (@hneg₂ _),
    fun n ψs hψ hψ₂ ↦ hsup n ψs hψ ?_, fun n ψs hψ hψ₂ ↦ hinf n ψs hψ ?_⟩
  · exact hψ₁.resolve_right fun h' ↦ hd hψ₂ (hneg₂ h')
  · exact hψ₁.resolve_left fun h' ↦ hd (hpos₂ h') hψ₂

/-- **Total `ω`-complete truth assignment.** A cofinally approximated condition `(pos, neg)`
extends, for any countable set `Γ` of formulas, to a condition `(pos', neg')` that is a total
truth assignment on `Γ` (every member of `Γ` is declared true or false, and none both), is
`ω`-complete on `Γ` (a disjunction in `Γ` declared true has a disjunct declared true, and a
conjunction in `Γ` declared false has a conjunct declared false), and all of whose finite parts,
added to `(pos, neg)`, are cofinally approximated.

The `ω`-completeness conjuncts are part of the statement because witnesses cannot be recovered
from a finished total assignment. Starting from the Morley seed (`isCofinallyApproximated_start`),
this gives the truth assignment from which the Ehrenfeucht–Mostowski template of the
Morley–Hanf theorem is later read. -/
theorem IsCofinallyApproximated.exists_total (h : IsCofinallyApproximated.{u, v, w} σ pos neg)
    {Γ : Set (Σ n, L.BoundedFormulaω Empty n)} (hΓ : Γ.Countable) :
    ∃ pos' neg', pos ⊆ pos' ∧ neg ⊆ neg' ∧ (∀ ψ ∈ Γ, ψ ∈ pos' ∨ ψ ∈ neg') ∧
      Disjoint pos' neg' ∧
      (∀ n (ψs : ℕ → L.BoundedFormulaω Empty n), ⟨n, .iSup ψs⟩ ∈ Γ → ⟨n, .iSup ψs⟩ ∈ pos' →
        ∃ i, ⟨n, ψs i⟩ ∈ pos') ∧
      (∀ n (ψs : ℕ → L.BoundedFormulaω Empty n), ⟨n, .iInf ψs⟩ ∈ Γ → ⟨n, .iInf ψs⟩ ∈ neg' →
        ∃ i, ⟨n, ψs i⟩ ∈ neg') ∧
      ∀ s ⊆ pos', s.Finite → ∀ t ⊆ neg', t.Finite →
        IsCofinallyApproximated.{u, v, w} σ (pos ∪ s) (neg ∪ t) := by
  have : Nonempty (Σ n, L.BoundedFormulaω Empty n) := ⟨⟨0, .falsum⟩⟩
  obtain ⟨θ, hθ⟩ := countable_iff_exists_subset_range.1 hΓ
  -- The stages: the `k`-th step decides `θ k` and supplies its witness.
  let C := {c : Set (Σ n, L.BoundedFormulaω Empty n) × Set (Σ n, L.BoundedFormulaω Empty n) //
    IsCofinallyApproximated.{u, v, w} σ c.1 c.2}
  choose P N hP hN happ hdec hsup hinf using fun (k : ℕ) (c : C) ↦ c.property.exists_stage (θ k)
  let stage : ℕ → C := fun k ↦ Nat.rec ⟨(pos, neg), h⟩ (fun k c ↦ ⟨(P k c, N k c), happ k c⟩) k
  have hmono₁ : Monotone fun k ↦ (stage k).val.1 := monotone_nat_of_le_succ fun k ↦ hP k _
  have hmono₂ : Monotone fun k ↦ (stage k).val.2 := monotone_nat_of_le_succ fun k ↦ hN k _
  -- A finite part of the union lies in a single stage.
  have hfin {f : ℕ → Set (Σ n, L.BoundedFormulaω Empty n)} (hf : Monotone f) {s}
      (hs : s ⊆ ⋃ k, f k) (hsf : s.Finite) : ∃ k, s ⊆ f k := by
    obtain ⟨s, rfl⟩ := hsf.exists_finset_coe
    exact Directed.exists_mem_subset_of_finset_subset_biUnion hf.directed_le hs
  have hdisj : Disjoint (⋃ k, (stage k).val.1) (⋃ k, (stage k).val.2) := by
    refine Set.disjoint_left.2 fun ψ hp hn ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hn
    exact Set.disjoint_left.1 (stage (max i j)).property.disjoint (hmono₁ (le_max_left i j) hi)
      (hmono₂ (le_max_right i j) hj)
  refine ⟨⋃ k, (stage k).val.1, ⋃ k, (stage k).val.2, subset_iUnion_of_subset 0 subset_rfl,
    subset_iUnion_of_subset 0 subset_rfl, fun ψ hψ ↦ ?_, hdisj, fun n ψs hψ hp ↦ ?_,
    fun n ψs hψ hn ↦ ?_, fun s hs hsf t ht htf ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := hθ hψ
    exact (hdec k (stage k)).imp (subset_iUnion_of_subset (k + 1) subset_rfl ·)
      (subset_iUnion_of_subset (k + 1) subset_rfl ·)
  · obtain ⟨k, hk⟩ := hθ hψ
    have hp' : θ k ∈ (stage (k + 1)).val.1 := (hdec k (stage k)).resolve_right fun hn ↦
      Set.disjoint_left.1 hdisj hp (subset_iUnion_of_subset (k + 1) subset_rfl (hk ▸ hn))
    obtain ⟨i, hi⟩ := hsup k (stage k) n ψs hk hp'
    exact ⟨i, subset_iUnion_of_subset (k + 1) subset_rfl hi⟩
  · obtain ⟨k, hk⟩ := hθ hψ
    have hn' : θ k ∈ (stage (k + 1)).val.2 := (hdec k (stage k)).resolve_left fun hp ↦
      Set.disjoint_left.1 hdisj (subset_iUnion_of_subset (k + 1) subset_rfl (hk ▸ hp)) hn
    obtain ⟨i, hi⟩ := hinf k (stage k) n ψs hk hn'
    exact ⟨i, subset_iUnion_of_subset (k + 1) subset_rfl hi⟩
  · obtain ⟨i, hi⟩ := hfin hmono₁ hs hsf
    obtain ⟨j, hj⟩ := hfin hmono₂ ht htf
    refine (stage (max i j)).property.mono (union_subset ?_ ?_) (union_subset ?_ ?_)
    · exact hmono₁ (Nat.zero_le _)
    · exact hi.trans (hmono₁ (le_max_left i j))
    · exact hmono₂ (Nat.zero_le _)
    · exact hj.trans (hmono₂ (le_max_right i j))

end Construction

end Language

end FirstOrder
