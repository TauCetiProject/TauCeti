/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.EM.Template
public import TauCeti.SetTheory.Cardinal.Partition.ErdosRado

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

## Main definitions

* `FirstOrder.Language.IsApproximatedOn pos neg H`: the members of `pos` hold and those of `neg`
  fail on the increasing tuples of a set `H` in a linearly ordered structure.
* `FirstOrder.Language.IsApproximatedAt σ pos neg κ`: some model of `σ`, linearly ordered, has a
  set of cardinality at least `κ` on whose increasing tuples the members of `pos` hold and those of
  `neg` fail.
* `FirstOrder.Language.IsCofinallyApproximated σ pos neg`: approximation at `ℶ_ α` for every
  `α < ω₁`.

## Main results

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

## References

* D. Marker, *Lectures on Infinitary Model Theory*, Lecture Notes in Logic 46 (2016), proof of
  Theorem 5.2: the two claims on deciding formulas and choosing witnesses, there stated for a
  consistency property of finite sets of sentences with new constants for the indiscernibles.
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

end Language

end FirstOrder
