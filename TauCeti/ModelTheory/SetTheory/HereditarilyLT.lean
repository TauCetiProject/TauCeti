/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class.Axioms
public import TauCeti.ModelTheory.SetTheory.Function
public import TauCeti.SetTheory.ZFC.HereditarilyLT

/-!
# The axioms of ZFC in the sets `H_ κ`

For a cardinal `κ`, the set `H_ κ = ZFSet.hereditarilyLT κ` of sets of hereditary cardinality
below `κ` is a transitive set, so with the membership inherited from `ZFSet` it satisfies
Extensionality and Foundation. This file characterizes the remaining single axioms and Separation
in `H_ κ`, and establishes Replacement for regular `κ`, using the criteria of
`TauCeti.ModelTheory.SetTheory.Class.Axioms`:

* Union, Separation and Choice hold in `H_ κ` for every cardinal `κ`.
* Empty Set holds exactly when `0 < κ`.
* Pairing holds exactly when `κ = 0` or `ℵ₀ ≤ κ`.
* Infinity holds exactly when `ℵ₀ < κ`.
* Replacement holds in `H_ κ` for every regular cardinal `κ` (and `H_ κ` satisfies Collection by
  `ZFSet.exists_mem_hereditarilyLT_forall_exists_mem`).
* Power Set holds exactly when `κ` is a strong pre-limit cardinal (for nonzero `κ`, a strong
  limit cardinal); hence, for regular `κ`, `H_ κ ⊨ Theory.zfc` exactly when `κ` is inaccessible.
* For infinite `κ`, every member `x` of `H_ κ` is in bijection, via a graph lying in `H_ κ`, with
  a von Neumann ordinal below `κ.ord`.

## Main declarations

* `ZFSet.hereditarilyLT_realize_emptySet_iff`, `ZFSet.hereditarilyLT_realize_pairing_iff`,
  `ZFSet.hereditarilyLT_realize_union`, `ZFSet.hereditarilyLT_realize_infinity_iff`,
  `ZFSet.hereditarilyLT_realize_separation`, `ZFSet.hereditarilyLT_realize_choice`,
  `ZFSet.hereditarilyLT_realize_replacement`: satisfaction of the axioms in `H_ κ`.
* `ZFSet.hereditarilyLT_realize_powerSet_iff`,
  `ZFSet.hereditarilyLT_realize_powerSet_iff_isStrongLimit`: characterization of Power Set in
  `H_ κ`.
* `ZFSet.hereditarilyLT_model_zfc_iff`: for regular `κ`, `H_ κ ⊨ Theory.zfc` exactly when `κ` is
  inaccessible.
* `ZFSet.exists_mem_hereditarilyLT_isInjFunc_iff`,
  `ZFSet.exists_mem_hereditarilyLT_isInjFunc_and_isSurjFunc_iff`,
  `ZFSet.exists_mem_hereditarilyLT_isInjFunc_and_isSurjFunc_toZFSet_ord_card`,
  `ZFSet.exists_mem_hereditarilyLT_isInjFunc_and_isSurjFunc`: for infinite `κ`, existence of
  injections and bijections in `H_ κ`, and every member of `H_ κ` is in bijection in `H_ κ` with
  `(card x).ord` (hence an ordinal below `κ.ord`).

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 12 (the
  models `H_ κ`, there written `H(κ)`).
-/

public section

universe u

open FirstOrder Language Structure Cardinal Ordinal

namespace ZFSet

variable {κ : Cardinal.{u}} {α : Type*}

/-- `H_ κ` satisfies the Empty Set Axiom exactly when `0 < κ`. -/
@[simp high]
theorem hereditarilyLT_realize_emptySet_iff : H_ κ ⊨ set.emptySet ↔ 0 < κ := by
  rw [(isTransitive_hereditarilyLT κ).realize_emptySet_iff, mem_hereditarilyLT,
    transitiveClosure_empty, card_empty]

/-- `H_ κ` satisfies Pairing exactly when `κ = 0` or `κ` is infinite. -/
@[simp high]
theorem hereditarilyLT_realize_pairing_iff : H_ κ ⊨ set.pairing ↔ κ = 0 ∨ ℵ₀ ≤ κ := by
  rw [← realize_sentence_coe_iff, ZFClass.realize_pairing_iff]
  constructor
  · intro h
    refine or_iff_not_imp_left.2 fun hne ↦ ?_
    rw [← omega0_le_ord]
    refine omega0_le_of_isSuccLimit (Ordinal.isSuccLimit_iff.2 ⟨ord_eq_zero.not.2 hne, ?_⟩)
    refine Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo.2 fun a ha ↦ ?_
    have haH : a.toZFSet ∈ H_ κ := toZFSet_mem_hereditarilyLT_iff.2 ha
    obtain ⟨z, hz, haz, -⟩ := h _ haH _ haH
    exact ⟨rank z, by simpa only [Ordinal.rank_toZFSet] using rank_lt_of_mem haz,
      mem_vonNeumann.1 (hereditarilyLT_subset_vonNeumann _ hz)⟩
  · rintro (rfl | hinf) x hx y hy
    · rw [SetLike.mem_coe, mem_hereditarilyLT] at hx
      exact (not_lt_bot hx).elim
    · exact ⟨{x, y}, (insert_mem_hereditarilyLT_iff hinf).2
        ⟨hx, (singleton_mem_hereditarilyLT_iff hinf).2 hy⟩,
        mem_pair.2 (.inl rfl), mem_pair.2 (.inr rfl)⟩

/-- `H_ κ` satisfies Union for every cardinal `κ`. -/
@[simp high]
theorem hereditarilyLT_realize_union : H_ κ ⊨ set.union := by
  rw [← realize_sentence_coe_iff,
    (ZFClass.isTransitive_coe.2 (isTransitive_hereditarilyLT κ)).realize_union_iff]
  exact fun x hx ↦ ⟨⋃₀ x, sUnion_mem_hereditarilyLT hx, subset_rfl⟩

/-- `H_ κ` satisfies every instance of Separation for every cardinal `κ`. -/
@[simp high]
theorem hereditarilyLT_realize_separation [Finite α] (φ : Language.set.Formula (α ⊕ Fin 1)) :
    H_ κ ⊨ set.separation φ := by
  rw [← realize_sentence_coe_iff]
  exact ZFClass.realize_separation_of_forall_subset_mem
    (fun _ hx _ hsub ↦ mem_hereditarilyLT_of_subset hsub hx) φ

/-- `H_ κ` satisfies Infinity exactly when `κ` is uncountable. -/
@[simp high]
theorem hereditarilyLT_realize_infinity_iff : H_ κ ⊨ set.infinity ↔ ℵ₀ < κ := by
  have hsep : ∀ n (φ : Language.set.Formula (Fin n ⊕ Fin 1)),
      ((H_ κ : ZFSet.{u}) : Set ZFSet.{u}) ⊨ set.separation φ :=
    fun _ φ ↦ (realize_sentence_coe_iff _ _).2 (hereditarilyLT_realize_separation φ)
  rw [← realize_sentence_coe_iff,
    (ZFClass.isTransitive_coe.2 (isTransitive_hereditarilyLT κ)).realize_infinity_iff_omega_mem
      hsep,
    SetLike.mem_coe, ← Ordinal.toZFSet_omega0, toZFSet_mem_hereditarilyLT_iff, omega0_lt_ord]

/-- `H_ κ` satisfies Choice for every cardinal `κ`: given a selector `S` for `F ∈ H_ κ`, its
intersection with `⋃₀ F` is a selector lying in `H_ κ`. -/
@[simp high]
theorem hereditarilyLT_realize_choice : H_ κ ⊨ set.choice := by
  rw [← realize_sentence_coe_iff]
  exact (ZFClass.isTransitive_coe.2 (isTransitive_hereditarilyLT κ))
    |>.realize_choice_of_union_of_forall_subset_mem
      ((realize_sentence_coe_iff _ _).2 hereditarilyLT_realize_union)
      fun _ hx _ hsub ↦ mem_hereditarilyLT_of_subset hsub hx

/-- For a regular cardinal `κ`, `H_ κ` satisfies every instance of Replacement. -/
theorem hereditarilyLT_realize_replacement (hκ : κ.IsRegular) [Finite α]
    (φ : Language.set.Formula (α ⊕ Fin 2)) : H_ κ ⊨ set.replacement φ := by
  rw [← realize_sentence_coe_iff]
  exact ZFClass.realize_replacement_of_forall_exists_range_subset
    (fun x hx f ↦ ⟨range fun a : x ↦ (f a : ZFSet.{u}),
      range_mem_hereditarilyLT hκ (card_lt_of_mem_hereditarilyLT hx) fun a ↦ (f a).property,
      fun a ↦ mem_range_self a⟩) φ

/-- `H_ κ` satisfies Power Set exactly when `κ` is a strong pre-limit cardinal. -/
@[simp high]
theorem hereditarilyLT_realize_powerSet_iff : H_ κ ⊨ set.powerSet ↔ κ.IsStrongPrelimit := by
  rw [← realize_sentence_coe_iff,
    (ZFClass.isTransitive_coe.2 (isTransitive_hereditarilyLT κ))
      |>.realize_powerSet_iff_forall_powerset_mem
        fun _ hx _ hsub ↦ mem_hereditarilyLT_of_subset hsub hx]
  refine ⟨fun h μ hμ ↦ ?_, fun hκ _ hx ↦ (powerset_mem_hereditarilyLT_iff hκ).2 hx⟩
  exact powerset_toZFSet_ord_mem_hereditarilyLT_iff.1
    (h _ (toZFSet_mem_hereditarilyLT_iff.2 (ord_lt_ord.2 hμ)))

/-- For a nonzero cardinal `κ`, `H_ κ` satisfies Power Set exactly when `κ` is a strong limit. -/
theorem hereditarilyLT_realize_powerSet_iff_isStrongLimit (hκ : κ ≠ 0) :
    H_ κ ⊨ set.powerSet ↔ κ.IsStrongLimit := by
  rw [hereditarilyLT_realize_powerSet_iff, Cardinal.isStrongLimit_iff, and_iff_right hκ]

/-- For a regular cardinal `κ`, `H_ κ` is a model of ZFC exactly when `κ` is inaccessible. -/
theorem hereditarilyLT_model_zfc_iff (hκ : κ.IsRegular) :
    H_ κ ⊨ Theory.zfc ↔ κ.IsInaccessible := by
  simp only [Theory.zfc_model_iff, Theory.zf_model_iff, hereditarilyLT_realize_choice,
    (isTransitive_hereditarilyLT κ).realize_extensionality, hereditarilyLT_realize_emptySet_iff,
    hereditarilyLT_realize_pairing_iff, hereditarilyLT_realize_union,
    hereditarilyLT_realize_powerSet_iff_isStrongLimit hκ.pos.ne',
    hereditarilyLT_realize_infinity_iff, realize_foundation_coe,
    hereditarilyLT_realize_separation, hereditarilyLT_realize_replacement hκ,
    true_and, and_true, hκ.pos, hκ.aleph0_le, or_true, isInaccessible_def, hκ, implies_true]
  exact and_comm

/-- For an infinite cardinal `κ` and members `x, y ∈ H_ κ`, an injection from `x` into `y`
belongs to `H_ κ` exactly when `card x ≤ card y`. -/
theorem exists_mem_hereditarilyLT_isInjFunc_iff (hκ : ℵ₀ ≤ κ) {x y : ZFSet.{u}}
    (hx : x ∈ H_ κ) (hy : y ∈ H_ κ) :
    (∃ f ∈ H_ κ, IsInjFunc x y f) ↔ card x ≤ card y := by
  refine ⟨fun ⟨_, _, hf⟩ ↦ hf.card_le, fun h ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_isInjFunc_iff_card_le.2 h
  exact ⟨f, hf.isFunc.mem_hereditarilyLT hκ hx hy, hf⟩

/-- For an infinite cardinal `κ` and members `x, y ∈ H_ κ`, a bijection from `x` onto `y` belongs
to `H_ κ` exactly when `card x = card y`. -/
theorem exists_mem_hereditarilyLT_isInjFunc_and_isSurjFunc_iff (hκ : ℵ₀ ≤ κ) {x y : ZFSet.{u}}
    (hx : x ∈ H_ κ) (hy : y ∈ H_ κ) :
    (∃ f ∈ H_ κ, IsInjFunc x y f ∧ IsSurjFunc x y f) ↔ card x = card y := by
  refine ⟨fun ⟨_, _, hfi, hfs⟩ ↦ le_antisymm hfi.card_le hfs.card_le, fun h ↦ ?_⟩
  obtain ⟨f, hfi, hfs⟩ := exists_isInjFunc_and_isSurjFunc_iff_card_eq.2 h
  exact ⟨f, hfi.isFunc.mem_hereditarilyLT hκ hx hy, hfi, hfs⟩

/-- For an infinite cardinal `κ`, every member `x` of `H_ κ` is in bijection, via a graph lying
in `H_ κ`, with the von Neumann ordinal `(card x).ord.toZFSet`. -/
theorem exists_mem_hereditarilyLT_isInjFunc_and_isSurjFunc_toZFSet_ord_card (hκ : ℵ₀ ≤ κ)
    {x : ZFSet.{u}} (hx : x ∈ H_ κ) : ∃ f ∈ H_ κ,
      IsInjFunc (card x).ord.toZFSet x f ∧ IsSurjFunc (card x).ord.toZFSet x f :=
  (exists_mem_hereditarilyLT_isInjFunc_and_isSurjFunc_iff hκ
    (toZFSet_mem_hereditarilyLT_iff.2 (ord_lt_ord.2 (card_lt_of_mem_hereditarilyLT hx))) hx).2
    (by rw [Ordinal.card_toZFSet, card_ord])

/-- For an infinite cardinal `κ`, every member `x` of `H_ κ` is in bijection, via a graph lying in
`H_ κ`, with a von Neumann ordinal below `κ.ord`. -/
theorem exists_mem_hereditarilyLT_isInjFunc_and_isSurjFunc (hκ : ℵ₀ ≤ κ) {x : ZFSet.{u}}
    (hx : x ∈ H_ κ) : ∃ α < κ.ord, ∃ f ∈ H_ κ,
      IsInjFunc α.toZFSet x f ∧ IsSurjFunc α.toZFSet x f :=
  ⟨(card x).ord, ord_lt_ord.2 (card_lt_of_mem_hereditarilyLT hx),
    exists_mem_hereditarilyLT_isInjFunc_and_isSurjFunc_toZFSet_ord_card hκ hx⟩

end ZFSet
