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
Extensionality and Foundation. This file decides every remaining axiom of ZFC in `H_ κ` using the
criteria of `TauCeti.ModelTheory.SetTheory.Class.Axioms`:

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
* `ZFSet.exists_mem_hereditarilyLT_isInjFunc_and_isSurjFunc`: every member of `H_ κ` is in
  bijection in `H_ κ` with an ordinal below `κ.ord`.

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
    by_contra! h'
    obtain ⟨hne, hlt⟩ := h'
    obtain ⟨n, rfl⟩ := lt_aleph0.1 hlt
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by exact_mod_cast hne)
    have hm : (m : Ordinal.{u}).toZFSet ∈ H_ ((m + 1 : ℕ) : Cardinal.{u}) := by
      rw [toZFSet_mem_hereditarilyLT_iff, lt_ord, Ordinal.card_nat]
      exact_mod_cast Nat.lt_succ_self m
    obtain ⟨z, hz, hmz, -⟩ := h _ hm _ hm
    have hsub : ((m + 1 : ℕ) : Ordinal.{u}).toZFSet ⊆ transitiveClosure z := by
      intro t ht
      have hmz' : (m : Ordinal.{u}).toZFSet ∈ transitiveClosure z :=
        subset_transitiveClosure z hmz
      rw [Nat.cast_succ, Ordinal.toZFSet_add_one, mem_insert_iff] at ht
      rcases ht with rfl | ht
      · exact hmz'
      · exact isTransitive_transitiveClosure z _ hmz' ht
    have hcard : ((m + 1 : ℕ) : Cardinal.{u}) ≤ card (transitiveClosure z) := by
      simpa only [Ordinal.card_toZFSet, Ordinal.card_nat] using card_mono hsub
    exact (mem_hereditarilyLT.1 hz).not_ge hcard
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
  constructor
  · intro h
    have hsep : ∀ n (φ : Language.set.Formula (Fin n ⊕ Fin 1)),
        ((H_ κ : ZFSet.{u}) : Set ZFSet.{u}) ⊨ set.separation φ :=
      fun _ φ ↦ (realize_sentence_coe_iff _ _).2 (hereditarilyLT_realize_separation φ)
    have hω : omega.{u} ∈ H_ κ :=
      (ZFClass.isTransitive_coe.2 (isTransitive_hereditarilyLT κ)).omega_mem_of_infinity hsep
        ((realize_sentence_coe_iff _ _).2 h)
    rw [← Ordinal.toZFSet_omega0, toZFSet_mem_hereditarilyLT_iff, omega0_lt_ord] at hω
    exact hω
  · intro hκ
    rw [← realize_sentence_coe_iff,
      (ZFClass.isTransitive_coe.2 (isTransitive_hereditarilyLT κ)).realize_infinity_iff]
    exact ⟨omega, Ordinal.toZFSet_omega0 ▸
      toZFSet_mem_hereditarilyLT_iff.2 (omega0_lt_ord.2 hκ), omega_zero, fun _ ↦ omega_succ⟩

/-- `H_ κ` satisfies Choice for every cardinal `κ`: given a selector `S` for `F ∈ H_ κ`, its
intersection with `⋃₀ F` is a selector lying in `H_ κ`. -/
@[simp high]
theorem hereditarilyLT_realize_choice : H_ κ ⊨ set.choice := by
  rw [← realize_sentence_coe_iff,
    (ZFClass.isTransitive_coe.2 (isTransitive_hereditarilyLT κ)).realize_choice_iff]
  intro F hF hne hdisj
  obtain ⟨S, hS⟩ := exists_selector hne hdisj
  refine ⟨S ∩ ⋃₀ F,
    mem_hereditarilyLT_of_subset (fun _ hz ↦ (mem_inter.1 hz).2) (sUnion_mem_hereditarilyLT hF),
    fun x hx ↦ ?_⟩
  have hmem (z : ZFSet.{u}) : z ∈ S ∩ ⋃₀ F ∧ z ∈ x ↔ z ∈ S ∧ z ∈ x := by
    rw [mem_inter]
    exact ⟨fun ⟨⟨hS, _⟩, hzx⟩ ↦ ⟨hS, hzx⟩,
      fun ⟨hS, hzx⟩ ↦ ⟨⟨hS, mem_sUnion_of_mem hzx hx⟩, hzx⟩⟩
  simpa only [hmem] using hS x hx

/-- For a regular cardinal `κ`, `H_ κ` satisfies every instance of Replacement. -/
theorem hereditarilyLT_realize_replacement (hκ : κ.IsRegular) [Finite α]
    (φ : Language.set.Formula (α ⊕ Fin 2)) : H_ κ ⊨ set.replacement φ := by
  rw [← realize_sentence_coe_iff]
  refine ZFClass.realize_replacement_of_forall_exists_range_subset (fun x hx f ↦ ?_) φ
  refine ⟨range fun a : x ↦ (f a : ZFSet.{u}), (mem_hereditarilyLT_iff_of_isRegular hκ).2
    ⟨fun z hz ↦ ?_, ?_⟩, fun a ↦ mem_range_self a⟩
  · obtain ⟨a, rfl⟩ := mem_range.1 hz
    exact (f a).property
  · refine lt_of_le_of_lt ?_ (card_lt_of_mem_hereditarilyLT hx)
    rw [← Cardinal.lift_le.{u + 1}]
    exact (lift_card_range_le.{u + 1, u} (f := fun a : x ↦ (f a : ZFSet.{u}))).trans_eq
      (by rw [cardinalMk_coe_sort, Cardinal.lift_lift])

/-- `H_ κ` satisfies Power Set exactly when `κ` is a strong pre-limit cardinal. -/
@[simp high]
theorem hereditarilyLT_realize_powerSet_iff : H_ κ ⊨ set.powerSet ↔ κ.IsStrongPrelimit := by
  rw [← realize_sentence_coe_iff,
    (ZFClass.isTransitive_coe.2 (isTransitive_hereditarilyLT κ)).realize_powerSet_iff]
  constructor
  · intro h μ hμ
    have hμ_mem : μ.ord.toZFSet ∈ H_ κ := toZFSet_mem_hereditarilyLT_iff.2 (ord_lt_ord.2 hμ)
    obtain ⟨z, hz, hsub⟩ := h _ hμ_mem
    have hps : powerset μ.ord.toZFSet ⊆ z := fun y hy ↦
      hsub y (mem_hereditarilyLT_of_subset_toZFSet_ord hμ (mem_powerset.1 hy)) (mem_powerset.1 hy)
    calc 2 ^ μ = card (powerset μ.ord.toZFSet) := by
          rw [card_powerset, Ordinal.card_toZFSet, card_ord]
      _ ≤ card z := card_mono hps
      _ < κ := card_lt_of_mem_hereditarilyLT hz
  · intro hκ x hx
    exact ⟨powerset x, (powerset_mem_hereditarilyLT_iff hκ).2 hx,
      fun y _ hy ↦ mem_powerset.2 hy⟩

/-- For a nonzero cardinal `κ`, `H_ κ` satisfies Power Set exactly when `κ` is a strong limit. -/
theorem hereditarilyLT_realize_powerSet_iff_isStrongLimit (hκ : κ ≠ 0) :
    H_ κ ⊨ set.powerSet ↔ κ.IsStrongLimit := by
  rw [hereditarilyLT_realize_powerSet_iff]
  exact ⟨fun h ↦ ⟨hκ, h⟩, IsStrongLimit.isStrongPrelimit⟩

/-- For a regular cardinal `κ`, `H_ κ` is a model of ZFC exactly when `κ` is inaccessible. -/
theorem hereditarilyLT_model_zfc_iff (hκ : κ.IsRegular) :
    H_ κ ⊨ Theory.zfc ↔ κ.IsInaccessible := by
  simp only [Theory.zfc_model_iff, Theory.zf_model_iff, hereditarilyLT_realize_choice,
    (isTransitive_hereditarilyLT κ).realize_extensionality, hereditarilyLT_realize_emptySet_iff,
    hereditarilyLT_realize_pairing_iff, hereditarilyLT_realize_union,
    hereditarilyLT_realize_powerSet_iff, hereditarilyLT_realize_infinity_iff,
    realize_foundation_coe, hereditarilyLT_realize_separation,
    hereditarilyLT_realize_replacement hκ, true_and, and_true, hκ.pos, hκ.aleph0_le, or_true,
    isInaccessible_def, hκ, implies_true]
  exact ⟨fun ⟨hlim, hω⟩ ↦ ⟨hω, ⟨hκ.pos.ne', hlim⟩⟩,
    fun ⟨hω, hlim⟩ ↦ ⟨hlim.isStrongPrelimit, hω⟩⟩

/-- For an infinite cardinal `κ`, every member `x` of `H_ κ` is in bijection, via a graph lying in
`H_ κ`, with a von Neumann ordinal below `κ.ord`. -/
theorem exists_mem_hereditarilyLT_isInjFunc_and_isSurjFunc (hκ : ℵ₀ ≤ κ) {x : ZFSet.{u}}
    (hx : x ∈ H_ κ) : ∃ α < κ.ord, ∃ f ∈ H_ κ,
      IsInjFunc α.toZFSet x f ∧ IsSurjFunc α.toZFSet x f := by
  let α : Ordinal.{u} := (card x).ord
  have hα : α < κ.ord := ord_lt_ord.2 (card_lt_of_mem_hereditarilyLT hx)
  obtain ⟨f, hfi, hfs⟩ := exists_isInjFunc_and_isSurjFunc_iff_card_eq.2
    (by rw [Ordinal.card_toZFSet, card_ord] : card α.toZFSet = card x)
  exact ⟨α, hα, f, mem_hereditarilyLT_of_subset hfi.isFunc.1
    (prod_mem_hereditarilyLT hκ (toZFSet_mem_hereditarilyLT_iff.2 hα) hx), hfi, hfs⟩

end ZFSet
