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
# The axioms of set theory in the sets `H_ κ`

This file determines which axioms of ZFC hold in the set `H_ κ = ZFSet.hereditarilyLT κ` of sets
of hereditary cardinality below a cardinal `κ`, with the membership inherited from the universe of
sets. Every set `H_ κ` is transitive and therefore satisfies Extensionality
(`ZFSet.IsTransitive.realize_extensionality`) and Foundation (`ZFSet.realize_foundation_coe`).
Every `H_ κ` also satisfies Union, Choice and every instance of Separation, because it contains
every subset of each of its members.

* Empty Set holds in `H_ κ` exactly when `0 < κ`.
* Pairing holds in `H_ κ` exactly when `κ = 0` or `ℵ₀ ≤ κ`.
* Infinity holds in `H_ κ` exactly when `ℵ₀ < κ`.
* For regular `κ`, `H_ κ` satisfies collection and every instance of Replacement. For singular
  infinite `κ`, collection fails in `H_ κ`.
* Power Set holds in `H_ κ` exactly when `κ` is a strong pre-limit cardinal (for nonzero `κ`, a
  strong limit cardinal). Hence for regular `κ`, `H_ κ` models ZFC exactly when `κ` is
  inaccessible.
* For infinite `κ`, every member `x` of `H_ κ` is in bijection, via a graph belonging to `H_ κ`,
  with a von Neumann ordinal below `κ.ord`.

## Main declarations

* `ZFSet.realize_emptySet_hereditarilyLT_iff`, `ZFSet.realize_pairing_hereditarilyLT_iff`,
  `ZFSet.realize_union_hereditarilyLT`, `ZFSet.realize_infinity_hereditarilyLT_iff`,
  `ZFSet.realize_separation_hereditarilyLT`, `ZFSet.realize_choice_hereditarilyLT`: satisfaction
  of the individual axioms in `H_ κ`.
* `ZFSet.exists_mem_hereditarilyLT_collection`,
  `ZFSet.exists_not_collection_hereditarilyLT_of_not_isRegular`,
  `ZFSet.realize_replacement_hereditarilyLT`: collection and Replacement for regular `κ`, and the
  failure of collection for singular infinite `κ`.
* `ZFSet.realize_powerSet_hereditarilyLT_iff_isStrongPrelimit`,
  `ZFSet.realize_powerSet_hereditarilyLT_iff`, `ZFSet.hereditarilyLT_model_zfc_iff`: Power Set and
  ZFC in `H_ κ`.
* `ZFSet.exists_mem_hereditarilyLT_bijection`: every member of `H_ κ` has cardinality below `κ`
  in the sense of `H_ κ`.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 12 (the
  models `H(κ)` for regular uncountable `κ`).
-/

public section

universe u

open Cardinal FirstOrder Language Order Ordinal

namespace ZFSet

section Axioms

variable {κ : Cardinal.{u}} {α : Type*}

/-- The set `H_ κ` satisfies the Empty Set Axiom exactly when `0 < κ`. -/
@[simp high]
theorem realize_emptySet_hereditarilyLT_iff : (H_ κ) ⊨ set.emptySet ↔ 0 < κ := by
  rw [(isTransitive_hereditarilyLT κ).realize_emptySet_iff, mem_hereditarilyLT,
    transitiveClosure_empty, card_empty]

/-- The set `H_ κ` satisfies Pairing exactly when `κ = 0` or `ℵ₀ ≤ κ`. -/
@[simp high]
theorem realize_pairing_hereditarilyLT_iff : (H_ κ) ⊨ set.pairing ↔ κ = 0 ∨ ℵ₀ ≤ κ := by
  rw [← (H_ κ).realize_sentence_coe_iff, ZFClass.realize_pairing_iff]
  refine ⟨fun h ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · by_contra! h'
    obtain ⟨h0, hlt⟩ := h'
    obtain ⟨n, hn⟩ := lt_aleph0.1 hlt
    have hnpos : 0 < n := Nat.pos_of_ne_zero fun hz ↦ h0 (by simpa [hz] using hn)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
    have hxm : (m : Ordinal.{u}).toZFSet ∈ H_ κ := toZFSet_mem_hereditarilyLT_iff.2 (by
      rw [lt_ord, card_nat, hn]
      exact Nat.cast_lt.2 (Nat.lt_succ_self m))
    obtain ⟨z, hz, hxz, -⟩ := h _ hxm _ hxm
    have hsub : insert (m : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet ⊆
        transitiveClosure z := fun t ht ↦ by
      rcases mem_insert_iff.1 ht with rfl | ht
      · exact subset_transitiveClosure z hxz
      · exact isTransitive_transitiveClosure z _ (subset_transitiveClosure z hxz) ht
    have hcard := (card_mono hsub).trans_lt (mem_hereditarilyLT.1 hz)
    rw [← Ordinal.toZFSet_add_one, ← Nat.cast_succ, Ordinal.card_toZFSet, card_nat, hn] at hcard
    exact hcard.false
  · rcases h with rfl | hκ
    · rw [SetLike.mem_coe, mem_hereditarilyLT] at hx
      exact (not_lt_of_ge zero_le hx).elim
    · exact ⟨{x, y}, (insert_mem_hereditarilyLT_iff hκ).2
        ⟨hx, (singleton_mem_hereditarilyLT_iff hκ).2 hy⟩,
        mem_pair.2 (.inl rfl), mem_pair.2 (.inr rfl)⟩

/-- Every set `H_ κ` satisfies Union. -/
@[simp high]
theorem realize_union_hereditarilyLT (κ : Cardinal.{u}) : (H_ κ) ⊨ set.union := by
  rw [← (H_ κ).realize_sentence_coe_iff,
    (ZFClass.isTransitive_coe.2 (isTransitive_hereditarilyLT κ)).realize_union_iff]
  exact fun x hx ↦ ⟨⋃₀ x, sUnion_mem_hereditarilyLT hx, subset_rfl⟩

/-- The set `H_ κ` satisfies Infinity exactly when `ℵ₀ < κ`. -/
@[simp high]
theorem realize_infinity_hereditarilyLT_iff : (H_ κ) ⊨ set.infinity ↔ ℵ₀ < κ := by
  rw [← (H_ κ).realize_sentence_coe_iff,
    (ZFClass.isTransitive_coe.2 (isTransitive_hereditarilyLT κ)).realize_infinity_iff,
    ← ord_lt_ord, ord_aleph0, ← toZFSet_mem_hereditarilyLT_iff, toZFSet_omega0]
  exact ⟨fun ⟨z, hz, h0, hs⟩ ↦
      mem_hereditarilyLT_of_subset (omega_subset_of_empty_mem_of_insert_self h0 hs) hz,
    fun hω ↦ ⟨omega, hω, omega_zero, fun _ ↦ omega_succ⟩⟩

/-- Every set `H_ κ` satisfies every instance of Separation. -/
@[simp high]
theorem realize_separation_hereditarilyLT (κ : Cardinal.{u}) [Finite α]
    (φ : Language.set.Formula (α ⊕ Fin 1)) : (H_ κ) ⊨ set.separation φ := by
  rw [← (H_ κ).realize_sentence_coe_iff]
  exact ZFClass.realize_separation_of_forall_subset_mem
    (fun _ hx _ hy ↦ mem_hereditarilyLT_of_subset hy hx) φ

/-- Every set `H_ κ` satisfies the Axiom of Choice. -/
@[simp high]
theorem realize_choice_hereditarilyLT (κ : Cardinal.{u}) : (H_ κ) ⊨ set.choice := by
  rw [← (H_ κ).realize_sentence_coe_iff]
  exact ZFClass.realize_choice_of_forall_subset_mem
    (((H_ κ).realize_sentence_coe_iff _).2 (realize_union_hereditarilyLT κ))
    fun _ hx _ hy ↦ mem_hereditarilyLT_of_subset hy hx

end Axioms

/-! ### Collection and Replacement -/

section Collection

variable {κ : Cardinal.{u}} {α : Type*}

/-- **Collection in `H_ κ`.** For a regular cardinal `κ`, if every member of `u ∈ H_ κ` is related
to some member of `H_ κ`, then some member `v` of `H_ κ` contains a witness for each member of
`u`. -/
theorem exists_mem_hereditarilyLT_collection (hκ : κ.IsRegular) {u : ZFSet.{u}}
    (hu : u ∈ H_ κ) {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : ∀ x ∈ u, ∃ y ∈ H_ κ, R x y) : ∃ v ∈ H_ κ, ∀ x ∈ u, ∃ y ∈ v, R x y := by
  choose f hfH hRf using fun x : u ↦ hR x.val x.property
  refine ⟨range f, (mem_hereditarilyLT_iff_of_isRegular hκ).2 ⟨fun z hz ↦ ?_, ?_⟩,
    fun x hx ↦ ⟨f ⟨x, hx⟩, mem_range_self _, hRf ⟨x, hx⟩⟩⟩
  · obtain ⟨x, rfl⟩ := mem_range.1 hz
    exact hfH x
  · rw [← Cardinal.lift_lt.{u, u + 1}]
    refine lift_card_range_le.trans_lt ?_
    simpa only [cardinalMk_coe_sort, Cardinal.lift_lift, Cardinal.lift_lt] using
      card_lt_of_mem_hereditarilyLT hu

/-- For a singular infinite cardinal `κ`, collection fails in `H_ κ`: there is a set `u ∈ H_ κ`
and a relation relating each member of `u` to an ordinal of `H_ κ` such that no member of `H_ κ`
contains a witness for every member of `u`. -/
theorem exists_not_collection_hereditarilyLT_of_not_isRegular (hκ : ℵ₀ ≤ κ)
    (hreg : ¬ κ.IsRegular) :
    ∃ u ∈ H_ κ, ∃ R : ZFSet.{u} → ZFSet.{u} → Prop,
      (∀ x ∈ u, ∃ y ∈ H_ κ, R x y) ∧ ¬ ∃ v ∈ H_ κ, ∀ x ∈ u, ∃ y ∈ v, R x y := by
  obtain ⟨s, hs, hscard⟩ := Order.exists_cof_eq (Set.Iio κ.ord)
  have hcof_lt : κ.ord.cof < κ :=
    (Ordinal.cof_ord_le κ).lt_of_ne fun h ↦ hreg ⟨hκ, h.ge⟩
  let u : ZFSet.{u} := κ.ord.cof.ord.toZFSet
  have hu : u ∈ H_ κ := toZFSet_mem_hereditarilyLT_iff.2 (ord_lt_ord.2 hcof_lt)
  have hmk : #(u : ZFSet.{u}) = #s := by
    rw [hscard, Ordinal.cof_Iio, ← Ordinal.lift_cof, cardinalMk_coe_sort,
      Ordinal.card_toZFSet, card_ord]
  obtain ⟨e⟩ := Cardinal.eq.1 hmk
  let R : ZFSet.{u} → ZFSet.{u} → Prop :=
    fun x y ↦ ∃ hx : x ∈ u, y = (e ⟨x, hx⟩).val.val.toZFSet
  refine ⟨u, hu, R, fun x hx ↦ ⟨_, toZFSet_mem_hereditarilyLT_iff.2 (e ⟨x, hx⟩).val.property,
    ⟨hx, rfl⟩⟩, ?_⟩
  rintro ⟨v, hv, hbound⟩
  obtain ⟨b, hbs, hble⟩ := hs ⟨rank v, mem_vonNeumann.1 (hereditarilyLT_subset_vonNeumann κ hv)⟩
  let x : u := e.symm ⟨b, hbs⟩
  obtain ⟨y, hyv, _, hyeq⟩ := hbound x.val x.property
  have hlt := rank_lt_of_mem hyv
  have hyeq' : y = b.val.toZFSet := by
    simpa [x] using hyeq
  rw [hyeq', rank_toZFSet] at hlt
  exact (Subtype.mk_le_mk.1 hble).not_gt hlt

/-- For a regular cardinal `κ`, the set `H_ κ` satisfies every instance of Replacement. -/
theorem realize_replacement_hereditarilyLT (hκ : κ.IsRegular) [Finite α]
    (φ : Language.set.Formula (α ⊕ Fin 2)) : (H_ κ) ⊨ set.replacement φ := by
  rw [← (H_ κ).realize_sentence_coe_iff]
  exact ZFClass.realize_replacement_of_forall_exists_range_subset
    (fun x hx f ↦ by
      obtain ⟨v, hv, hfv⟩ := exists_mem_hereditarilyLT_collection hκ hx
        (R := fun a y ↦ ∃ ha : a ∈ x, y = (f ⟨a, ha⟩).val)
        fun a ha ↦ ⟨(f ⟨a, ha⟩).val, (f ⟨a, ha⟩).property, ha, rfl⟩
      refine ⟨v, hv, fun a ↦ ?_⟩
      obtain ⟨y, hyv, _, hy⟩ := hfv a.val a.property
      exact hy ▸ hyv) φ

end Collection

/-! ### Power Set, ZFC, and internal cardinality -/

section PowerSetAndZFC

variable {κ : Cardinal.{u}}

/-- The set `H_ κ` satisfies Power Set exactly when `κ` is a strong pre-limit cardinal. -/
@[simp high]
theorem realize_powerSet_hereditarilyLT_iff_isStrongPrelimit :
    (H_ κ) ⊨ set.powerSet ↔ κ.IsStrongPrelimit := by
  rw [← (H_ κ).realize_sentence_coe_iff,
    (ZFClass.isTransitive_coe.2 (isTransitive_hereditarilyLT κ)).realize_powerSet_iff]
  refine ⟨fun h μ hμ ↦ ?_, fun hκ x hx ↦ ⟨powerset x, (powerset_mem_hereditarilyLT_iff hκ).2 hx,
    fun y _ hy ↦ mem_powerset.2 hy⟩⟩
  obtain ⟨z, hz, hsub⟩ := h μ.ord.toZFSet (toZFSet_mem_hereditarilyLT_iff.2 (ord_lt_ord.2 hμ))
  have hpow : powerset μ.ord.toZFSet ⊆ z := fun y hy ↦
    hsub y (mem_hereditarilyLT_of_subset_toZFSet_ord hμ (mem_powerset.1 hy)) (mem_powerset.1 hy)
  calc 2 ^ μ = card (powerset μ.ord.toZFSet) := by
          rw [card_powerset, Ordinal.card_toZFSet, card_ord]
    _ ≤ card z := card_mono hpow
    _ < κ := card_lt_of_mem_hereditarilyLT hz

/-- For a nonzero cardinal `κ`, `H_ κ` satisfies Power Set exactly when `κ` is a strong limit. -/
theorem realize_powerSet_hereditarilyLT_iff (hκ : κ ≠ 0) :
    (H_ κ) ⊨ set.powerSet ↔ κ.IsStrongLimit := by
  rw [realize_powerSet_hereditarilyLT_iff_isStrongPrelimit]
  exact ⟨fun h ↦ ⟨hκ, h⟩, IsStrongLimit.isStrongPrelimit⟩

/-- For a regular cardinal `κ`, `H_ κ` is a model of ZFC exactly when `κ` is inaccessible. -/
theorem hereditarilyLT_model_zfc_iff (hκ : κ.IsRegular) :
    (H_ κ) ⊨ Theory.zfc ↔ κ.IsInaccessible := by
  simp only [Theory.zfc_model_iff, Theory.zf_model_iff,
    (isTransitive_hereditarilyLT κ).realize_extensionality,
    realize_emptySet_hereditarilyLT_iff, realize_pairing_hereditarilyLT_iff,
    realize_union_hereditarilyLT, realize_powerSet_hereditarilyLT_iff_isStrongPrelimit,
    realize_infinity_hereditarilyLT_iff, realize_foundation_coe,
    realize_separation_hereditarilyLT, realize_replacement_hereditarilyLT hκ,
    realize_choice_hereditarilyLT, isInaccessible_def, hκ, true_and, implies_true, and_true]
  exact ⟨fun ⟨_, _, hslim, hω⟩ ↦ ⟨hω, ⟨(aleph0_pos.trans hω).ne', hslim⟩⟩,
    fun ⟨hω, hslim⟩ ↦ ⟨aleph0_pos.trans hω, .inr hκ.aleph0_le, hslim.isStrongPrelimit, hω⟩⟩

/-- For an infinite cardinal `κ`, every member of `H_ κ` is in bijection with a von Neumann
ordinal below `κ.ord`, witnessed by a graph belonging to `H_ κ`. -/
theorem exists_mem_hereditarilyLT_bijection (hκ : ℵ₀ ≤ κ) {x : ZFSet.{u}} (hx : x ∈ H_ κ) :
    ∃ α < κ.ord, ∃ f ∈ H_ κ, IsInjFunc α.toZFSet x f ∧ IsSurjFunc α.toZFSet x f := by
  have hα : (card x).ord < κ.ord := ord_lt_ord.2 (card_lt_of_mem_hereditarilyLT hx)
  obtain ⟨f, hfi, hfs⟩ := exists_isInjFunc_and_isSurjFunc_iff_card_eq.2
    (by simp : card (card x).ord.toZFSet = card x)
  have hfM : f ∈ H_ κ := mem_hereditarilyLT_of_subset hfi.isFunc.1
    (prod_mem_hereditarilyLT hκ (toZFSet_mem_hereditarilyLT_iff.2 hα) hx)
  exact ⟨(card x).ord, hα, f, hfM, hfi, hfs⟩

end PowerSetAndZFC

end ZFSet
