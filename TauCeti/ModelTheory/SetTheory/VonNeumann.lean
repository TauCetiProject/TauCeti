/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class.Axioms
public import TauCeti.ModelTheory.SetTheory.Function
public import TauCeti.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# The axioms of set theory in the cumulative hierarchy

This file determines which axioms of ZFC hold in a level `V_ o = ZFSet.vonNeumann o` of the
cumulative hierarchy, with the membership inherited from the universe of sets. Every level is
transitive and therefore satisfies Extensionality (`ZFSet.IsTransitive.realize_extensionality`)
and Foundation (`ZFSet.realize_foundation_coe`). Every level also satisfies Union, Choice and every
instance of Separation, because it contains every subset of each of its members.

* Empty Set holds in `V_ o` exactly when `0 < o`.
* Pairing and Power Set hold in `V_ o` exactly when `o` is a successor-prelimit ordinal, that is,
  `0` or a limit ordinal.
* Infinity holds in `V_ o` exactly when `ω < o`.
* If `κ` is a regular strong limit cardinal (that is, `ℵ₀` or an inaccessible cardinal), then
  `V_ κ.ord` contains the range of every function from a member of `V_ κ.ord` to `V_ κ.ord`, and
  hence satisfies every instance of Replacement. In particular, `V_ ω` satisfies Replacement, and
  `V_ κ.ord` models ZFC for every inaccessible cardinal `κ`.
* `V_ (ω + ω)` fails an instance of Replacement (namely the function sending each natural number
  `n` to `ω + n`), and therefore does not model ZF.
* For `o ≥ ω`, the closure of `V_ o` under ranges of arbitrary functions from members of `V_ o`
  to `V_ o` holds exactly when `o = κ.ord` for a regular strong limit cardinal `κ`; for `o > ω`,
  exactly when `κ` is inaccessible.

## Main declarations

* `ZFSet.realize_emptySet_vonNeumann_iff`, `ZFSet.realize_pairing_vonNeumann_iff`,
  `ZFSet.realize_union_vonNeumann`, `ZFSet.realize_powerSet_vonNeumann_iff`,
  `ZFSet.realize_infinity_vonNeumann_iff`, `ZFSet.realize_separation_vonNeumann`,
  `ZFSet.realize_choice_vonNeumann`: satisfaction of the individual axioms in `V_ o`.
* `ZFSet.range_mem_vonNeumann_ord`, `ZFSet.realize_replacement_vonNeumann_ord`,
  `ZFSet.realize_replacement_vonNeumann_omega0`: Replacement in `V_ κ.ord` for regular strong
  limit `κ`, and in `V_ ω`.
* `ZFSet.vonNeumann_model_zfc`: `V_ κ.ord ⊨ Theory.zfc` for inaccessible `κ`.
* `ZFSet.exists_not_realize_replacement_vonNeumann_omega0_add_omega0`,
  `ZFSet.not_model_zf_vonNeumann_omega0_add_omega0`: failure of Replacement and ZF in `V_ (ω + ω)`.
* `ZFSet.range_mem_vonNeumann_one`, `ZFSet.isSuccPrelimit_of_forall_range_mem_vonNeumann`,
  `ZFSet.range_mem_vonNeumann_iff_of_omega0_le`, `ZFSet.range_mem_vonNeumann_iff`:
  characterization of regular strong limit and inaccessible cardinals via closure of `V_ o` under
  ranges of arbitrary functions.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 12 (the
  models `V_ λ` and `V_ κ` for inaccessible `κ`).
* Akihiro Kanamori, *The Higher Infinite*, 2nd ed., Springer (2009), §1 (inaccessibility).
-/

public section

universe u

open Cardinal FirstOrder Language Order Ordinal

namespace ZFSet

section Axioms

variable {o : Ordinal.{u}} {α : Type*}

/-- The level `V_ o` satisfies the Empty Set Axiom exactly when `0 < o`. -/
@[simp high]
theorem realize_emptySet_vonNeumann_iff : (V_ o) ⊨ set.emptySet ↔ 0 < o := by
  rw [(isTransitive_vonNeumann o).realize_emptySet_iff, mem_vonNeumann, rank_empty]

/-- The level `V_ o` satisfies Pairing exactly when `o` is `0` or a limit ordinal. -/
@[simp high]
theorem realize_pairing_vonNeumann_iff : (V_ o) ⊨ set.pairing ↔ IsSuccPrelimit o := by
  rw [← (V_ o).realize_sentence_coe_iff, ZFClass.realize_pairing_iff,
    isSuccPrelimit_iff_forall_singleton_mem_vonNeumann]
  refine ⟨fun h x hx ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · obtain ⟨z, hz, hxz, -⟩ := h x hx x hx
    exact mem_vonNeumann_of_subset (fun _ ht ↦ (mem_singleton.1 ht) ▸ hxz) hz
  · have ho : IsSuccPrelimit o :=
      isSuccPrelimit_iff_forall_singleton_mem_vonNeumann.2 h
    exact ⟨{x, y}, (insert_mem_vonNeumann_iff ho).2 ⟨hx, (singleton_mem_vonNeumann_iff ho).2 hy⟩,
      mem_pair.2 (.inl rfl), mem_pair.2 (.inr rfl)⟩

/-- Every level `V_ o` of the cumulative hierarchy satisfies Union. -/
@[simp high]
theorem realize_union_vonNeumann (o : Ordinal.{u}) : (V_ o) ⊨ set.union := by
  rw [← (V_ o).realize_sentence_coe_iff,
    (ZFClass.isTransitive_coe.2 (isTransitive_vonNeumann o)).realize_union_iff]
  exact fun x hx ↦ ⟨⋃₀ x, sUnion_mem_vonNeumann hx, subset_rfl⟩

/-- The level `V_ o` satisfies Power Set exactly when `o` is `0` or a limit ordinal. -/
@[simp high]
theorem realize_powerSet_vonNeumann_iff : (V_ o) ⊨ set.powerSet ↔ IsSuccPrelimit o := by
  rw [← (V_ o).realize_sentence_coe_iff,
    (ZFClass.isTransitive_coe.2 (isTransitive_vonNeumann o)).realize_powerSet_iff]
  refine ⟨fun h ↦ ?_, fun ho x hx ↦ ⟨powerset x, (powerset_mem_vonNeumann_iff ho).2 hx,
    fun y _ hy ↦ mem_powerset.2 hy⟩⟩
  by_contra ho
  obtain ⟨a, rfl⟩ := not_isSuccPrelimit_iff_mem_range_succ.1 ho
  obtain ⟨z, hz, hsub⟩ := h (V_ a) (vonNeumann_mem_of_lt (lt_succ a))
  have hmem : powerset (V_ a) ∈ V_ (succ a) := mem_vonNeumann_of_subset
    (fun y hy ↦ hsub y (mem_vonNeumann_of_subset (mem_powerset.1 hy)
      (vonNeumann_mem_of_lt (lt_succ a))) (mem_powerset.1 hy)) hz
  have := mem_vonNeumann.1 hmem
  rw [rank_powerset, rank_vonNeumann] at this
  exact this.false

/-- The level `V_ o` satisfies Infinity exactly when `ω < o`. -/
@[simp high]
theorem realize_infinity_vonNeumann_iff : (V_ o) ⊨ set.infinity ↔ ω < o := by
  rw [← (V_ o).realize_sentence_coe_iff,
    (ZFClass.isTransitive_coe.2 (isTransitive_vonNeumann o)).realize_infinity_iff,
    ← omega_mem_vonNeumann_iff]
  exact ⟨fun ⟨z, hz, h0, hs⟩ ↦
      mem_vonNeumann_of_subset (omega_subset_of_empty_mem_of_insert_self h0 hs) hz,
    fun hω ↦ ⟨omega, hω, omega_zero, fun _ ↦ omega_succ⟩⟩

/-- Every level `V_ o` of the cumulative hierarchy satisfies every instance of Separation. -/
@[simp high]
theorem realize_separation_vonNeumann (o : Ordinal.{u}) [Finite α]
    (φ : Language.set.Formula (α ⊕ Fin 1)) : (V_ o) ⊨ set.separation φ := by
  rw [← (V_ o).realize_sentence_coe_iff]
  exact ZFClass.realize_separation_of_forall_subset_mem
    (fun _ hx _ hy ↦ mem_vonNeumann_of_subset hy hx) φ

/-- Every level `V_ o` of the cumulative hierarchy satisfies the Axiom of Choice. -/
@[simp high]
theorem realize_choice_vonNeumann (o : Ordinal.{u}) : (V_ o) ⊨ set.choice := by
  rw [← (V_ o).realize_sentence_coe_iff]
  exact ZFClass.realize_choice_of_forall_subset_mem
    (((V_ o).realize_sentence_coe_iff _).2 (realize_union_vonNeumann o))
    fun _ hx _ hy ↦ mem_vonNeumann_of_subset hy hx

end Axioms

/-! ### Replacement and ZFC in `V_ λ` -/

section Replacement

variable {κ : Cardinal.{u}} {α : Type*}

/-- For a regular strong limit cardinal `κ`, the range of every function from a member of
`V_ κ.ord` into `V_ κ.ord` is a member of `V_ κ.ord`. -/
theorem range_mem_vonNeumann_ord (hreg : κ.IsRegular) (hlim : κ.IsStrongLimit)
    {x : ZFSet.{u}} (hx : x ∈ V_ κ.ord) (f : x → ZFSet.{u}) (hf : ∀ a, f a ∈ V_ κ.ord) :
    range f ∈ V_ κ.ord := by
  refine (mem_vonNeumann_ord_iff hreg hlim).2 ⟨fun z hz ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := mem_range.1 hz
    exact hf a
  · rw [← Cardinal.lift_lt.{u, u + 1}]
    refine lift_card_range_le.trans_lt ?_
    simpa only [cardinalMk_coe_sort, Cardinal.lift_lift, Cardinal.lift_lt] using
      card_lt_of_mem_vonNeumann_ord hreg hlim hx

/-- For a regular strong limit cardinal `κ`, the level `V_ κ.ord` satisfies every instance of
Replacement. -/
theorem realize_replacement_vonNeumann_ord (hreg : κ.IsRegular) (hlim : κ.IsStrongLimit)
    [Finite α] (φ : Language.set.Formula (α ⊕ Fin 2)) : (V_ κ.ord) ⊨ set.replacement φ := by
  rw [← (V_ κ.ord).realize_sentence_coe_iff]
  exact ZFClass.realize_replacement_of_forall_exists_range_subset
    (fun x hx f ↦ ⟨range fun a : x ↦ (f a : ZFSet.{u}),
      range_mem_vonNeumann_ord hreg hlim hx _ fun a ↦ (f a).property,
      fun a ↦ mem_range.2 ⟨a, rfl⟩⟩) φ

/-- The level `V_ ω` of hereditarily finite sets satisfies every instance of Replacement. -/
@[simp high]
theorem realize_replacement_vonNeumann_omega0 [Finite α]
    (φ : Language.set.Formula (α ⊕ Fin 2)) : (V_ ω) ⊨ set.replacement φ := by
  rw [← ord_aleph0]
  exact realize_replacement_vonNeumann_ord isRegular_aleph0 isStrongLimit_aleph0 φ

/-- For an inaccessible cardinal `κ`, the level `V_ κ.ord` of the cumulative hierarchy is a model
of ZFC. -/
theorem vonNeumann_model_zfc (hκ : κ.IsInaccessible) : (V_ κ.ord) ⊨ Theory.zfc := by
  have hlim : IsSuccPrelimit κ.ord := (isSuccLimit_ord hκ.isRegular.aleph0_le).isSuccPrelimit
  simp only [Theory.zfc_model_iff, Theory.zf_model_iff,
    (isTransitive_vonNeumann _).realize_extensionality,
    realize_emptySet_vonNeumann_iff, realize_pairing_vonNeumann_iff,
    realize_union_vonNeumann, realize_powerSet_vonNeumann_iff,
    realize_infinity_vonNeumann_iff, realize_foundation_coe,
    realize_separation_vonNeumann, realize_replacement_vonNeumann_ord hκ.isRegular hκ.isStrongLimit,
    realize_choice_vonNeumann, hlim, hκ.isRegular.ord_pos, omega0_lt_ord.2 hκ.aleph0_lt,
    and_self, implies_true]

end Replacement

/-! ### Failure of Replacement in `V_ (ω + ω)` -/

section OmegaAddOmega

open BoundedFormula

/-- The formula with parameter `p = Sum.inl 0` (standing for `ω`), input `x = Sum.inr 0` and
output `y = Sum.inr 1` asserting that `y` is an ordinal containing `p` and there is a bijection
between `x` and `y \ p`. In `V_ (ω + ω)` with `p = ω` and `x = n`, this uniquely defines
`y = ω + n`. -/
private def addOmegaFormula : Language.set.Formula (Fin 1 ⊕ Fin 2) :=
  set.isOrdinalFormula.relabel (fun _ ↦ Sum.inr 1) ⊓
    set.subsetFormula (Sum.inl 0) (Sum.inr 1) ⊓
    ∃' ∃' (
      (∀' (Language.mem.boundedFormula₂ &2 &0 ⇔
        (Language.mem.boundedFormula₂ &2 (var (Sum.inl (Sum.inr 1))) ⊓
          ∼(Language.mem.boundedFormula₂ &2 (var (Sum.inl (Sum.inl 0))))))) ⊓
      BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inr 1]
        set.isInjFuncFormula ⊓
      BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inr 1]
        set.isSurjFuncFormula)

/-- The set `(ω + k) \ ω` has cardinality `k`. -/
private theorem card_sep_notMem_omega (k : ℕ) :
    card ((ω + (k : Ordinal.{u})).toZFSet.sep (· ∉ omega)) = k := by
  let f : ULift.{u + 1} (Fin k) → ((ω + (k : Ordinal.{u})).toZFSet.sep (· ∉ omega) : ZFSet.{u}) :=
    fun i ↦ ⟨(ω + (i.down.val : Ordinal.{u})).toZFSet, mem_sep.2
      ⟨toZFSet_mem_toZFSet_iff.2 ((add_lt_add_iff_left ω).2 (Nat.cast_lt.2 i.down.isLt)),
        fun h ↦ by
          rw [← toZFSet_omega0, toZFSet_mem_toZFSet_iff] at h
          exact h.not_ge (le_add_of_nonneg_right zero_le)⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j heq ↦ ?_, fun x ↦ ?_⟩
    · have h := toZFSet_injective (Subtype.mk.inj heq)
      have h' : (i.down.val : Ordinal.{u}) = j.down.val := add_left_cancel h
      exact ULift.ext_iff.2 (Fin.ext (Nat.cast_injective h'))
    · obtain ⟨hx, hnot⟩ := mem_sep.1 x.property
      obtain ⟨α, hα, hαeq⟩ := mem_toZFSet_iff.1 hx
      have hωα : ω ≤ α := not_lt.1 fun hlt ↦ hnot (hαeq ▸ toZFSet_omega0 ▸
        toZFSet_mem_toZFSet_iff.2 hlt)
      have hlt : α - ω < k := by
        rw [← add_lt_add_iff_left ω, Ordinal.add_sub_cancel_of_le hωα]
        exact hα
      obtain ⟨m, hm⟩ := lt_omega0.1 (hlt.trans (natCast_lt_omega0 k))
      rw [hm] at hlt
      have hm_lt : m < k := Nat.cast_lt (α := Ordinal.{u}).1 hlt
      refine ⟨ULift.up ⟨m, hm_lt⟩, Subtype.ext ?_⟩
      dsimp only [f]
      rw [← hm, Ordinal.add_sub_cancel_of_le hωα, hαeq]
  have hmk : #((ω + (k : Ordinal.{u})).toZFSet.sep (· ∉ omega) : ZFSet.{u}) = k := by
    simpa [Cardinal.mk_fin] using (Cardinal.mk_congr (Equiv.ofBijective f hbij)).symm
  rw [cardinalMk_coe_sort] at hmk
  rw [← Cardinal.lift_inj.{u, u + 1}, hmk, Cardinal.lift_natCast]

/-- An ordinal in `[ω, ω + ω)` is of the form `ω + k` for some natural number `k`. -/
private theorem exists_nat_eq_omega0_add {α : Ordinal.{u}} (hω : ω ≤ α) (hlt : α < ω + ω) :
    ∃ k : ℕ, α = ω + k := by
  have hsub : α - ω < ω := by
    rw [← add_lt_add_iff_left ω, Ordinal.add_sub_cancel_of_le hω]
    exact hlt
  obtain ⟨k, hk⟩ := lt_omega0.1 hsub
  exact ⟨k, by rw [← hk, Ordinal.add_sub_cancel_of_le hω]⟩

/-- Unfolding `addOmegaFormula` in `V_ (ω + ω)` in terms of `IsInjFunc` and `IsSurjFunc`. -/
private theorem realize_addOmegaFormula_unfold
    (v : Fin 1 → V_ (ω + ω : Ordinal.{u})) (x y : V_ (ω + ω : Ordinal.{u})) :
    addOmegaFormula.Realize (Sum.elim v ![x, y]) ↔
      y.val.IsOrdinal ∧ (v 0).val ⊆ y.val ∧
      ∃ d f : V_ (ω + ω : Ordinal.{u}),
        (∀ t : V_ (ω + ω : Ordinal.{u}), t.val ∈ d.val ↔ t.val ∈ y.val ∧ t.val ∉ (v 0).val) ∧
        IsInjFunc x.val d.val f.val ∧ IsSurjFunc x.val d.val f.val := by
  have hT : (V_ (ω + ω : Ordinal.{u})).IsTransitive := isTransitive_vonNeumann _
  have hord : (Formula.relabel (fun _ ↦ Sum.inr 1) set.isOrdinalFormula).Realize
      (Sum.elim v ![x, y]) ↔ y.val.IsOrdinal := by
    rw [Formula.realize_relabel, hT.realize_isOrdinalFormula]; rfl
  have hsub : (set.subsetFormula (Sum.inl 0) (Sum.inr 1)).Realize (Sum.elim v ![x, y]) ↔
      (v 0).val ⊆ y.val := by
    rw [hT.realize_subsetFormula]; rfl
  have hsnoc10 (d f : V_ (ω + ω : Ordinal.{u})) :
      Fin.snoc (α := fun _ ↦ V_ (ω + ω : Ordinal.{u}))
        (Fin.snoc (α := fun _ ↦ V_ (ω + ω : Ordinal.{u})) (default : Fin 0 → _) d) f 0 = d := by
    simp [Fin.snoc]
  have hsnoc11 (d f : V_ (ω + ω : Ordinal.{u})) :
      Fin.snoc (α := fun _ ↦ V_ (ω + ω : Ordinal.{u}))
        (Fin.snoc (α := fun _ ↦ V_ (ω + ω : Ordinal.{u})) (default : Fin 0 → _) d) f 1 = f := by
    simp [Fin.snoc]
  have hsnoc20 (d f t : V_ (ω + ω : Ordinal.{u})) :
      Fin.snoc (α := fun _ ↦ V_ (ω + ω : Ordinal.{u}))
        (Fin.snoc (α := fun _ ↦ V_ (ω + ω : Ordinal.{u}))
          (Fin.snoc (α := fun _ ↦ V_ (ω + ω : Ordinal.{u}))
            (default : Fin 0 → _) d) f) t 0 = d := by
    simp [Fin.snoc]
  have hsnoc22 (d f t : V_ (ω + ω : Ordinal.{u})) :
      Fin.snoc (α := fun _ ↦ V_ (ω + ω : Ordinal.{u}))
        (Fin.snoc (α := fun _ ↦ V_ (ω + ω : Ordinal.{u}))
          (Fin.snoc (α := fun _ ↦ V_ (ω + ω : Ordinal.{u}))
            (default : Fin 0 → _) d) f) t 2 = t := by
    simp [Fin.snoc]
  have h1 (d f : V_ (ω + ω : Ordinal.{u})) :
      (BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inr 1]
        set.isInjFuncFormula).Realize (Sum.elim v ![x, y])
        (Fin.snoc (Fin.snoc (default : Fin 0 → _) d) f) ↔
      IsInjFunc x.val d.val f.val := by
    rw [Formula.boundedFormula_realize_relabel, hT.realize_isInjFuncFormula]
    simp [hsnoc10, hsnoc11]
  have h2 (d f : V_ (ω + ω : Ordinal.{u})) :
      (BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inr 1]
        set.isSurjFuncFormula).Realize (Sum.elim v ![x, y])
        (Fin.snoc (Fin.snoc (default : Fin 0 → _) d) f) ↔
      IsSurjFunc x.val d.val f.val := by
    rw [Formula.boundedFormula_realize_relabel, hT.realize_isSurjFuncFormula]
    simp [hsnoc10, hsnoc11]
  rw [addOmegaFormula, Formula.realize_inf, Formula.realize_inf, hord, hsub]
  simp only [Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    h1, h2, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun d ↦ exists_congr fun f ↦ and_congr_left fun _ ↦ ?_
  simp [BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_not,
    realize_rel₂, relMap_mem_coe, hsnoc20, hsnoc22]

private theorem realize_addOmegaFormula_iff {n : ℕ}
    (y : V_ (ω + ω : Ordinal.{u})) :
    let hω : omega.{u} ∈ V_ (ω + ω : Ordinal.{u}) := omega_mem_vonNeumann_iff.2 (by simp)
    let hn : (n : Ordinal.{u}).toZFSet ∈ V_ (ω + ω : Ordinal.{u}) :=
      toZFSet_mem_vonNeumann_iff.2 ((natCast_lt_omega0 n).trans (by simp))
    addOmegaFormula.Realize (Sum.elim ![⟨omega, hω⟩] ![⟨(n : Ordinal.{u}).toZFSet, hn⟩, y]) ↔
      (y : ZFSet.{u}) = (ω + (n : Ordinal.{u})).toZFSet := by
  have hT : (V_ (ω + ω : Ordinal.{u})).IsTransitive := isTransitive_vonNeumann _
  have hlim : IsSuccPrelimit (ω + ω : Ordinal.{u}) :=
    (isSuccLimit_add ω isSuccLimit_omega0).isSuccPrelimit
  have hn : (n : Ordinal.{u}).toZFSet ∈ V_ (ω + ω : Ordinal.{u}) :=
    toZFSet_mem_vonNeumann_iff.2 ((natCast_lt_omega0 n).trans (by simp))
  dsimp only
  rw [realize_addOmegaFormula_unfold]
  constructor
  · rintro ⟨hyord, hωy, d, f, hd, hinj, hsurj⟩
    obtain ⟨α, hαeq⟩ := isOrdinal_iff_mem_range_toZFSet.1 hyord
    have hα_lt : α < ω + ω := toZFSet_mem_vonNeumann_iff.1 (hαeq.symm ▸ y.property)
    have hωα : ω ≤ α := toZFSet_subset_toZFSet_iff.1 (by rwa [toZFSet_omega0, hαeq])
    obtain ⟨k, hαeq'⟩ := exists_nat_eq_omega0_add hωα hα_lt
    rw [← hαeq, hαeq'] at hd ⊢
    have hdeq : (d : ZFSet.{u}) = (ω + (k : Ordinal.{u})).toZFSet.sep (· ∉ omega) :=
      (hT.coe_eq_iff_forall_mem d (fun _ hz ↦
        hT.mem_trans (mem_sep.1 hz).1 (hαeq' ▸ hαeq.symm ▸ y.property))).2 fun t ↦ by
          simpa only [mem_sep, Matrix.cons_val_zero] using hd t
    rw [hdeq] at hinj hsurj
    have hcard : card (n : Ordinal.{u}).toZFSet =
        card ((ω + (k : Ordinal.{u})).toZFSet.sep (· ∉ omega)) :=
      le_antisymm hinj.card_le hsurj.card_le
    rw [card_toZFSet, card_nat, card_sep_notMem_omega] at hcard
    rw [Nat.cast_injective hcard]
  · intro hyeq
    have hωsub : omega.{u} ⊆ (ω + (n : Ordinal.{u})).toZFSet := by
      rw [← toZFSet_omega0, toZFSet_subset_toZFSet_iff]
      exact le_add_of_nonneg_right zero_le
    refine ⟨by rw [hyeq]; exact isOrdinal_toZFSet _, by rw [hyeq]; exact hωsub, ?_⟩
    let dSet : ZFSet.{u} := (ω + (n : Ordinal.{u})).toZFSet.sep (· ∉ omega)
    have hdM : dSet ∈ V_ (ω + ω : Ordinal.{u}) :=
      mem_vonNeumann_of_subset sep_subset (hyeq ▸ y.property)
    have hcard : card (n : Ordinal.{u}).toZFSet = card dSet := by
      rw [card_toZFSet, card_nat, card_sep_notMem_omega]
    obtain ⟨fSet, hf_inj, hf_surj⟩ := exists_isInjFunc_and_isSurjFunc_iff_card_eq.2 hcard
    have hfM : fSet ∈ V_ (ω + ω : Ordinal.{u}) :=
      mem_vonNeumann_of_subset hf_inj.isFunc.1 (prod_mem_vonNeumann hlim hn hdM)
    exact ⟨⟨dSet, hdM⟩, ⟨fSet, hfM⟩, fun t ↦ by simp [dSet, hyeq], hf_inj, hf_surj⟩

/-- The level `V_ (ω + ω)` fails an instance of Replacement: the formula defining `n ↦ ω + n`
on `ω` has values cofinal in `V_ (ω + ω)`. -/
theorem exists_not_realize_replacement_vonNeumann_omega0_add_omega0 :
    ∃ φ : Language.set.Formula (Fin 1 ⊕ Fin 2),
      ¬ (V_ (ω + ω : Ordinal.{u})) ⊨ set.replacement φ := by
  refine ⟨addOmegaFormula, fun hrep ↦ ?_⟩
  have hω_lt : ω < (ω + ω : Ordinal.{u}) := by simp
  have hω : omega.{u} ∈ V_ (ω + ω : Ordinal.{u}) := omega_mem_vonNeumann_iff.2 hω_lt
  have hmem (n : ℕ) : (n : Ordinal.{u}).toZFSet ∈ V_ (ω + ω : Ordinal.{u}) :=
    toZFSet_mem_vonNeumann_iff.2 ((natCast_lt_omega0 n).trans hω_lt)
  have hval (n : ℕ) : (ω + (n : Ordinal.{u})).toZFSet ∈ V_ (ω + ω : Ordinal.{u}) :=
    toZFSet_mem_vonNeumann_iff.2 ((add_lt_add_iff_left ω).2 (natCast_lt_omega0 n))
  obtain ⟨B, hB⟩ := (set.realize_replacement addOmegaFormula).1 hrep ![⟨omega, hω⟩] ⟨omega, hω⟩
    fun x hx ↦ by
      obtain ⟨n, hn⟩ := mem_omega_iff.1 (by simpa using hx)
      have hxeq : x = ⟨(n : Ordinal.{u}).toZFSet, hmem n⟩ := Subtype.ext hn.symm
      subst hxeq
      refine ⟨⟨(ω + (n : Ordinal.{u})).toZFSet, hval n⟩,
        (realize_addOmegaFormula_iff _).2 rfl, fun y hy ↦
          Subtype.ext ((realize_addOmegaFormula_iff y).1 hy)⟩
  have hB_lt : rank (B : ZFSet.{u}) < ω + ω := mem_vonNeumann.1 B.property
  have hω_le : ω ≤ rank (B : ZFSet.{u}) := by
    obtain ⟨y, hyB, hy⟩ := hB ⟨(0 : Ordinal.{u}).toZFSet, hmem 0⟩ (by simp [relMap_mem_coe])
    have hlt := rank_lt_of_mem (by simpa only [relMap_mem_coe, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hyB)
    rw [(realize_addOmegaFormula_iff (n := 0) y).1 hy, Nat.cast_zero, add_zero, rank_toZFSet] at hlt
    exact hlt.le
  obtain ⟨k, hBeq⟩ := exists_nat_eq_omega0_add hω_le hB_lt
  obtain ⟨y, hyB, hy⟩ := hB ⟨(k : Ordinal.{u}).toZFSet, hmem k⟩
    (by simp [relMap_mem_coe, ← toZFSet_omega0])
  have hlt := rank_lt_of_mem (by simpa only [relMap_mem_coe, Matrix.cons_val_zero,
    Matrix.cons_val_one] using hyB)
  rw [(realize_addOmegaFormula_iff y).1 hy, rank_toZFSet, hBeq] at hlt
  exact hlt.false

/-- The level `V_ (ω + ω)` does not model ZF. -/
theorem not_model_zf_vonNeumann_omega0_add_omega0 :
    ¬ (V_ (ω + ω : Ordinal.{u})) ⊨ Theory.zf := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_not_realize_replacement_vonNeumann_omega0_add_omega0
  exact hφ (set.realize_replacement_of_model_zf φ)

end OmegaAddOmega

/-! ### Closure of `V_ o` under ranges of arbitrary functions -/

section RangeClosure

/-- The level `V_ 1` is closed under ranges of arbitrary functions from its members, since its
only member is `∅`. -/
theorem range_mem_vonNeumann_one {x : ZFSet.{u}} (hx : x ∈ V_ 1) (f : x → ZFSet.{u}) :
    range f ∈ V_ 1 := by
  have hx_empty : x = ∅ := by
    have hrx : rank x = 0 := nonpos_iff_eq_zero.1 <|
      Order.lt_succ_iff.1 (by simpa [Order.succ_eq_add_one] using mem_vonNeumann.1 hx)
    refine (eq_empty x).2 fun z hz ↦ ?_
    have := rank_lt_of_mem hz
    rw [hrx] at this
    exact (not_lt_of_ge zero_le this).elim
  have hrange_empty : range f = ∅ := by
    refine (eq_empty _).2 fun z hz ↦ ?_
    obtain ⟨a, -⟩ := mem_range.1 hz
    exact notMem_empty a.val (hx_empty ▸ a.property)
  rw [hrange_empty, mem_vonNeumann, rank_empty]
  exact zero_lt_one

/-- For `1 < o`, if `V_ o` contains the range of every function from a member of `V_ o` to `V_ o`,
then `o` is a limit ordinal. -/
theorem isSuccPrelimit_of_forall_range_mem_vonNeumann {o : Ordinal.{u}} (ho : 1 < o)
    (h : ∀ x ∈ V_ o, ∀ f : x → ZFSet.{u}, (∀ a, f a ∈ V_ o) → range f ∈ V_ o) :
    IsSuccPrelimit o := by
  refine isSuccPrelimit_iff_forall_singleton_mem_vonNeumann.2 fun y hy ↦ ?_
  have h1 : ({∅} : ZFSet.{u}) ∈ V_ o := by
    rw [mem_vonNeumann, rank_singleton, rank_empty, Order.succ_eq_add_one, zero_add]
    exact ho
  have hrange : range (fun _ : ({∅} : ZFSet.{u}) ↦ y) = {y} := by
    ext z
    simp [mem_range, eq_comm]
  rw [← hrange]
  exact h {∅} h1 (fun _ ↦ y) (fun _ ↦ hy)

private theorem eq_card_ord_of_forall_range_mem_vonNeumann {o : Ordinal.{u}}
    (h : ∀ x ∈ V_ o, ∀ f : x → ZFSet.{u}, (∀ a, f a ∈ V_ o) → range f ∈ V_ o) :
    o = o.card.ord := by
  by_contra hne
  have hlt : o.card.ord < o := lt_of_le_of_ne (ord_card_le o) (Ne.symm hne)
  have hmk : #(o.card.ord.toZFSet : ZFSet.{u}) = #(Set.Iio o) := by
    simp [cardinalMk_coe_sort, Ordinal.card_toZFSet, card_ord, cardinalMk_Iio]
  obtain ⟨e⟩ := Cardinal.eq.1 hmk
  have hrange : range (fun a : o.card.ord.toZFSet ↦ (e a).val.toZFSet) = o.toZFSet := by
    ext z
    simp only [mem_range, mem_toZFSet_iff]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨(e a).val, (e a).property, ha⟩,
      fun ⟨α, hα, hz⟩ ↦ ⟨e.symm ⟨α, hα⟩, by simpa using hz⟩⟩
  have := h _ (toZFSet_mem_vonNeumann_iff.2 hlt) (fun a ↦ (e a).val.toZFSet)
    (fun a ↦ toZFSet_mem_vonNeumann_iff.2 (e a).property)
  rw [hrange, toZFSet_mem_vonNeumann_iff] at this
  exact this.false

private theorem isRegular_card_of_forall_range_mem_vonNeumann {o : Ordinal.{u}} (ho : ω ≤ o)
    (hord : o = o.card.ord)
    (h : ∀ x ∈ V_ o, ∀ f : x → ZFSet.{u}, (∀ a, f a ∈ V_ o) → range f ∈ V_ o) :
    o.card.IsRegular := by
  refine ⟨aleph0_le_card.2 ho, ?_⟩
  by_contra! hcof
  have hlt : o.cof.ord < o := (ord_lt_ord.2 (by simpa only [← hord] using hcof)).trans_eq hord.symm
  obtain ⟨s, hs, hscard⟩ := Order.exists_cof_eq (Set.Iio o)
  have hmk : #(o.cof.ord.toZFSet : ZFSet.{u}) = #s := by
    rw [hscard, Ordinal.cof_Iio, ← Ordinal.lift_cof, cardinalMk_coe_sort,
      Ordinal.card_toZFSet, card_ord]
  obtain ⟨e⟩ := Cardinal.eq.1 hmk
  have hmem := h _ (toZFSet_mem_vonNeumann_iff.2 hlt) (fun a ↦ (e a).val.val.toZFSet)
    (fun a ↦ toZFSet_mem_vonNeumann_iff.2 (e a).val.property)
  obtain ⟨b, hbs, hble⟩ := hs ⟨_, mem_vonNeumann.1 hmem⟩
  have hlt' := rank_lt_of_mem (mem_range_self
    (f := fun a : o.cof.ord.toZFSet ↦ (e a).val.val.toZFSet) (e.symm ⟨b, hbs⟩))
  simp only [Equiv.apply_symm_apply, rank_toZFSet] at hlt'
  exact (Subtype.mk_le_mk.1 hble).not_gt hlt'

private theorem isStrongLimit_card_of_forall_range_mem_vonNeumann {o : Ordinal.{u}} (ho : ω ≤ o)
    (hlim : IsSuccPrelimit o) (hord : o = o.card.ord)
    (h : ∀ x ∈ V_ o, ∀ f : x → ZFSet.{u}, (∀ a, f a ∈ V_ o) → range f ∈ V_ o) :
    o.card.IsStrongLimit := by
  refine ⟨(aleph0_pos.trans_le (aleph0_le_card.2 ho)).ne', fun μ hμ ↦ ?_⟩
  by_contra! hle
  have hμlt : μ.ord < o := (ord_lt_ord.2 hμ).trans_eq hord.symm
  have hpow : powerset μ.ord.toZFSet ∈ V_ o :=
    (powerset_mem_vonNeumann_iff hlim).2 (toZFSet_mem_vonNeumann_iff.2 hμlt)
  have hmk : #(Set.Iio o) ≤ #(powerset μ.ord.toZFSet : ZFSet.{u}) := by
    rw [cardinalMk_Iio, cardinalMk_coe_sort, card_powerset, Ordinal.card_toZFSet, card_ord,
      Cardinal.lift_le]
    exact hle
  obtain ⟨g⟩ := (Cardinal.le_def _ _).1 hmk
  have : Nonempty (Set.Iio o) := ⟨⟨0, omega0_pos.trans_le ho⟩⟩
  have hsurj : Function.Surjective (Function.invFun g) :=
    Function.invFun_surjective g.injective
  have hrange : range (fun a : powerset μ.ord.toZFSet ↦ (Function.invFun g a).val.toZFSet) =
      o.toZFSet := by
    ext z
    simp only [mem_range, mem_toZFSet_iff]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨(Function.invFun g a).val, (Function.invFun g a).property, ha⟩, ?_⟩
    rintro ⟨α, hα, rfl⟩
    obtain ⟨a, ha⟩ := hsurj ⟨α, hα⟩
    exact ⟨a, by rw [ha]⟩
  have := h _ hpow (fun a ↦ (Function.invFun g a).val.toZFSet)
    (fun a ↦ toZFSet_mem_vonNeumann_iff.2 (Function.invFun g a).property)
  rw [hrange, toZFSet_mem_vonNeumann_iff] at this
  exact this.false

/-- For an ordinal `o ≥ ω`, the level `V_ o` contains the range of every function from a member of
`V_ o` to `V_ o` exactly when `o = κ.ord` for a regular strong limit cardinal `κ` (that is, `ℵ₀`
or an inaccessible cardinal). -/
theorem range_mem_vonNeumann_iff_of_omega0_le {o : Ordinal.{u}} (ho : ω ≤ o) :
    (∀ x ∈ V_ o, ∀ f : x → ZFSet.{u}, (∀ a, f a ∈ V_ o) → range f ∈ V_ o) ↔
      ∃ κ : Cardinal.{u}, κ.IsRegular ∧ κ.IsStrongLimit ∧ o = κ.ord := by
  refine ⟨fun h ↦ ?_, by
    rintro ⟨κ, hreg, hlim, rfl⟩ x hx f hf
    exact range_mem_vonNeumann_ord hreg hlim hx f hf⟩
  have hlim := isSuccPrelimit_of_forall_range_mem_vonNeumann (one_lt_omega0.trans_le ho) h
  have hord := eq_card_ord_of_forall_range_mem_vonNeumann h
  exact ⟨o.card, isRegular_card_of_forall_range_mem_vonNeumann ho hord h,
    isStrongLimit_card_of_forall_range_mem_vonNeumann ho hlim hord h, hord⟩

/-- For an ordinal `o > ω`, the level `V_ o` contains the range of every function from a member of
`V_ o` to `V_ o` exactly when `o = κ.ord` for an inaccessible cardinal `κ`. -/
theorem range_mem_vonNeumann_iff {o : Ordinal.{u}} (ho : ω < o) :
    (∀ x ∈ V_ o, ∀ f : x → ZFSet.{u}, (∀ a, f a ∈ V_ o) → range f ∈ V_ o) ↔
      ∃ κ : Cardinal.{u}, κ.IsInaccessible ∧ o = κ.ord := by
  rw [range_mem_vonNeumann_iff_of_omega0_le ho.le]
  refine exists_congr fun κ ↦ ⟨fun ⟨hreg, hlim, heq⟩ ↦ ?_,
    fun ⟨hinc, heq⟩ ↦ ⟨hinc.isRegular, hinc.isStrongLimit, heq⟩⟩
  rw [heq] at ho
  exact ⟨isInaccessible_def.2 ⟨omega0_lt_ord.1 ho, hreg, hlim⟩, heq⟩

end RangeClosure

end ZFSet
