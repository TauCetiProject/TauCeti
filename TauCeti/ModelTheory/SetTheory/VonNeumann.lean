/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class.Axioms
public import TauCeti.ModelTheory.SetTheory.Function
public import TauCeti.SetTheory.ZFC.VonNeumann
import TauCeti.ModelTheory.SetTheory.HereditarilyLT

/-!
# The axioms of ZFC in the levels `V_ α` of the cumulative hierarchy

Each level `V_ α = ZFSet.vonNeumann α` of the cumulative hierarchy is a transitive set, so with
the membership inherited from `ZFSet` it satisfies Extensionality and Foundation. This file
characterizes the remaining single axioms and Separation in `V_ α`, establishes Replacement for
`V_ κ.ord` when `κ` is regular and a strong limit (and hence `V_ ω` and inaccessible `κ`), and
shows Replacement fails in `V_ (ω + ω)`, using the criteria of
`TauCeti.ModelTheory.SetTheory.Class.Axioms`:

* Union, Separation and Choice hold in every level `V_ α`.
* The Empty Set Axiom holds exactly when `0 < α`.
* Pairing and Power Set hold exactly when `α` is a successor-prelimit ordinal (`0` or a limit
  ordinal).
* Infinity holds exactly when `ω < α`.
* Replacement holds in `V_ κ.ord` for every regular strong limit cardinal `κ`, in particular in
  `V_ ω` and in `V_ κ.ord` for every inaccessible cardinal `κ`; hence `V_ κ.ord ⊨ Theory.zfc` for
  inaccessible `κ`.
* Every level `V_ α` elementarily equivalent to the universe `ZFSet` (in particular every level
  admitting an elementary embedding into `ZFSet`) has `α` a limit ordinal above `ω` and satisfies
  ZFC.
* Replacement fails in `V_ (ω + ω)`: the formula defining `y = ω + x` for `x ∈ ω` gives a
  definable function on `ω` whose values are unbounded in `V_ (ω + ω)`.

## Main declarations

* `ZFSet.vonNeumann_realize_emptySet_iff`, `ZFSet.vonNeumann_realize_union`,
  `ZFSet.vonNeumann_realize_separation`, `ZFSet.vonNeumann_realize_choice`,
  `ZFSet.vonNeumann_realize_pairing_iff`, `ZFSet.vonNeumann_realize_powerSet_iff`,
  `ZFSet.vonNeumann_realize_infinity_iff`: satisfaction of the single axioms and Separation in
  `V_ α`.
* `ZFSet.vonNeumann_realize_replacement_of_isRegular_isStrongLimit`,
  `ZFSet.vonNeumann_omega0_realize_replacement`: satisfaction of Replacement in `V_ κ.ord` for
  regular strong limit `κ`, and in `V_ ω`.
* `ZFSet.vonNeumann_model_zfc`: `V_ κ.ord ⊨ Theory.zfc` for every inaccessible cardinal `κ`.
* `ZFSet.isSuccLimit_and_omega0_lt_and_model_zfc_of_vonNeumann_elementarilyEquivalent`: every level
  `V_ α` elementarily equivalent to `ZFSet` has `α` a limit ordinal above `ω` and satisfies ZFC.
* `ZFSet.exists_not_vonNeumann_omega0_add_omega0_realize_replacement`,
  `ZFSet.not_vonNeumann_omega0_add_omega0_model_zf`: failure of Replacement (and hence ZF) in
  `V_ (ω + ω)`.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 12 (the
  models `V_ λ` and `V_ κ`).
* Akihiro Kanamori, *The Higher Infinite*, 2nd ed., Springer (2009), §1 (inaccessibility).
-/

public section

universe u

open FirstOrder Language Structure BoundedFormula Cardinal Order Ordinal

namespace ZFSet

variable {o : Ordinal.{u}} {α : Type*}

/-! ### Extensionality, Foundation, Empty Set, Union, Separation and Choice -/

/-- A level `V_ o` satisfies the Empty Set Axiom exactly when `0 < o`. -/
@[simp high]
theorem vonNeumann_realize_emptySet_iff : V_ o ⊨ set.emptySet ↔ 0 < o := by
  rw [(isTransitive_vonNeumann o).realize_emptySet_iff, mem_vonNeumann, rank_empty]

/-- Every level `V_ o` satisfies Union, since it is closed under `⋃₀`. -/
@[simp high]
theorem vonNeumann_realize_union : V_ o ⊨ set.union := by
  rw [← realize_sentence_coe_iff,
    (ZFClass.isTransitive_coe.2 (isTransitive_vonNeumann o)).realize_union_iff]
  exact fun x hx ↦ ⟨⋃₀ x, sUnion_mem_vonNeumann hx, subset_rfl⟩

/-- Every level `V_ o` satisfies every instance of Separation, since it contains every subset of
each of its members. -/
@[simp high]
theorem vonNeumann_realize_separation [Finite α] (φ : Language.set.Formula (α ⊕ Fin 1)) :
    V_ o ⊨ set.separation φ := by
  rw [← realize_sentence_coe_iff]
  exact ZFClass.realize_separation_of_forall_subset_mem
    (fun _ hx _ hsub ↦ mem_vonNeumann_of_subset hsub hx) φ

/-- Every level `V_ o` satisfies Choice: given a selector `S` for `F ∈ V_ o`, its intersection with
`⋃₀ F` is a selector lying in `V_ o`. -/
@[simp high]
theorem vonNeumann_realize_choice : V_ o ⊨ set.choice := by
  rw [← realize_sentence_coe_iff]
  exact (ZFClass.isTransitive_coe.2 (isTransitive_vonNeumann o))
    |>.realize_choice_of_union_of_forall_subset_mem
      ((realize_sentence_coe_iff _ _).2 vonNeumann_realize_union)
      fun _ hx _ hsub ↦ mem_vonNeumann_of_subset hsub hx

/-! ### Pairing, Power Set and Infinity -/

/-- A level `V_ o` satisfies Pairing exactly when `o` is `0` or a limit ordinal. -/
@[simp high]
theorem vonNeumann_realize_pairing_iff : V_ o ⊨ set.pairing ↔ IsSuccPrelimit o := by
  constructor
  · intro h
    refine isSuccPrelimit_iff_forall_singleton_mem_vonNeumann.2 fun x hx ↦ ?_
    simpa only [pair_eq_singleton] using
      (isTransitive_vonNeumann o).insert_singleton_mem_of_pairing
        (fun _ φ ↦ vonNeumann_realize_separation φ) h hx hx
  · intro ho
    rw [← realize_sentence_coe_iff, ZFClass.realize_pairing_iff]
    intro x hx y hy
    exact ⟨{x, y}, (insert_mem_vonNeumann_iff ho).2 ⟨hx, (singleton_mem_vonNeumann_iff ho).2 hy⟩,
      mem_pair.2 (.inl rfl), mem_pair.2 (.inr rfl)⟩

/-- A level `V_ o` satisfies Power Set exactly when `o` is `0` or a limit ordinal. -/
@[simp high]
theorem vonNeumann_realize_powerSet_iff : V_ o ⊨ set.powerSet ↔ IsSuccPrelimit o := by
  rw [← realize_sentence_coe_iff,
    (ZFClass.isTransitive_coe.2 (isTransitive_vonNeumann o))
      |>.realize_powerSet_iff_forall_powerset_mem
        fun _ hx _ hsub ↦ mem_vonNeumann_of_subset hsub hx]
  exact ⟨fun h ↦ isSuccPrelimit_iff_forall_singleton_mem_vonNeumann.2 fun x hx ↦
      mem_vonNeumann_of_subset (fun _ ht ↦ mem_powerset.2 (mem_singleton.1 ht ▸ subset_rfl))
        (h x hx),
    fun ho _ hx ↦ (powerset_mem_vonNeumann_iff ho).2 hx⟩

/-- A level `V_ o` satisfies Infinity exactly when `ω < o`. -/
@[simp high]
theorem vonNeumann_realize_infinity_iff : V_ o ⊨ set.infinity ↔ ω < o := by
  have hsep : ∀ n (φ : Language.set.Formula (Fin n ⊕ Fin 1)),
      ((V_ o : ZFSet.{u}) : Set ZFSet.{u}) ⊨ set.separation φ :=
    fun _ φ ↦ (realize_sentence_coe_iff _ _).2 (vonNeumann_realize_separation φ)
  rw [← realize_sentence_coe_iff,
    (ZFClass.isTransitive_coe.2 (isTransitive_vonNeumann o)).realize_infinity_iff_omega_mem hsep,
    SetLike.mem_coe, omega_mem_vonNeumann_iff]

/-! ### Replacement and ZFC -/

/-- For a regular strong limit cardinal `κ` (that is, `ℵ₀` or an inaccessible cardinal), `V_ κ.ord`
satisfies every instance of Replacement. -/
theorem vonNeumann_realize_replacement_of_isRegular_isStrongLimit {κ : Cardinal.{u}}
    (hreg : κ.IsRegular) (hlim : κ.IsStrongLimit) [Finite α]
    (φ : Language.set.Formula (α ⊕ Fin 2)) : V_ κ.ord ⊨ set.replacement φ := by
  rw [← hereditarilyLT_eq_vonNeumann (card_vonNeumann_ord hreg hlim).le]
  exact hereditarilyLT_realize_replacement hreg φ

/-- The level `V_ ω` of hereditarily finite sets satisfies every instance of Replacement. -/
@[simp high]
theorem vonNeumann_omega0_realize_replacement [Finite α] (φ : Language.set.Formula (α ⊕ Fin 2)) :
    V_ ω ⊨ set.replacement φ :=
  ord_aleph0 ▸ vonNeumann_realize_replacement_of_isRegular_isStrongLimit
    isRegular_aleph0 isStrongLimit_aleph0 φ

/-- For every inaccessible cardinal `κ`, the level `V_ κ.ord` of the cumulative hierarchy is a
model of ZFC. -/
theorem vonNeumann_model_zfc {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    V_ κ.ord ⊨ Theory.zfc := by
  rw [← hereditarilyLT_eq_vonNeumann (card_vonNeumann_ord hκ.isRegular hκ.isStrongLimit).le]
  exact (hereditarilyLT_model_zfc_iff hκ.isRegular).2 hκ

/-- Every level `V_ o` elementarily equivalent to the universe `ZFSet` (in particular every level
admitting an elementary embedding into `ZFSet`) has `o` a limit ordinal above `ω` and satisfies
ZFC. -/
theorem isSuccLimit_and_omega0_lt_and_model_zfc_of_vonNeumann_elementarilyEquivalent
    (h : V_ o ≅[Language.set] ZFSet.{u}) : IsSuccLimit o ∧ ω < o ∧ V_ o ⊨ Theory.zfc := by
  have hzfc : V_ o ⊨ Theory.zfc := h.symm.theory_model
  have hω : ω < o := vonNeumann_realize_infinity_iff.1
    (Theory.realize_sentence_of_mem Theory.zf (by simp))
  exact ⟨Ordinal.isSuccLimit_iff.2 ⟨(omega0_pos.trans hω).ne', vonNeumann_realize_pairing_iff.1
    (Theory.realize_sentence_of_mem Theory.zf (by simp))⟩, hω, hzfc⟩

/-! ### Failure of Replacement in `V_ (ω + ω)` -/

/-- The formula with parameter `w` (variable `inl 0`), input `x` (variable `inr 0`) and output `y`
(variable `inr 1`) asserting that `y` is an ordinal containing `w` and there is a bijection from
`x` onto `y \ w`. With `w = ω`, this defines `y = ω + x` for `x ∈ ω` in `V_ (ω + ω)`. -/
private def omegaAddFormula : Language.set.Formula (Fin 1 ⊕ Fin 2) :=
  set.isOrdinalFormula.relabel ![Sum.inr 1] ⊓
    set.subsetFormula (Sum.inl 0) (Sum.inr 1) ⊓
    ∃' ((∀' (mem.boundedFormula₂ &1 &0 ⇔
        (mem.boundedFormula₂ &1 (var (Sum.inl (Sum.inr 1))) ⊓
          ∼(mem.boundedFormula₂ &1 (var (Sum.inl (Sum.inl 0))))))) ⊓
      ∃' (BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inr 1]
            set.isInjFuncFormula ⊓
          BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inr 1]
            set.isSurjFuncFormula))

private theorem omega_mem_vonNeumann_add : omega.{u} ∈ V_ (ω + ω) :=
  omega_mem_vonNeumann_iff.2 (by simp)

private theorem realize_omegaAddFormula (x y : V_ (ω + ω)) :
    omegaAddFormula.Realize (Sum.elim ![⟨omega, omega_mem_vonNeumann_add⟩] ![x, y]) ↔
      (y : ZFSet.{u}).IsOrdinal ∧ omega ⊆ (y : ZFSet.{u}) ∧
        ∃ f ∈ V_ (ω + ω),
          IsInjFunc (x : ZFSet.{u}) ((y : ZFSet.{u}).sep (· ∉ omega)) f ∧
          IsSurjFunc (x : ZFSet.{u}) ((y : ZFSet.{u}).sep (· ∉ omega)) f := by
  have hM : (V_ (ω + ω) : ZFSet.{u}).IsTransitive := isTransitive_vonNeumann _
  rw [omegaAddFormula, Formula.realize_inf, Formula.realize_inf, Formula.realize_relabel,
    hM.realize_isOrdinalFormula, hM.realize_subsetFormula]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply, Formula.Realize, realize_ex, realize_inf, realize_all, realize_iff,
    realize_not, realize_rel₂, Term.realize_var, relMap_mem_coe,
    Formula.boundedFormula_realize_relabel, Matrix.empty_eq (default : Fin 0 → V_ (ω + ω))]
  have hpair_eval (d f : V_ (ω + ω)) :
      (set.isInjFuncFormula.Realize
          (Sum.elim (Sum.elim ![⟨omega, omega_mem_vonNeumann_add⟩] ![x, y])
              (Fin.snoc (Fin.snoc ![] d) f) ∘ ![Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inr 1]) ∧
        set.isSurjFuncFormula.Realize
          (Sum.elim (Sum.elim ![⟨omega, omega_mem_vonNeumann_add⟩] ![x, y])
              (Fin.snoc (Fin.snoc ![] d) f) ∘ ![Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inr 1])) ↔
        IsInjFunc (x : ZFSet.{u}) (d : ZFSet.{u}) (f : ZFSet.{u}) ∧
        IsSurjFunc (x : ZFSet.{u}) (d : ZFSet.{u}) (f : ZFSet.{u}) := by
    rw [hM.realize_isInjFuncFormula, hM.realize_isSurjFuncFormula]
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Sum.elim_inl, Sum.elim_inr,
      Fin.snoc_apply_zero, Fin.snoc_zero, show (1 : Fin 2) = Fin.last 1 by decide, Fin.snoc_last]
  rw [and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨d, hd, f, hf⟩
    have hd_eq : (d : ZFSet.{u}) = (y : ZFSet.{u}).sep (· ∉ omega) :=
      (hM.coe_eq_iff_forall_mem d fun z hz ↦ hM.mem_trans (mem_sep.1 hz).1 y.property).2
        fun t ↦ by
          simpa only [Fin.snoc_apply_zero, Fin.snoc_zero,
            show (1 : Fin 2) = Fin.last 1 by decide, Fin.snoc_last, mem_sep] using hd t
    exact ⟨f, f.property, hd_eq ▸ ((hpair_eval d f).1 hf).1, hd_eq ▸ ((hpair_eval d f).1 hf).2⟩
  · rintro ⟨f, hfM, hfi, hfs⟩
    let d : V_ (ω + ω) :=
      ⟨(y : ZFSet.{u}).sep (· ∉ omega), mem_vonNeumann_of_subset sep_subset y.property⟩
    exact ⟨d, fun t ↦ by simp [d], ⟨f, hfM⟩, (hpair_eval d ⟨f, hfM⟩).2 ⟨hfi, hfs⟩⟩

private theorem realize_omegaAddFormula_iff (n : ℕ) (y : V_ (ω + ω)) :
    omegaAddFormula.Realize
      (Sum.elim ![⟨omega, omega_mem_vonNeumann_add⟩]
        ![⟨(n : Ordinal.{u}).toZFSet,
          toZFSet_mem_vonNeumann_iff.2 ((natCast_lt_omega0 n).trans_le le_self_add)⟩, y]) ↔
      (y : ZFSet.{u}) = (ω + (n : Ordinal.{u})).toZFSet := by
  rw [realize_omegaAddFormula]
  constructor
  · rintro ⟨hyo, hωy, f, -, hfi, hfs⟩
    obtain ⟨β, hβ⟩ := isOrdinal_iff_mem_range_toZFSet.1 hyo
    have hωβ : ω ≤ β := toZFSet_subset_toZFSet_iff.1 (by rwa [toZFSet_omega0, hβ])
    obtain ⟨δ, rfl⟩ := exists_add_of_le hωβ
    rw [← hβ] at hfi hfs ⊢
    have hδ : δ = n := Ordinal.card_eq_nat.1 <| by
      simpa only [sep_notMem, ← toZFSet_omega0, card_sdiff_toZFSet_add, Ordinal.card_toZFSet,
        Ordinal.card_nat] using (exists_isInjFunc_and_isSurjFunc_iff_card_eq.1 ⟨f, hfi, hfs⟩).symm
    rw [hδ]
  · intro hy
    refine ⟨hy ▸ isOrdinal_toZFSet _, hy ▸ toZFSet_omega0 ▸
      toZFSet_subset_toZFSet_iff.2 le_self_add, ?_⟩
    rw [hy]
    obtain ⟨f, hfi, hfs⟩ := exists_isInjFunc_and_isSurjFunc_iff_card_eq.2
      (by simp only [sep_notMem, ← toZFSet_omega0, card_sdiff_toZFSet_add, Ordinal.card_toZFSet,
        Ordinal.card_nat] :
        card (n : Ordinal.{u}).toZFSet = card (((ω + (n : Ordinal.{u})).toZFSet).sep (· ∉ omega)))
    have hlim : IsSuccPrelimit (ω + ω) :=
      (Ordinal.isSuccLimit_add ω isSuccLimit_omega0).isSuccPrelimit
    refine ⟨f, mem_vonNeumann_of_subset hfi.isFunc.1 ?_, hfi, hfs⟩
    exact prod_mem_vonNeumann hlim
      (toZFSet_mem_vonNeumann_iff.2 ((natCast_lt_omega0 n).trans_le le_self_add))
      (mem_vonNeumann_of_subset sep_subset
        (toZFSet_mem_vonNeumann_iff.2 (add_lt_add_right (natCast_lt_omega0 n) ω)))

/-- The level `V_ (ω + ω)` fails an instance of Replacement: the formula defining `y = ω + x` on
`ω` has range unbounded in `V_ (ω + ω)`. -/
theorem exists_not_vonNeumann_omega0_add_omega0_realize_replacement :
    ∃ φ : Language.set.Formula (Fin 1 ⊕ Fin 2),
      ¬(V_ (ω + ω : Ordinal.{u}) ⊨ set.replacement φ) := by
  refine ⟨omegaAddFormula, fun hrep ↦ ?_⟩
  simp only [set.realize_replacement, relMap_mem_coe, Matrix.cons_val_zero, Matrix.cons_val_one]
    at hrep
  let w : V_ (ω + ω : Ordinal.{u}) := ⟨omega, omega_mem_vonNeumann_add⟩
  obtain ⟨B, hB⟩ := hrep ![w] w fun x hx ↦ by
    obtain ⟨n, hn⟩ := mem_omega_iff.1 hx
    have hlt : ω + (n : Ordinal.{u}) < ω + ω := add_lt_add_right (natCast_lt_omega0 n) ω
    have hx_eq : x = ⟨(n : Ordinal.{u}).toZFSet,
        toZFSet_mem_vonNeumann_iff.2 ((natCast_lt_omega0 n).trans_le le_self_add)⟩ :=
      Subtype.ext hn.symm
    rw [hx_eq]
    refine (existsUnique_congr fun y ↦ realize_omegaAddFormula_iff n y).2 ?_
    exact Subtype.val_injective.existsUnique_iff_exists.2
      ⟨⟨(ω + (n : Ordinal.{u})).toZFSet, toZFSet_mem_vonNeumann_iff.2 hlt⟩, rfl⟩
  have hr : rank (B : ZFSet.{u}) < ω + ω := mem_vonNeumann.1 B.property
  obtain ⟨d, hd, hm⟩ := (Ordinal.lt_add_iff_of_isSuccLimit isSuccLimit_omega0).1 hr
  obtain ⟨m, rfl⟩ := lt_omega0.1 hd
  let xm : V_ (ω + ω : Ordinal.{u}) := ⟨(m : Ordinal.{u}).toZFSet,
    toZFSet_mem_vonNeumann_iff.2 ((natCast_lt_omega0 m).trans_le le_self_add)⟩
  obtain ⟨y, hyB, hyφ⟩ := hB xm (mem_omega_iff.2 ⟨m, rfl⟩)
  rw [realize_omegaAddFormula_iff] at hyφ
  have hlt : ω + (m : Ordinal.{u}) < rank (B : ZFSet.{u}) := by
    simpa only [hyφ, rank_toZFSet] using rank_lt_of_mem hyB
  exact (hlt.trans hm).false

/-- The level `V_ (ω + ω)` is not a model of ZF, since it fails Replacement. -/
theorem not_vonNeumann_omega0_add_omega0_model_zf : ¬(V_ (ω + ω : Ordinal.{u}) ⊨ Theory.zf) := by
  intro hzf
  obtain ⟨φ, hφ⟩ := exists_not_vonNeumann_omega0_add_omega0_realize_replacement
  exact hφ (Theory.realize_sentence_of_mem Theory.zf (set.replacement_mem_zf φ))

end ZFSet
