/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class.Axioms
public import TauCeti.ModelTheory.SetTheory.Function
public import TauCeti.ModelTheory.SetTheory.Ordinal
public import TauCeti.SetTheory.ZFC.VonNeumann

/-!
# The axioms of ZFC in the levels `V_ α` of the cumulative hierarchy

Each level `V_ α = ZFSet.vonNeumann α` of the cumulative hierarchy is a transitive set, so with
the membership inherited from `ZFSet` it satisfies Extensionality and Foundation. This file decides
every remaining axiom of ZFC in `V_ α` using the criteria of
`TauCeti.ModelTheory.SetTheory.Class.Axioms`:

* Union, Separation and Choice hold in every level `V_ α`.
* The Empty Set Axiom holds exactly when `0 < α`.
* Pairing and Power Set hold exactly when `α` is a successor-prelimit ordinal (`0` or a limit
  ordinal).
* Infinity holds exactly when `ω < α`.
* Replacement holds in `V_ κ.ord` for every regular strong limit cardinal `κ`, in particular in
  `V_ ω` and in `V_ κ.ord` for every inaccessible cardinal `κ`; hence `V_ κ.ord ⊨ Theory.zfc` for
  inaccessible `κ`.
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
  rw [← realize_sentence_coe_iff,
    (ZFClass.isTransitive_coe.2 (isTransitive_vonNeumann o)).realize_choice_iff]
  intro F hF hne hdisj
  obtain ⟨S, hS⟩ := exists_selector hne hdisj
  refine ⟨S ∩ ⋃₀ F,
    mem_vonNeumann_of_subset (fun _ hz ↦ (mem_inter.1 hz).2) (sUnion_mem_vonNeumann hF),
    fun x hx ↦ ?_⟩
  have hmem (z : ZFSet.{u}) : z ∈ S ∩ ⋃₀ F ∧ z ∈ x ↔ z ∈ S ∧ z ∈ x := by
    rw [mem_inter]
    exact ⟨fun ⟨⟨hS, _⟩, hzx⟩ ↦ ⟨hS, hzx⟩,
      fun ⟨hS, hzx⟩ ↦ ⟨⟨hS, mem_sUnion_of_mem hzx hx⟩, hzx⟩⟩
  simpa only [hmem] using hS x hx

/-! ### Pairing, Power Set and Infinity -/

/-- A level `V_ o` satisfies Pairing exactly when `o` is `0` or a limit ordinal. -/
@[simp high]
theorem vonNeumann_realize_pairing_iff : V_ o ⊨ set.pairing ↔ IsSuccPrelimit o := by
  constructor
  · intro h
    refine isSuccPrelimit_iff_forall_singleton_mem_vonNeumann.2 fun x hx ↦ ?_
    have hsep : ∀ n (φ : Language.set.Formula (Fin n ⊕ Fin 1)),
        ((V_ o : ZFSet.{u}) : Set ZFSet.{u}) ⊨ set.separation φ :=
      fun _ φ ↦ (realize_sentence_coe_iff _ _).2 (vonNeumann_realize_separation φ)
    have hpair := (ZFClass.isTransitive_coe.2 (isTransitive_vonNeumann o))
      |>.insert_singleton_mem_of_pairing hsep ((realize_sentence_coe_iff _ _).2 h) hx hx
    simpa only [pair_eq_singleton, SetLike.mem_coe] using hpair
  · intro ho
    rw [← realize_sentence_coe_iff, ZFClass.realize_pairing_iff]
    intro x hx y hy
    exact ⟨{x, y}, (insert_mem_vonNeumann_iff ho).2 ⟨hx, (singleton_mem_vonNeumann_iff ho).2 hy⟩,
      mem_pair.2 (.inl rfl), mem_pair.2 (.inr rfl)⟩

/-- A level `V_ o` satisfies Power Set exactly when `o` is `0` or a limit ordinal. -/
@[simp high]
theorem vonNeumann_realize_powerSet_iff : V_ o ⊨ set.powerSet ↔ IsSuccPrelimit o := by
  rw [← realize_sentence_coe_iff,
    (ZFClass.isTransitive_coe.2 (isTransitive_vonNeumann o)).realize_powerSet_iff]
  constructor
  · intro h
    refine isSuccPrelimit_iff_forall_singleton_mem_vonNeumann.2 fun x hx ↦ ?_
    obtain ⟨z, hz, hsub⟩ := h x hx
    have hps : powerset x ⊆ z := fun y hy ↦
      hsub y (mem_vonNeumann_of_subset (mem_powerset.1 hy) hx) (mem_powerset.1 hy)
    refine mem_vonNeumann.2 ?_
    have hlt := rank_mono hps
    rw [rank_powerset] at hlt
    rw [rank_singleton]
    exact hlt.trans_lt (mem_vonNeumann.1 hz)
  · intro ho x hx
    exact ⟨powerset x, (powerset_mem_vonNeumann_iff ho).2 hx,
      fun y _ hy ↦ mem_powerset.2 hy⟩

/-- A level `V_ o` satisfies Infinity exactly when `ω < o`. -/
@[simp high]
theorem vonNeumann_realize_infinity_iff : V_ o ⊨ set.infinity ↔ ω < o := by
  constructor
  · intro h
    have hsep : ∀ n (φ : Language.set.Formula (Fin n ⊕ Fin 1)),
        ((V_ o : ZFSet.{u}) : Set ZFSet.{u}) ⊨ set.separation φ :=
      fun _ φ ↦ (realize_sentence_coe_iff _ _).2 (vonNeumann_realize_separation φ)
    exact omega_mem_vonNeumann_iff.1 <|
      (ZFClass.isTransitive_coe.2 (isTransitive_vonNeumann o)).omega_mem_of_infinity hsep
        ((realize_sentence_coe_iff _ _).2 h)
  · intro ho
    rw [← realize_sentence_coe_iff,
      (ZFClass.isTransitive_coe.2 (isTransitive_vonNeumann o)).realize_infinity_iff]
    exact ⟨omega, omega_mem_vonNeumann_iff.2 ho, omega_zero, fun _ ↦ omega_succ⟩

/-! ### Replacement and ZFC -/

/-- For a regular strong limit cardinal `κ` (that is, `ℵ₀` or an inaccessible cardinal), `V_ κ.ord`
satisfies every instance of Replacement. -/
theorem vonNeumann_realize_replacement_of_isRegular_isStrongLimit {κ : Cardinal.{u}}
    (hreg : κ.IsRegular) (hlim : κ.IsStrongLimit) [Finite α]
    (φ : Language.set.Formula (α ⊕ Fin 2)) : V_ κ.ord ⊨ set.replacement φ := by
  rw [← realize_sentence_coe_iff]
  refine ZFClass.realize_replacement_of_forall_exists_range_subset (fun x hx f ↦ ?_) φ
  have hmem := (range_mem_vonNeumann_iff_of_omega0_le (omega0_le_ord.2 hlim.aleph0_le)).2
    ⟨κ, hreg, hlim, rfl⟩ x hx (fun a ↦ (f a : ZFSet.{u})) (fun a ↦ (f a).property)
  exact ⟨range fun a : x ↦ (f a : ZFSet.{u}), hmem, fun a ↦ mem_range_self a⟩

/-- The level `V_ ω` of hereditarily finite sets satisfies every instance of Replacement. -/
theorem vonNeumann_omega0_realize_replacement [Finite α] (φ : Language.set.Formula (α ⊕ Fin 2)) :
    V_ ω ⊨ set.replacement φ :=
  ord_aleph0 ▸ vonNeumann_realize_replacement_of_isRegular_isStrongLimit
    isRegular_aleph0 isStrongLimit_aleph0 φ

/-- For every inaccessible cardinal `κ`, the level `V_ κ.ord` of the cumulative hierarchy is a
model of ZFC. -/
theorem vonNeumann_model_zfc {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    V_ κ.ord ⊨ Theory.zfc := by
  have hpre : IsSuccPrelimit κ.ord := (isSuccLimit_ord hκ.aleph0_lt.le).isSuccPrelimit
  simp only [Theory.zfc_model_iff, Theory.zf_model_iff, vonNeumann_realize_choice,
    (isTransitive_vonNeumann _).realize_extensionality, vonNeumann_realize_emptySet_iff,
    vonNeumann_realize_pairing_iff, vonNeumann_realize_union, vonNeumann_realize_powerSet_iff,
    vonNeumann_realize_infinity_iff, realize_foundation_coe, vonNeumann_realize_separation,
    vonNeumann_realize_replacement_of_isRegular_isStrongLimit hκ.isRegular hκ.isStrongLimit]
  exact ⟨trivial, trivial, hκ.isRegular.ord_pos, hpre, trivial, hpre,
    omega0_lt_ord.2 hκ.aleph0_lt, trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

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

private theorem snoc_two_zero {β : Type*} (a b : β) :
    Fin.snoc (α := fun _ ↦ β) (Fin.snoc (α := fun _ ↦ β) ![] a) b 0 = a := by
  rw [show (0 : Fin 2) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc,
    show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]

private theorem snoc_two_one {β : Type*} (a b : β) :
    Fin.snoc (α := fun _ ↦ β) (Fin.snoc (α := fun _ ↦ β) ![] a) b 1 = b := by
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]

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
      Matrix.head_cons, Matrix.tail_cons, Sum.elim_inl, Sum.elim_inr, snoc_two_zero, snoc_two_one]
  rw [and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨d, hd, f, hf⟩
    have hd_eq : (d : ZFSet.{u}) = (y : ZFSet.{u}).sep (· ∉ omega) :=
      (hM.coe_eq_iff_forall_mem d fun z hz ↦ hM.mem_trans (mem_sep.1 hz).1 y.property).2
        fun t ↦ by simpa only [snoc_two_zero, snoc_two_one, mem_sep] using hd t
    exact ⟨f, f.property, hd_eq ▸ ((hpair_eval d f).1 hf).1, hd_eq ▸ ((hpair_eval d f).1 hf).2⟩
  · rintro ⟨f, hfM, hfi, hfs⟩
    let d : V_ (ω + ω) :=
      ⟨(y : ZFSet.{u}).sep (· ∉ omega), mem_vonNeumann_of_subset sep_subset y.property⟩
    exact ⟨d, fun t ↦ by simp [d], ⟨f, hfM⟩, (hpair_eval d ⟨f, hfM⟩).2 ⟨hfi, hfs⟩⟩

/-- Bijection between the finite ordinal `m` and `(ω + m) \ ω`, sending `k` to `ω + k`. -/
private noncomputable def toZFSetEquivSepOmegaAdd (m : ℕ) :
    ((m : Ordinal.{u}).toZFSet) ≃ (((ω + (m : Ordinal.{u})).toZFSet).sep (· ∉ omega) : ZFSet.{u}) :=
  Equiv.ofBijective
    (fun a ↦ ⟨(ω + rank a.val).toZFSet, mem_sep.2 ⟨by
      have ha : rank a.val < (m : Ordinal.{u}) := by
        simpa only [rank_toZFSet] using rank_lt_of_mem a.property
      exact toZFSet_mem_toZFSet_iff.2 (add_lt_add_right ha ω),
      fun hmem ↦ by
        have hlt : ω + rank a.val < ω := by
          rw [← toZFSet_omega0] at hmem
          exact toZFSet_mem_toZFSet_iff.1 hmem
        exact (not_lt_of_ge (le_self_add (a := ω) (b := rank a.val))) hlt⟩⟩)
    ⟨fun a b h ↦ by
      have heq := Ordinal.toZFSet_injective (congrArg Subtype.val h)
      have hr : rank a.val = rank b.val := add_left_cancel heq
      have ha : a.val.IsOrdinal := (isOrdinal_toZFSet _).mem a.property
      have hb : b.val.IsOrdinal := (isOrdinal_toZFSet _).mem b.property
      exact Subtype.ext (by rw [← ha.toZFSet_rank_eq, ← hb.toZFSet_rank_eq, hr]),
    fun z ↦ by
      obtain ⟨hz, hnot⟩ := mem_sep.1 z.property
      obtain ⟨β, hβ, hβeq⟩ := Ordinal.mem_toZFSet_iff.1 hz
      have hωβ : ω ≤ β := by
        by_contra! hlt
        exact hnot (hβeq ▸ toZFSet_omega0 ▸ toZFSet_mem_toZFSet_iff.2 hlt)
      have hlt : β - ω < (m : Ordinal.{u}) := by
        rw [← add_lt_add_iff_left ω, Ordinal.add_sub_cancel_of_le hωβ]
        exact hβ
      refine ⟨⟨(β - ω).toZFSet, toZFSet_mem_toZFSet_iff.2 hlt⟩, Subtype.ext ?_⟩
      simp only [rank_toZFSet, Ordinal.add_sub_cancel_of_le hωβ, hβeq]⟩

private theorem card_sep_toZFSet_omega0_add_nat (m : ℕ) :
    card (((ω + (m : Ordinal.{u})).toZFSet).sep (· ∉ omega)) = m := by
  have hmk := Cardinal.mk_congr (toZFSetEquivSepOmegaAdd.{u} m)
  simp only [cardinalMk_coe_sort, Cardinal.lift_inj] at hmk
  simpa [Ordinal.card_toZFSet] using hmk.symm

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
    have hβlt : β < ω + ω := by
      have := mem_vonNeumann.1 y.property
      rwa [← hβ, rank_toZFSet] at this
    have hsub_lt : β - ω < ω := by
      rwa [← add_lt_add_iff_left ω, Ordinal.add_sub_cancel_of_le hωβ]
    obtain ⟨m, hm⟩ := lt_omega0.1 hsub_lt
    have hβeq : β = ω + (m : Ordinal.{u}) := by
      rw [← hm, Ordinal.add_sub_cancel_of_le hωβ]
    rw [← hβ, hβeq] at hfi hfs ⊢
    have hle₁ : (n : Cardinal.{u}) ≤ m := by
      simpa only [Ordinal.card_toZFSet, Ordinal.card_nat, card_sep_toZFSet_omega0_add_nat]
        using hfi.card_le
    have hle₂ : (m : Cardinal.{u}) ≤ n := by
      simpa only [Ordinal.card_toZFSet, Ordinal.card_nat, card_sep_toZFSet_omega0_add_nat]
        using hfs.card_le
    rw [Nat.cast_injective (le_antisymm hle₁ hle₂)]
  · intro hy
    refine ⟨hy ▸ isOrdinal_toZFSet _, hy ▸ toZFSet_omega0 ▸
      toZFSet_subset_toZFSet_iff.2 le_self_add, ?_⟩
    rw [hy]
    obtain ⟨f, hfi, hfs⟩ := exists_isInjFunc_and_isSurjFunc_iff_card_eq.2
      (by rw [Ordinal.card_toZFSet, Ordinal.card_nat, card_sep_toZFSet_omega0_add_nat] :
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
  rw [set.realize_replacement] at hrep
  let w : V_ (ω + ω : Ordinal.{u}) := ⟨omega, omega_mem_vonNeumann_add⟩
  obtain ⟨B, hB⟩ := hrep ![w] w fun x hx ↦ by
    obtain ⟨n, hn⟩ := mem_omega_iff.1 hx
    have hlt : ω + (n : Ordinal.{u}) < ω + ω := add_lt_add_right (natCast_lt_omega0 n) ω
    refine ⟨⟨(ω + (n : Ordinal.{u})).toZFSet, toZFSet_mem_vonNeumann_iff.2 hlt⟩, ?_, fun y hy ↦ ?_⟩
    · have : x = ⟨(n : Ordinal.{u}).toZFSet,
          toZFSet_mem_vonNeumann_iff.2 ((natCast_lt_omega0 n).trans_le le_self_add)⟩ :=
        Subtype.ext hn.symm
      dsimp only
      rw [this, realize_omegaAddFormula_iff]
    · have : x = ⟨(n : Ordinal.{u}).toZFSet,
          toZFSet_mem_vonNeumann_iff.2 ((natCast_lt_omega0 n).trans_le le_self_add)⟩ :=
        Subtype.ext hn.symm
      dsimp only at hy
      rw [this, realize_omegaAddFormula_iff] at hy
      exact Subtype.ext hy
  have hr : rank (B : ZFSet.{u}) < ω + ω := mem_vonNeumann.1 B.property
  have ⟨m, hm⟩ : ∃ m : ℕ, rank (B : ZFSet.{u}) < ω + (m : Ordinal.{u}) := by
    by_cases h : rank (B : ZFSet.{u}) < ω
    · exact ⟨0, by simpa using h⟩
    · push Not at h
      have hsub : rank (B : ZFSet.{u}) - ω < ω := by
        rwa [← add_lt_add_iff_left ω, Ordinal.add_sub_cancel_of_le h]
      obtain ⟨k, hk⟩ := lt_omega0.1 hsub
      exact ⟨k + 1, by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← hk, Ordinal.add_sub_cancel_of_le h]
        exact lt_add_one _⟩
  let xm : V_ (ω + ω : Ordinal.{u}) := ⟨(m : Ordinal.{u}).toZFSet,
    toZFSet_mem_vonNeumann_iff.2 ((natCast_lt_omega0 m).trans_le le_self_add)⟩
  obtain ⟨y, hyB, hyφ⟩ := hB xm (mem_omega_iff.2 ⟨m, rfl⟩)
  rw [realize_omegaAddFormula_iff] at hyφ
  have hlt : ω + (m : Ordinal.{u}) < rank (B : ZFSet.{u}) := by
    simpa only [relMap_mem_coe, Matrix.cons_val_zero, Matrix.cons_val_one, hyφ, rank_toZFSet] using
      rank_lt_of_mem hyB
  exact (hlt.trans hm).false

/-- The level `V_ (ω + ω)` is not a model of ZF, since it fails Replacement. -/
theorem not_vonNeumann_omega0_add_omega0_model_zf : ¬(V_ (ω + ω : Ordinal.{u}) ⊨ Theory.zf) := by
  intro hzf
  obtain ⟨φ, hφ⟩ := exists_not_vonNeumann_omega0_add_omega0_realize_replacement
  exact hφ (Theory.realize_sentence_of_mem Theory.zf (set.replacement_mem_zf φ))

end ZFSet
