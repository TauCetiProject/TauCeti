/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class
import TauCeti.ModelTheory.Substitution
import TauCeti.SetTheory.ZFC.Ordinal

/-!
# Inclusion, transitive sets, ordinals, and `ω` in the language of set theory

This file writes, as formulas of the first-order language of set theory
`FirstOrder.Language.set`, the assertions that a set is a subset of another, that a set is
empty, that a set is the ordinal successor `x ∪ {x}` of another, that a set is transitive (every
member of a member of `x` being a member of `x`), that a set is a von Neumann ordinal (a
transitive set of transitive sets, Mathlib's `ZFSet.IsTransitive` and `ZFSet.IsOrdinal`), that it
is a successor ordinal, a limit ordinal, a natural number (`x ∈ ω`), and that it equals `ω`.

All nine formulas are `Δ₀`: all their quantifiers are bounded by membership. They hold in the
universe of sets exactly when the assertion they express holds, and, by the absoluteness of `Δ₀`
formulas (`FirstOrder.Language.BoundedFormula.IsDeltaZero.formula_realize_val_comp` and
`ZFClass.IsTransitive.formula_realize_val_comp`), so they do in every transitive set and every
transitive class with the inherited membership. In particular a transitive set and the universe of
sets agree on which of its elements are ordinals, limit ordinals, natural numbers, and `ω`; this
is the first step towards comparing the ordinals of a ground model with those of an extension.

This file also provides `FirstOrder.Language.set.isLeastOrdFormula`, which turns a unary bounded
formula `ψ` into the formula asserting that a variable is the least ordinal satisfying `ψ`.

## Main declarations

* `FirstOrder.Language.set.subsetFormula`, `FirstOrder.Language.set.emptyFormula`,
  `FirstOrder.Language.set.succFormula`, `FirstOrder.Language.set.isTransitiveFormula`,
  `FirstOrder.Language.set.isOrdinalFormula`, `FirstOrder.Language.set.isSuccOrdinalFormula`,
  `FirstOrder.Language.set.isLimitOrdinalFormula`, `FirstOrder.Language.set.isNatFormula`,
  `FirstOrder.Language.set.omegaFormula`: the `Δ₀` formulas.
* `FirstOrder.Language.set.isLeastOrdFormula`: the formula asserting that `&0` is the least
  ordinal satisfying a given unary bounded formula, with defining equation
  `FirstOrder.Language.set.isLeastOrdFormula_def` and substitution lemma
  `FirstOrder.Language.set.subst_isLeastOrdFormula`.
* `FirstOrder.Language.set.realize_subsetFormula`: the meaning of the formula `x ⊆ y` in a structure
  for the language of set theory.
* `FirstOrder.Language.set.realize_isLeastOrdFormula`: the meaning of `isLeastOrdFormula` in any
  structure for the language of set theory.
* `FirstOrder.Language.set.isDeltaZero_*`: each formula is `Δ₀`, together with
  `FirstOrder.Language.set.isDeltaZero_isLeastOrdFormula_iff`.
* `ZFSet.realize_*`: their satisfaction in the universe of sets, together with
  `ZFSet.realize_isLeastOrdFormula`.
* `ZFSet.IsTransitive.realize_*`: absoluteness of all nine formulas for a transitive set, together
  with `ZFSet.IsTransitive.realize_isLeastOrdFormula`.
* `ZFClass.IsTransitive.realize_*`: absoluteness of all nine formulas for a transitive class,
  together with `ZFClass.IsTransitive.realize_isLeastOrdFormula`.
* `ZFClass.IsTransitive.isOrdinal_apply_iff`: a map between transitive classes preserving and
  reflecting `isOrdinalFormula` preserves and reflects being a von Neumann ordinal.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 12, Lemma 12.10
  (being transitive and being an ordinal are `Δ₀`, hence absolute for transitive models).
* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter IV, Theorem 3.3.
-/

public section

universe u

namespace FirstOrder

namespace Language

open BoundedFormula

namespace set

variable {α : Type*}

/-- The formula saying that the set `x` (variable `i`) is a subset of the set `y` (variable `j`):
`∀ t ∈ x, t ∈ y`. -/
def subsetFormula (i j : α) : Language.set.Formula α :=
  (mem.boundedFormula₂ &0 (var (Sum.inl j))).allMem (var (Sum.inl i))

/-- The formula saying that the set `x` (variable `0`) is transitive:
`∀ y ∈ x, ∀ z ∈ y, z ∈ x`. -/
def isTransitiveFormula : Language.set.Formula (Fin 1) :=
  ((mem.boundedFormula₂ (var (Sum.inr (Fin.last 1))) (var (Sum.inl 0))).allMem &0).allMem
    (var (Sum.inl 0))

/-- The formula saying that the set `x` (variable `0`) is an ordinal: it is transitive, and so is
each of its elements, `∀ w ∈ x, ∀ z ∈ w, ∀ y ∈ z, y ∈ w`. -/
def isOrdinalFormula : Language.set.Formula (Fin 1) :=
  isTransitiveFormula ⊓
    (((mem.boundedFormula₂ (var (Sum.inr (Fin.last 2))) &0).allMem
      (var (Sum.inr (Fin.last 1)))).allMem &0).allMem (var (Sum.inl 0))

@[simp]
theorem isDeltaZero_subsetFormula (i j : α) : (subsetFormula i j).IsDeltaZero := by
  simp [subsetFormula]

/-- The formula `x ⊆ y` holds in a structure for the language of set theory when every member of `x`
in the structure is a member of `y`. -/
theorem realize_subsetFormula {N : Type*} [Language.set.Structure N] (v : α → N) (i j : α) :
    (subsetFormula i j).Realize v ↔
      ∀ t, Structure.RelMap mem ![t, v i] → Structure.RelMap mem ![t, v j] := by
  simp [subsetFormula, Formula.Realize, Fin.snoc_zero]

@[simp]
theorem isDeltaZero_isTransitiveFormula : isTransitiveFormula.IsDeltaZero := by
  simp [isTransitiveFormula]

@[simp]
theorem isDeltaZero_isOrdinalFormula : isOrdinalFormula.IsDeltaZero := by
  simp [isOrdinalFormula]

/-- The `Δ₀` formula `x = ∅` in the variable `x = 0`: `∀ t ∈ x, ⊥`. -/
def emptyFormula : Language.set.Formula (Fin 1) :=
  (⊥ : Language.set.BoundedFormula (Fin 1) 1).allMem (var (Sum.inl 0))

/-- The `Δ₀` formula `y = x ∪ {x}` in the variables `x = 0` and `y = 1`. -/
def succFormula : Language.set.Formula (Fin 2) :=
  mem.boundedFormula₂ (var (Sum.inl 0)) (var (Sum.inl 1)) ⊓ subsetFormula 0 1 ⊓
    (&0 =' var (Sum.inl 0) ⊔ mem.boundedFormula₂ &0 (var (Sum.inl 0))).allMem (var (Sum.inl 1))

/-- The `Δ₀` formula saying that `x` (variable `0`) is a successor ordinal. -/
def isSuccOrdinalFormula : Language.set.Formula (Fin 1) :=
  isOrdinalFormula ⊓
    (BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl 0] succFormula).exMem (var (Sum.inl 0))

/-- The `Δ₀` formula saying that `x` (variable `0`) is a limit ordinal: a nonempty ordinal with no
largest element. -/
def isLimitOrdinalFormula : Language.set.Formula (Fin 1) :=
  isOrdinalFormula ⊓ emptyFormula.not ⊓
    ((mem.boundedFormula₂ &0 &1).exMem (var (Sum.inl 0))).allMem (var (Sum.inl 0))

/-- The `Δ₀` formula saying that `x` (variable `0`) is a natural number (a member of `ω`): an
ordinal that is neither a limit ordinal nor contains a limit ordinal. -/
def isNatFormula : Language.set.Formula (Fin 1) :=
  isOrdinalFormula ⊓ isLimitOrdinalFormula.not ⊓
    (BoundedFormula.relabel (k := 0) ![Sum.inr 0] isLimitOrdinalFormula.not).allMem
      (var (Sum.inl 0))

/-- The `Δ₀` formula saying that `x` (variable `0`) equals `ω`: a limit ordinal all of whose
elements are natural numbers. -/
def omegaFormula : Language.set.Formula (Fin 1) :=
  isLimitOrdinalFormula ⊓
    (BoundedFormula.relabel (k := 0) ![Sum.inr 0] isNatFormula).allMem (var (Sum.inl 0))

@[simp]
theorem isDeltaZero_emptyFormula : emptyFormula.IsDeltaZero := by
  simp [emptyFormula]

@[simp]
theorem isDeltaZero_succFormula : succFormula.IsDeltaZero := by
  simp [succFormula]

@[simp]
theorem isDeltaZero_isSuccOrdinalFormula : isSuccOrdinalFormula.IsDeltaZero :=
  isDeltaZero_isOrdinalFormula.inf ((isDeltaZero_succFormula.relabel _).exMem _)

@[simp]
theorem isDeltaZero_isLimitOrdinalFormula : isLimitOrdinalFormula.IsDeltaZero := by
  simp [isLimitOrdinalFormula]

@[simp]
theorem isDeltaZero_isNatFormula : isNatFormula.IsDeltaZero :=
  (isDeltaZero_isOrdinalFormula.inf isDeltaZero_isLimitOrdinalFormula.not).inf
    ((isDeltaZero_isLimitOrdinalFormula.not.relabel _).allMem _)

@[simp]
theorem isDeltaZero_omegaFormula : omegaFormula.IsDeltaZero :=
  isDeltaZero_isLimitOrdinalFormula.inf ((isDeltaZero_isNatFormula.relabel _).allMem _)

/-- The formula asserting that the bound variable `&0` is the least ordinal satisfying `ψ`
(with free-variable parameters from `α`). -/
def isLeastOrdFormula (ψ : Language.set.BoundedFormula α 1) :
    Language.set.BoundedFormula α 1 :=
  BoundedFormula.relabel (k := 0) (Sum.inr : Fin 1 → α ⊕ Fin 1) isOrdinalFormula ⊓ ψ ⊓
    (∼(ψ.liftAt 1 0)).allMem &0

/-- Unfolding lemma for `isLeastOrdFormula`. -/
theorem isLeastOrdFormula_def (ψ : Language.set.BoundedFormula α 1) :
    isLeastOrdFormula ψ =
      BoundedFormula.relabel (k := 0) (Sum.inr : Fin 1 → α ⊕ Fin 1) isOrdinalFormula ⊓ ψ ⊓
        (∼(ψ.liftAt 1 0)).allMem &0 :=
  (rfl)

/-- Substituting terms for the free variables of `isLeastOrdFormula ψ` substitutes them in `ψ`. -/
@[simp]
theorem subst_isLeastOrdFormula {β : Type*} (ψ : Language.set.BoundedFormula α 1)
    (f : α → Language.set.Term β) :
    (isLeastOrdFormula ψ).subst f = isLeastOrdFormula (ψ.subst f) := by
  have hord :
      (BoundedFormula.relabel (k := 0) (Sum.inr : Fin 1 → α ⊕ Fin 1) isOrdinalFormula).subst f =
        BoundedFormula.relabel (k := 0) (Sum.inr : Fin 1 → β ⊕ Fin 1) isOrdinalFormula := by
    rw [← relabel_subst_eq_subst_relabel Term.var (Sum.inr : Fin 1 → β ⊕ Fin 1)
      (Sum.inr : Fin 1 → α ⊕ Fin 1) f (fun _ ↦ rfl), subst_var]
  simp only [isLeastOrdFormula_def, subst_inf, subst_allMem, subst_not, subst_liftAt, hord]
  rfl

/-- `isLeastOrdFormula ψ` is `Δ₀` if and only if `ψ` is `Δ₀`. -/
@[simp]
theorem isDeltaZero_isLeastOrdFormula_iff {ψ : Language.set.BoundedFormula α 1} :
    (isLeastOrdFormula ψ).IsDeltaZero ↔ ψ.IsDeltaZero := by
  simp only [isLeastOrdFormula, isDeltaZero_inf_iff, isDeltaZero_allMem_iff,
    isDeltaZero_not_iff]
  exact ⟨fun h ↦ h.1.2,
    fun h ↦ ⟨⟨isDeltaZero_isOrdinalFormula.relabel _, h⟩, h.liftAt (Nat.zero_le 1)⟩⟩

/-- In any structure for the language of set theory, `isLeastOrdFormula ψ` holds of `xs` under
parameters `v` exactly when `xs 0` satisfies `isOrdinalFormula`, `ψ` holds at `(v, xs)`, and no
element standing in the membership relation to `xs 0` satisfies `ψ` under `v`. -/
theorem realize_isLeastOrdFormula {N : Type*} [Language.set.Structure N]
    (ψ : Language.set.BoundedFormula α 1) (v : α → N) (xs : Fin 1 → N) :
    (isLeastOrdFormula ψ).Realize v xs ↔
      isOrdinalFormula.Realize xs ∧ ψ.Realize v xs ∧
        ∀ w : N, Structure.RelMap mem ![w, xs 0] → ¬ ψ.Realize v ![w] := by
  simp only [isLeastOrdFormula, realize_inf, realize_allMem, realize_not,
    Formula.boundedFormula_realize_relabel, Sum.elim_comp_inr,
    BoundedFormula.realize_liftAt_one (Nat.zero_le 1), and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun w ↦
    imp_congr_right fun _ ↦ not_congr ?_
  have hidx : (Fin.snoc xs w ∘
      fun i : Fin 1 ↦ if (i : ℕ) < 0 then Fin.castSucc i else i.succ) = ![w] := by
    funext i
    rw [Fin.eq_zero i]
    exact Fin.snoc_last (α := fun _ ↦ N) w xs
  rw [hidx]

end set

end Language

end FirstOrder

namespace ZFSet

open FirstOrder Language BoundedFormula
open scoped Ordinal

variable {M : ZFSet.{u}} {α : Type*}

/-- In the universe of sets, the formula `x ⊆ y` holds exactly when `x` is a subset of `y`. -/
@[simp]
theorem realize_subsetFormula (v : α → ZFSet.{u}) (i j : α) :
    (set.subsetFormula i j).Realize v ↔ v i ⊆ v j := by
  simp [set.realize_subsetFormula, subset_def]

/-- In the universe of sets, the formula `x` is transitive holds exactly when `x` is a transitive
set. -/
@[simp]
theorem realize_isTransitiveFormula (v : Fin 1 → ZFSet.{u}) :
    set.isTransitiveFormula.Realize v ↔ (v 0).IsTransitive := by
  simp only [set.isTransitiveFormula, Formula.Realize, realize_allMem, realize_rel₂,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  simp [IsTransitive, subset_def, relMap_mem, Fin.snoc_zero]

/-- In the universe of sets, the formula `x` is an ordinal holds exactly when `x` is a von Neumann
ordinal. -/
@[simp]
theorem realize_isOrdinalFormula (v : Fin 1 → ZFSet.{u}) :
    set.isOrdinalFormula.Realize v ↔ (v 0).IsOrdinal := by
  rw [set.isOrdinalFormula, Formula.realize_inf, realize_isTransitiveFormula,
    isOrdinal_iff_forall_mem_isTransitive]
  simp only [Formula.Realize, realize_allMem, realize_rel₂, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last]
  simp [IsTransitive, subset_def, relMap_mem, Fin.snoc_zero]

/-- In the universe of sets, `emptyFormula` holds of `x` exactly when `x = ∅`. -/
@[simp]
theorem realize_emptyFormula (v : Fin 1 → ZFSet.{u}) :
    set.emptyFormula.Realize v ↔ v 0 = ∅ := by
  rw [set.emptyFormula, Formula.Realize, ZFSet.eq_empty]
  simp [relMap_mem]

/-- In the universe of sets, `succFormula` holds of `(x, y)` exactly when `y = insert x x`. -/
@[simp]
theorem realize_succFormula (v : Fin 2 → ZFSet.{u}) :
    set.succFormula.Realize v ↔ v 1 = insert (v 0) (v 0) := by
  rw [set.succFormula, Formula.realize_inf, Formula.realize_inf,
    realize_subsetFormula, ZFSet.ext_iff]
  suffices h : (v 0 ∈ v 1 ∧ v 0 ⊆ v 1) ∧ (∀ t ∈ v 1, t = v 0 ∨ t ∈ v 0) ↔
      ∀ t, t ∈ v 1 ↔ t = v 0 ∨ t ∈ v 0 by
    simpa [Formula.Realize, relMap_mem, subset_def, mem_insert_iff, Fin.snoc] using h
  refine ⟨fun ⟨⟨h0, hsub⟩, hall⟩ t ↦ ⟨hall t, fun h ↦ h.elim (· ▸ h0) (hsub ·)⟩,
    fun h ↦ ⟨⟨(h (v 0)).2 (.inl rfl), fun t ht ↦ (h t).2 (.inr ht)⟩, fun t ht ↦ (h t).1 ht⟩⟩

/-- In the universe of sets, `isSuccOrdinalFormula` holds of `x` exactly when `x` is the von
Neumann ordinal of a successor ordinal. -/
@[simp]
theorem realize_isSuccOrdinalFormula (v : Fin 1 → ZFSet.{u}) :
    set.isSuccOrdinalFormula.Realize v ↔ ∃ o : Ordinal.{u}, v 0 = (o + 1).toZFSet := by
  have hr : set.isSuccOrdinalFormula.Realize v ↔
      (v 0).IsOrdinal ∧ ∃ y ∈ v 0, v 0 = insert y y := by
    rw [set.isSuccOrdinalFormula, Formula.realize_inf, realize_isOrdinalFormula, Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [hr]
  constructor
  · rintro ⟨hord, y, hy, hsucc⟩
    have hyord : y.IsOrdinal := hord.mem hy
    exact ⟨rank y, by rw [Ordinal.toZFSet_add_one, hyord.toZFSet_rank_eq, hsucc]⟩
  · rintro ⟨o, ho⟩
    refine ⟨ho ▸ isOrdinal_toZFSet _, o.toZFSet, ?_, by rw [ho, Ordinal.toZFSet_add_one]⟩
    rw [ho]
    exact Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_succ o)

/-- In the universe of sets, `isLimitOrdinalFormula` holds of `x` exactly when `x` is the von
Neumann ordinal of a limit ordinal. -/
@[simp]
theorem realize_isLimitOrdinalFormula (v : Fin 1 → ZFSet.{u}) :
    set.isLimitOrdinalFormula.Realize v ↔
      ∃ o : Ordinal.{u}, Order.IsSuccLimit o ∧ v 0 = o.toZFSet := by
  have hr : set.isLimitOrdinalFormula.Realize v ↔
      ((v 0).IsOrdinal ∧ v 0 ≠ ∅) ∧ ∀ y ∈ v 0, ∃ z ∈ v 0, y ∈ z := by
    rw [set.isLimitOrdinalFormula, Formula.realize_inf, Formula.realize_inf,
      realize_isOrdinalFormula, Formula.realize_not, realize_emptyFormula, Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  have hlim (hord : (v 0).IsOrdinal) :
      (v 0 ≠ ∅ ∧ ∀ y ∈ v 0, ∃ z ∈ v 0, y ∈ z) ↔ Order.IsSuccLimit (rank (v 0)) := by
    simp_rw [hord.forall_mem_iff, hord.exists_mem_iff, Ordinal.toZFSet_mem_toZFSet_iff,
      Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo, Set.Nonempty,
      Set.mem_Ioo]
    refine and_congr ?_ (forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_comm)
    conv_lhs => rw [← hord.toZFSet_rank_eq, ← Ordinal.toZFSet_zero]
    exact Ordinal.toZFSet_injective.ne_iff
  rw [hr, and_assoc]
  exact ⟨fun ⟨hord, h⟩ ↦ ⟨rank (v 0), (hlim hord).1 h, hord.toZFSet_rank_eq.symm⟩,
    fun ⟨o, ho, hvo⟩ ↦ ⟨hvo ▸ isOrdinal_toZFSet o,
      (hlim (hvo ▸ isOrdinal_toZFSet o)).2 (by simpa [hvo] using ho)⟩⟩

/-- In the universe of sets, `isNatFormula` holds of `x` exactly when `x ∈ ZFSet.omega`. -/
@[simp]
theorem realize_isNatFormula (v : Fin 1 → ZFSet.{u}) :
    set.isNatFormula.Realize v ↔ v 0 ∈ omega := by
  have hr : set.isNatFormula.Realize v ↔
      ((v 0).IsOrdinal ∧ ¬∃ o : Ordinal.{u}, Order.IsSuccLimit o ∧ v 0 = o.toZFSet) ∧
        ∀ y ∈ v 0, ¬∃ o : Ordinal.{u}, Order.IsSuccLimit o ∧ y = o.toZFSet := by
    rw [set.isNatFormula, Formula.realize_inf, Formula.realize_inf,
      realize_isOrdinalFormula, Formula.realize_not, realize_isLimitOrdinalFormula, Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [hr]
  constructor
  · rintro ⟨⟨hord, hnotlim⟩, hall⟩
    have hlt : rank (v 0) < (ω : Ordinal.{u}) := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.1 hge) with heq | hgt
      · exact hnotlim ⟨ω, Ordinal.isSuccLimit_omega0, by rw [← hord.toZFSet_rank_eq, heq]⟩
      · have hmem : (ω : Ordinal.{u}).toZFSet ∈ v 0 := by
          rw [← hord.toZFSet_rank_eq]
          exact Ordinal.toZFSet_mem_toZFSet_iff.2 hgt
        exact hall _ hmem ⟨ω, Ordinal.isSuccLimit_omega0, rfl⟩
    rw [← Ordinal.toZFSet_omega0, ← hord.toZFSet_rank_eq]
    exact Ordinal.toZFSet_mem_toZFSet_iff.2 hlt
  · intro h
    obtain ⟨n, hn⟩ := mem_omega_iff.1 h
    rw [← hn]
    refine ⟨⟨isOrdinal_toZFSet _, fun ⟨o, ho, heq⟩ ↦
        Order.not_isSuccLimit_natCast n (Ordinal.toZFSet_injective heq ▸ ho)⟩, fun y hy ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 (ha.trans (Ordinal.natCast_lt_omega0 n))
    exact fun ⟨o, ho, heq⟩ ↦ Order.not_isSuccLimit_natCast m (Ordinal.toZFSet_injective heq ▸ ho)

/-- In the universe of sets, `omegaFormula` holds of `x` exactly when `x = ZFSet.omega`. -/
@[simp]
theorem realize_omegaFormula (v : Fin 1 → ZFSet.{u}) :
    set.omegaFormula.Realize v ↔ v 0 = omega := by
  have hr : set.omegaFormula.Realize v ↔
      (∃ o : Ordinal.{u}, Order.IsSuccLimit o ∧ v 0 = o.toZFSet) ∧ ∀ y ∈ v 0, y ∈ omega := by
    rw [set.omegaFormula, Formula.realize_inf, realize_isLimitOrdinalFormula, Formula.Realize]
    simp [relMap_mem, Fin.snoc]
  rw [hr]
  constructor
  · rintro ⟨⟨o, ho, hvo⟩, hall⟩
    rw [hvo] at hall ⊢
    have hle : o ≤ ω := by
      rw [← Ordinal.toZFSet_subset_toZFSet_iff, Ordinal.toZFSet_omega0]
      exact hall
    rw [le_antisymm hle (Ordinal.omega0_le_of_isSuccLimit ho), Ordinal.toZFSet_omega0]
  · intro h
    rw [h, ← Ordinal.toZFSet_omega0]
    exact ⟨⟨ω, Ordinal.isSuccLimit_omega0, rfl⟩, fun y hy ↦ hy⟩

/-- In the universe of sets, `isLeastOrdFormula ψ` holds of `xs` under parameters `v` exactly
when `xs 0` is a von Neumann ordinal satisfying `ψ` and no member of `xs 0` satisfies `ψ`. -/
@[simp]
theorem realize_isLeastOrdFormula (ψ : Language.set.BoundedFormula α 1)
    (v : α → ZFSet.{u}) (xs : Fin 1 → ZFSet.{u}) :
    (set.isLeastOrdFormula ψ).Realize v xs ↔
      (xs 0).IsOrdinal ∧ ψ.Realize v xs ∧ ∀ w ∈ xs 0, ¬ ψ.Realize v ![w] := by
  simp [set.realize_isLeastOrdFormula, relMap_mem]

/-- **Absoluteness of inclusion**: in a transitive set, two elements satisfy the formula `x ⊆ y`
exactly when the first is a subset of the second. -/
theorem IsTransitive.realize_subsetFormula (hM : M.IsTransitive) (v : α → M) (i j : α) :
    (set.subsetFormula i j).Realize v ↔ (v i : ZFSet.{u}) ⊆ v j := by
  rw [← (set.isDeltaZero_subsetFormula i j).formula_realize_val_comp hM,
    ZFSet.realize_subsetFormula, Function.comp_apply, Function.comp_apply]

/-- **Absoluteness of emptiness**: in a transitive set, an element satisfies `emptyFormula`
exactly when it is `∅`. -/
theorem IsTransitive.realize_emptyFormula (hM : M.IsTransitive) (v : Fin 1 → M) :
    set.emptyFormula.Realize v ↔ (v 0 : ZFSet.{u}) = ∅ := by
  rw [← set.isDeltaZero_emptyFormula.formula_realize_val_comp hM, ZFSet.realize_emptyFormula]
  rfl

/-- **Absoluteness of ordinal successor**: in a transitive set, `(x, y)` satisfies `succFormula`
exactly when `y = insert x x`. -/
theorem IsTransitive.realize_succFormula (hM : M.IsTransitive) (v : Fin 2 → M) :
    set.succFormula.Realize v ↔
      (v 1 : ZFSet.{u}) = insert (v 0 : ZFSet.{u}) (v 0 : ZFSet.{u}) := by
  rw [← set.isDeltaZero_succFormula.formula_realize_val_comp hM, ZFSet.realize_succFormula]
  rfl

/-- **Absoluteness of transitivity**: in a transitive set, an element satisfies the formula `x` is
transitive exactly when it is a transitive set. -/
theorem IsTransitive.realize_isTransitiveFormula (hM : M.IsTransitive) (v : Fin 1 → M) :
    set.isTransitiveFormula.Realize v ↔ (v 0 : ZFSet.{u}).IsTransitive := by
  rw [← set.isDeltaZero_isTransitiveFormula.formula_realize_val_comp hM,
    ZFSet.realize_isTransitiveFormula, Function.comp_apply]

/-- **Absoluteness of ordinals**: in a transitive set, an element satisfies the formula `x` is an
ordinal exactly when it is a von Neumann ordinal. -/
theorem IsTransitive.realize_isOrdinalFormula (hM : M.IsTransitive) (v : Fin 1 → M) :
    set.isOrdinalFormula.Realize v ↔ (v 0 : ZFSet.{u}).IsOrdinal := by
  rw [← set.isDeltaZero_isOrdinalFormula.formula_realize_val_comp hM,
    ZFSet.realize_isOrdinalFormula, Function.comp_apply]

/-- **Absoluteness of successor ordinals**: in a transitive set, `isSuccOrdinalFormula` holds of
`x` exactly when `x` is the von Neumann ordinal of a successor ordinal. -/
theorem IsTransitive.realize_isSuccOrdinalFormula (hM : M.IsTransitive) (v : Fin 1 → M) :
    set.isSuccOrdinalFormula.Realize v ↔
      ∃ o : Ordinal.{u}, (v 0 : ZFSet.{u}) = (o + 1).toZFSet := by
  rw [← set.isDeltaZero_isSuccOrdinalFormula.formula_realize_val_comp hM,
    ZFSet.realize_isSuccOrdinalFormula]
  rfl

/-- **Absoluteness of limit ordinals**: in a transitive set, `isLimitOrdinalFormula` holds of `x`
exactly when `x` is the von Neumann ordinal of a limit ordinal. -/
theorem IsTransitive.realize_isLimitOrdinalFormula (hM : M.IsTransitive) (v : Fin 1 → M) :
    set.isLimitOrdinalFormula.Realize v ↔
      ∃ o : Ordinal.{u}, Order.IsSuccLimit o ∧ (v 0 : ZFSet.{u}) = o.toZFSet := by
  rw [← set.isDeltaZero_isLimitOrdinalFormula.formula_realize_val_comp hM,
    ZFSet.realize_isLimitOrdinalFormula]
  rfl

/-- **Absoluteness of natural numbers**: in a transitive set, `isNatFormula` holds of `x` exactly
when `x ∈ ZFSet.omega`. -/
theorem IsTransitive.realize_isNatFormula (hM : M.IsTransitive) (v : Fin 1 → M) :
    set.isNatFormula.Realize v ↔ (v 0 : ZFSet.{u}) ∈ omega := by
  rw [← set.isDeltaZero_isNatFormula.formula_realize_val_comp hM, ZFSet.realize_isNatFormula]
  rfl

/-- **Absoluteness of `ω`**: in a transitive set, `omegaFormula` holds of `x` exactly when
`x = ZFSet.omega`. -/
theorem IsTransitive.realize_omegaFormula (hM : M.IsTransitive) (v : Fin 1 → M) :
    set.omegaFormula.Realize v ↔ (v 0 : ZFSet.{u}) = omega := by
  rw [← set.isDeltaZero_omegaFormula.formula_realize_val_comp hM, ZFSet.realize_omegaFormula]
  rfl

/-- In a transitive set `M`, `isLeastOrdFormula ψ` holds of `xs` under parameters `v` exactly
when `xs 0` is a von Neumann ordinal satisfying `ψ` and no member of `xs 0` in `M` satisfies
`ψ`. -/
theorem IsTransitive.realize_isLeastOrdFormula (hM : M.IsTransitive)
    (ψ : Language.set.BoundedFormula α 1) (v : α → M) (xs : Fin 1 → M) :
    (set.isLeastOrdFormula ψ).Realize v xs ↔
      (xs 0 : ZFSet.{u}).IsOrdinal ∧ ψ.Realize v xs ∧
        ∀ w : M, (w : ZFSet.{u}) ∈ (xs 0 : ZFSet.{u}) → ¬ ψ.Realize v ![w] := by
  simp [set.realize_isLeastOrdFormula, hM.realize_isOrdinalFormula]

end ZFSet

namespace ZFClass

open FirstOrder Language

variable {C : ZFClass.{u}} {α : Type*}

/-- **Absoluteness of inclusion**: in a transitive class, two elements satisfy the formula `x ⊆ y`
exactly when the first is a subset of the second. -/
theorem IsTransitive.realize_subsetFormula (hC : C.IsTransitive) (v : α → C) (i j : α) :
    (set.subsetFormula i j).Realize v ↔ (v i : ZFSet.{u}) ⊆ (v j : ZFSet.{u}) := by
  rw [← hC.formula_realize_val_comp (set.isDeltaZero_subsetFormula i j),
    ZFSet.realize_subsetFormula, Function.comp_apply, Function.comp_apply]

/-- Absoluteness of `x = ∅` for transitive classes. -/
theorem IsTransitive.realize_emptyFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.emptyFormula.Realize v ↔ (v 0 : ZFSet.{u}) = ∅ := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_emptyFormula, ZFSet.realize_emptyFormula]
  rfl

/-- Absoluteness of `y = x ∪ {x}` for transitive classes. -/
theorem IsTransitive.realize_succFormula (hC : C.IsTransitive) (v : Fin 2 → C) :
    set.succFormula.Realize v ↔
      (v 1 : ZFSet.{u}) = insert (v 0 : ZFSet.{u}) (v 0 : ZFSet.{u}) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_succFormula, ZFSet.realize_succFormula]
  rfl

/-- **Absoluteness of transitivity**: in a transitive class, an element satisfies the formula `x` is
transitive exactly when it is a transitive set. -/
theorem IsTransitive.realize_isTransitiveFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isTransitiveFormula.Realize v ↔ (v 0 : ZFSet.{u}).IsTransitive := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isTransitiveFormula,
    ZFSet.realize_isTransitiveFormula, Function.comp_apply]

/-- **Absoluteness of ordinals**: in a transitive class, an element satisfies the formula `x` is an
ordinal exactly when it is a von Neumann ordinal. -/
theorem IsTransitive.realize_isOrdinalFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isOrdinalFormula.Realize v ↔ (v 0 : ZFSet.{u}).IsOrdinal := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isOrdinalFormula,
    ZFSet.realize_isOrdinalFormula, Function.comp_apply]

/-- Absoluteness of being a successor ordinal for transitive classes. -/
theorem IsTransitive.realize_isSuccOrdinalFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isSuccOrdinalFormula.Realize v ↔
      ∃ o : Ordinal.{u}, (v 0 : ZFSet.{u}) = (o + 1).toZFSet := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isSuccOrdinalFormula,
    ZFSet.realize_isSuccOrdinalFormula]
  rfl

/-- Absoluteness of being a limit ordinal for transitive classes. -/
theorem IsTransitive.realize_isLimitOrdinalFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isLimitOrdinalFormula.Realize v ↔
      ∃ o : Ordinal.{u}, Order.IsSuccLimit o ∧ (v 0 : ZFSet.{u}) = o.toZFSet := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isLimitOrdinalFormula,
    ZFSet.realize_isLimitOrdinalFormula]
  rfl

/-- Absoluteness of being a natural number (`x ∈ ω`) for transitive classes. -/
theorem IsTransitive.realize_isNatFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.isNatFormula.Realize v ↔ (v 0 : ZFSet.{u}) ∈ ZFSet.omega := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isNatFormula, ZFSet.realize_isNatFormula]
  rfl

/-- Absoluteness of `x = ω` for transitive classes. -/
theorem IsTransitive.realize_omegaFormula (hC : C.IsTransitive) (v : Fin 1 → C) :
    set.omegaFormula.Realize v ↔ (v 0 : ZFSet.{u}) = ZFSet.omega := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_omegaFormula, ZFSet.realize_omegaFormula]
  rfl

/-- In a transitive class `C`, `isLeastOrdFormula ψ` holds of `xs` under parameters `v` exactly
when `xs 0` is a von Neumann ordinal satisfying `ψ` and no member of `xs 0` in `C` satisfies
`ψ`. -/
theorem IsTransitive.realize_isLeastOrdFormula (hC : C.IsTransitive)
    (ψ : Language.set.BoundedFormula α 1) (v : α → C) (xs : Fin 1 → C) :
    (set.isLeastOrdFormula ψ).Realize v xs ↔
      (xs 0 : ZFSet.{u}).IsOrdinal ∧ ψ.Realize v xs ∧
        ∀ w : C, (w : ZFSet.{u}) ∈ (xs 0 : ZFSet.{u}) → ¬ ψ.Realize v ![w] := by
  simp [set.realize_isLeastOrdFormula, hC.realize_isOrdinalFormula]

/-- A map between transitive classes that preserves and reflects `isOrdinalFormula` preserves
and reflects being a von Neumann ordinal. -/
theorem IsTransitive.isOrdinal_apply_iff (hC : C.IsTransitive) {D : ZFClass.{u}}
    (hD : D.IsTransitive) {g : C → D}
    (hg : ∀ x : C, set.isOrdinalFormula.Realize (g ∘ ![x]) ↔ set.isOrdinalFormula.Realize ![x])
    (x : C) : (g x : ZFSet.{u}).IsOrdinal ↔ (x : ZFSet.{u}).IsOrdinal := by
  have hcomp : g ∘ ![x] = ![g x] := (FinVec.map_eq g ![x]).symm
  have h : set.isOrdinalFormula.Realize ![g x] ↔ set.isOrdinalFormula.Realize ![x] :=
    hcomp ▸ hg x
  simpa only [Matrix.cons_val_zero] using
    (hD.realize_isOrdinalFormula ![g x]).symm.trans (h.trans (hC.realize_isOrdinalFormula ![x]))

end ZFClass
