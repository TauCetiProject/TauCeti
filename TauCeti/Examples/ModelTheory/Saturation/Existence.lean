/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.SetTheory.Cardinal.Aleph
public import TauCeti.ModelTheory.Saturation.Basic
import Mathlib.ModelTheory.Order
import Mathlib.Order.Filter.Ultrafilter.Cardinality
import TauCeti.ModelTheory.Saturation.Existence
import TauCeti.ModelTheory.Saturation.FiniteTypes

/-!
# Examples of saturated elementary extensions

This file checks the existence theorems for saturated elementary extensions on `(ℕ, ≤)` and shows
that the language-cardinality hypothesis `L.card ≤ κ` in the cardinality-bounded existence
theorems (Marker, *Model Theory: An Introduction*, Theorem 4.3.12; Tent–Ziegler, *A Course in
Model Theory*, Lemma 6.1.2) cannot be dropped.

In the language having a unary predicate symbol for every subset of `ℕ`, interpreted on `ℕ` as
membership in that subset, every ultrafilter on `ℕ` defines a finitely satisfiable type over `∅`,
and distinct ultrafilters yield pairwise incompatible types. Any `ℵ₁`-saturated elementary
extension of `ℕ` realizes all of them, so its cardinality is at least `2 ^ (2 ^ ℵ₀)`, strictly
larger than `#ℕ ^ ℵ₀ = 2 ^ ℵ₀`.
-/

public section

open FirstOrder FirstOrder.Language
open scoped Cardinal

namespace TauCeti.Examples

/-- Relation symbols for the language with a unary predicate for every subset of `ℕ`. -/
inductive PowersetNatRel : ℕ → Type
  | mem (s : Set ℕ) : PowersetNatRel 1

/-- The language with no function symbols and one unary predicate symbol for every subset of `ℕ`. -/
abbrev powersetNatLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := PowersetNatRel

/-- The standard structure on `ℕ` in `powersetNatLang`, interpreting each subset predicate by
membership. -/
@[instance_reducible]
def powersetNatStructure : powersetNatLang.Structure ℕ where
  funMap f := f.elim
  RelMap r x :=
    match r with
    | .mem s => x 0 ∈ s

attribute [local instance] powersetNatStructure

/-- In `powersetNatStructure`, the unary predicate for `s ⊆ ℕ` holds iff its argument lies in
`s`. -/
@[simp]
theorem powersetNatStructure_relMap (s : Set ℕ) (x : Fin 1 → ℕ) :
    powersetNatStructure.RelMap (.mem s) x ↔ x 0 ∈ s :=
  Iff.rfl

/-- The unary predicate formula corresponding to a subset `s ⊆ ℕ`. -/
private def memPred (s : Set ℕ) : powersetNatLang.Formula (Empty ⊕ Unit) :=
  BoundedFormula.rel (.mem s) fun _ => Term.var (Sum.inl (Sum.inr ()))

/-- In any elementary extension of `(ℕ, 𝒫(ℕ))`, no element satisfies both `s` and `sᶜ`. -/
private theorem not_realize_memPred_and_compl {N : Type} [powersetNatLang.Structure N]
    (e : ℕ ↪ₑ[powersetNatLang] N) (s : Set ℕ) (z : N)
    (hs : (memPred s).Realize (Sum.elim Empty.elim fun _ => z))
    (hsc : (memPred sᶜ).Realize (Sum.elim Empty.elim fun _ => z)) : False := by
  let ψ : powersetNatLang.Formula Empty := ((memPred s).imp (memPred sᶜ).not).iAlls Unit
  have hnat : ψ.Realize (M := ℕ) Empty.elim := by
    rw [Formula.realize_iAlls]
    intro x
    simp only [memPred, Formula.Realize, BoundedFormula.Realize, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, powersetNatStructure_relMap]
    exact fun hn hnc => hnc hn
  have hN : ψ.Realize (e ∘ Empty.elim) := (e.map_formula ψ Empty.elim).2 hnat
  rw [Formula.realize_iAlls] at hN
  have hz := hN fun _ => z
  rw [Formula.realize_imp, Formula.realize_not] at hz
  have harg : (Sum.elim (⇑e ∘ Empty.elim) fun _ : Unit => z) =
      Sum.elim Empty.elim fun _ : Unit => z := by
    funext x; rcases x with x | _
    · exact x.elim
    · rfl
  rw [harg] at hz
  exact hz hs hsc

/-- An `ℵ₁`-saturated elementary extension of `ℕ` in the language with a unary predicate for every
subset of `ℕ` has cardinality at least `2 ^ (2 ^ ℵ₀)`, strictly larger than `#ℕ ^ ℵ₀`. -/
theorem two_power_two_power_aleph0_le_mk_of_isSaturated (N : Type) [powersetNatLang.Structure N]
    (e : ℕ ↪ₑ[powersetNatLang] N)
    (hN : powersetNatLang.IsSaturated (Cardinal.aleph.{0} 1) N) :
    2 ^ (2 ^ ℵ₀ : Cardinal.{0}) ≤ #N ∧ #ℕ ^ ℵ₀ < #N := by
  classical
  have hreal (U : Ultrafilter ℕ) :
      ∃ y : N, ∀ s ∈ U, (memPred s).Realize (Sum.elim Empty.elim fun _ => y) := by
    obtain ⟨y, hy⟩ := hN.exists_realize Empty.elim (by
      simp only [Cardinal.mk_empty]
      exact Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_aleph 1))
      (memPred '' (U : Filter ℕ).sets) fun t ht => by
        obtain ⟨u, hu, rfl⟩ := Finset.subset_set_image_iff.1 ht
        have hmem : (⋂ s ∈ u, s) ∈ (U : Filter ℕ) :=
          (Filter.biInter_finset_mem u).2 fun s hs => hu hs
        obtain ⟨n, hn⟩ := U.nonempty_of_mem hmem
        refine ⟨e n, fun φ hφ => ?_⟩
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hφ
        have h := (e.map_formula (memPred s) (Sum.elim Empty.elim fun _ => n)).2 (by
          simp only [memPred, Formula.Realize, BoundedFormula.Realize, Term.realize_var,
            Sum.elim_inl, Sum.elim_inr, powersetNatStructure_relMap]
          exact Set.mem_iInter₂.1 hn s hs)
        have harg : (⇑e ∘ Sum.elim Empty.elim fun _ : Unit => n) =
            Sum.elim Empty.elim fun _ : Unit => e n := by
          funext x; rcases x with x | _
          · exact x.elim
          · rfl
        rwa [harg] at h
    exact ⟨y, fun s hs => hy _ ⟨s, hs, rfl⟩⟩
  choose y hy using hreal
  have hy_inj : Function.Injective y := fun U V hUV => by
    refine Ultrafilter.eq_of_le (Filter.le_def.2 fun s hsV => by_contra fun hsU => ?_)
    exact not_realize_memPred_and_compl e s (y V) (hy V s hsV)
      (hUV ▸ hy U sᶜ (U.compl_mem_iff_notMem.2 hsU))
  have hUcard : (2 : Cardinal.{0}) ^ (2 ^ ℵ₀ : Cardinal.{0}) = #(Ultrafilter ℕ) := by
    simpa only [Cardinal.mk_nat] using (Cardinal.mk_ultrafilter_of_infinite (α := ℕ)).symm
  have hbound : 2 ^ (2 ^ ℵ₀ : Cardinal.{0}) ≤ #N :=
    hUcard.trans_le (Cardinal.mk_le_of_injective hy_inj)
  refine ⟨hbound, ?_⟩
  rw [Cardinal.mk_nat, Cardinal.power_self_eq le_rfl]
  exact (Cardinal.cantor (2 ^ ℵ₀ : Cardinal.{0})).trans_le hbound

-- Sanity instantiations of the existence theorems on `(ℕ, ≤)`.
example (κ : Cardinal.{0}) :
    letI := orderStructure ℕ
    ∃ (N : Type) (_ : Language.order.Structure N),
      Language.order.IsSaturated κ N ∧ Nonempty (ℕ ↪ₑ[Language.order] N) :=
  letI := orderStructure ℕ
  exists_elementaryEmbedding_isSaturated ℕ κ

example :
    letI := orderStructure ℕ
    ∃ (N : Type) (_ : Language.order.Structure N),
      Language.order.IsSaturated (Order.succ (ℵ₀ : Cardinal.{0})) N ∧
        Nonempty (ℕ ↪ₑ[Language.order] N) ∧ #N ≤ #ℕ ^ ℵ₀ := by
  let := orderStructure ℕ
  refine exists_elementaryEmbedding_isSaturated_succ_card_le ℕ ℵ₀ le_rfl ?_
  simpa only [Language.card, Cardinal.lift_id] using
    Cardinal.mk_le_aleph0 (α := Language.order.Symbols)

example :
    letI := orderStructure ℕ
    ∃ (N : Type) (_ : Language.order.Structure N),
      Language.order.IsSaturated (Order.succ (ℵ₀ : Cardinal.{0})) N ∧
        Nonempty (ℕ ↪ₑ[Language.order] N) ∧ #N ≤ 2 ^ ℵ₀ := by
  let := orderStructure ℕ
  refine exists_elementaryEmbedding_isSaturated_succ_card_le_two_power ℕ ℵ₀ le_rfl ?_ ?_
  · simpa only [Language.card, Cardinal.lift_id] using
      Cardinal.mk_le_aleph0 (α := Language.order.Symbols)
  · rw [Cardinal.mk_nat]
    exact (Cardinal.cantor ℵ₀).le

end TauCeti.Examples
