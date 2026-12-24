/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.LinearAlgebra.Quotient.Subquotient

/-!
# Cyclic control of finitely generated `S`-torsion modules

Over a possibly noncommutative ring, suppose each element of the module is killed
by some scalar in a fixed submonoid `S`.
The corresponding principal left ideal quotients surject onto the successive factors
of the filtration by partial spans.

`Module.IsTorsion'.exists_cyclic_filtration` gives a strict filtration of minimal
generator length, together with the generators and a scalar in `S` killing each one.

This is the cyclic reduction in Weibo Fu, *Sharp bounds for multiplicities of
Bianchi modular forms*, arXiv:2201.11190v2, §6, p. 23.
-/

public section

open Submodule

private lemma notMem_span_erase_of_card_le_spanFinrank
    {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M] [DecidableEq M]
    {s : Finset M} (hc : s.card ≤ (span A (s : Set M)).spanFinrank) {a : M} (ha : a ∈ s) :
    a ∉ span A (s.erase a : Set M) := by
  intro hm
  have heq := span_insert_eq_span hm
  rw [← Finset.coe_insert, Finset.insert_erase ha] at heq
  have hle := spanFinrank_span_le_ncard_of_finite (R := A) (s.erase a).finite_toSet
  rw [← heq, Set.ncard_coe_finset] at hle
  exact (Finset.card_erase_lt_of_mem ha).not_ge (hc.trans hle)

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

namespace Module

/-- A finitely generated `S`-torsion module admits a strict filtration by adjoining one
generator at a time. Each chosen scalar `δ i` kills the generator already in `M`,
so the same relations can be used to bound maps out of `M`. -/
theorem IsTorsion'.exists_cyclic_filtration {S : Submonoid A} [Module.Finite A M]
    (h : IsTorsion' M S) :
    ∃ (n : ℕ) (x : Fin n → M) (δ : Fin n → S) (F : Fin (n + 1) → Submodule A M),
      n = (⊤ : Submodule A M).spanFinrank ∧ span A (Set.range x) = ⊤ ∧
      (∀ i, (δ i : A) • x i = 0) ∧ StrictMono F ∧ F 0 = ⊥ ∧ F (Fin.last n) = ⊤ ∧
      ∀ i : Fin n, F i.succ = A ∙ x i ⊔ F i.castSucc ∧
        ∃ f : (A ⧸ span A {(δ i : A)}) →ₗ[A] (F i.succ).Subquotient (F i.castSucc),
          Function.Surjective f := by
  classical
  obtain ⟨s, hc, hs⟩ := (Finite.fg_top (R := A) (M := M)).exists_span_finset_card_eq_spanFinrank
  let e := s.equivFin.symm
  let x : Fin s.card → M := fun i ↦ e i
  have hx : Set.range x = ↑s :=
    (e.surjective.range_comp Subtype.val).trans Subtype.range_coe
  choose δ hδ using fun i ↦ h (x := x i)
  simp only [Submonoid.smul_def] at hδ
  let t (j : Fin (s.card + 1)) := x '' {i | i.val < j.val}
  let F (j) := span A (t j)
  have step (i : Fin s.card) : F i.succ = A ∙ x i ⊔ F i.castSucc := by
    have ht : t i.succ = insert (x i) (t i.castSucc) := by
      unfold t
      rw [← Set.image_insert_eq]
      congr 1
      ext j
      simp [le_iff_eq_or_lt, Fin.ext_iff]
    exact (congrArg (span A) ht).trans (span_insert _ _)
  refine ⟨s.card, x, δ, F, hc, hx ▸ hs, hδ, Fin.strictMono_iff_lt_succ.mpr ?_,
    by simp [F, t], ?_, ?_⟩
  -- A redundant step would give a smaller generating set by deleting its generator.
  · intro i
    rw [step]
    refine lt_of_le_not_ge le_sup_right fun he ↦ ?_
    have hi : x i ∈ s := (e i).property
    have hle : F i.castSucc ≤ span A (s.erase (x i) : Set M) := by
      apply span_mono
      rintro _ ⟨j, hj, rfl⟩
      exact Finset.mem_erase.mpr ⟨fun hji ↦ (ne_of_lt hj) (congrArg Fin.val
        (e.injective (Subtype.ext hji))), (e j).property⟩
    apply notMem_span_erase_of_card_le_spanFinrank (A := A) (by rw [hs, hc]) hi
    exact hle (he (mem_sup_left (mem_span_singleton_self (x i))))
  · have ht : t (Fin.last s.card) = Set.range x := by
      simp [t]
    simp only [F, ht, hx, hs]
  · intro i
    have hi : x i ∈ F i.succ := by rw [step]; exact mem_sup_left (mem_span_singleton_self _)
    obtain ⟨f, hf, _⟩ := (F i.succ).exists_surjective_quotSpanSingleton_subquotient
      ⟨x i, hi⟩ (δ i : A) (step i).le (by simpa only [hδ] using
        (zero_mem (F i.castSucc)))
    exact ⟨step i, f, hf⟩

end Module
