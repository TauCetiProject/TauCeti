/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Quotient.SpanSingleton

/-!
# Cyclic control of finitely generated torsion modules

Over a possibly noncommutative ring, choose one regular scalar killing each generator.
The corresponding principal left ideal quotients surject onto the successive factors
of the filtration by partial spans. The same scalars bound the dimension of maps into
any finite-dimensional target, by evaluation on the generators.

* `Module.IsTorsion.exists_cyclic_filtration` gives a strict filtration of minimal
  generator length, together with the generators and their annihilators.
* `Module.finrank_linearMap_le_sum_finrank_quotSpanSingleton` applies to any generating
  family with specified relations, even when the scalars are zero divisors.

This is the cyclic reduction in Weibo Fu, *Sharp bounds for multiplicities of
Bianchi modular forms*, arXiv:2201.11190v2, §6, p. 23.
-/

public section

open Submodule LinearMap
open scoped nonZeroDivisors

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- If the class of `x` generates `Q / (Q ⊓ P)` and `δ • x ∈ P`, there is a
surjection from the principal cyclic quotient by `δ` sending one to the class of `x`. -/
theorem Submodule.exists_surjective_quotSpanSingleton_subquotient
    {P Q : Submodule A M} (x : Q) (δ : A) (hQ : Q ≤ A ∙ (x : M) ⊔ P) (hδ : δ • (x : M) ∈ P) :
    ∃ f : (A ⧸ span A {δ}) →ₗ[A] Q.Subquotient P, Function.Surjective f ∧
      f (Quotient.mk 1) = Quotient.mk x := by
  let g := toSpanSingleton A (Q.Subquotient P) (Quotient.mk x)
  have hg : span A {δ} ≤ ker g := by
    simp only [span_singleton_le_iff_mem, mem_ker, g, toSpanSingleton_apply, ← Quotient.mk_smul]
    exact (Subquotient.mk_eq_zero_iff _).mpr hδ
  refine ⟨liftQ _ g hg, fun z ↦ ?_, by simp [g]⟩
  obtain ⟨v, rfl⟩ := Quotient.mk_surjective _ z
  obtain ⟨u, hu, w, hw, huv⟩ := mem_sup.mp (hQ v.property)
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hu
  refine ⟨Quotient.mk a, ?_⟩
  rw [liftQ_apply]
  unfold g
  rw [toSpanSingleton_apply, ← Quotient.mk_smul, eq_comm,
    Subquotient.mk_eq_mk_iff, ← huv]
  simpa only [Submodule.coe_smul, add_sub_cancel_left] using hw

namespace Module

/-- A finitely generated torsion module admits a strict filtration by adjoining one
generator at a time. Each regular scalar `δ i` kills the generator already in `M`,
so the same relations can be used to bound maps out of `M`. -/
theorem IsTorsion.exists_cyclic_filtration [Module.Finite A M] (h : IsTorsion A M) :
    ∃ (n : ℕ) (x : Fin n → M) (δ : Fin n → A⁰) (F : Fin (n + 1) → Submodule A M),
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
    have hm := hle (he (mem_sup_left (mem_span_singleton_self (x i))))
    have heq := span_insert_eq_span hm
    rw [← Finset.coe_insert, Finset.insert_erase hi, hs] at heq
    have hle' := spanFinrank_span_le_ncard_of_finite (R := A) (s.erase (x i)).finite_toSet
    rw [← heq, Set.ncard_coe_finset, ← hc] at hle'
    exact (Finset.card_erase_lt_of_mem hi).not_ge hle'
  · have ht : t (Fin.last s.card) = Set.range x := by
      simp [t]
    simp only [F, ht, hx, hs]
  · intro i
    have hi : x i ∈ F i.succ := by rw [step]; exact mem_sup_left (mem_span_singleton_self _)
    obtain ⟨f, hf, _⟩ := exists_surjective_quotSpanSingleton_subquotient
      (Q := F i.succ) ⟨x i, hi⟩ (δ i : A) (step i).le (by simpa only [hδ] using
        (zero_mem (F i.castSucc)))
    exact ⟨step i, f, hf⟩

/-- Evaluation on generators embeds the Hom space into the product of the kernels
of their annihilators. Each kernel has the dimension of the corresponding cyclic Hom. -/
theorem finrank_linearMap_le_sum_finrank_quotSpanSingleton
    (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module A V] [Module K V]
    [SMulCommClass A K V] [Module.Finite K V] {ι : Type*} [Fintype ι] {x : ι → M}
    (hx : span A (Set.range x) = ⊤) (δ : ι → A) (hδ : ∀ i, δ i • x i = 0) :
    finrank K (M →ₗ[A] V) ≤ ∑ i, finrank K ((A ⧸ span A {δ i}) →ₗ[A] V) := by
  let P (i) := ker (DistribSMul.toLinearMap K V (δ i))
  let ev : (M →ₗ[A] V) →ₗ[K] ∀ i, P i := LinearMap.pi fun i ↦
    (applyₗ' K (x i)).codRestrict (P i) fun f ↦ by
      simp [P, ← map_smul, hδ]
  have hinj : Function.Injective ev := fun f g hfg ↦
    LinearMap.ext_on_range hx fun i ↦ congrArg Subtype.val (congrFun hfg i)
  simp_rw [(quotSpanSingletonLinearMapEquivKer K V _).finrank_eq]
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (finrank_pi_fintype K)

end Module
