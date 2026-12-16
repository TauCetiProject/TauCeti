/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod

/-!
# Separating permutation products with rows from a set

If every square matrix with rows in a set has two equal products in its Leibniz expansion,
the set is covered by boundedly many fibers of coordinate ratios. This gives a way to pass
from relations on tuples of points to a cover by relations on individual points.
-/

public section

open Finset

namespace Set

variable {ι G : Type*} [Fintype ι] [CommGroup G]

private theorem exists_update_forall_perm_prod_div_ne_one [DecidableEq ι] {S : Set (ι → G)}
    (hS : ∀ C : Finset (ι × ι × G), #C ≤ (Fintype.card ι).factorial ^ 2 →
      (∀ c ∈ C, c.1 ≠ c.2.1) →
      ∃ x ∈ S, ∀ c ∈ C, x c.1 / x c.2.1 ≠ c.2.2)
    (k : ι) (x : ι → ι → G) :
    ∃ y ∈ S, ∀ σ τ : Equiv.Perm ι, σ k ≠ τ k →
      (∏ i, Function.update x k y i (σ i) / Function.update x k y i (τ i)) ≠ 1 := by
  classical
  let pairs : Finset (Equiv.Perm ι × Equiv.Perm ι) :=
    Finset.univ.filter fun p ↦ p.1 k ≠ p.2 k
  let constraint (p : Equiv.Perm ι × Equiv.Perm ι) : ι × ι × G :=
    (p.1 k, p.2 k, (∏ i ∈ Finset.univ.erase k, x i (p.1 i) / x i (p.2 i))⁻¹)
  have hcard : #(pairs.image constraint) ≤ (Fintype.card ι).factorial ^ 2 :=
    card_image_le.trans <| (card_filter_le _ _).trans <| by
      simp [Fintype.card_perm, pow_two]
  obtain ⟨y, hy, hyavoid⟩ := hS (pairs.image constraint) hcard (by
    rintro _ hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    exact (mem_filter.mp hp).2)
  refine ⟨y, hy, fun σ τ hστ ↦ ?_⟩
  have ha := hyavoid (constraint (σ, τ)) (Finset.mem_image_of_mem _ (by
    simp [pairs, hστ]))
  rw [← mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
  have hprod : (∏ i ∈ Finset.univ.erase k,
      Function.update x k y i (σ i) / Function.update x k y i (τ i)) =
      ∏ i ∈ Finset.univ.erase k, x i (σ i) / x i (τ i) :=
    prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [hprod]
  exact fun h ↦ ha (mul_eq_one_iff_eq_inv.mp h)

/-- Suppose that every square array of rows from `S` has a collision between the products
associated to distinct column permutations. Then `S` is covered by at most `(n!)²` fibers
of ratios between distinct coordinates, where `n` is the number of coordinates. -/
theorem exists_finset_div_eq_cover_of_not_injective_perm_prod (S : Set (ι → G))
    (h : ∀ x : ι → ι → G, (∀ i, x i ∈ S) →
      ¬ Function.Injective (fun σ : Equiv.Perm ι ↦ ∏ i, x i (σ i))) :
    ∃ C : Finset (ι × ι × G), #C ≤ (Fintype.card ι).factorial ^ 2 ∧
      (∀ c ∈ C, c.1 ≠ c.2.1) ∧ ∀ x ∈ S, ∃ c ∈ C, x c.1 / x c.2.1 = c.2.2 := by
  classical
  by_contra hcover
  have hAvoid (C : Finset (ι × ι × G)) (hC : #C ≤ (Fintype.card ι).factorial ^ 2)
      (hij : ∀ c ∈ C, c.1 ≠ c.2.1) : ∃ x ∈ S, ∀ c ∈ C, x c.1 / x c.2.1 ≠ c.2.2 := by
    by_contra! hAll
    exact hcover ⟨C, hC, hij, hAll⟩
  -- After selecting the rows in `T`, products are distinct whenever the permutations
  -- differ only in those rows. Changing one more row preserves those inequalities.
  have hrows (T : Finset ι) :
      ∃ x : ι → ι → G, (∀ i, x i ∈ S) ∧
        ∀ σ τ : Equiv.Perm ι, σ ≠ τ → (∀ i ∉ T, σ i = τ i) →
          (∏ i, x i (σ i) / x i (τ i)) ≠ 1 := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨y, hy, _⟩ := hAvoid ∅ (by simp) (by simp)
      exact ⟨fun _ ↦ y, fun _ ↦ hy, fun σ τ hστ hagree ↦
        (hστ (Equiv.ext fun i ↦ hagree i (Finset.notMem_empty i))).elim⟩
    | @insert j T _ ih =>
      obtain ⟨x, hx, hdiff⟩ := ih
      obtain ⟨y, hy, hyprod⟩ := exists_update_forall_perm_prod_div_ne_one hAvoid j x
      refine ⟨Function.update x j y,
        (Function.forall_update_iff x (fun _ row ↦ row ∈ S)).2 ⟨hy, fun i _ ↦ hx i⟩,
        fun σ τ hστ hagree ↦ ?_⟩
      by_cases hlast : σ j = τ j
      · have hold : ∀ i ∉ T, σ i = τ i := by
          intro i hi
          by_cases hij : i = j
          · simpa [hij] using hlast
          · exact hagree i (by simp [hij, hi])
        convert hdiff σ τ hστ hold using 1
        refine prod_congr rfl fun i _ ↦ ?_
        by_cases hi : i = j
        · simp [hi, hlast]
        · rw [Function.update_of_ne hi]
      · exact hyprod σ τ hlast
  obtain ⟨x, hx, hdiff⟩ := hrows Finset.univ
  refine h x hx fun σ τ heq ↦ by
    by_contra hστ
    apply hdiff σ τ hστ (fun i hi ↦ (hi (Finset.mem_univ i)).elim)
    rw [prod_div_distrib]
    exact div_eq_one.mpr heq

end Set
