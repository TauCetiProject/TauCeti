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

variable {n : ℕ} {G : Type*} [CommGroup G]

private theorem exists_update_forall_perm_prod_div_ne_one {S : Set (Fin n → G)}
    (hS : ∀ C : Finset (Fin n × Fin n × G), #C ≤ n.factorial ^ 2 →
      (∀ c ∈ C, c.1 ≠ c.2.1) →
      ∃ x ∈ S, ∀ c ∈ C, x c.1 / x c.2.1 ≠ c.2.2)
    (k : Fin n) (x : Fin n → Fin n → G) :
    ∃ y ∈ S, ∀ σ τ : Equiv.Perm (Fin n), σ k ≠ τ k →
      (∏ i, Function.update x k y i (σ i) / Function.update x k y i (τ i)) ≠ 1 := by
  classical
  let pairs : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun p ↦ p.1 k ≠ p.2 k
  let constraint (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : Fin n × Fin n × G :=
    (p.1 k, p.2 k, (∏ i ∈ Finset.univ.erase k, x i (p.1 i) / x i (p.2 i))⁻¹)
  have hcard : #(pairs.image constraint) ≤ n.factorial ^ 2 :=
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
of ratios between distinct coordinates. -/
theorem exists_finset_div_eq_cover_of_not_injective_perm_prod (S : Set (Fin n → G))
    (h : ∀ x : Fin n → Fin n → G, (∀ i, x i ∈ S) →
      ¬ Function.Injective (fun σ : Equiv.Perm (Fin n) ↦ ∏ i, x i (σ i))) :
    ∃ C : Finset (Fin n × Fin n × G), #C ≤ n.factorial ^ 2 ∧
      (∀ c ∈ C, c.1 ≠ c.2.1) ∧ ∀ x ∈ S, ∃ c ∈ C, x c.1 / x c.2.1 = c.2.2 := by
  classical
  by_contra hcover
  have hAvoid (C : Finset (Fin n × Fin n × G)) (hC : #C ≤ n.factorial ^ 2)
      (hij : ∀ c ∈ C, c.1 ≠ c.2.1) : ∃ x ∈ S, ∀ c ∈ C, x c.1 / x c.2.1 ≠ c.2.2 := by
    by_contra! hAll
    exact hcover ⟨C, hC, hij, hAll⟩
  -- After selecting the first `k` rows, products are distinct whenever the permutations
  -- differ only in those rows. Changing the next row preserves those inequalities.
  have hrows (k : ℕ) (hk : k ≤ n) :
      ∃ x : Fin n → Fin n → G, (∀ i, x i ∈ S) ∧
        ∀ σ τ : Equiv.Perm (Fin n), σ ≠ τ → (∀ i : Fin n, k ≤ i.val → σ i = τ i) →
          (∏ i, x i (σ i) / x i (τ i)) ≠ 1 := by
    induction k with
    | zero =>
      obtain ⟨y, hy, _⟩ := hAvoid ∅ (by simp) (by simp)
      exact ⟨fun _ ↦ y, fun _ ↦ hy, fun σ τ hστ hagree ↦
        (hστ (Equiv.ext fun i ↦ hagree i (Nat.zero_le _))).elim⟩
    | succ k ih =>
      obtain ⟨x, hx, hdiff⟩ := ih (by omega)
      let j : Fin n := ⟨k, by omega⟩
      obtain ⟨y, hy, hyprod⟩ := exists_update_forall_perm_prod_div_ne_one hAvoid j x
      refine ⟨Function.update x j y, fun i ↦ ?_, fun σ τ hστ hagree ↦ ?_⟩
      · by_cases hi : i = j
        · simpa [hi] using hy
        · simpa [Function.update_of_ne hi] using hx i
      · by_cases hlast : σ j = τ j
        · have hold : ∀ i : Fin n, k ≤ i.val → σ i = τ i := by
            intro i hi
            by_cases hij : i = j
            · simpa [hij] using hlast
            · exact hagree i (by
                have hne : i.val ≠ k := fun hval ↦ hij (Fin.ext hval)
                omega)
          convert hdiff σ τ hστ hold using 1
          refine prod_congr rfl fun i _ ↦ ?_
          by_cases hi : i = j
          · simp [hi, hlast]
          · rw [Function.update_of_ne hi]
        · exact hyprod σ τ hlast
  obtain ⟨x, hx, hdiff⟩ := hrows n le_rfl
  refine h x hx fun σ τ heq ↦ by
    by_contra hστ
    apply hdiff σ τ hστ (fun i hi ↦ (Nat.not_le_of_lt i.isLt hi).elim)
    rw [prod_div_distrib]
    exact div_eq_one.mpr heq

end Set
