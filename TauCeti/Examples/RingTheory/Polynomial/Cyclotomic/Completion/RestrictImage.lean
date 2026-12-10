/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.RestrictImage

/-!
# Restrictions between integral cyclotomic completions are not surjective

Over `ℤ`, the polynomial `3 - 2q = 1 - 2 Φ₁` is a unit of the order-one completion `ℤ[q]^{1}`,
but not of `ℤ[q]^{1, 2}`: its value at `q = -1` is `5`. Since the restriction from `{1, 2}` to
`{1}` is injective, the inverse of `3 - 2q` in `ℤ[q]^{1}` is not a restriction. The examples then
check Habiro's three integral cases, as the roadmap states them and at specific orders.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion PolyFamilyLimit

/-- `ℤ` is separated at every prime, as the positive orders are connected over `ℤ`. -/
theorem isHausdorff_int_span_prime (p : ℕ) (hp : p.Prime) :
    IsHausdorff (Ideal.span {(p : ℤ)}) ℤ :=
  isCycloAdjConnected_pos_iff.1 isCycloAdjConnected_int_pos p hp

/-! ### The inverse of `3 - 2q` -/

/-- `3 - 2q` is a unit of `ℤ[q]^{1}`: modulo `Φ₁ = q - 1` it is `1`. -/
example : IsUnit (fromPoly ℤ {1} (3 - 2 * X)) := by
  rw [isUnit_iff_isUnit_proj_cycloProd (Set.finite_singleton 1), proj_fromPoly,
    show (3 - 2 * X : ℤ[X]) = 1 - 2 * cycloProd ℤ (Set.finite_singleton 1) by
      rw [cycloProd_singleton, cyclotomic_one]; ring,
    map_sub, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero, map_one]
  exact isUnit_one

/-- No element of `ℤ[q]^{1, 2}` restricts to an inverse of `3 - 2q` in `ℤ[q]^{1}`: as the
restriction is injective, `3 - 2q` would be a unit of `ℤ[q]^{1, 2}`, but its value at `q = -1` is
`5`. -/
example (x : CycloCompletion ℤ {1, 2}) :
    fromPoly ℤ {1} (3 - 2 * X) *
      restrict ℤ (Set.singleton_subset_iff.2 (Set.mem_insert 1 {2})) x ≠ 1 := by
  intro hx
  have h1 : fromPoly ℤ {1, 2} (3 - 2 * X) * x = 1 := by
    refine restrict_injective_of_isCycloAdjConnected (Relation.isChainConnectedOn_pair_iff.2
      (cycloAdjacent_int_iff.2 (.inr ⟨2, Nat.prime_two, 1, one_pos, .inr rfl⟩)))
      (Set.singleton_nonempty 1) (Set.singleton_subset_iff.2 (Set.mem_insert 1 {2})) ?_
    rw [map_mul, map_one, ← hx,
      restrict_fromPoly (R := ℤ) (Set.singleton_subset_iff.2 (Set.mem_insert 1 {2}))]
  have h5 := (IsUnit.of_mul_eq_one _ h1).map
    (proj ⟨cyclotomic 2 ℤ, cyclotomic_mem_cycloIndex (Set.mem_insert_of_mem 1 rfl)⟩)
  rw [proj_fromPoly] at h5
  have h := h5.map (AdjoinRoot.lift (RingHom.id ℤ) (-1) (by simp [cyclotomic_two]))
  rw [AdjoinRoot.lift_mk] at h
  norm_num [Int.isUnit_iff] at h

/-! ### Habiro's three cases over `ℤ`

The statements of the roadmap. The divisor case allows `n = 0`, every order dividing `0`, and the
third case restricts from all orders, `0` included.
-/

/-- Restriction from two distinct adjacent orders to one of them is not surjective. -/
example {m n : ℕ} (hmn : m ≠ n) (h : CycloAdjacent ℤ m n) :
    ¬Function.Surjective (restrict ℤ (show ({m} : Set ℕ) ⊆ {m, n} by simp)) :=
  not_surjective_restrict_pair isHausdorff_int_span_prime hmn h

/-- For `m ∣ n` with `m ≠ n`, restriction from the divisors of `n` to the divisors of `m` is not
surjective. -/
example {m n : ℕ} (hm : 0 < m) (hmn : m ∣ n) (hne : m ≠ n) :
    ¬Function.Surjective (restrict ℤ
      (show {d | d ∣ m} ⊆ {d | d ∣ n} from fun _ hd ↦ dvd_trans hd hmn)) := by
  have hT : {d | d ∣ m} = (m.divisors : Set ℕ) := by
    ext; simp [hm.ne']
  rcases eq_or_ne n 0 with rfl | hn
  · -- Every order divides `0`, so the restriction factors through the positive orders.
    intro h
    have hTpos : {d | d ∣ m} ⊆ {n | 0 < n} := fun d hd ↦ Nat.pos_of_dvd_of_pos hd hm
    rw [← restrict_comp (R := ℤ) hTpos (show {n | 0 < n} ⊆ {d | d ∣ 0} from fun d _ ↦ dvd_zero d),
      AlgHom.coe_comp] at h
    exact not_surjective_restrict_pos isHausdorff_int_span_prime (hT ▸ Finset.finite_toSet _)
      ⟨1, one_dvd m⟩ hTpos h.of_comp
  · have key : ∀ (A B : Set ℕ) (hBA : B ⊆ A), A = n.divisors → B = m.divisors →
        ¬Function.Surjective (restrict ℤ hBA) := by
      rintro A B hBA rfl rfl
      exact not_surjective_restrict_divisors isHausdorff_int_span_prime hn hmn hne
    exact key _ _ _ (by ext; simp [hn]) hT

/-- Restriction from all orders to a nonempty finite set of positive orders is not surjective. -/
example {S : Set ℕ} (hS : S.Finite) (hne : S.Nonempty) (h0 : ∀ n ∈ S, 0 < n) :
    ¬Function.Surjective (restrict ℤ (Set.subset_univ S)) := by
  intro h
  rw [← restrict_comp (R := ℤ) (show S ⊆ {n | 0 < n} from h0) (Set.subset_univ _),
    AlgHom.coe_comp] at h
  exact not_surjective_restrict_pos isHausdorff_int_span_prime hS hne h0 h.of_comp

/-! ### Specific orders -/

/-- Restriction from the orders `{1, 2}` to `{1}` is not surjective. -/
example : ¬Function.Surjective
    (restrict ℤ (Set.singleton_subset_iff.2 (Set.mem_insert 1 {2}) : ({1} : Set ℕ) ⊆ {1, 2})) :=
  not_surjective_restrict_pair isHausdorff_int_span_prime (by decide)
    (cycloAdjacent_int_iff.2 (.inr ⟨2, Nat.prime_two, 1, one_pos, .inr rfl⟩))

/-- Restriction from the divisors of twelve to the divisors of four is not surjective. -/
example : ¬Function.Surjective (restrict ℤ (Finset.coe_subset.2
    (Nat.divisors_subset_of_dvd (by decide : (12 : ℕ) ≠ 0) (by decide : 4 ∣ 12)))) :=
  not_surjective_restrict_divisors isHausdorff_int_span_prime (by decide) (by decide) (by decide)

/-- The full integral cyclotomic completion is a proper subring of the order-one completion. -/
example : ¬Function.Surjective
    (restrict ℤ (Set.singleton_subset_iff.2 Nat.one_pos : ({1} : Set ℕ) ⊆ {n | 0 < n})) :=
  not_surjective_restrict_pos isHausdorff_int_span_prime (Set.finite_singleton 1)
    (Set.singleton_nonempty 1) _

/-- The criterion with the ideal `(3)` of `ℤ`: modulo `3`, `Φ₁ - Φ₂ = -2` is `1`, so `Φ₂` and `Φ₁`
are coprime there, and restriction from `{1, 2}` to `{1}` is not surjective. -/
example : ¬Function.Surjective
    (restrict ℤ (Set.singleton_subset_iff.2 (Set.mem_insert 1 {2}) : ({1} : Set ℕ) ⊆ {1, 2})) := by
  have h3 : (3 : (ℤ ⧸ Ideal.span {(3 : ℤ)})[X]) = 0 := by
    rw [← map_ofNat C 3, ← map_ofNat (Ideal.Quotient.mk _) 3,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self 3), map_zero]
  refine not_surjective_restrict _ (restrict_injective_of_isCycloAdjConnected
    (Relation.isChainConnectedOn_pair_iff.2
      (cycloAdjacent_int_iff.2 (.inr ⟨2, Nat.prime_two, 1, one_pos, .inr rfl⟩)))
    (Set.singleton_nonempty 1) _) (Set.finite_singleton 1) (Set.mem_insert_of_mem 1 rfl) two_pos
    (I := Ideal.span {3}) (by norm_num [Ideal.span_singleton_eq_top, Int.isUnit_iff]) ?_
  rintro t rfl
  exact ⟨-1, 1, by rw [cyclotomic_two, cyclotomic_one]; linear_combination -h3⟩

end TauCeti.Examples
