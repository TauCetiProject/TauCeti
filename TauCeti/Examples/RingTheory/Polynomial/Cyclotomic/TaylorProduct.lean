/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Filtration
public import TauCeti.RingTheory.Polynomial.Cyclotomic.TaylorProduct

import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable

/-!
# The universal Taylor product: reference values

The jet coordinates at precision `N` are the reduced coordinates `γ_{m,k+1,j}` of weight
`m (k + 1) < N`. Precision one keeps none of them, precision two keeps the order-one value, and
precision three keeps the order-one value and first jet and the order-two value: three
coordinates. At precision three the weighted Taylor filtration asks exactly for those three
coefficients to vanish. The collection with `u` in order two and zero elsewhere has its only
nonzero coefficient in weight four, so it lies in `P_{ℤ,4}` but not in `P_{ℤ,5}`; a filtration
without the weights, or without the shift `l = k + 1`, places it differently.

The reduced representative of `q ^ 2` modulo `Φ_3 = q ^ 2 + q + 1` is `-q - 1`, so the `q`
coordinate of the constant collection `(z_m ^ 2)_m` in order three is `-1`. The zero collection
has all coordinates zero, and the one collection has `γ_{m,1,0} = 1` and no other nonzero
coordinate. Coefficient maps fix the universal roots. Over a nontrivial ring `K` with a root `ζ`
of `Φ_4`, such as `i` in `ℚ(i)`, the universal algebra `A_4(K)` has rank two, and evaluation at `ζ`
kills its nonzero class `q - ζ`: one embedded copy of `K` would lose a component.

The product is the limit of its finite Taylor quotients. The classes modulo the `P_{ℤ,N}` of the
partial sums `∑_{k < N} u ^ k`, in every order, reconstruct the geometric series `∑_k u ^ k`, which
no single partial sum represents. Without compatibility nothing is reconstructed: a collection with
the class of the constant `N` modulo every `P_{ℤ,N}` would have the coordinate `2` and the
coordinate `3` in weight one.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.1, (298)–(300), p. 59, and (304)–(305), p. 60.
-/

public section

open Polynomial TauCeti TaylorProduct

open scoped Nat

namespace TauCeti.Examples

/-- At precision one no coordinate is kept. -/
example : jetIndex 1 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun ⟨m, k, j⟩ h ↦ ?_
  have hpos : 0 < (m : ℕ) * (k + 1) := Nat.mul_pos m.pos (Nat.succ_pos k)
  have hw : (m : ℕ) * (k + 1) < 1 := (mem_jetIndex.1 h).1
  omega

/-- At precision two only the order-one value is kept. -/
example : jetIndex 2 = {(1, 0, 0)} := by
  ext ⟨m, k, j⟩
  simp only [mem_jetIndex, Set.mem_singleton_iff, Prod.mk.injEq, ← PNat.coe_eq_one_iff]
  have h0 := m.pos
  obtain ⟨h1, h2⟩ := le_weight m k
  constructor
  · rintro ⟨hw, hj⟩
    have hm : (m : ℕ) = 1 := by omega
    rw [hm, Nat.totient_one] at hj
    omega
  · rintro ⟨hm, rfl, rfl⟩
    simp [hm]

/-- At precision three the order-one value and first jet and the order-two value are kept. -/
theorem jetIndex_three : jetIndex 3 = {(1, 0, 0), (1, 1, 0), (2, 0, 0)} := by
  ext ⟨m, k, j⟩
  simp only [mem_jetIndex, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
    ← PNat.coe_inj, PNat.val_ofNat]
  have h0 := m.pos
  obtain ⟨h1, h2⟩ := le_weight m k
  constructor
  · rintro ⟨hw, hj⟩
    obtain hm | hm : (m : ℕ) = 1 ∨ (m : ℕ) = 2 := by omega
    · rw [hm, Nat.totient_one] at hj
      rw [hm] at hw
      omega
    · rw [hm, Nat.totient_two] at hj
      rw [hm] at hw
      omega
  · rintro (⟨hm, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩) <;> simp [hm]

/-- Precision three keeps three coordinates. -/
example : (jetIndex 3).ncard = 3 := by
  rw [jetIndex_three, Set.ncard_eq_three]
  exact ⟨_, _, _, by decide, by decide, by decide, rfl⟩

/-- At precision three the filtration kills the order-one coefficients of `1` and `u` and the
order-two constant coefficient; the higher orders are unrestricted. -/
example {R : Type*} [CommRing R] (x : TaylorProduct R) :
    x ∈ weightIdeal R 3 ↔ PowerSeries.coeff 0 (x 1) = 0 ∧ PowerSeries.coeff 1 (x 1) = 0 ∧
      PowerSeries.coeff 0 (x 2) = 0 := by
  rw [PowerSeries.mem_weightIdeal_iff_coeff_eq_zero]
  refine ⟨fun h ↦ ⟨h 1 0 (by simp), h 1 1 (by simp), h 2 0 (by simp)⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ m k hw
  -- The weight condition says that `(m, k, 0)` is one of the three jet coordinates.
  have h : (m, k, 0) ∈ jetIndex 3 := mem_jetIndex.2 ⟨hw, Nat.totient_pos.2 m.pos⟩
  simp only [jetIndex_three, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  exacts [h0, h1, h2]

/-- The collection with `u` in order two lies in `P_{ℤ,4}` but not in `P_{ℤ,5}`. -/
example : (Pi.single 2 PowerSeries.X : TaylorProduct ℤ) ∈ weightIdeal ℤ 4 ∧
    (Pi.single 2 PowerSeries.X : TaylorProduct ℤ) ∉ weightIdeal ℤ 5 := by
  have : Nontrivial (AdjoinRoot (cyclotomic ((2 : ℕ+) : ℕ) ℤ)) :=
    (AdjoinRoot.nontrivial_iff_of_monic (cyclotomic.monic _ ℤ)).2
      (degree_cyclotomic_pos _ ℤ (by simp))
  simp only [PowerSeries.mem_weightIdeal_iff_coeff_eq_zero]
  refine ⟨fun m k hw ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_ne m 2 with rfl | hm
    · obtain rfl : k = 0 := by simp at hw; omega
      rw [Pi.single_eq_same, PowerSeries.coeff_zero_X]
    · rw [Pi.single_eq_of_ne hm, map_zero]
  · have h21 := h 2 1 (by simp)
    rw [Pi.single_eq_same, PowerSeries.coeff_one_X] at h21
    exact one_ne_zero h21

/-- The `q` coordinate of `q ^ 2` modulo `Φ_3` is `-1`. -/
example : coord 3 0 1 (fun _ ↦ PowerSeries.C (AdjoinRoot.root _ ^ 2) : TaylorProduct ℤ) = -1 := by
  have hdeg : (-X - 1 : ℤ[X]).degree < (cyclotomic 3 ℤ).degree := by
    have h1 : (-X - 1 : ℤ[X]).degree = 1 := by compute_degree!
    have h2 : (X ^ 2 + X + 1 : ℤ[X]).degree = 2 := by compute_degree!
    rw [cyclotomic_three, h1, h2]
    decide
  have h : X ^ 2 %ₘ cyclotomic 3 ℤ = -X - 1 :=
    (div_modByMonic_unique 1 _ (cyclotomic.monic 3 ℤ)
      ⟨by rw [cyclotomic_three]; ring, hdeg⟩).2
  rw [coord_eq_coeff_modByMonic (g := X ^ 2)
    (by rw [PowerSeries.coeff_zero_C, map_pow, AdjoinRoot.mk_X]), PNat.val_ofNat, h]
  simp [coeff_one]

/-- Coefficient maps fix the universal roots. -/
example {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    map f (fun _ ↦ PowerSeries.C (AdjoinRoot.root _)) =
      fun _ ↦ PowerSeries.C (AdjoinRoot.root _) := by
  funext m
  rw [map_apply, PowerSeries.map_C, AdjoinRoot.map_root]

/-- The zero collection has all coordinates zero. -/
example {R : Type*} [CommRing R] (m : ℕ+) (k j : ℕ) : coord m k j (0 : TaylorProduct R) = 0 :=
  map_zero _

/-- The one collection has `γ_{m,1,0} = 1`, and its other coordinates vanish. -/
example : coord 5 0 0 (1 : TaylorProduct ℤ) = 1 ∧ coord 5 0 1 (1 : TaylorProduct ℤ) = 0 ∧
    coord 5 1 0 (1 : TaylorProduct ℤ) = 0 := by
  simp

/-- Over a nontrivial ring with a root `ζ` of `Φ_4`, such as `i` in `ℚ(i)`, the universal algebra
`A_4` has rank two, and evaluation at `ζ` kills its nonzero class `q - ζ`. -/
example {K : Type*} [CommRing K] [Nontrivial K] {ζ : K} (hζ : aeval ζ (cyclotomic 4 K) = 0) :
    Module.finrank K (AdjoinRoot (cyclotomic 4 K)) = 2 ∧
      AdjoinRoot.mk (cyclotomic 4 K) (X - C ζ) ≠ 0 ∧
      AdjoinRoot.lift (RingHom.id K) ζ (f := cyclotomic 4 K) (by rwa [aeval_def] at hζ)
        (AdjoinRoot.mk (cyclotomic 4 K) (X - C ζ)) = 0 := by
  have h4 : (cyclotomic 4 K).natDegree = 2 := by
    rw [natDegree_cyclotomic]
    decide
  refine ⟨?_, AdjoinRoot.mk_ne_zero_of_natDegree_lt (cyclotomic.monic 4 K) (X_sub_C_ne_zero ζ)
    (by rw [natDegree_X_sub_C, h4]; norm_num), by simp⟩
  rw [finrank_adjoinRoot_cyclotomic]
  decide

/-- The product is the limit of its finite Taylor quotients. -/
example : Function.Bijective
    (ModuleTower.toLimQuotients (weightIdeal ℤ) PowerSeries.weightIdeal_antitone) :=
  PowerSeries.isCompleteFiltration_weightIdeal.toLimQuotients_bijective

/-- The geometric series `∑_k u ^ k`, in every order, is the only collection with the class of the
partial sum `∑_{k < N} u ^ k` modulo every `P_{ℤ,N}`. -/
example : ∃! x : TaylorProduct ℤ, ∀ N, Ideal.Quotient.mk (weightIdeal ℤ N) x =
    Ideal.Quotient.mk _ (∑ k ∈ Finset.range N, (fun _ ↦ PowerSeries.X : TaylorProduct ℤ) ^ k) := by
  have h (N : ℕ) : Ideal.Quotient.mk (weightIdeal ℤ N) (fun _ ↦ PowerSeries.mk 1) =
      Ideal.Quotient.mk _ (∑ k ∈ Finset.range N, (fun _ ↦ PowerSeries.X : TaylorProduct ℤ) ^ k) :=
    PowerSeries.quotientMk_weightIdeal_eq_iff_coeff_eq.2 fun m k hk ↦ by
      have : k < N := by have := (le_weight m k).2; omega
      simp [Finset.sum_apply, PowerSeries.coeff_X_pow, this]
  -- Uniqueness: the filtration is separated.
  refine ⟨_, h, fun x hx ↦ sub_eq_zero.1 <|
    PowerSeries.isCompleteFiltration_weightIdeal.eq_zero_of_forall_mem _ fun N ↦ ?_⟩
  exact Ideal.Quotient.eq.1 ((hx N).trans (h N).symm)

/-- Compatibility is needed: no collection has the class of the constant `N` modulo every
`P_{ℤ,N}`, since its coordinate of weight one would be both `2` and `3`. -/
example : ¬ ∃ x : TaylorProduct ℤ, ∀ N : ℕ, Ideal.Quotient.mk (weightIdeal ℤ N) x =
    Ideal.Quotient.mk _ (algebraMap ℤ _ N) := by
  rintro ⟨x, hx⟩
  have h (N : ℕ) (hN : 1 < N) : coord 1 0 0 x = N := by
    rw [coord_apply, PowerSeries.quotientMk_weightIdeal_eq_iff_coeff_eq.1 (hx N) 1 0
      (by simpa using hN), ← coord_apply]
    simpa using coord_algebraMap (R := ℤ) 1 0 0 N
  have := (h 2 (by norm_num)).symm.trans (h 3 (by norm_num))
  norm_num at this

end TauCeti.Examples
