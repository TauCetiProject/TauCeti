/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.TaylorProduct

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
  have h1 : (m : ℕ) ≤ m * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  have h2 : k + 1 ≤ m * (k + 1) := Nat.le_mul_of_pos_left _ m.pos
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
  have h1 : (m : ℕ) ≤ m * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  have h2 : k + 1 ≤ m * (k + 1) := Nat.le_mul_of_pos_left _ m.pos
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
  rw [mem_weightIdeal_iff_coeff_eq_zero]
  refine ⟨fun h ↦ ⟨h 1 0 (by simp), h 1 1 (by simp), h 2 0 (by simp)⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ m k hw
  have hm0 := m.pos
  have hm1 : (m : ℕ) ≤ m * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  have hk1 : k + 1 ≤ m * (k + 1) := Nat.le_mul_of_pos_left _ m.pos
  obtain hm | hm : (m : ℕ) = 1 ∨ (m : ℕ) = 2 := by omega
  · obtain rfl := PNat.coe_eq_one_iff.1 hm
    rw [hm, one_mul] at hw
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    exacts [h0, h1]
  · obtain rfl : m = 2 := PNat.coe_inj.1 (by simpa using hm)
    obtain rfl : k = 0 := by rw [hm] at hw; omega
    exact h2

/-- The collection with `u` in order two lies in `P_{ℤ,4}` but not in `P_{ℤ,5}`. -/
example : (Pi.single 2 PowerSeries.X : TaylorProduct ℤ) ∈ weightIdeal ℤ 4 ∧
    (Pi.single 2 PowerSeries.X : TaylorProduct ℤ) ∉ weightIdeal ℤ 5 := by
  have : Nontrivial (AdjoinRoot (cyclotomic ((2 : ℕ+) : ℕ) ℤ)) :=
    (AdjoinRoot.nontrivial_iff_of_monic (cyclotomic.monic _ ℤ)).2
      (degree_cyclotomic_pos _ ℤ (by simp))
  simp only [mem_weightIdeal_iff_coeff_eq_zero]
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
    rw [cyclotomic_three, show (-X - 1 : ℤ[X]) = -(X + 1) by ring, degree_neg]
    have h1 : (X + 1 : ℤ[X]).degree = 1 := by compute_degree!
    have h2 : (X ^ 2 + X + 1 : ℤ[X]).degree = 2 := by compute_degree!
    rw [h1, h2]
    decide
  have h : X ^ 2 %ₘ cyclotomic 3 ℤ = -X - 1 :=
    (div_modByMonic_unique 1 _ (cyclotomic.monic 3 ℤ)
      ⟨by rw [cyclotomic_three]; ring, hdeg⟩).2
  rw [coord_apply, PowerSeries.coeff_zero_C, ← AdjoinRoot.mk_X, ← map_pow,
    AdjoinRoot.modByMonicHom_mk, PNat.val_ofNat, h]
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
  rw [(AdjoinRoot.powerBasis' (cyclotomic.monic 4 K)).finrank, AdjoinRoot.powerBasis'_dim, h4]

end TauCeti.Examples
