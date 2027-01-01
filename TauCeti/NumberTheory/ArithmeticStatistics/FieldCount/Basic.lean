/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.NumberFieldFamily
import TauCeti.Data.Set.Card

/-!
# Counting number fields in signed discriminant intervals

The field counts of Bhargava, Shankar and Tsimerman (*On the Davenport–Heilbronn theorems
and second order terms*, Theorems 1 and 2) use strict bounds on the signed discriminant.
We count classes in `NumberFieldFamily.isoFamily`, allowing any restriction given by a set
of classes. This makes invariance under isomorphism automatic.

* `NumberFieldFamily.countDiscr` counts each class once. A symmetric interval gives the
  strict height count, and the two half intervals select the two parities of the number
  of complex places.
* `NumberFieldFamily.autCountDiscr` weights each class by the reciprocal of its automorphism
  count. Multiplying by the degree counts embedded fields in an algebraic closure
  (`NumberFieldFamily.mul_autCountDiscr_eq_ncard_preimage`), using
  `NumberFieldFamily.ncard_toFiniteExtensionClass_preimage`. In degree two even the
  unweighted count agrees with the embedded count (`NumberFieldFamily.countDiscr_two`).
* `NumberFieldFamily.countDiscr_eq_add_of_nonpos_of_nonneg` splits the count at discriminant
  zero, and `NumberFieldFamily.countDiscr_zero_left_eq_countDiscr_even` and
  `NumberFieldFamily.countDiscr_zero_right_eq_countDiscr_odd` identify the two parts with the
  even and odd signatures, for intervals that need not be symmetric.
-/

public section
noncomputable section

namespace TauCeti

namespace NumberFieldFamily

open Set

variable (n : ℕ) (S : Set (FiniteExtensionClass ℚ)) (a b X : ℝ)

/-- Degree-`n` classes in `S` whose signed discriminants lie strictly between `a` and `b`. -/
def discrClasses : Set (FiniteExtensionClass ℚ) :=
  {c ∈ S | c.finrank = n ∧ (c.discr : ℝ) ∈ Ioo a b}

@[simp, grind =]
theorem mem_discrClasses {c : FiniteExtensionClass ℚ} :
    c ∈ discrClasses n S a b ↔ c ∈ S ∧ c.finrank = n ∧ a < c.discr ∧ c.discr < b :=
  Iff.rfl

/-- A signed interval is bounded in the absolute discriminant height. -/
theorem discrClasses_subset_height_le :
    discrClasses n S a b ⊆ {c | isoFamily.height c ≤ max |a| |b|} := by
  intro c hc
  rw [mem_ofPred_eq, height_isoFamily, abs_le]
  exact ⟨(neg_le.mp ((neg_le_abs a).trans (le_max_left _ _))).trans hc.2.2.1.le,
    hc.2.2.2.le.trans ((le_abs_self b).trans (le_max_right _ _))⟩

/-- Hermite finiteness for signed intervals with arbitrary restrictions. -/
theorem finite_discrClasses : (discrClasses n S a b).Finite :=
  (isoFamily.finite_height_le _).subset (discrClasses_subset_height_le n S a b)

/-- Enlarging the family in degree `n` and the interval preserves membership. -/
theorem discrClasses_mono {S T : Set (FiniteExtensionClass ℚ)} {a b a' b' : ℝ}
    (hST : ∀ c : FiniteExtensionClass ℚ, c.finrank = n → c ∈ S → c ∈ T) (h : Ioo a b ⊆ Ioo a' b') :
    discrClasses n S a b ⊆ discrClasses n T a' b' :=
  fun c hc ↦ ⟨hST c hc.2.1 hc.1, hc.2.1, h hc.2.2⟩

/-- The selected classes depend only on the restriction in degree `n`. -/
theorem discrClasses_congr {S T : Set (FiniteExtensionClass ℚ)}
    (h : ∀ c : FiniteExtensionClass ℚ, c.finrank = n → (c ∈ S ↔ c ∈ T)) :
    discrClasses n S a b = discrClasses n T a b := by
  ext c
  simp only [mem_discrClasses]
  grind

/-- Selecting classes in a union amounts to taking the union of the selections. -/
theorem discrClasses_union (T : Set (FiniteExtensionClass ℚ)) :
    discrClasses n (S ∪ T) a b = discrClasses n S a b ∪ discrClasses n T a b := by
  simp only [discrClasses, mem_union, sep_union]

/-- Restrictions that are disjoint in degree `n` select disjoint sets of classes. -/
theorem disjoint_discrClasses {S T : Set (FiniteExtensionClass ℚ)}
    (h : ∀ c : FiniteExtensionClass ℚ, c.finrank = n → c ∈ S → c ∉ T) :
    Disjoint (discrClasses n S a b) (discrClasses n T a b) :=
  disjoint_left.mpr fun c hc hc' ↦ h c hc.2.1 hc.1 hc'.1

/-- No discriminant is zero, so an interval around zero is the union of its two halves. -/
theorem discrClasses_union_zero (ha : a ≤ 0) (hb : 0 ≤ b) :
    discrClasses n S 0 b ∪ discrClasses n S a 0 = discrClasses n S a b := by
  ext c
  have h0 : (c.discr : ℝ) ≠ 0 := Int.cast_ne_zero.mpr c.discr_ne_zero
  simp only [mem_union, mem_discrClasses]
  grind

/-- Number of degree-`n` number fields in `S` up to isomorphism with `a < Disc < b`. -/
def countDiscr : ℕ := (discrClasses n S a b).ncard

theorem countDiscr_eq_ncard : countDiscr n S a b = (discrClasses n S a b).ncard := (rfl)

@[simp]
theorem countDiscr_of_le (h : b ≤ a) : countDiscr n S a b = 0 := by
  simp [countDiscr, discrClasses, Ioo_eq_empty_of_le h]

@[simp]
theorem countDiscr_zero : countDiscr 0 S a b = 0 := by
  simp [countDiscr, discrClasses]

@[simp]
theorem countDiscr_empty : countDiscr n ∅ a b = 0 := by
  simp [countDiscr, discrClasses]

/-- Enlarging both the family in degree `n` and the open interval can only increase the count. -/
theorem countDiscr_mono {S T : Set (FiniteExtensionClass ℚ)} {a b a' b' : ℝ}
    (hST : ∀ c : FiniteExtensionClass ℚ, c.finrank = n → c ∈ S → c ∈ T) (h : Ioo a b ⊆ Ioo a' b') :
    countDiscr n S a b ≤ countDiscr n T a' b' :=
  ncard_le_ncard (discrClasses_mono n hST h) (finite_discrClasses n T a' b')

/-- Only agreement in degree `n` matters for a degree-`n` count. -/
theorem countDiscr_congr {S T : Set (FiniteExtensionClass ℚ)}
    (h : ∀ c : FiniteExtensionClass ℚ, c.finrank = n → (c ∈ S ↔ c ∈ T)) :
    countDiscr n S a b = countDiscr n T a b := by
  rw [countDiscr_eq_ncard, countDiscr_eq_ncard, discrClasses_congr n a b h]

/-- Restrictions that are disjoint in degree `n` give additive counts. -/
theorem countDiscr_union_of_disjoint {S T : Set (FiniteExtensionClass ℚ)}
    (h : ∀ c : FiniteExtensionClass ℚ, c.finrank = n → c ∈ S → c ∉ T) :
    countDiscr n (S ∪ T) a b = countDiscr n S a b + countDiscr n T a b := by
  simp only [countDiscr_eq_ncard]
  rw [discrClasses_union, ncard_union_eq (disjoint_discrClasses n a b h)
    (finite_discrClasses ..) (finite_discrClasses ..)]

/-- Partition a sum of arbitrary class weights by the number of complex places. -/
theorem sum_discrClasses_eq_sum_nrComplexPlaces {M : Type*} [AddCommMonoid M]
    (w : FiniteExtensionClass ℚ → M) :
    ∑ c ∈ (finite_discrClasses n S a b).toFinset, w c =
      ∑ r ∈ Finset.range (n / 2 + 1),
        ∑ c ∈ (finite_discrClasses n (S ∩ {c | c.nrComplexPlaces = r}) a b).toFinset, w c := by
  have h : ∀ c ∈ (finite_discrClasses n S a b).toFinset,
      c.nrComplexPlaces ∈ Finset.range (n / 2 + 1) := by
    intro c hc
    have hn := ((finite_discrClasses n S a b).mem_toFinset.mp hc).2.1
    simpa [hn] using c.nrComplexPlaces_le
  rw [← Finset.sum_fiberwise_of_maps_to h]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext c
  simp [and_assoc, and_left_comm, and_comm]

/-- Partition the field count by the number of complex places. -/
theorem countDiscr_eq_sum_nrComplexPlaces :
    countDiscr n S a b = ∑ r ∈ Finset.range (n / 2 + 1),
      countDiscr n (S ∩ {c | c.nrComplexPlaces = r}) a b := by
  simpa only [countDiscr_eq_ncard, ncard_eq_toFinset_card _ (finite_discrClasses ..),
    Finset.card_eq_sum_ones] using sum_discrClasses_eq_sum_nrComplexPlaces n S a b (fun _ ↦ 1)

/-- A symmetric interval gives the strict count ordered by absolute discriminant. -/
theorem countDiscr_eq_countLT :
    countDiscr n S (-X) X = isoFamily.countLT {c ∈ S | c.finrank = n} X := by
  rw [countDiscr_eq_ncard, ArithmeticFamily.countLT_eq_ncard]
  congr 1
  ext c
  simp only [mem_discrClasses, mem_ofPred_eq, height_isoFamily, abs_lt, and_assoc]

/-- Positive discriminants are even signatures: restricting the interval `(a, b)` to even
signatures leaves `(0, b)`, as soon as `a ≤ 0` or `b ≤ 0`. -/
theorem discrClasses_zero_left_eq_discrClasses_even (h : a ≤ 0 ∨ b ≤ 0) :
    discrClasses n S 0 b = discrClasses n {c ∈ S | Even c.nrComplexPlaces} a b := by
  ext c
  simp only [mem_discrClasses, mem_ofPred_eq, FiniteExtensionClass.even_nrComplexPlaces_iff,
    ← Int.cast_pos (R := ℝ)]
  grind

/-- Negative discriminants are odd signatures: restricting the interval `(a, b)` to odd
signatures leaves `(a, 0)`, as soon as `0 ≤ a` or `0 ≤ b`. -/
theorem discrClasses_zero_right_eq_discrClasses_odd (h : 0 ≤ a ∨ 0 ≤ b) :
    discrClasses n S a 0 = discrClasses n {c ∈ S | Odd c.nrComplexPlaces} a b := by
  ext c
  simp only [mem_discrClasses, mem_ofPred_eq, FiniteExtensionClass.odd_nrComplexPlaces_iff,
    ← Int.cast_lt_zero (R := ℝ)]
  grind

/-- Positive discriminants select precisely the even signatures in the symmetric interval. -/
theorem discrClasses_pos_eq_discrClasses_even :
    discrClasses n S 0 X = discrClasses n {c ∈ S | Even c.nrComplexPlaces} (-X) X :=
  discrClasses_zero_left_eq_discrClasses_even n S (-X) X (by grind)

/-- Negative discriminants select precisely the odd signatures in the symmetric interval. -/
theorem discrClasses_neg_eq_discrClasses_odd :
    discrClasses n S (-X) 0 = discrClasses n {c ∈ S | Odd c.nrComplexPlaces} (-X) X :=
  discrClasses_zero_right_eq_discrClasses_odd n S (-X) X (by grind)

/-- Restricting `(a, b)` to even signatures recovers the count on `(0, b)`. -/
theorem countDiscr_zero_left_eq_countDiscr_even (h : a ≤ 0 ∨ b ≤ 0) :
    countDiscr n S 0 b = countDiscr n {c ∈ S | Even c.nrComplexPlaces} a b := by
  simp only [countDiscr_eq_ncard, discrClasses_zero_left_eq_discrClasses_even n S a b h]

/-- Restricting `(a, b)` to odd signatures recovers the count on `(a, 0)`. -/
theorem countDiscr_zero_right_eq_countDiscr_odd (h : 0 ≤ a ∨ 0 ≤ b) :
    countDiscr n S a 0 = countDiscr n {c ∈ S | Odd c.nrComplexPlaces} a b := by
  simp only [countDiscr_eq_ncard, discrClasses_zero_right_eq_discrClasses_odd n S a b h]

/-- A negative discriminant forces an odd signature. -/
@[simp]
theorem countDiscr_even_of_nonpos (hb : b ≤ 0) :
    countDiscr n {c ∈ S | Even c.nrComplexPlaces} a b = 0 := by
  rw [← countDiscr_zero_left_eq_countDiscr_even n S a b (.inr hb), countDiscr_of_le n S 0 b hb]

/-- A positive discriminant forces an even signature. -/
@[simp]
theorem countDiscr_odd_of_nonneg (ha : 0 ≤ a) :
    countDiscr n {c ∈ S | Odd c.nrComplexPlaces} a b = 0 := by
  rw [← countDiscr_zero_right_eq_countDiscr_odd n S a b (.inl ha), countDiscr_of_le n S a 0 ha]

/-- Restricting to even signatures in the symmetric interval recovers the positive count. -/
theorem countDiscr_pos_eq_countDiscr_even :
    countDiscr n S 0 X = countDiscr n {c ∈ S | Even c.nrComplexPlaces} (-X) X := by
  simp only [countDiscr_eq_ncard, discrClasses_pos_eq_discrClasses_even]

/-- Restricting to odd signatures in the symmetric interval recovers the negative count. -/
theorem countDiscr_neg_eq_countDiscr_odd :
    countDiscr n S (-X) 0 = countDiscr n {c ∈ S | Odd c.nrComplexPlaces} (-X) X := by
  simp only [countDiscr_eq_ncard, discrClasses_neg_eq_discrClasses_odd]

/-- The positive half of the absolute count selects even numbers of complex places. -/
theorem countDiscr_pos_eq_countLT :
    countDiscr n S 0 X =
      isoFamily.countLT {c ∈ S | c.finrank = n ∧ Even c.nrComplexPlaces} X := by
  rw [countDiscr_pos_eq_countDiscr_even, countDiscr_eq_countLT]
  simp only [mem_ofPred_eq, and_left_comm, and_comm]

/-- The negative half of the absolute count selects odd numbers of complex places. -/
theorem countDiscr_neg_eq_countLT :
    countDiscr n S (-X) 0 =
      isoFamily.countLT {c ∈ S | c.finrank = n ∧ Odd c.nrComplexPlaces} X := by
  rw [countDiscr_neg_eq_countDiscr_odd, countDiscr_eq_countLT]
  simp only [mem_ofPred_eq, and_left_comm, and_comm]

/-- An interval around zero can be split at zero, since no discriminant vanishes. -/
theorem countDiscr_eq_add_of_nonpos_of_nonneg (ha : a ≤ 0) (hb : 0 ≤ b) :
    countDiscr n S a b = countDiscr n S 0 b + countDiscr n S a 0 := by
  have hd : Disjoint (discrClasses n S 0 b) (discrClasses n S a 0) :=
    disjoint_left.mpr fun _ hc hc' ↦ hc.2.2.1.not_gt hc'.2.2.2
  simp only [countDiscr_eq_ncard]
  rw [← discrClasses_union_zero n S a b ha hb,
    ncard_union_eq hd (finite_discrClasses ..) (finite_discrClasses ..)]

/-- Splitting the absolute count by sign loses no field at zero. -/
theorem countDiscr_eq_add :
    countDiscr n S (-X) X = countDiscr n S 0 X + countDiscr n S (-X) 0 := by
  rcases le_total 0 X with hX | hX
  · exact countDiscr_eq_add_of_nonpos_of_nonneg n S (-X) X (neg_nonpos.mpr hX) hX
  · simp [countDiscr_of_le, hX]

/-- In degree one only the rational field can contribute, at discriminant one. -/
theorem countDiscr_one [Decidable (FiniteExtensionClass.self ℚ ∈ S ∧ a < 1 ∧ 1 < b)] :
    countDiscr 1 S a b =
      if FiniteExtensionClass.self ℚ ∈ S ∧ a < 1 ∧ 1 < b then 1 else 0 := by
  classical
  have h : discrClasses 1 S a b ⊆ ({FiniteExtensionClass.self ℚ} : Finset _) := by
    intro c hc
    exact Finset.mem_singleton.mpr (FiniteExtensionClass.finrank_eq_one_iff.mp hc.2.1)
  rw [countDiscr_eq_ncard, ncard_eq_sum_ite_of_subset h, Finset.sum_singleton]
  simp

/-- The reciprocal-automorphism weighted count in an open discriminant interval.
For a non-Galois cubic field the summand is one and its embedded multiplicity is three. -/
def autCountDiscr : ℚ :=
  ∑ c ∈ (finite_discrClasses n S a b).toFinset, (c.natCardAut : ℚ)⁻¹

theorem autCountDiscr_eq_sum :
    autCountDiscr n S a b =
      ∑ c ∈ (finite_discrClasses n S a b).toFinset, (c.natCardAut : ℚ)⁻¹ := (rfl)

@[simp]
theorem autCountDiscr_of_le (h : b ≤ a) : autCountDiscr n S a b = 0 := by
  simp [autCountDiscr, Finset.sum_eq_zero, discrClasses, Ioo_eq_empty_of_le h]

@[simp]
theorem autCountDiscr_zero : autCountDiscr 0 S a b = 0 := by
  simp [autCountDiscr, Finset.sum_eq_zero, mem_discrClasses]

@[simp]
theorem autCountDiscr_empty : autCountDiscr n ∅ a b = 0 := by
  simp [autCountDiscr, Finset.sum_eq_zero, mem_discrClasses]

/-- A sum of reciprocal automorphism counts is nonnegative. -/
theorem autCountDiscr_nonneg : 0 ≤ autCountDiscr n S a b := by
  rw [autCountDiscr_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Enlarging the family in degree `n` and the interval can only increase the weighted count. -/
theorem autCountDiscr_mono {S T : Set (FiniteExtensionClass ℚ)} {a b a' b' : ℝ}
    (hST : ∀ c : FiniteExtensionClass ℚ, c.finrank = n → c ∈ S → c ∈ T) (h : Ioo a b ⊆ Ioo a' b') :
    autCountDiscr n S a b ≤ autCountDiscr n T a' b' := by
  unfold autCountDiscr
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finite.toFinset_mono (discrClasses_mono n hST h)) (fun _ _ _ ↦ by positivity)

/-- Equal selections of classes have the same automorphism-weighted count. -/
theorem autCountDiscr_eq_of_discrClasses_eq {m : ℕ} {S T : Set (FiniteExtensionClass ℚ)}
    {a b a' b' : ℝ} (h : discrClasses n S a b = discrClasses m T a' b') :
    autCountDiscr n S a b = autCountDiscr m T a' b' := by
  unfold autCountDiscr
  exact Finset.sum_congr (Finite.toFinset_inj.mpr h) fun _ _ ↦ rfl

/-- Only agreement in degree `n` matters for the weighted count. -/
theorem autCountDiscr_congr {S T : Set (FiniteExtensionClass ℚ)}
    (h : ∀ c : FiniteExtensionClass ℚ, c.finrank = n → (c ∈ S ↔ c ∈ T)) :
    autCountDiscr n S a b = autCountDiscr n T a b :=
  autCountDiscr_eq_of_discrClasses_eq n (discrClasses_congr n a b h)

/-- Reciprocal-automorphism weights add over restrictions that are disjoint in degree `n`. -/
theorem autCountDiscr_union_of_disjoint {S T : Set (FiniteExtensionClass ℚ)}
    (h : ∀ c : FiniteExtensionClass ℚ, c.finrank = n → c ∈ S → c ∉ T) :
    autCountDiscr n (S ∪ T) a b = autCountDiscr n S a b + autCountDiscr n T a b := by
  classical
  unfold autCountDiscr
  rw [← Finset.sum_union (Finite.disjoint_toFinset.mpr (disjoint_discrClasses n a b h))]
  refine Finset.sum_congr (Finset.coe_injective ?_) fun _ _ ↦ rfl
  simp only [Finite.coe_toFinset, Finset.coe_union, discrClasses_union]

/-- Partition the weighted count by the number of complex places. -/
theorem autCountDiscr_eq_sum_nrComplexPlaces :
    autCountDiscr n S a b = ∑ r ∈ Finset.range (n / 2 + 1),
      autCountDiscr n (S ∩ {c | c.nrComplexPlaces = r}) a b := by
  simp only [autCountDiscr_eq_sum]
  exact sum_discrClasses_eq_sum_nrComplexPlaces n S a b (fun c ↦ (c.natCardAut : ℚ)⁻¹)

/-- Even signatures give the positive part of the weighted count. -/
theorem autCountDiscr_pos_eq_autCountDiscr_even :
    autCountDiscr n S 0 X = autCountDiscr n {c ∈ S | Even c.nrComplexPlaces} (-X) X :=
  autCountDiscr_eq_of_discrClasses_eq n (discrClasses_pos_eq_discrClasses_even n S X)

/-- Odd signatures give the negative part of the weighted count. -/
theorem autCountDiscr_neg_eq_autCountDiscr_odd :
    autCountDiscr n S (-X) 0 = autCountDiscr n {c ∈ S | Odd c.nrComplexPlaces} (-X) X :=
  autCountDiscr_eq_of_discrClasses_eq n (discrClasses_neg_eq_discrClasses_odd n S X)

/-- Splitting the weighted absolute count by discriminant sign preserves the total weight. -/
theorem autCountDiscr_eq_add :
    autCountDiscr n S (-X) X = autCountDiscr n S 0 X + autCountDiscr n S (-X) 0 := by
  rw [autCountDiscr_pos_eq_autCountDiscr_even, autCountDiscr_neg_eq_autCountDiscr_odd,
    ← autCountDiscr_union_of_disjoint, ← sep_or,
    sep_eq_self_iff_mem_true.mpr (fun _ _ ↦ Nat.even_or_odd _)]
  exact fun _ _ he ho ↦ Nat.not_even_iff_odd.mpr ho.2 he.2

/-- The rational field has weight one and is the only possible contribution in degree one. -/
theorem autCountDiscr_one [Decidable (FiniteExtensionClass.self ℚ ∈ S ∧ a < 1 ∧ 1 < b)] :
    autCountDiscr 1 S a b =
      if FiniteExtensionClass.self ℚ ∈ S ∧ a < 1 ∧ 1 < b then 1 else 0 := by
  classical
  rw [autCountDiscr_eq_sum, Finset.sum_eq_ite (FiniteExtensionClass.self ℚ)]
  · simp
  · intro c hc hne
    exact (hne (FiniteExtensionClass.finrank_eq_one_iff.mp
      ((finite_discrClasses 1 S a b).mem_toFinset.mp hc).2.1)).elim

/-- Multiplication by the degree replaces each reciprocal weight by the number of
embedded copies. -/
theorem mul_autCountDiscr :
    n * autCountDiscr n S a b =
      ∑ c ∈ (finite_discrClasses n S a b).toFinset, (c.autWeight : ℚ) := by
  rw [autCountDiscr_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hn := ((finite_discrClasses n S a b).mem_toFinset.mp hc).2.1
  rw [← div_eq_mul_inv, div_eq_iff (by exact_mod_cast c.natCardAut_ne_zero)]
  exact_mod_cast (c.autWeight_mul_natCardAut.trans hn).symm

/-- Sum of the embedded multiplicities, divided by the degree. -/
theorem autCountDiscr_eq_sum_div :
    autCountDiscr n S a b =
      (∑ c ∈ (finite_discrClasses n S a b).toFinset, (c.autWeight : ℚ)) / n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [eq_div_iff (by exact_mod_cast hn), mul_comm, mul_autCountDiscr]

variable (A : Type*) [Field A] [CharZero A] [IsSepClosed A]

/-- Over an algebraic closure, the embedded fields above the selected classes are counted
by the sum of the automorphism weights. -/
theorem ncard_preimage_discrClasses :
    (Embedded.toFiniteExtensionClass ⁻¹' discrClasses n S a b : Set (Embedded A)).ncard =
      ∑ c ∈ (finite_discrClasses n S a b).toFinset, c.autWeight := by
  rw [ncard_toFiniteExtensionClass_preimage,
    finsum_mem_eq_finite_toFinset_sum _ (finite_discrClasses n S a b)]

/-- The degree times the weighted count on a signed interval is the number of embedded fields
above the selected classes. -/
theorem mul_autCountDiscr_eq_ncard_preimage :
    n * autCountDiscr n S a b =
      (Embedded.toFiniteExtensionClass ⁻¹' discrClasses n S a b : Set (Embedded A)).ncard := by
  rw [mul_autCountDiscr, ← Nat.cast_sum, ncard_preimage_discrClasses]

/-- In degree two each class has exactly one embedded representative. -/
theorem ncard_preimage_discrClasses_two :
    (Embedded.toFiniteExtensionClass ⁻¹' discrClasses 2 S a b : Set (Embedded A)).ncard =
      countDiscr 2 S a b := by
  rw [ncard_preimage_discrClasses, countDiscr_eq_ncard,
    ncard_eq_toFinset_card _ (finite_discrClasses 2 S a b)]
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun c hc ↦
    FiniteExtensionClass.autWeight_eq_one_of_finrank_eq_two c.isSeparable
      ((finite_discrClasses 2 S a b).mem_toFinset.mp hc).2.1

/-- **Quadratic fields.** Every quadratic field is Galois, so counting classes in degree two
counts the embedded quadratic fields with the same restrictions. -/
theorem countDiscr_two :
    countDiscr 2 S a b =
      {K : Embedded A | K.toFiniteExtensionClass ∈ S ∧ Module.finrank ℚ K.val = 2 ∧
        a < NumberField.discr K.val ∧ (NumberField.discr K.val : ℝ) < b}.ncard := by
  rw [← ncard_preimage_discrClasses_two (A := A)]
  congr 1
  ext K
  simp only [mem_preimage, mem_discrClasses, mem_ofPred_eq,
    Embedded.finrank_toFiniteExtensionClass, Embedded.discr_toFiniteExtensionClass]

/-- The degree times the weighted absolute count equals the strict embedded count.
This applies with an arbitrary restriction on the isomorphism class. -/
theorem mul_autCountDiscr_eq_countLT :
    n * autCountDiscr n S (-X) X =
      ((embeddedFamily A).countLT
        {K ∈ ofDegree A n | K.toFiniteExtensionClass ∈ S} X : ℚ) := by
  rw [mul_autCountDiscr_eq_ncard_preimage (A := A), ArithmeticFamily.countLT_eq_ncard]
  congr 2
  ext K
  rw [mem_preimage, mem_discrClasses, ← and_assoc, ← abs_lt, ← height_isoFamily,
    height_isoFamily_toFiniteExtensionClass, Embedded.finrank_toFiniteExtensionClass]
  simp only [mem_ofPred_eq, mem_ofDegree, and_comm]

end NumberFieldFamily

end TauCeti
