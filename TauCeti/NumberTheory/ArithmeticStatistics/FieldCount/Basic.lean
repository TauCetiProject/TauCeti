/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.NumberFieldFamily
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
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
  count. Multiplying by the degree counts embedded fields in an algebraic closure, using
  `NumberFieldFamily.natCard_fiber_toFiniteExtensionClass`. In degree two even the
  unweighted count agrees with the embedded count.
-/

public section
noncomputable section

namespace TauCeti

namespace FiniteExtensionClass

/-- Signed absolute discriminant of a number field up to isomorphism. -/
def discr (c : FiniteExtensionClass ℚ) : ℤ :=
  c.lift (fun K _ _ _ ↦ haveI := NumberField.of_module_finite ℚ K; NumberField.discr K)
    fun K L _ _ _ _ _ _ e ↦ by
      have := NumberField.of_module_finite ℚ K
      have := NumberField.of_module_finite ℚ L
      exact NumberField.discr_eq_discr_of_ringEquiv _ e.toRingEquiv

/-- The signed discriminant of a class can be computed on any representative. -/
@[simp]
theorem discr_mk (K : Type*) [Field K] [NumberField K] :
    (mk ℚ K).discr = NumberField.discr K := by
  obtain ⟨L, _, _, _, hL⟩ := exists_mk (mk ℚ K)
  obtain ⟨e⟩ := (mk_eq_mk_iff K L).mp hL
  have := NumberField.of_module_finite ℚ L
  rw [hL, discr, lift_mk, NumberField.discr_eq_discr_of_ringEquiv _ e.toRingEquiv]

@[simp]
theorem discr_self : (self ℚ).discr = 1 := by
  rw [self_def, discr_mk, NumberField.discr_rat]

@[simp]
theorem discr_ne_zero (c : FiniteExtensionClass ℚ) : c.discr ≠ 0 := by
  induction c using induction_on_intermediateField with
  | h K =>
    have := NumberField.of_module_finite ℚ K
    rw [discr_mk]
    exact NumberField.discr_ne_zero K

/-- Number of conjugate pairs of nonreal embeddings of a number field up to isomorphism. -/
def nrComplexPlaces (c : FiniteExtensionClass ℚ) : ℕ :=
  (c.finrank - c.lift (fun K _ _ _ ↦ Nat.card (K →ₐ[ℚ] ℝ))
    (fun _ _ _ _ _ _ _ _ e ↦ Nat.card_congr (e.arrowCongr AlgEquiv.refl))) / 2

/-- The signature statistic agrees with the number of complex places of a representative. -/
@[simp]
theorem nrComplexPlaces_mk (K : Type*) [Field K] [NumberField K] :
    (mk ℚ K).nrComplexPlaces = NumberField.InfinitePlace.nrComplexPlaces K := by
  obtain ⟨L, _, _, _, hL⟩ := exists_mk (mk ℚ K)
  obtain ⟨e⟩ := (mk_eq_mk_iff K L).mp hL
  rw [nrComplexPlaces, finrank_mk, hL, lift_mk,
    ← Nat.card_congr (e.arrowCongr (AlgEquiv.refl : ℝ ≃ₐ[ℚ] ℝ)),
    ← Nat.card_congr (RingHom.equivRatAlgHom K ℝ),
    NumberField.InfinitePlace.natCard_ringHom_real]
  exact NumberField.InfinitePlace.finrank_sub_nrRealPlaces_div_two_eq_nrComplexPlaces K

/-- Each complex place accounts for two embeddings. -/
theorem nrComplexPlaces_le (c : FiniteExtensionClass ℚ) :
    c.nrComplexPlaces ≤ c.finrank / 2 :=
  Nat.div_le_div_right (Nat.sub_le _ _)

/-- Brill's sign rule for a number field class. -/
theorem even_nrComplexPlaces_iff (c : FiniteExtensionClass ℚ) :
    Even c.nrComplexPlaces ↔ 0 < c.discr := by
  induction c using induction_on_intermediateField with
  | h K =>
    have := NumberField.of_module_finite ℚ K
    rw [nrComplexPlaces_mk, discr_mk]
    exact NumberField.InfinitePlace.even_nrComplexPlaces_iff_zero_lt_discr K

/-- Negative discriminants correspond precisely to odd numbers of complex places. -/
theorem odd_nrComplexPlaces_iff (c : FiniteExtensionClass ℚ) :
    Odd c.nrComplexPlaces ↔ c.discr < 0 := by
  rw [← Nat.not_even_iff_odd, even_nrComplexPlaces_iff, not_lt]
  exact ⟨fun h ↦ h.lt_of_ne c.discr_ne_zero, le_of_lt⟩

end FiniteExtensionClass

namespace NumberFieldFamily

open Set

variable (n : ℕ) (S : Set (FiniteExtensionClass ℚ)) (a b X : ℝ)

/-- The class height forgets just the sign of the discriminant. -/
theorem height_isoFamily (c : FiniteExtensionClass ℚ) :
    isoFamily.height c = |(c.discr : ℝ)| := by
  induction c using FiniteExtensionClass.induction_on_intermediateField with
  | h K =>
    have := NumberField.of_module_finite ℚ K
    rw [height_isoFamily_mk, FiniteExtensionClass.discr_mk]

/-- Degree-`n` classes in `S` whose signed discriminants lie strictly between `a` and `b`. -/
def discrClasses : Set (FiniteExtensionClass ℚ) :=
  {c ∈ S | c.finrank = n ∧ (c.discr : ℝ) ∈ Ioo a b}

@[simp]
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

/-- Enlarging both the family and the open interval can only increase the count. -/
theorem countDiscr_mono {S T : Set (FiniteExtensionClass ℚ)} {a b a' b' : ℝ}
    (hST : S ⊆ T) (h : Ioo a b ⊆ Ioo a' b') :
    countDiscr n S a b ≤ countDiscr n T a' b' :=
  ncard_le_ncard (fun _ hc ↦ ⟨hST hc.1, hc.2.1, h hc.2.2⟩) (finite_discrClasses n T a' b')

/-- Only agreement in degree `n` matters for a degree-`n` count. -/
theorem countDiscr_congr {S T : Set (FiniteExtensionClass ℚ)}
    (h : ∀ c : FiniteExtensionClass ℚ, c.finrank = n → (c ∈ S ↔ c ∈ T)) :
    countDiscr n S a b = countDiscr n T a b := by
  unfold countDiscr
  congr 1
  ext c
  simp only [mem_discrClasses]
  grind

/-- Disjoint restrictions give additive counts. -/
theorem countDiscr_union_of_disjoint {S T : Set (FiniteExtensionClass ℚ)} (h : Disjoint S T) :
    countDiscr n (S ∪ T) a b = countDiscr n S a b + countDiscr n T a b := by
  have hd : Disjoint (discrClasses n S a b) (discrClasses n T a b) :=
    h.mono (sep_subset _ _) (sep_subset _ _)
  simp only [countDiscr_eq_ncard]
  rw [← ncard_union_eq hd (finite_discrClasses ..) (finite_discrClasses ..)]
  congr 1
  ext c
  simp [or_and_right]

/-- Partition the field count by the number of complex places. -/
theorem countDiscr_eq_sum_nrComplexPlaces :
    countDiscr n S a b = ∑ r ∈ Finset.range (n / 2 + 1),
      countDiscr n (S ∩ {c | c.nrComplexPlaces = r}) a b := by
  classical
  let t := (finite_discrClasses n S a b).toFinset
  have h : MapsTo FiniteExtensionClass.nrComplexPlaces (↑t : Set _)
      ↑(Finset.range (n / 2 + 1)) := by
    intro c hc
    have hn := ((finite_discrClasses n S a b).mem_toFinset.mp hc).2.1
    simpa [hn] using c.nrComplexPlaces_le
  rw [countDiscr_eq_ncard, ncard_eq_toFinset_card _ (finite_discrClasses n S a b),
    Finset.card_eq_sum_card_fiberwise h]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← ncard_coe_finset, countDiscr_eq_ncard]
  congr 1
  ext c
  simp only [t, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, mem_discrClasses,
    mem_inter_iff, mem_ofPred_eq]
  tauto

/-- A symmetric interval gives the strict count ordered by absolute discriminant. -/
theorem countDiscr_eq_countLT :
    countDiscr n S (-X) X = isoFamily.countLT {c ∈ S | c.finrank = n} X := by
  rw [countDiscr_eq_ncard, ArithmeticFamily.countLT_eq_ncard]
  congr 1
  ext c
  simp only [mem_discrClasses, mem_ofPred_eq, height_isoFamily, abs_lt, and_assoc]

/-- The positive half of the absolute count selects even numbers of complex places. -/
theorem countDiscr_pos_eq_countLT :
    countDiscr n S 0 X =
      isoFamily.countLT {c ∈ S | c.finrank = n ∧ Even c.nrComplexPlaces} X := by
  rw [countDiscr_eq_ncard, ArithmeticFamily.countLT_eq_ncard]
  congr 1
  ext c
  simp only [mem_discrClasses, mem_ofPred_eq, height_isoFamily, abs_lt,
    FiniteExtensionClass.even_nrComplexPlaces_iff, ← Int.cast_pos (R := ℝ)]
  grind

/-- The negative half of the absolute count selects odd numbers of complex places. -/
theorem countDiscr_neg_eq_countLT :
    countDiscr n S (-X) 0 =
      isoFamily.countLT {c ∈ S | c.finrank = n ∧ Odd c.nrComplexPlaces} X := by
  rw [countDiscr_eq_ncard, ArithmeticFamily.countLT_eq_ncard]
  congr 1
  ext c
  simp only [mem_discrClasses, mem_ofPred_eq, height_isoFamily, abs_lt,
    FiniteExtensionClass.odd_nrComplexPlaces_iff, ← Int.cast_lt_zero (R := ℝ)]
  grind

/-- Restricting to odd signatures in the symmetric interval recovers the negative count. -/
theorem countDiscr_neg_eq_countDiscr_odd :
    countDiscr n S (-X) 0 = countDiscr n {c ∈ S | Odd c.nrComplexPlaces} (-X) X := by
  rw [countDiscr_neg_eq_countLT, countDiscr_eq_countLT]
  congr 1
  ext c
  simp only [mem_ofPred_eq]
  tauto

/-- Splitting the absolute count by sign loses no field at zero. -/
theorem countDiscr_eq_add :
    countDiscr n S (-X) X = countDiscr n S 0 X + countDiscr n S (-X) 0 := by
  rw [countDiscr_eq_countLT, countDiscr_pos_eq_countLT, countDiscr_neg_eq_countLT,
    ← ArithmeticFamily.countLT_union_of_disjoint]
  · congr 1
    ext c
    simp only [mem_union, mem_ofPred_eq, ← Nat.not_even_iff_odd]
    tauto
  · rw [disjoint_left]
    rintro c ⟨_, _, he⟩ ⟨_, _, ho⟩
    exact Nat.not_even_iff_odd.mpr ho he

open scoped Classical in
/-- In degree one only the rational field can contribute, at discriminant one. -/
theorem countDiscr_one :
    countDiscr 1 S a b =
      if FiniteExtensionClass.self ℚ ∈ S ∧ a < 1 ∧ 1 < b then 1 else 0 := by
  have h : discrClasses 1 S a b =
      {c | c = FiniteExtensionClass.self ℚ ∧ c ∈ S ∧ a < 1 ∧ 1 < b} := by
    ext c
    simp only [mem_discrClasses, FiniteExtensionClass.finrank_eq_one_iff, mem_ofPred_eq]
    by_cases hc : c = FiniteExtensionClass.self ℚ <;> simp [hc]
  rw [countDiscr_eq_ncard, h]
  split
  · rw [ncard_eq_one]
    exact ⟨_, eq_singleton_iff_unique_mem.mpr ⟨⟨rfl, by assumption⟩, fun _ hc ↦ hc.1⟩⟩
  · refine ncard_eq_zero_iff.mpr (.inl (Set.eq_empty_of_forall_notMem ?_))
    rintro c ⟨rfl, hc⟩
    contradiction

/-- The reciprocal-automorphism weighted count in an open discriminant interval.
For a non-Galois cubic field the summand is one and its embedded multiplicity is three. -/
def autCountDiscr : ℚ :=
  ∑ c ∈ (finite_discrClasses n S a b).toFinset, (c.natCardAut : ℚ)⁻¹

theorem autCountDiscr_eq_sum :
    autCountDiscr n S a b =
      ∑ c ∈ (finite_discrClasses n S a b).toFinset, (c.natCardAut : ℚ)⁻¹ := (rfl)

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
  · subst n
    simp [autCountDiscr, Finset.sum_eq_zero, mem_discrClasses]
  rw [eq_div_iff (by exact_mod_cast hn), mul_comm, mul_autCountDiscr]

variable (A : Type*) [Field A] [CharZero A] [IsSepClosed A]

/-- Over an algebraic closure, the embedded fields above the selected classes are counted
by the sum of the automorphism weights. -/
theorem ncard_preimage_discrClasses :
    (Embedded.toFiniteExtensionClass ⁻¹' discrClasses n S a b : Set (Embedded A)).ncard =
      ∑ c ∈ (finite_discrClasses n S a b).toFinset, c.autWeight := by
  rw [ncard_preimage_eq_sum_ncard_preimage_singleton _
    (finite_discrClasses n S a b) (fun c _ ↦ Filter.TendstoCofinite.finite_preimage_singleton _ c)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Nat.card_coe_set_eq]
  exact natCard_fiber_toFiniteExtensionClass c

/-- In degree two each class has exactly one embedded representative. -/
theorem ncard_preimage_discrClasses_two :
    (Embedded.toFiniteExtensionClass ⁻¹' discrClasses 2 S a b : Set (Embedded A)).ncard =
      countDiscr 2 S a b := by
  rw [ncard_preimage_discrClasses, countDiscr_eq_ncard,
    ncard_eq_toFinset_card _ (finite_discrClasses 2 S a b)]
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl ?_
  intro c hc
  have hn := ((finite_discrClasses 2 S a b).mem_toFinset.mp hc).2.1
  clear hc
  induction c using FiniteExtensionClass.induction_on with
  | h L =>
    rw [FiniteExtensionClass.finrank_mk] at hn
    exact FiniteExtensionClass.autWeight_mk_of_finrank_eq_two L hn

/-- The degree times the weighted absolute count equals the strict embedded count.
This applies with an arbitrary restriction on the isomorphism class. -/
theorem mul_autCountDiscr_eq_countLT :
    n * autCountDiscr n S (-X) X =
      ((embeddedFamily A).countLT
        {K ∈ ofDegree A n | K.toFiniteExtensionClass ∈ S} X : ℚ) := by
  rw [mul_autCountDiscr, ← Nat.cast_sum, ← ncard_preimage_discrClasses (A := A),
    ArithmeticFamily.countLT_eq_ncard]
  congr 2
  ext K
  rw [mem_preimage, mem_discrClasses, ← and_assoc, ← abs_lt, ← height_isoFamily,
    height_isoFamily_toFiniteExtensionClass, Embedded.finrank_toFiniteExtensionClass]
  simp only [mem_ofPred_eq, mem_ofDegree, and_comm]

end NumberFieldFamily

end TauCeti
