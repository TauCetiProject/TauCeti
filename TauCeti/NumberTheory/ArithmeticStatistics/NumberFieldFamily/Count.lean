/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.ArithmeticStatistics.NumberFieldFamily.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Transport

/-!
# Counting number fields in a signed discriminant interval

For `n ≥ 1`, a predicate `P` on number fields up to `ℚ`-isomorphism and reals `ξ < η`, the
*number field counting function* `N_n(P; ξ, η)` is the number of isomorphism classes of number
fields `K` of degree `n` with `ξ < Disc(K) < η` and `P(K)`, where `Disc(K)` is the *signed*
discriminant. These are the counts in the theorems of Davenport–Heilbronn and
Bhargava–Shankar–Tsimerman on cubic fields and of Bhargava on quartic and quintic fields, which
count fields up to isomorphism and treat positive and negative discriminants separately.

A predicate invariant under `ℚ`-algebra isomorphism is the same thing as a predicate on the type
`TauCeti.FiniteExtensionClass ℚ` of isomorphism classes (`TauCeti.FiniteExtensionClass.lift`), so
the predicates here are predicates on classes. The signed discriminant and the number `r₂` of
complex places are isomorphism invariants, and descend to classes. The sign of the discriminant is
`(-1) ^ r₂` (`NumberField.sign_discr`), so the classes with negative discriminant are exactly those
with `r₂` odd.

The counted classes have height `|Disc(K)| ≤ max |ξ| |η|` in the family
`TauCeti.NumberFieldFamily.isoFamily`, so there are finitely many by Hermite's theorem. Since the
discriminant never vanishes, the classes with `|Disc(K)| < X` are counted by the two signed
intervals `(0, X)` and `(-X, 0)`, and these are the strict counts `countLT` of the subfamilies of
`isoFamily` split by the parity of `r₂`.

Classes, not embedded fields, are counted: a non-Galois cubic field has three conjugate copies in
an algebraic closure of `ℚ` but is counted once. The *automorphism-weighted count*
`N_n^{Aut}(P; ξ, η)` gives each class the rational weight `1 / #Aut(K/ℚ)`, and
`n · N_n^{Aut}(P; ξ, η)` is the number of embedded fields `K ⊆ AlgebraicClosure ℚ` of degree `n`
with `ξ < Disc(K) < η` and `P(K)`. Quadratic fields are Galois, so `N₂` counts embedded quadratic
fields.

## Main definitions

* `TauCeti.FiniteExtensionClass.discr`: the signed discriminant of a class of number fields.
* `TauCeti.FiniteExtensionClass.nrComplexPlaces`: the number `r₂` of complex places of a class.
* `TauCeti.NumberFieldFamily.fieldCountSet`: the classes counted by `N_n(P; ξ, η)`.
* `TauCeti.NumberFieldFamily.fieldCount`: the number field counting function `N_n(P; ξ, η)`.
* `TauCeti.NumberFieldFamily.autWeightedFieldCount`: the automorphism-weighted count
  `N_n^{Aut}(P; ξ, η)`.

## Main results

* `TauCeti.NumberFieldFamily.finite_fieldCountSet`: `N_n(P; ξ, η)` counts a finite set.
* `TauCeti.NumberFieldFamily.fieldCount_mono` and `TauCeti.NumberFieldFamily.fieldCount_or`:
  monotonicity, and additivity over disjoint predicates.
* `TauCeti.NumberFieldFamily.fieldCount_eq_sum_nrComplexPlaces`: the decomposition by signature,
  and `TauCeti.NumberFieldFamily.fieldCount_eq_add_fieldCount`: the splitting at discriminant `0`.
* `TauCeti.NumberFieldFamily.fieldCount_zero_eq_countLT`,
  `TauCeti.NumberFieldFamily.fieldCount_neg_zero_eq_countLT` and
  `TauCeti.NumberFieldFamily.fieldCount_neg_eq_countLT`: the strict counts of `isoFamily` at
  cutoff `X` are `N_n^+(P; X) = N_n(P; 0, X)`, `N_n^-(P; X) = N_n(P; -X, 0)` and
  `N_n(P; X) = N_n(P; -X, X)`.
* `TauCeti.NumberFieldFamily.natCast_mul_autWeightedFieldCount` and
  `TauCeti.NumberFieldFamily.natCast_mul_autWeightedFieldCount_add`: `n · N_n^{Aut}` counts
  embedded fields, in a signed interval and below an absolute cutoff.
* `TauCeti.NumberFieldFamily.fieldCount_two`: `N₂` counts embedded quadratic fields.
* `TauCeti.NumberFieldFamily.fieldCount_one`: the only number field of degree one is `ℚ`.

## References

* M. Bhargava, A. Shankar, J. Tsimerman, *On the Davenport–Heilbronn theorems and second order
  terms*, Invent. Math. 193 (2013), Theorem 1.
* M. Bhargava, A. Shankar, X. Wang, *Geometry-of-numbers methods over global fields I:
  Prehomogeneous vector spaces*, arXiv:1512.03035, Theorem 1.
-/

public section

namespace TauCeti

open Module NumberField

namespace FiniteExtensionClass

/-- Induction principle for classes of number fields: it suffices to prove a property for the
classes `mk ℚ L` of number fields `L`, with their canonical `ℚ`-algebra structure. -/
@[elab_as_elim]
theorem induction_on_numberField {motive : FiniteExtensionClass ℚ → Prop}
    (c : FiniteExtensionClass ℚ) (h : ∀ (L : Type) [Field L] [NumberField L], motive (mk ℚ L)) :
    motive c :=
  c.induction_on fun L _ _ _ ↦ by
    have := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
    obtain rfl : ‹Algebra ℚ L› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    have := NumberField.of_module_finite ℚ L
    exact h L

/-- The **signed discriminant** `Disc(K) ∈ ℤ` of a class of number fields. -/
noncomputable def discr (c : FiniteExtensionClass ℚ) : ℤ :=
  c.lift (fun L _ _ _ ↦ haveI := NumberField.of_module_finite ℚ L; NumberField.discr L)
    fun L₁ L₂ _ _ _ _ _ _ e ↦ by
      have := NumberField.of_module_finite ℚ L₁
      have := NumberField.of_module_finite ℚ L₂
      exact discr_eq_discr_of_ringEquiv _ e.toRingEquiv

/-- The discriminant of the class of a number field `L` is `Disc(L)`. -/
@[simp]
theorem discr_mk (L : Type*) [Field L] [NumberField L] :
    (mk ℚ L).discr = NumberField.discr L := by
  obtain ⟨M, _, _, _, hM⟩ := exists_mk (mk ℚ L)
  obtain ⟨e⟩ := (mk_eq_mk_iff L M).1 hM
  have := NumberField.of_module_finite ℚ M
  rw [hM, discr, lift_mk, discr_eq_discr_of_ringEquiv _ e.toRingEquiv]

/-- The class of `ℚ` has discriminant `1`. -/
@[simp]
theorem discr_self : (self ℚ).discr = 1 := by
  rw [self_def, discr_mk, discr_rat]

/-- The discriminant of a number field is nonzero. -/
theorem discr_ne_zero (c : FiniteExtensionClass ℚ) : c.discr ≠ 0 := by
  induction c using induction_on_numberField with
  | h L => rw [discr_mk]; exact NumberField.discr_ne_zero L

/-- The number `r₂` of **complex places** of a class of number fields. -/
noncomputable def nrComplexPlaces (c : FiniteExtensionClass ℚ) : ℕ :=
  c.lift (fun L _ _ _ ↦ haveI := NumberField.of_module_finite ℚ L; InfinitePlace.nrComplexPlaces L)
    fun L₁ L₂ _ _ _ _ _ _ e ↦ by
      have := NumberField.of_module_finite ℚ L₁
      have := NumberField.of_module_finite ℚ L₂
      classical
      exact Fintype.card_congr <| (InfinitePlace.equivOfRingEquiv e.toRingEquiv).subtypeEquiv
        fun w ↦ (InfinitePlace.isComplex_equivOfRingEquiv_iff _ w).symm

/-- The number of complex places of the class of a number field `L` is that of `L`. -/
@[simp]
theorem nrComplexPlaces_mk (L : Type*) [Field L] [NumberField L] :
    (mk ℚ L).nrComplexPlaces = InfinitePlace.nrComplexPlaces L := by
  obtain ⟨M, _, _, _, hM⟩ := exists_mk (mk ℚ L)
  obtain ⟨e⟩ := (mk_eq_mk_iff L M).1 hM
  have := NumberField.of_module_finite ℚ M
  rw [hM, nrComplexPlaces, lift_mk]
  classical
  exact Fintype.card_congr <| (InfinitePlace.equivOfRingEquiv e.symm.toRingEquiv).subtypeEquiv
    fun w ↦ (InfinitePlace.isComplex_equivOfRingEquiv_iff _ w).symm

/-- The class of `ℚ` has no complex place. -/
@[simp]
theorem nrComplexPlaces_self : (self ℚ).nrComplexPlaces = 0 := by
  rw [self_def, nrComplexPlaces_mk]
  exact InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)

/-- A number field of degree `n` has at most `n / 2` complex places, since `r₁ + 2 r₂ = n`. -/
theorem nrComplexPlaces_le_finrank_div_two (c : FiniteExtensionClass ℚ) :
    c.nrComplexPlaces ≤ c.finrank / 2 := by
  induction c using induction_on_numberField with
  | h L =>
    rw [nrComplexPlaces_mk, finrank_mk, ← InfinitePlace.card_add_two_mul_card_eq_rank]
    omega

/-- Quadratic fields are Galois, so a class of degree two has weight `1`. -/
theorem autWeight_eq_one_of_finrank_eq_two {c : FiniteExtensionClass ℚ} (hc : c.finrank = 2) :
    c.autWeight = 1 := by
  induction c using FiniteExtensionClass.induction_on with
  | h L =>
    rw [finrank_mk] at hc
    exact autWeight_mk_of_finrank_eq_two L hc

/-- **Sign of the discriminant.** `sign Disc(K) = (-1) ^ r₂(K)`. -/
theorem sign_discr (c : FiniteExtensionClass ℚ) : c.discr.sign = (-1) ^ c.nrComplexPlaces := by
  induction c using induction_on_numberField with
  | h L => rw [discr_mk, nrComplexPlaces_mk, NumberField.sign_discr]

/-- A number field has positive discriminant exactly when `r₂` is even. -/
theorem discr_pos_iff (c : FiniteExtensionClass ℚ) : 0 < c.discr ↔ Even c.nrComplexPlaces := by
  rw [← Int.sign_eq_one_iff_pos, sign_discr, neg_one_pow_eq_one_iff_even (by decide)]

/-- A number field has negative discriminant exactly when `r₂` is odd. -/
theorem discr_neg_iff (c : FiniteExtensionClass ℚ) : c.discr < 0 ↔ Odd c.nrComplexPlaces := by
  rw [← Nat.not_even_iff_odd, ← discr_pos_iff, not_lt, le_iff_lt_or_eq]
  exact (or_iff_left c.discr_ne_zero).symm

end FiniteExtensionClass

namespace NumberFieldFamily

open FiniteExtensionClass

/-- The height of a class in `isoFamily` is the absolute value of its discriminant. -/
theorem height_isoFamily (c : FiniteExtensionClass ℚ) :
    isoFamily.height c = |(c.discr : ℝ)| := by
  induction c using induction_on_numberField with
  | h L => rw [height_isoFamily_mk, discr_mk]

/-- **The classes counted by `N_n(P; ξ, η)`**: the classes of number fields `K` of degree `n` with
`ξ < Disc(K) < η` and `P(K)`, for the signed discriminant `Disc(K)`. -/
def fieldCountSet (n : ℕ) (P : FiniteExtensionClass ℚ → Prop) (ξ η : ℝ) :
    Set (FiniteExtensionClass ℚ) :=
  {c | c.finrank = n ∧ ξ < c.discr ∧ (c.discr : ℝ) < η ∧ P c}

/-- Membership in the counted set of classes. -/
@[simp]
theorem mem_fieldCountSet {n : ℕ} {P : FiniteExtensionClass ℚ → Prop} {ξ η : ℝ}
    {c : FiniteExtensionClass ℚ} :
    c ∈ fieldCountSet n P ξ η ↔ c.finrank = n ∧ ξ < c.discr ∧ (c.discr : ℝ) < η ∧ P c :=
  Iff.rfl

/-- The classes counted by `N_n(P; ξ, η)` have height at most `max |ξ| |η|` in `isoFamily`. -/
theorem fieldCountSet_subset (n : ℕ) (P : FiniteExtensionClass ℚ → Prop) (ξ η : ℝ) :
    fieldCountSet n P ξ η ⊆ {c | isoFamily.height c ≤ max |ξ| |η|} := by
  rintro c ⟨-, hξ, hη, -⟩
  rw [Set.mem_ofPred_eq, height_isoFamily, abs_le]
  constructor
  · exact (neg_le.mpr ((neg_le_abs ξ).trans (le_max_left _ _))).trans hξ.le
  · exact hη.le.trans ((le_abs_self η).trans (le_max_right _ _))

/-- **Finiteness of the field count**, by Hermite's theorem. -/
theorem finite_fieldCountSet (n : ℕ) (P : FiniteExtensionClass ℚ → Prop) (ξ η : ℝ) :
    (fieldCountSet n P ξ η).Finite :=
  (isoFamily.finite_height_le _).subset (fieldCountSet_subset n P ξ η)

/-- **The number field counting function** `N_n(P; ξ, η)`: the number of isomorphism classes of
number fields `K` of degree `n` with signed discriminant `ξ < Disc(K) < η` and `P(K)`. -/
noncomputable def fieldCount (n : ℕ) (P : FiniteExtensionClass ℚ → Prop) (ξ η : ℝ) : ℕ :=
  (fieldCountSet n P ξ η).ncard

/-- Unfold `fieldCount` as the cardinality of the counted set of classes. -/
theorem fieldCount_def (n : ℕ) (P : FiniteExtensionClass ℚ → Prop) (ξ η : ℝ) :
    fieldCount n P ξ η = (fieldCountSet n P ξ η).ncard := (rfl)

variable {n : ℕ} {P P' : FiniteExtensionClass ℚ → Prop} {ξ η ξ' η' : ℝ}

/-- `N_n(P; ξ, η)` is monotone in the predicate and in the interval. -/
theorem fieldCount_mono (hP : ∀ c, P c → P' c) (hξ : ξ' ≤ ξ) (hη : η ≤ η') :
    fieldCount n P ξ η ≤ fieldCount n P' ξ' η' :=
  Set.ncard_le_ncard (fun _ ⟨hn, h₁, h₂, h₃⟩ ↦ ⟨hn, hξ.trans_lt h₁, h₂.trans_le hη, hP _ h₃⟩)
    (finite_fieldCountSet n P' ξ' η')

/-- `N_n(P; ξ, η)` depends only on the values of `P` on classes of degree `n`. -/
theorem fieldCount_congr (h : ∀ c : FiniteExtensionClass ℚ, c.finrank = n → (P c ↔ P' c)) :
    fieldCount n P ξ η = fieldCount n P' ξ η := by
  rw [fieldCount_def, fieldCount_def]
  congr 1
  ext c
  simp only [mem_fieldCountSet]
  grind

/-- `N_n(P ∨ P'; ξ, η) = N_n(P; ξ, η) + N_n(P'; ξ, η)` for disjoint predicates. -/
theorem fieldCount_or (h : ∀ c, P c → ¬P' c) :
    fieldCount n (fun c ↦ P c ∨ P' c) ξ η = fieldCount n P ξ η + fieldCount n P' ξ η := by
  have hdisj : Disjoint (fieldCountSet n P ξ η) (fieldCountSet n P' ξ η) :=
    Set.disjoint_left.mpr fun c hc hc' ↦ h c hc.2.2.2 hc'.2.2.2
  rw [fieldCount_def, fieldCount_def, fieldCount_def, ← Set.ncard_union_eq hdisj
    (finite_fieldCountSet _ _ _ _) (finite_fieldCountSet _ _ _ _)]
  congr 1
  ext c
  simp only [mem_fieldCountSet, Set.mem_union]
  grind

/-- **Decomposition by signature.** `N_n(P; ξ, η) = ∑_{r₂ = 0}^{⌊n/2⌋} N_n(P ∧ r₂(K) = r₂; ξ, η)`.
-/
theorem fieldCount_eq_sum_nrComplexPlaces :
    fieldCount n P ξ η = ∑ r ∈ Finset.range (n / 2 + 1),
      fieldCount n (fun c ↦ P c ∧ c.nrComplexPlaces = r) ξ η := by
  classical
  rw [fieldCount_def, Set.ncard_eq_toFinset_card _ (finite_fieldCountSet n P ξ η),
    Finset.card_eq_sum_card_fiberwise (f := FiniteExtensionClass.nrComplexPlaces)
      (t := Finset.range (n / 2 + 1)) fun c hc ↦ by
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset, mem_fieldCountSet] at hc
        exact Finset.mem_range_succ_iff.mpr (hc.1 ▸ c.nrComplexPlaces_le_finrank_div_two)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [fieldCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext c
  simp only [Finset.coe_filter, Set.Finite.mem_toFinset, mem_fieldCountSet, Set.mem_ofPred_eq]
  grind

/-- `N_n(P; ξ, η) = N_n(P; ξ, 0) + N_n(P; 0, η)` for `ξ ≤ 0 ≤ η`, since no discriminant is zero. -/
theorem fieldCount_eq_add_fieldCount (hξ : ξ ≤ 0) (hη : 0 ≤ η) :
    fieldCount n P ξ η = fieldCount n P ξ 0 + fieldCount n P 0 η := by
  have hdisj : Disjoint (fieldCountSet n P ξ 0) (fieldCountSet n P 0 η) :=
    Set.disjoint_left.mpr fun c hc hc' ↦ hc.2.2.1.not_gt hc'.2.1
  rw [fieldCount_def, fieldCount_def, fieldCount_def, ← Set.ncard_union_eq hdisj
    (finite_fieldCountSet _ _ _ _) (finite_fieldCountSet _ _ _ _)]
  congr 1
  ext c
  have hc : (c.discr : ℝ) ≠ 0 := Int.cast_ne_zero.mpr c.discr_ne_zero
  simp only [mem_fieldCountSet, Set.mem_union]
  constructor
  · rintro ⟨hn, h₁, h₂, hP⟩
    rcases hc.lt_or_gt with h | h
    · exact .inl ⟨hn, h₁, h, hP⟩
    · exact .inr ⟨hn, h, h₂, hP⟩
  · rintro (⟨hn, h₁, h₂, hP⟩ | ⟨hn, h₁, h₂, hP⟩)
    · exact ⟨hn, h₁, h₂.trans_le hη, hP⟩
    · exact ⟨hn, hξ.trans_lt h₁, h₂, hP⟩

/-- **Positive discriminants.** `N_n^+(P; X) = N_n(P; 0, X)` is the strict count at cutoff `X`
of the classes of degree `n` satisfying `P` with `r₂` even. -/
theorem fieldCount_zero_eq_countLT (X : ℝ) :
    fieldCount n P 0 X =
      isoFamily.countLT {c | c.finrank = n ∧ P c ∧ Even c.nrComplexPlaces} X := by
  rw [fieldCount_def, isoFamily.countLT_eq_ncard]
  congr 1
  ext c
  simp only [mem_fieldCountSet, Set.mem_ofPred_eq, height_isoFamily, ← discr_pos_iff,
    Int.cast_pos]
  constructor
  · rintro ⟨hn, h₁, h₂, hP⟩
    exact ⟨⟨hn, hP, h₁⟩, by rwa [abs_of_pos (Int.cast_pos.mpr h₁)]⟩
  · rintro ⟨⟨hn, hP, h₁⟩, h₂⟩
    exact ⟨hn, h₁, by rwa [abs_of_pos (Int.cast_pos.mpr h₁)] at h₂, hP⟩

/-- **Negative discriminants.** `N_n^-(P; X) = N_n(P; -X, 0)` is the strict count at cutoff `X` of
the classes of degree `n` satisfying `P` with `r₂` odd. -/
theorem fieldCount_neg_zero_eq_countLT (X : ℝ) :
    fieldCount n P (-X) 0 =
      isoFamily.countLT {c | c.finrank = n ∧ P c ∧ Odd c.nrComplexPlaces} X := by
  rw [fieldCount_def, isoFamily.countLT_eq_ncard]
  congr 1
  ext c
  simp only [mem_fieldCountSet, Set.mem_ofPred_eq, height_isoFamily, ← discr_neg_iff]
  constructor
  · rintro ⟨hn, h₁, h₂, hP⟩
    exact ⟨⟨hn, hP, Int.cast_lt_zero.mp h₂⟩, by rw [abs_of_neg h₂]; linarith⟩
  · rintro ⟨⟨hn, hP, h₁⟩, h₂⟩
    have h₁' : (c.discr : ℝ) < 0 := Int.cast_lt_zero.mpr h₁
    exact ⟨hn, by rw [abs_of_neg h₁'] at h₂; linarith, h₁', hP⟩

/-- **Absolute discriminant count.** `N_n(P; X) = N_n(P; -X, X)` is the strict count at cutoff `X`
of the classes of degree `n` satisfying `P`, that is, of those with `0 < |Disc(K)| < X`. -/
theorem fieldCount_neg_eq_countLT (X : ℝ) :
    fieldCount n P (-X) X = isoFamily.countLT {c | c.finrank = n ∧ P c} X := by
  rw [fieldCount_def, isoFamily.countLT_eq_ncard]
  congr 1
  ext c
  simp only [mem_fieldCountSet, Set.mem_ofPred_eq, height_isoFamily, abs_lt]
  grind

/-- A positive discriminant forces `r₂` even, so `N_n(P ∧ r₂ odd; 0, X) = 0`. -/
theorem fieldCount_zero_odd_eq_zero (X : ℝ) :
    fieldCount n (fun c ↦ P c ∧ Odd c.nrComplexPlaces) 0 X = 0 := by
  rw [fieldCount_def, Set.ncard_eq_zero (finite_fieldCountSet _ _ _ _),
    Set.eq_empty_iff_forall_notMem]
  rintro c ⟨-, h₁, -, -, hodd⟩
  exact Nat.not_even_iff_odd.mpr hodd (c.discr_pos_iff.mp (Int.cast_pos.mp h₁))

/-- **Negative discriminants are odd signatures.** `N_n(P; -X, 0) = N_n(P ∧ r₂ odd; -X, X)`. -/
theorem fieldCount_neg_zero_eq_fieldCount_odd (X : ℝ) :
    fieldCount n P (-X) 0 = fieldCount n (fun c ↦ P c ∧ Odd c.nrComplexPlaces) (-X) X := by
  rw [fieldCount_neg_zero_eq_countLT, fieldCount_neg_eq_countLT]

/-- **Fields of degree one.** The only number field of degree one is `ℚ`, of discriminant `1`. -/
theorem fieldCount_one [Decidable (ξ < 1 ∧ 1 < η ∧ P (self ℚ))] :
    fieldCount 1 P ξ η = if ξ < 1 ∧ 1 < η ∧ P (self ℚ) then 1 else 0 := by
  have h : fieldCountSet 1 P ξ η = {c | c = self ℚ ∧ ξ < 1 ∧ 1 < η ∧ P (self ℚ)} := by
    ext c
    simp only [mem_fieldCountSet, FiniteExtensionClass.finrank_eq_one_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl, h⟩
      simpa using h
    · rintro ⟨rfl, h⟩
      simpa using h
  rw [fieldCount_def, h]
  split_ifs with hc
  · simp [hc]
  · simp [hc]

/-- **The automorphism-weighted count** `N_n^{Aut}(P; ξ, η) = ∑ 1 / #Aut(K/ℚ)`, the sum over the
classes counted by `N_n(P; ξ, η)`. -/
noncomputable def autWeightedFieldCount (n : ℕ) (P : FiniteExtensionClass ℚ → Prop) (ξ η : ℝ) :
    ℚ :=
  ∑ᶠ c ∈ fieldCountSet n P ξ η, (c.natCardAut : ℚ)⁻¹

/-- Unfold `autWeightedFieldCount` as a finite sum over the counted set of classes. -/
theorem autWeightedFieldCount_def (n : ℕ) (P : FiniteExtensionClass ℚ → Prop) (ξ η : ℝ) :
    autWeightedFieldCount n P ξ η = ∑ᶠ c ∈ fieldCountSet n P ξ η, (c.natCardAut : ℚ)⁻¹ := (rfl)

/-- `n · N_n^{Aut}(P; ξ, η) = ∑ w(K)`, the sum of the automorphism weights
`w(K) = n / #Aut(K/ℚ)` over the classes counted by `N_n(P; ξ, η)`. -/
theorem natCast_mul_autWeightedFieldCount_eq_finsum :
    (n : ℚ) * autWeightedFieldCount n P ξ η =
      ∑ᶠ c ∈ fieldCountSet n P ξ η, (c.autWeight : ℚ) := by
  rw [autWeightedFieldCount_def, mul_finsum_mem' _ _ (finite_fieldCountSet n P ξ η)]
  refine finsum_mem_congr rfl fun c hc ↦ ?_
  rw [← hc.1, ← autWeight_mul_natCardAut, Nat.cast_mul, mul_inv_cancel_right₀]
  exact_mod_cast c.natCardAut_ne_zero

variable (A : Type*) [Field A] [CharZero A] [IsSepClosed A]

/-- **Weighted count of embedded fields.** Over a separably closed field `A`, such as
`AlgebraicClosure ℚ`, `n · N_n^{Aut}(P; ξ, η)` is the number of embedded fields `K ⊆ A` of
degree `n` with `ξ < Disc(K) < η` and `P(K)`. -/
theorem natCast_mul_autWeightedFieldCount :
    (n : ℚ) * autWeightedFieldCount n P ξ η =
      (Embedded.toFiniteExtensionClass ⁻¹' fieldCountSet n P ξ η : Set (Embedded A)).ncard := by
  rw [natCast_mul_autWeightedFieldCount_eq_finsum, ncard_toFiniteExtensionClass_preimage,
    Nat.cast_finsum_mem (finite_fieldCountSet n P ξ η)]

/-- **Weighted count below an absolute cutoff.** Over a separably closed field `A`, such as
`AlgebraicClosure ℚ`, `n · N_n^{Aut}(P; X)` is the strict count at cutoff `X` of the embedded
fields `K ⊆ A` of degree `n` with `P(K)`, that is, of those with `|Disc(K)| < X`. -/
theorem natCast_mul_autWeightedFieldCount_add (X : ℝ) :
    (n : ℚ) * (autWeightedFieldCount n P 0 X + autWeightedFieldCount n P (-X) 0) =
      (embeddedFamily A).countLT
        (Embedded.toFiniteExtensionClass ⁻¹' {c | c.finrank = n ∧ P c}) X := by
  have hdisj : Disjoint
      (Embedded.toFiniteExtensionClass ⁻¹' fieldCountSet n P 0 X : Set (Embedded A))
      (Embedded.toFiniteExtensionClass ⁻¹' fieldCountSet n P (-X) 0) :=
    Set.disjoint_left.mpr fun _ hc hc' ↦ hc.2.1.not_gt hc'.2.2.1
  rw [mul_add, natCast_mul_autWeightedFieldCount A, natCast_mul_autWeightedFieldCount A,
    ← Nat.cast_add, ← Set.ncard_union_eq hdisj (Filter.TendstoCofinite.finite_preimage _
      (finite_fieldCountSet _ _ _ _)) (Filter.TendstoCofinite.finite_preimage _
      (finite_fieldCountSet _ _ _ _)), ← Set.preimage_union, ArithmeticFamily.countLT_eq_ncard]
  congr 2
  ext K
  have hc : (K.toFiniteExtensionClass.discr : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr K.toFiniteExtensionClass.discr_ne_zero
  simp only [Set.mem_preimage, Set.mem_union, mem_fieldCountSet, Set.mem_ofPred_eq,
    ← height_isoFamily_toFiniteExtensionClass, height_isoFamily, abs_lt]
  grind

/-- **Quadratic fields.** Every quadratic field is Galois, so over a separably closed field `A`,
such as `AlgebraicClosure ℚ`, `N₂(P; ξ, η)` is the number of embedded quadratic fields `K ⊆ A` with
`ξ < Disc(K) < η` and `P(K)`. -/
theorem fieldCount_two :
    fieldCount 2 P ξ η =
      {K : Embedded A | finrank ℚ K.val = 2 ∧ ξ < discr K.val ∧ (discr K.val : ℝ) < η ∧
        P K.toFiniteExtensionClass}.ncard := by
  rw [fieldCount_def, ← finsum_one, ← finsum_mem_congr rfl fun c hc ↦
      autWeight_eq_one_of_finrank_eq_two (mem_fieldCountSet.mp hc).1,
    ← ncard_toFiniteExtensionClass_preimage (A := A)]
  congr 1
  ext K
  simp only [Set.mem_preimage, mem_fieldCountSet, Embedded.toFiniteExtensionClass_eq_mk,
    finrank_mk, discr_mk, Set.mem_ofPred_eq]

end NumberFieldFamily

end TauCeti
