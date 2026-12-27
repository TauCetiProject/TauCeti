/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.Weight

/-!
# Free families of integers

A family `e : ι → M` *has no small relations up to `B`* (`TauCeti.HasNoSmallRelations B e`) if
two vectors `α, β : ι →₀ ℕ` with `degree α = degree β ≤ B` and `∑ α i • e i = ∑ β i • e i` are
equal. For `ι = Fin N` and `B = (N + 1) ^ 2` these are the free integers `e 1, …, e N`.

For a decreasing family `y` of nonnegative integers with `B * y j < y i` whenever `i < j`, the
weight `∑ α i * y i` is strictly increasing in `α` for the lexicographic order on vectors of a
fixed degree `d ≤ B` (`Finsupp.weight_lt_weight_of_toLex_lt`). So such a family has no small
relations up to `B`. Reversing the order gives the same for increasing families with
`B * y i < y j` whenever `i < j`.

## Main definitions

* `TauCeti.HasNoSmallRelations B e`: vectors of the same degree at most `B` with the same
  weight with respect to `e` are equal.

## Main results

* `TauCeti.hasNoSmallRelations_iff`, `TauCeti.HasNoSmallRelations.eq`: the characterization of
  the predicate by vectors `α, β` and its use to conclude `α = β`.
* `TauCeti.HasNoSmallRelations.mono`: the predicate passes to smaller bounds.
* `TauCeti.HasNoSmallRelations.injective`: up to a positive bound, the family is injective.
* `TauCeti.hasNoSmallRelations_comp_iff`: it is invariant under composition with an injective
  additive homomorphism; `TauCeti.hasNoSmallRelations_neg_iff` is the case of negation.
* `TauCeti.hasNoSmallRelations_add_const_iff`: it is invariant under translation;
  `TauCeti.hasNoSmallRelations_const_add_mul_iff`: in a ring without zero divisors, it is invariant
  under `x ↦ c + s * x` for `s ≠ 0`.
* `TauCeti.hasNoSmallRelations_of_rapid_decrease`: rapidly decreasing nonnegative integers have
  no small relations.
* `TauCeti.hasNoSmallRelations_of_lacunary`: lacunary nonnegative integers have no small
  relations.
* `TauCeti.hasNoSmallRelations_neg_sum_Ioo`: the shifted entries `-∑_{j < h < N} (κ h + 1)` of a
  weight with rapidly decreasing column multiplicities `κ` have no small relations.

## Provenance

The predicate is `New.HasNoSmallRelations` of the folder `grh` of
https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
`Lib/General/LinearAlgebra/MatrixPolynomials`, with the bound `(n + 1) ^ 2` made a parameter. The
lexicographic comparison follows `New.hasNoSmallRelations_of_lacunary` of
`Lib/GaloisRep/WeightCongruence` there, under the weaker gap condition `B * y j < y i`.
`TauCeti.hasNoSmallRelations_neg_sum_Ioo` is the gap-condition core of
`New.hasNoSmallRelations_of_rapid_decrease` of `Lib/GaloisRep/WeightCongruence` there, which
specializes it to the multiplicities `(n + 1) ^ (4 * (n - h))`.
`TauCeti.HasNoSmallRelations.injective` is `New.HasNoSmallRelations.injective` of
`Lib/GaloisRep/KillingPolynomials` there, for any positive bound.
`TauCeti.hasNoSmallRelations_const_add_mul_iff` generalizes
`New.HasNoSmallRelations.const_add_mul` in `src/Lib/GaloisRep/Main/SplitCase.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from grh-lean).
-/

public section

namespace TauCeti

variable {ι M M' : Type*}

/-- The family `e` has no small relations up to `B`: two vectors `α, β : ι →₀ ℕ` with
`degree α = degree β ≤ B` and `weight e α = weight e β` are equal. -/
def HasNoSmallRelations [AddCommMonoid M] (B : ℕ) (e : ι → M) : Prop :=
  ∀ d ≤ B, {α : ι →₀ ℕ | α.degree = d}.InjOn (Finsupp.weight e)

/-- A family has no small relations up to `B` if and only if two vectors `α, β : ι →₀ ℕ` with
`degree α = degree β ≤ B` and the same weight are equal. -/
theorem hasNoSmallRelations_iff [AddCommMonoid M] {B : ℕ} {e : ι → M} :
    HasNoSmallRelations B e ↔ ∀ ⦃α β : ι →₀ ℕ⦄, α.degree = β.degree → β.degree ≤ B →
      Finsupp.weight e α = Finsupp.weight e β → α = β := by
  refine ⟨fun he α β hdeg hB h ↦ he _ hB hdeg rfl h, fun he d hd α hα β hβ h ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hα hβ
  exact he (hα.trans hβ.symm) (hβ ▸ hd) h

/-- Two vectors of the same degree at most `B` with the same weight with respect to a family
with no small relations up to `B` are equal. -/
theorem HasNoSmallRelations.eq [AddCommMonoid M] {B : ℕ} {e : ι → M}
    (he : HasNoSmallRelations B e) {α β : ι →₀ ℕ} (hdeg : α.degree = β.degree)
    (hB : β.degree ≤ B) (h : Finsupp.weight e α = Finsupp.weight e β) : α = β :=
  hasNoSmallRelations_iff.1 he hdeg hB h

/-- Having no small relations passes to smaller bounds. -/
theorem HasNoSmallRelations.mono [AddCommMonoid M] {B B' : ℕ} {e : ι → M}
    (he : HasNoSmallRelations B e) (h : B' ≤ B) : HasNoSmallRelations B' e :=
  hasNoSmallRelations_iff.2 fun _ _ hdeg hB ↦ he.eq hdeg (hB.trans h)

/-- A family with no small relations up to a positive bound is injective: compare the vectors
`single i 1` and `single j 1` of degree `1`. -/
theorem HasNoSmallRelations.injective [AddCommMonoid M] {B : ℕ} {e : ι → M}
    (he : HasNoSmallRelations B e) (hB : 1 ≤ B) : Function.Injective e := fun i j h ↦
  Finsupp.single_left_injective one_ne_zero <| he.eq (by simp) (by simpa using hB)
    (by simpa [Finsupp.weight_single] using h)

/-- Having no small relations is invariant under composition with an injective additive
homomorphism. -/
theorem hasNoSmallRelations_comp_iff [AddCommMonoid M] [AddCommMonoid M'] {B : ℕ}
    {f : M →+ M'} (hf : Function.Injective f) {e : ι → M} :
    HasNoSmallRelations B (f ∘ e) ↔ HasNoSmallRelations B e := by
  simp only [hasNoSmallRelations_iff, Finsupp.weight_comp, hf.eq_iff]

/-- Having no small relations is invariant under negation. -/
@[simp]
theorem hasNoSmallRelations_neg_iff [AddCommGroup M] {B : ℕ} {e : ι → M} :
    HasNoSmallRelations B (-e) ↔ HasNoSmallRelations B e :=
  hasNoSmallRelations_comp_iff (f := (AddEquiv.neg M).toAddMonoidHom) neg_injective

/-- Having no small relations is invariant under translation. -/
@[simp]
theorem hasNoSmallRelations_add_const_iff [AddCancelCommMonoid M] {B : ℕ} {e : ι → M} (c : M) :
    HasNoSmallRelations B (fun i ↦ e i + c) ↔ HasNoSmallRelations B e := by
  simp only [hasNoSmallRelations_iff]
  refine forall₂_congr fun α β ↦ forall_congr' fun hdeg ↦ ?_
  simp [hdeg]

/-- Having no small relations is invariant under an affine map `x ↦ c + s * x` with `s ≠ 0`, in a
ring without zero divisors. -/
theorem hasNoSmallRelations_const_add_mul_iff {R : Type*} [NonUnitalNonAssocRing R]
    [IsLeftCancelMulZero R] {B : ℕ} {e : ι → R} (c : R) {s : R} (hs : s ≠ 0) :
    HasNoSmallRelations B (fun i ↦ c + s * e i) ↔ HasNoSmallRelations B e := by
  simp_rw [add_comm c]
  exact (hasNoSmallRelations_add_const_iff c).trans <|
    hasNoSmallRelations_comp_iff (f := AddMonoidHom.mulLeft s) (mul_right_injective₀ hs)

/-- Nonnegative integers `y i` with `B * y j < y i` whenever `i < j` (a rapidly decreasing
family) have no small relations up to `B`. -/
theorem hasNoSmallRelations_of_rapid_decrease [LinearOrder ι] {B : ℕ} {y : ι → ℤ}
    (hy : ∀ i, 0 ≤ y i) (h_gap : ∀ i j, i < j → B * y j < y i) : HasNoSmallRelations B y := by
  refine hasNoSmallRelations_iff.2 fun α β hdeg hB h ↦ ?_
  by_contra h_ne
  rcases lt_or_gt_of_ne (toLex.injective.ne h_ne) with h_lt | h_lt
  · exact (Finsupp.weight_lt_weight_of_toLex_lt hy h_gap hdeg hB h_lt).ne h
  · exact (Finsupp.weight_lt_weight_of_toLex_lt hy h_gap hdeg.symm (hdeg ▸ hB) h_lt).ne' h

/-- Nonnegative integers `y i` with `B * y i < y j` whenever `i < j` (a lacunary family) have
no small relations up to `B`. -/
theorem hasNoSmallRelations_of_lacunary [LinearOrder ι] {B : ℕ} {y : ι → ℤ}
    (hy : ∀ i, 0 ≤ y i) (h_gap : ∀ i j, i < j → B * y i < y j) : HasNoSmallRelations B y :=
  hasNoSmallRelations_of_rapid_decrease (ι := ιᵒᵈ) hy fun i j h ↦ h_gap j i h


/-- **Free weight columns.** Let `κ h` be column multiplicities such that, for `0 < j < N`, the
partial sum `∑_{j < h < N} (κ h + 1)` times `B` is less than `κ j + 1`. Then the shifted entries
`-∑_{j < h < N} (κ h + 1)`, `j < N`, have no small relations up to `B`. -/
theorem hasNoSmallRelations_neg_sum_Ioo {N B : ℕ} {κ : ℕ → ℕ}
    (hκ : ∀ j, 0 < j → j < N → B * ∑ h ∈ Finset.Ioo j N, (κ h + 1) < κ j + 1) :
    HasNoSmallRelations B fun j : Fin N ↦ -((∑ h ∈ Finset.Ioo (j : ℕ) N, (κ h + 1) : ℕ) : ℤ) := by
  refine hasNoSmallRelations_neg_iff.2 <|
    hasNoSmallRelations_of_rapid_decrease (fun _ ↦ Int.natCast_nonneg _) fun i j hij ↦ ?_
  -- The sum for `i` contains the term `κ j + 1`, which beats `B` times the sum for `j`.
  have hj : (j : ℕ) ∈ Finset.Ioo (i : ℕ) N := Finset.mem_Ioo.2 ⟨hij, j.is_lt⟩
  have h := (hκ j (Nat.zero_lt_of_lt hij) j.is_lt).trans_le
    (Finset.single_le_sum (f := fun h ↦ κ h + 1) (fun _ _ ↦ Nat.zero_le _) hj)
  exact_mod_cast h

end TauCeti
