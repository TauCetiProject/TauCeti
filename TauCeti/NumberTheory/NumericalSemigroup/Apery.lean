/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumericalSemigroup.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.NumberTheory.NumericalSemigroup.ResidueBasis
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.CardIntervalMod

/-!
# Apéry sets of numerical semigroups

For an additive submonoid `S` of `ℕ` and `n : ℕ`, the Apéry set `S.aperySet n` consists of the
elements `s ∈ S` such that `s - n` (computed in `ℤ`) does not lie in `S`. When `0 < n ∈ S` its
elements are exactly the least elements of `S` in their residue classes modulo `n`, and when
moreover `S` is a numerical semigroup there is exactly one such element in each residue class.

Apéry sets are the basic tool for computing the invariants of a numerical semigroup: for
`0 < n ∈ S`, every element of `S` is uniquely a multiple of `n` plus an element of the Apéry set,
and for every `0 < n` Selmer's formula reads off the Frobenius number as the largest element of
the Apéry set minus `n`. For `0 < n ∈ S`, the gaps congruent to an element `w` of the Apéry set
are the `w / n` numbers `w - n, w - 2 n, …`, which gives Selmer's formula for the genus.

The Apéry set is the set of natural numbers in the residue basis `TauCeti.residueBasis n` of the
image of `S` in `ℤ`, and its finiteness, its least-element property and the unique decomposition
`s = k * n + w` are derived from the corresponding results on residue bases.

## Main definitions

* `AddSubmonoid.aperySet S n`: the Apéry set of `S` with respect to `n`.

## Main results

* `AddSubmonoid.aperySet_eq_preimage_residueBasis`: the Apéry set is the preimage under the cast
  `ℕ → ℤ` of the residue basis of the image of `S`.

* `AddSubmonoid.mem_aperySet_iff_forall_modEq_le`: for `0 < n ∈ S`, the Apéry set consists of
  the least elements of `S` in their residue classes modulo `n`.
* `AddSubmonoid.IsNumericalSemigroup.bijOn_mod_aperySet`: reduction modulo `n ∈ S` is a
  bijection from the Apéry set of a numerical semigroup onto `{0, …, n - 1}`.
* `AddSubmonoid.IsNumericalSemigroup.ncard_aperySet`: for a numerical semigroup `S` and `n ∈ S`,
  the Apéry set has exactly `n` elements.
* `AddSubmonoid.existsUnique_mem_aperySet_mul_add_eq`: for `0 < n ∈ S`, every `s ∈ S` is
  uniquely `k * n + w` with `w` in the Apéry set.
* `AddSubmonoid.closure_insert_aperySet`: for `0 < n ∈ S`, `n` and the Apéry set generate `S`.
* `AddSubmonoid.IsNumericalSemigroup.numericalFrobenius_eq_sSup_aperySet_sub`: Selmer's formula
  `F(S) = max Ap(S, n) - n`. It holds for every positive `n`, not only for `n ∈ S`.
* `AddSubmonoid.IsNumericalSemigroup.notMem_iff_exists_mem_aperySet_lt_modEq`: for `0 < n ∈ S`,
  the gaps of a numerical semigroup are the natural numbers below the element of the Apéry set in
  their residue class modulo `n`.
* `AddSubmonoid.IsNumericalSemigroup.numericalGenus_eq_finsum_aperySet_div` and
  `AddSubmonoid.IsNumericalSemigroup.two_mul_finsum_aperySet`: Selmer's formula
  `g(S) = (1 / n) Σ_{w ∈ Ap(S, n)} w - (n - 1) / 2` for the genus, for `0 < n ∈ S`.
* `AddSubmonoid.mem_aperySet_of_add_mem_aperySet_left`: the Apéry set is closed under summands
  taken in `S`.

## References

* A. Assi and P. A. García-Sánchez, *Numerical semigroups and applications* (2014),
  §1, Lemma 4, Proposition 6, Corollary 7 and Proposition 12; §2, Lemma 46.
-/

public section

namespace AddSubmonoid

variable {S : AddSubmonoid ℕ} {n s w : ℕ}

/-- The **Apéry set** of `S` with respect to `n`: the elements `s ∈ S` that are not `n` more than
an element of `S`, i.e. those for which `s - n`, computed in `ℤ`, does not belong to `S`. -/
def aperySet (S : AddSubmonoid ℕ) (n : ℕ) : Set ℕ :=
  {s | s ∈ S ∧ ∀ t ∈ S, t + n ≠ s}

/-- Membership in the Apéry set, unfolded. -/
theorem mem_aperySet : s ∈ S.aperySet n ↔ s ∈ S ∧ ∀ t ∈ S, t + n ≠ s := Iff.rfl

/-- Membership in the Apéry set, with the difference `s - n` taken in `ℕ`. -/
@[grind =]
theorem mem_aperySet_iff_sub_notMem : s ∈ S.aperySet n ↔ s ∈ S ∧ (n ≤ s → s - n ∉ S) := by
  refine and_congr_right fun _ ↦ ⟨fun h hle hmem ↦ h _ hmem (Nat.sub_add_cancel hle), ?_⟩
  rintro h t ht rfl
  exact h (Nat.le_add_left n t) (by simpa using ht)

/-- Membership in the Apéry set, with the difference `s - n` taken in `ℤ`. -/
theorem mem_aperySet_iff_natCast_ne_sub : s ∈ S.aperySet n ↔ s ∈ S ∧ ∀ t ∈ S, (t : ℤ) ≠ s - n := by
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  constructor <;> intro h <;> omega

/-- The Apéry set of `S` with respect to `n` consists of the natural numbers whose casts lie in
the residue basis `TauCeti.residueBasis n` of the image of `S` in `ℤ`. -/
theorem aperySet_eq_preimage_residueBasis :
    S.aperySet n = Nat.cast ⁻¹' TauCeti.residueBasis n (Nat.cast '' (S : Set ℕ)) := by
  ext s
  rw [mem_aperySet_iff_natCast_ne_sub, Set.mem_preimage, TauCeti.mem_residueBasis,
    Nat.cast_injective.mem_set_image]
  simp only [Set.mem_image, SetLike.mem_coe, not_exists, not_and]

/-- For `n ∈ S`, the image of `S` in `ℤ` is stable under adding `n`. -/
theorem add_mem_natCast_image (hn : n ∈ S) {a : ℤ} (ha : a ∈ Nat.cast '' (S : Set ℕ)) :
    a + n ∈ Nat.cast '' (S : Set ℕ) := by
  obtain ⟨s, hs, rfl⟩ := ha
  exact ⟨s + n, S.add_mem hs hn, Nat.cast_add s n⟩

/-- The Apéry set of `S` is contained in `S`. -/
theorem aperySet_subset : S.aperySet n ⊆ S := fun _ hs ↦ hs.1

/-- For `n ≠ 0`, the Apéry set contains `0`. -/
theorem zero_mem_aperySet (hn : n ≠ 0) : 0 ∈ S.aperySet n :=
  ⟨S.zero_mem, fun _ _ h ↦ hn (by omega)⟩

/-- Every element of `S` below `n` lies in the Apéry set. -/
theorem mem_aperySet_of_lt (hs : s ∈ S) (h : s < n) : s ∈ S.aperySet n :=
  ⟨hs, fun _ _ _ ↦ by omega⟩

/-- The Apéry set with respect to `0` is empty. -/
@[simp]
theorem aperySet_zero : S.aperySet 0 = ∅ := by
  rw [aperySet_eq_preimage_residueBasis, TauCeti.residueBasis_zero, Set.preimage_empty]

/-- An element of `S` plus `n` never lies in the Apéry set. -/
@[simp]
theorem add_notMem_aperySet {t : ℕ} (ht : t ∈ S) : t + n ∉ S.aperySet n :=
  fun h ↦ h.2 t ht rfl

/-- `n` never lies in its own Apéry set. -/
@[simp]
theorem self_notMem_aperySet : n ∉ S.aperySet n := by
  simpa using add_notMem_aperySet (n := n) S.zero_mem

/-- The Apéry set with respect to `n` contains `0` if and only if `n ≠ 0`. -/
@[simp]
theorem zero_mem_aperySet_iff : 0 ∈ S.aperySet n ↔ n ≠ 0 :=
  ⟨fun h hn ↦ by subst hn; exact self_notMem_aperySet h, zero_mem_aperySet⟩

/-- The Apéry set with respect to `n` is empty if and only if `n = 0`. -/
@[simp]
theorem aperySet_eq_empty_iff : S.aperySet n = ∅ ↔ n = 0 := by
  refine ⟨fun h ↦ by_contra fun hn ↦ ?_, by rintro rfl; exact aperySet_zero⟩
  simpa [h] using zero_mem_aperySet (S := S) hn

/-- The Apéry set with respect to `n` is nonempty if and only if `n ≠ 0`. -/
@[simp]
theorem nonempty_aperySet_iff : (S.aperySet n).Nonempty ↔ n ≠ 0 := by
  rw [← Set.ne_empty_iff_nonempty, ne_eq, aperySet_eq_empty_iff]

/-- The Apéry set of `ℕ` with respect to `n` is `{0, …, n - 1}`. -/
@[simp]
theorem aperySet_top : (⊤ : AddSubmonoid ℕ).aperySet n = Set.Iio n := by
  ext s
  simp only [mem_aperySet, mem_top, true_and, forall_const, Set.mem_Iio]
  refine ⟨fun h ↦ ?_, fun h t ht ↦ by omega⟩
  by_contra! hle
  exact h (s - n) (Nat.sub_add_cancel hle)

/-- A natural number above an element `w ∈ S` and congruent to it modulo `n ∈ S` lies in `S`. -/
theorem mem_of_le_of_modEq {m : ℕ} (hn : n ∈ S) (hw : w ∈ S) (hle : w ≤ m)
    (h : w ≡ m [MOD n]) : m ∈ S :=
  Nat.cast_injective.mem_set_image.mp <| TauCeti.mem_of_le_of_modEq
    (fun _ ↦ add_mem_natCast_image hn) ⟨w, hw, rfl⟩ (by exact_mod_cast hle)
    (Int.natCast_modEq_iff.mpr h)

/-- For `n ∈ S`, an element of the Apéry set is at most every element of `S` congruent to it
modulo `n`. -/
@[grind →]
theorem le_of_mem_aperySet_of_modEq (hn : n ∈ S) (hw : w ∈ S.aperySet n) (hs : s ∈ S)
    (h : w ≡ s [MOD n]) : w ≤ s := by
  rw [aperySet_eq_preimage_residueBasis] at hw
  exact_mod_cast TauCeti.le_of_mem_residueBasis_of_modEq (fun _ ↦ add_mem_natCast_image hn) hw
    ⟨s, hs, rfl⟩ (Int.natCast_modEq_iff.mpr h)

/-- For `n ∈ S` and an element `w` of the Apéry set, a natural number congruent to `w` modulo `n`
lies in `S` if and only if it is at least `w`. -/
theorem mem_iff_le_of_mem_aperySet_of_modEq (hn : n ∈ S) (hw : w ∈ S.aperySet n)
    (h : w ≡ s [MOD n]) : s ∈ S ↔ w ≤ s :=
  ⟨fun hs ↦ le_of_mem_aperySet_of_modEq hn hw hs h, fun hle ↦ mem_of_le_of_modEq hn hw.1 hle h⟩

/-- For `0 < n ∈ S`, the Apéry set consists of the least elements of `S` in their residue
classes modulo `n`. -/
theorem mem_aperySet_iff_forall_modEq_le (hn : n ∈ S) (hpos : n ≠ 0) :
    w ∈ S.aperySet n ↔ w ∈ S ∧ ∀ s ∈ S, w ≡ s [MOD n] → w ≤ s := by
  refine ⟨fun hw ↦ ⟨hw.1, fun s hs h ↦ le_of_mem_aperySet_of_modEq hn hw hs h⟩, ?_⟩
  rintro ⟨hw, hmin⟩
  refine ⟨hw, fun t ht hsum ↦ ?_⟩
  have := hmin t ht (hsum ▸ Nat.add_modulus_modEq_iff.mpr rfl)
  omega

/-- For `n ∈ S`, two elements of the Apéry set congruent modulo `n` are equal. -/
@[grind →]
theorem eq_of_mem_aperySet_of_modEq {v : ℕ} (hn : n ∈ S) (hv : v ∈ S.aperySet n)
    (hw : w ∈ S.aperySet n) (h : v ≡ w [MOD n]) : v = w :=
  le_antisymm (le_of_mem_aperySet_of_modEq hn hv hw.1 h)
    (le_of_mem_aperySet_of_modEq hn hw hv.1 h.symm)

/-- For `n ∈ S`, reduction modulo `n` is injective on the Apéry set. -/
theorem injOn_mod_aperySet (hn : n ∈ S) : Set.InjOn (· % n) (S.aperySet n) :=
  fun _ hv _ hw h ↦ eq_of_mem_aperySet_of_modEq hn hv hw h

/-- For `n ∈ S`, the Apéry set is finite. -/
theorem finite_aperySet (hn : n ∈ S) : (S.aperySet n).Finite := by
  rw [aperySet_eq_preimage_residueBasis]
  exact (TauCeti.finite_residueBasis fun _ ↦ add_mem_natCast_image hn).preimage
    Nat.cast_injective.injOn

/-- For `n ≠ 0`, below every `s ∈ S` there is an element of the Apéry set congruent to `s`
modulo `n`. -/
theorem exists_mem_aperySet_modEq_le (hpos : n ≠ 0) (hs : s ∈ S) :
    ∃ w ∈ S.aperySet n, w ≡ s [MOD n] ∧ w ≤ s := by
  obtain ⟨b, hb, k, hbk⟩ := TauCeti.exists_mem_residueBasis_add_mul_eq
    (A := Nat.cast '' (S : Set ℕ)) (Nat.pos_of_ne_zero hpos)
    ⟨0, by rintro _ ⟨t, -, rfl⟩; exact Int.natCast_nonneg t⟩ ⟨s, hs, rfl⟩
  obtain ⟨w, -, rfl⟩ := TauCeti.residueBasis_subset hb
  refine ⟨w, by rwa [aperySet_eq_preimage_residueBasis], ?_, Nat.cast_le.mp
    (hbk ▸ le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg n)))⟩
  rw [← Int.natCast_modEq_iff, ← hbk]
  exact Int.modEq_add_mul_modulus_iff.mpr Int.ModEq.rfl

/-- In a numerical semigroup, every residue class modulo `n ≠ 0` contains an element of the
Apéry set. -/
theorem IsNumericalSemigroup.exists_mem_aperySet_modEq (h : S.IsNumericalSemigroup)
    (hpos : n ≠ 0) (i : ℕ) : ∃ w ∈ S.aperySet n, w ≡ i [MOD n] := by
  have hs : n * S.numericalConductor + i ∈ S :=
    mem_of_numericalConductor_le h (by nlinarith [Nat.one_le_iff_ne_zero.mpr hpos])
  obtain ⟨w, hw, hmod, -⟩ := exists_mem_aperySet_modEq_le hpos hs
  exact ⟨w, hw, hmod.trans (Nat.mul_add_mod _ _ _)⟩

/-- **Apéry's lemma.** For a numerical semigroup `S` and `n ∈ S`, reduction modulo `n` is a
bijection from the Apéry set onto `{0, …, n - 1}`. -/
theorem IsNumericalSemigroup.bijOn_mod_aperySet (h : S.IsNumericalSemigroup) (hn : n ∈ S) :
    Set.BijOn (· % n) (S.aperySet n) (Set.Iio n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  refine ⟨fun w _ ↦ Nat.mod_lt w hpos, injOn_mod_aperySet hn, fun i hi ↦ ?_⟩
  obtain ⟨w, hw, hmod⟩ := h.exists_mem_aperySet_modEq hpos.ne' i
  exact ⟨w, hw, Eq.trans hmod (Nat.mod_eq_of_lt hi)⟩

/-- For a numerical semigroup `S` and `n ∈ S`, the Apéry set has exactly `n` elements. -/
theorem IsNumericalSemigroup.ncard_aperySet (h : S.IsNumericalSemigroup) (hn : n ∈ S) :
    (S.aperySet n).ncard = n := by
  rw [(h.bijOn_mod_aperySet hn).ncard_eq, Set.ncard_Iio_nat]

/-- For `n ∈ S`, the decomposition of a natural number as `k * n + w` with `w` in the Apéry set
is unique. -/
theorem mul_add_eq_mul_add_iff_of_mem_aperySet {k₁ k₂ w₁ w₂ : ℕ} (hn : n ∈ S)
    (hw₁ : w₁ ∈ S.aperySet n) (hw₂ : w₂ ∈ S.aperySet n) :
    k₁ * n + w₁ = k₂ * n + w₂ ↔ k₁ = k₂ ∧ w₁ = w₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rw [aperySet_eq_preimage_residueBasis] at hw₁ hw₂
  have hcast : ((k₁ * n + w₁ : ℕ) : ℤ) = ((k₂ * n + w₂ : ℕ) : ℤ) := congrArg _ h
  push_cast at hcast
  have := TauCeti.injOn_add_mul_residueBasis (fun _ ↦ add_mem_natCast_image hn)
    (x₁ := ((w₁ : ℤ), k₁)) ⟨hw₁, Set.mem_univ _⟩ (x₂ := ((w₂ : ℤ), k₂)) ⟨hw₂, Set.mem_univ _⟩
    (by dsimp only; linarith)
  simp only [Prod.mk.injEq, Nat.cast_inj] at this
  exact ⟨this.2, this.1⟩

/-- For `0 < n ∈ S`, every element of `S` is uniquely of the form `k * n + w` with `w` in the
Apéry set. -/
theorem existsUnique_mem_aperySet_mul_add_eq (hn : n ∈ S) (hpos : n ≠ 0) (hs : s ∈ S) :
    ∃! p : ℕ × ℕ, p.2 ∈ S.aperySet n ∧ p.1 * n + p.2 = s := by
  obtain ⟨w, hw, hmod, hle⟩ := exists_mem_aperySet_modEq_le hpos hs
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
  have hs' : k * n + w = s := by rw [Nat.mul_comm] at hk; omega
  refine ⟨(k, w), ⟨hw, hs'⟩, ?_⟩
  rintro ⟨k', w'⟩ ⟨hw', hsum⟩
  obtain ⟨rfl, rfl⟩ :=
    (mul_add_eq_mul_add_iff_of_mem_aperySet hn hw' hw).mp (hsum.trans hs'.symm)
  rfl

/-- For `0 < n ∈ S`, the elements of `S` are exactly the numbers `k * n + w` with `w` in the
Apéry set. -/
theorem mem_iff_exists_mem_aperySet_mul_add_eq (hn : n ∈ S) (hpos : n ≠ 0) :
    s ∈ S ↔ ∃ k, ∃ w ∈ S.aperySet n, k * n + w = s := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · obtain ⟨⟨k, w⟩, ⟨hw, hsum⟩, -⟩ := existsUnique_mem_aperySet_mul_add_eq hn hpos hs
    exact ⟨k, w, hw, hsum⟩
  · rintro ⟨k, w, hw, rfl⟩
    rw [← smul_eq_mul]
    exact S.add_mem (S.nsmul_mem hn k) hw.1

/-- For `0 < n ∈ S`, the submonoid `S` is generated by `n` together with its Apéry set. Since
`0` lies in every submonoid, the element `0` of the Apéry set may be discarded. -/
theorem closure_insert_aperySet (hn : n ∈ S) (hpos : n ≠ 0) :
    closure (insert n (S.aperySet n)) = S := by
  refine le_antisymm (closure_le.mpr (Set.insert_subset hn aperySet_subset)) fun s hs ↦ ?_
  obtain ⟨⟨k, w⟩, ⟨hw, rfl⟩, -⟩ := existsUnique_mem_aperySet_mul_add_eq hn hpos hs
  rw [← smul_eq_mul]
  exact add_mem (nsmul_mem (subset_closure (Set.mem_insert n _)) k)
    (subset_closure (Set.mem_insert_of_mem n hw))

/-- For a numerical semigroup `S` and `n ≠ 0`, the largest element of the Apéry set is
`C(S) + n - 1`, where `C(S)` is the conductor. -/
theorem IsNumericalSemigroup.isGreatest_aperySet (h : S.IsNumericalSemigroup) (hpos : n ≠ 0) :
    IsGreatest (S.aperySet n) (S.numericalConductor + n - 1) := by
  refine ⟨⟨mem_of_numericalConductor_le h (by omega), fun t ht hsum ↦ ?_⟩, fun s hs ↦ ?_⟩
  · have hc : S.numericalConductor ≤ t := (numericalConductor_le_iff h).mpr fun m hm ↦ by
      rcases hm.eq_or_lt with rfl | hlt
      · exact ht
      · exact mem_of_numericalConductor_le h (by omega)
    omega
  · by_contra! hlt
    exact hs.2 (s - n) (mem_of_numericalConductor_le h (by omega)) (by omega)

/-- For a numerical semigroup `S`, the Apéry set with respect to any `n` is finite. -/
theorem IsNumericalSemigroup.finite_aperySet (h : S.IsNumericalSemigroup) :
    (S.aperySet n).Finite := by
  rcases eq_or_ne n 0 with rfl | hpos
  · simp
  exact (Set.finite_Iic _).subset (h.isGreatest_aperySet hpos).2

/-- **Selmer's formula** for the Frobenius number: for a numerical semigroup `S` and `n ≠ 0`,
`F(S) = max Ap(S, n) - n`. The usual hypothesis `n ∈ S` is not needed. -/
theorem IsNumericalSemigroup.numericalFrobenius_eq_sSup_aperySet_sub
    (h : S.IsNumericalSemigroup) (hpos : n ≠ 0) :
    S.numericalFrobenius = (sSup (S.aperySet n) : ℕ) - n := by
  rw [(h.isGreatest_aperySet hpos).csSup_eq]
  have := S.numericalFrobenius_add_one
  omega

/-- For a numerical semigroup `S` and `0 < n ∈ S`, a natural number is a gap exactly when it lies
below the element of the Apéry set in its residue class modulo `n`. -/
theorem IsNumericalSemigroup.notMem_iff_exists_mem_aperySet_lt_modEq
    (h : S.IsNumericalSemigroup) (hn : n ∈ S) (hpos : n ≠ 0) :
    s ∉ S ↔ ∃ w ∈ S.aperySet n, s < w ∧ s ≡ w [MOD n] := by
  refine ⟨fun hs ↦ ?_, fun ⟨w, hw, hlt, hmod⟩ hs ↦ ?_⟩
  · obtain ⟨w, hw, hmod⟩ := h.exists_mem_aperySet_modEq hpos s
    exact ⟨w, hw, lt_of_not_ge fun hle ↦ hs (mem_of_le_of_modEq hn hw.1 hle hmod), hmod.symm⟩
  · exact (le_of_mem_aperySet_of_modEq hn hw hs hmod.symm).not_gt hlt

/-- For a numerical semigroup `S` and `0 < n ∈ S`, the genus is the sum of the quotients `w / n`
over the Apéry set `Ap(S, n)`: the gaps congruent to `w ∈ Ap(S, n)` modulo `n` are the `w / n`
numbers `w - n, w - 2 n, …` below `w`. -/
theorem IsNumericalSemigroup.numericalGenus_eq_finsum_aperySet_div (h : S.IsNumericalSemigroup)
    (hn : n ∈ S) (hpos : n ≠ 0) :
    S.numericalGenus = ∑ᶠ w ∈ S.aperySet n, w / n := by
  classical
  have hA := h.finite_aperySet (n := n)
  have hgaps : S.numericalGaps =
      ↑(hA.toFinset.biUnion fun w ↦ (Finset.range w).filter (· ≡ w [MOD n])) := by
    ext x
    rw [mem_numericalGaps, h.notMem_iff_exists_mem_aperySet_lt_modEq hn hpos]
    simp [and_left_comm]
  rw [numericalGenus_def, hgaps, Set.ncard_coe_finset, Finset.card_biUnion,
    finsum_mem_eq_finite_toFinset_sum _ hA]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card (hr := Nat.pos_of_ne_zero hpos)]
    simp
  · intro v hv w hw hvw
    refine Finset.disjoint_left.mpr fun x hxv hxw ↦ hvw ?_
    rw [Finset.mem_filter] at hxv hxw
    exact eq_of_mem_aperySet_of_modEq hn (hA.mem_toFinset.mp hv) (hA.mem_toFinset.mp hw)
      (hxv.2.symm.trans hxw.2)

/-- **Selmer's formula** for the genus: for a numerical semigroup `S` and `n ∈ S`,
`2 Σ_{w ∈ Ap(S, n)} w = 2 n g(S) + n (n - 1)`, that is
`g(S) = (1 / n) Σ_{w ∈ Ap(S, n)} w - (n - 1) / 2` when `n ≠ 0`. At `n = 0` both sides vanish. -/
theorem IsNumericalSemigroup.two_mul_finsum_aperySet (h : S.IsNumericalSemigroup) (hn : n ∈ S) :
    2 * ∑ᶠ w ∈ S.aperySet n, w = 2 * n * S.numericalGenus + n * (n - 1) := by
  rcases eq_or_ne n 0 with rfl | hpos
  · simp [aperySet_zero]
  have hA := h.finite_aperySet (n := n)
  -- Split each `w` as `n * (w / n) + w % n`; the residues `w % n` run once over `{0, …, n - 1}`.
  have hmod : ∑ᶠ w ∈ S.aperySet n, w % n = ∑ i ∈ Finset.range n, i := by
    rw [← finsum_mem_coe_finset, Finset.coe_range]
    exact finsum_mem_eq_of_bijOn _ (h.bijOn_mod_aperySet hn) fun _ _ ↦ rfl
  have hsum : ∑ᶠ w ∈ S.aperySet n, w = n * S.numericalGenus + ∑ i ∈ Finset.range n, i := by
    rw [h.numericalGenus_eq_finsum_aperySet_div hn hpos, mul_finsum_mem' _ _ hA, ← hmod,
      ← finsum_mem_add_distrib hA]
    exact finsum_mem_congr rfl fun w _ ↦ (Nat.div_add_mod w n).symm
  rw [hsum, ← Finset.sum_range_id_mul_two]
  ring

/-- If a sum of two elements of `S` lies in the Apéry set, so does the first summand. -/
@[grind →]
theorem mem_aperySet_of_add_mem_aperySet_left {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (h : x + y ∈ S.aperySet n) : x ∈ S.aperySet n :=
  ⟨hx, fun t ht hsum ↦ h.2 (t + y) (S.add_mem ht hy) (by omega)⟩

/-- If a sum of two elements of `S` lies in the Apéry set, so does the second summand. -/
@[grind →]
theorem mem_aperySet_of_add_mem_aperySet_right {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (h : x + y ∈ S.aperySet n) : y ∈ S.aperySet n :=
  mem_aperySet_of_add_mem_aperySet_left hy hx (Nat.add_comm x y ▸ h)

/-- The Apéry set of the semigroup generated by `3` and `5` with respect to `3`. -/
example : (closure ({3, 5} : Set ℕ)).aperySet 3 = {0, 5, 10} := by
  have h : (closure ({3, 5} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_pair_iff 3 5).mpr (by decide)
  have h3 : 3 ∈ closure ({3, 5} : Set ℕ) := subset_closure (by simp)
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (finite_aperySet h3)).symm
  · simp only [Set.insert_subset_iff, Set.singleton_subset_iff, mem_aperySet_iff_sub_notMem,
      mem_closure_pair, smul_eq_mul]
    refine ⟨⟨⟨0, 0, rfl⟩, by omega⟩, ⟨⟨0, 1, rfl⟩, ?_⟩, ⟨⟨0, 2, rfl⟩, ?_⟩⟩ <;>
      rintro - ⟨a, b, hab⟩ <;> omega
  · rw [h.ncard_aperySet h3, Set.ncard_eq_three.mpr ⟨0, 5, 10, by decide, by decide, by decide,
      rfl⟩]

/-- The Apéry set of `ℕ` with respect to `1`. -/
example : (⊤ : AddSubmonoid ℕ).aperySet 1 = {0} := by
  ext
  simp

end AddSubmonoid
