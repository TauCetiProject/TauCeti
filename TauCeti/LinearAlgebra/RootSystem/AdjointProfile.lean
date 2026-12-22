/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection

/-!
# Adjoint root profiles

Let `b` be a base of a finite root pairing, so that every root has a column of integer coefficients
`c = (c_k)` along the simple roots (`RootPairing.Base.rootCoefficients`). Given integer labels
`a = (a_k)` on the simple roots, the **adjoint root profile** of `a` is the function `D(a) : ℤ → ℕ`,

`D(a)_m = r·[m = 0] + #{roots α : ∑_k c_k(α) a_k = m}`,

where `r` is the number of simple roots (`RootPairing.Base.adjointProfile`).

Its meaning is Lie-theoretic. If `L` is a Lie algebra with nondegenerate Killing form, `H` a
splitting Cartan subalgebra and `h ∈ H` an element at which the simple roots take the values
`a_k`, then `D(a)_m` is the dimension of the eigenspace of `ad h` at `m`: each root space is a line
on which `h` acts by `∑_k c_k a_k`, and `H` itself, of dimension `r`, lies in the zero eigenspace
(`RootPairing.Base.finrank_ad_eigenspace_eq_adjointProfile`). For the characteristic of an
`sl₂`-triple (the labels of its dominant neutral element), the profile is therefore the list of
graded adjoint multiplicities, a finite integer computation on the roots that can be compared
across label vectors.

## Main definitions

* `RootPairing.Base.adjointProfile b a m`: the profile `D(a)_m`.

## Main results

* `RootPairing.Base.finsum_adjointProfile`: the profile sums to the rank plus the number of roots.
* `RootPairing.Base.adjointProfile_apply_neg`: the profile is symmetric, `D(a)_(-m) = D(a)_m`.
* `RootPairing.Base.adjointProfile_neg`: negating the labels does not change the profile.
* `RootPairing.Base.adjointProfile_zero`: at the zero labels the profile is concentrated in
  degree `0`.
* `RootPairing.Base.adjointProfile_eq_zero_of_lt_abs`: for a reduced irreducible crystallographic
  system with highest root `θ`, the profile vanishes in degrees `m` with `∑_k |a_k| θ_k < |m|`,
  because the coefficients of every root are bounded in absolute value by those of `θ`
  (`RootPairing.Base.abs_rootCoefficients_le`), and
  `RootPairing.Base.adjointProfile_eq_zero_of_mul_height_lt_abs` gives the bound `c · ht(θ)` for
  labels bounded by `c` in absolute value.

## References

* W. A. de Graaf, *Computing with nilpotent orbits in simple Lie algebras of exceptional type*,
  LMS Journal of Computation and Mathematics 11 (2008), §2.
* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, Appendix, proof of Lemma 10.9.
-/

public section

open Finset

namespace RootPairing.Base

variable {ι R V U : Type*} [Fintype ι] [CommRing R] [CharZero R] [AddCommGroup V] [Module R V]
  [AddCommGroup U] [Module R U] {P : RootPairing ι R V U} (b : P.Base)

/-- The **adjoint root profile** of integer labels `a` on the simple roots of the base `b`: its
value at `m` is the number of roots `α` whose simple-root coefficients `c_k` satisfy
`∑_k c_k a_k = m`, plus the number of simple roots when `m = 0`. When `a` records the simple-root
values of an element `h` of a splitting Cartan subalgebra, this is the dimension of the eigenspace
of `ad h` at `m` (`RootPairing.Base.finrank_ad_eigenspace_eq_adjointProfile`). -/
noncomputable def adjointProfile (a : b.support → ℤ) (m : ℤ) : ℕ :=
  (if m = 0 then #b.support else 0) + #{i | ∑ k, b.rootCoefficients i k * a k = m}

/-- The defining formula of the profile. -/
theorem adjointProfile_def (a : b.support → ℤ) (m : ℤ) :
    b.adjointProfile a m =
      (if m = 0 then #b.support else 0) + #{i | ∑ k, b.rootCoefficients i k * a k = m} :=
  (rfl)

/-- In degree zero the profile counts the simple roots and the roots on which the labels vanish. -/
theorem adjointProfile_apply_zero (a : b.support → ℤ) :
    b.adjointProfile a 0 = #b.support + #{i | ∑ k, b.rootCoefficients i k * a k = 0} := by
  simp [adjointProfile_def]

/-- In a nonzero degree `m` the profile counts the roots on which the labels take the value `m`. -/
theorem adjointProfile_apply_of_ne_zero (a : b.support → ℤ) {m : ℤ} (hm : m ≠ 0) :
    b.adjointProfile a m = #{i | ∑ k, b.rootCoefficients i k * a k = m} := by
  simp [adjointProfile_def, hm]

/-- At the zero labels every root contributes in degree zero, so the profile is the rank plus the
number of roots there, and zero elsewhere. -/
theorem adjointProfile_zero (m : ℤ) :
    b.adjointProfile 0 m = if m = 0 then #b.support + Fintype.card ι else 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [adjointProfile_apply_zero]
  · simp [adjointProfile_apply_of_ne_zero _ _ hm, hm, eq_comm (a := (0 : ℤ))]

/-- **The profile is symmetric**: negation of roots exchanges the degrees `m` and `-m`. -/
@[simp]
theorem adjointProfile_apply_neg (a : b.support → ℤ) (m : ℤ) :
    b.adjointProfile a (-m) = b.adjointProfile a m := by
  let := P.indexNeg
  simp only [adjointProfile_def, neg_eq_zero]
  congr 1
  refine card_equiv (Equiv.neg ι) fun i ↦ ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.neg_apply, indexNeg_neg,
    rootCoefficients_reflectionPerm_self, Pi.neg_apply, neg_mul, sum_neg_distrib]
  omega

/-- **Negating the labels does not change the profile.** -/
@[simp]
theorem adjointProfile_neg (a : b.support → ℤ) : b.adjointProfile (-a) = b.adjointProfile a := by
  funext m
  rw [← b.adjointProfile_apply_neg a m]
  simp only [adjointProfile_def, neg_eq_zero, Pi.neg_apply, mul_neg, sum_neg_distrib]
  congr 1
  refine congrArg card (filter_congr fun i _ ↦ ?_)
  omega

/-- **The profile sums to the rank plus the number of roots**, which for the root system of a
Lie algebra is its dimension. -/
theorem finsum_adjointProfile (a : b.support → ℤ) :
    ∑ᶠ m, b.adjointProfile a m = #b.support + Fintype.card ι := by
  classical
  set f : ι → ℤ := fun i ↦ ∑ k, b.rootCoefficients i k * a k
  have hs : Function.support (b.adjointProfile a) ⊆ ↑(insert 0 (univ.image f)) := by
    intro m hm
    by_contra h
    simp only [coe_insert, coe_image, coe_univ, Set.image_univ, Set.mem_insert_iff,
      Set.mem_range, not_or, not_exists] at h
    refine hm ?_
    rw [b.adjointProfile_apply_of_ne_zero a h.1, card_eq_zero, filter_eq_empty_iff]
    exact fun i _ ↦ h.2 i
  rw [finsum_eq_sum_of_support_subset _ hs]
  simp only [adjointProfile_def, sum_add_distrib, sum_ite_eq', mem_insert, true_or, ↓reduceIte]
  congr 1
  rw [← card_univ]
  exact (card_eq_sum_card_fiberwise (f := f)
    fun i _ ↦ mem_insert_of_mem (mem_image_of_mem f (mem_univ i))).symm

/-! ### Vanishing beyond the highest root -/

section HighestRoot

variable [P.IsCrystallographic] [IsDomain R] [Nonempty ι] [P.IsReduced] [P.IsIrreducible]

/-- **The profile vanishes beyond the highest root**: in a degree `m` with
`∑_k |a_k| θ_k < |m|`, where `θ` is the highest root, no root and no simple root contributes. -/
theorem adjointProfile_eq_zero_of_lt_abs {a : b.support → ℤ} {m : ℤ}
    (hm : ∑ k, |a k| * b.rootCoefficients b.highestRoot k < |m|) : b.adjointProfile a m = 0 := by
  have hθ := b.zero_le_rootCoefficients_iff.mpr b.isPos_highestRoot
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg (a k)) (hθ k)).not_gt (by simpa using hm)
  rw [b.adjointProfile_apply_of_ne_zero a hm0, card_eq_zero, filter_eq_empty_iff]
  rintro i - rfl
  exact (b.abs_sum_rootCoefficients_mul_le i a).not_gt hm

/-- For labels bounded by `c` in absolute value, the profile vanishes in degrees `m` with
`c · ht(θ) < |m|`, where `θ` is the highest root. For labels in `{0, 1, 2}` this confines the
profile to `|m| ≤ 2 · ht(θ)`. -/
theorem adjointProfile_eq_zero_of_mul_height_lt_abs {a : b.support → ℤ} {c m : ℤ}
    (ha : ∀ k, |a k| ≤ c) (hm : c * b.height b.highestRoot < |m|) : b.adjointProfile a m = 0 := by
  have hθ := b.zero_le_rootCoefficients_iff.mpr b.isPos_highestRoot
  refine b.adjointProfile_eq_zero_of_lt_abs (lt_of_le_of_lt ?_ hm)
  rw [← sum_rootCoefficients_eq_height, mul_sum]
  exact sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (ha k) (hθ k)

end HighestRoot

end RootPairing.Base
