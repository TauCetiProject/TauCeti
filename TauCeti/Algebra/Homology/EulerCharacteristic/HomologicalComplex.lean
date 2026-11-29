/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.EulerCharacteristic
public import TauCeti.Algebra.Category.ModuleCat.Finrank
import Mathlib.Order.Filter.Cofinite
import TauCeti.Algebra.Homology.ModuleCat.Finrank

/-!
# Euler--Poincaré for homological complexes of arbitrary shape

Mathlib defines `HomologicalComplex.eulerChar` and `HomologicalComplex.homologyEulerChar` for a
complex `K : HomologicalComplex (ModuleCat R) c` of any shape `c : ComplexShape ι` equipped with
alternating signs `[c.EulerCharSigns]`. Because pages of a spectral sequence are complexes indexed
by `ℤ × ℤ` whose differential direction changes from page to page, the Euler--Poincaré identity
is needed for complexes of arbitrary shape `c`.

This file proves the Euler--Poincaré identity for complexes of arbitrary shape `c` over any ring
`R` satisfying rank--nullity (`[HasRankNullity R]`, covering division rings and commutative
domains such as `ℤ`, with no Noetherian or strong-rank-condition assumption), using
`HomologicalComplex.finrank_X_eq_finrank_homology_add_finrank_range_add_finrank_range`:

* `HomologicalComplex.finite_not_isZero_X_of_eventually_isZero`: an `ℕ`-indexed complex whose
  terms vanish in all sufficiently large degrees has finitely many nonzero terms.
* `HomologicalComplex.sum_finrank_X_eq_sum_finrank_homology`: on any finite set `s : Finset ι`
  on which the terms of `K` have finite rank (`Module.rank R (K.X i) < Cardinal.aleph0`) and whose
  boundary differentials into and out of `s` vanish, the signed sums of term finranks and homology
  finranks over `s` agree; the boundary ranks cancel pairwise across `s × s` via `c.χ_next`.
* `HomologicalComplex.sum_finrank_X_eq_sum_finrank_homology_of_isZero`: specialization to a
  complex vanishing outside `s` whose terms on `s` have finite rank.
* `HomologicalComplex.eulerChar_eq_homologyEulerChar`: if every term `K.X i` has finite rank and
  `K.X i` is nonzero for only finitely many indices `i`, then `K.eulerChar = K.homologyEulerChar`.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Sections 1.1 and 1.3.
* Jean-Pierre Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54
  (1951), 425--505, Chapter II, Section 4.
-/

public section

open CategoryTheory Limits Module

universe u v

namespace HomologicalComplex

section Support

/-- An `ℕ`-indexed homological complex whose terms vanish in all sufficiently large degrees has
finitely many nonzero terms. -/
theorem finite_not_isZero_X_of_eventually_isZero {A : Type*} [Category* A] [HasZeroMorphisms A]
    {c : ComplexShape ℕ} (K : HomologicalComplex A c)
    (hK : ∀ᶠ n in Filter.atTop, IsZero (K.X n)) :
    {n : ℕ | ¬ IsZero (K.X n)}.Finite :=
  Filter.eventually_cofinite.mp (by rwa [Nat.cofinite_eq_atTop])

end Support

section RankNullity

variable {R : Type u} [Ring R] [HasRankNullity.{v} R]
  {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{v} R) c)
  [c.EulerCharSigns]

/-- **Euler--Poincaré on a finite index set.** Let `s : Finset ι` be a finite set of indices on
which the terms of `K` have finite rank (`Module.rank R (K.X i) < Cardinal.aleph0`), and suppose
that every differential entering `s` from outside `s` or leaving `s` to outside `s` vanishes. Then
the signed sums over `s` of the term finranks and of the homology finranks agree. -/
theorem sum_finrank_X_eq_sum_finrank_homology (s : Finset ι)
    (hrank : ∀ i ∈ s, Module.rank R (K.X i) < Cardinal.aleph0)
    (hprev : ∀ i ∈ s, c.prev i ∉ s → K.d (c.prev i) i = 0)
    (hnext : ∀ i ∈ s, c.next i ∉ s → K.d i (c.next i) = 0) :
    ∑ i ∈ s, (c.χ i : ℤ) * finrank R (K.X i) =
      ∑ i ∈ s, (c.χ i : ℤ) * finrank R (K.homology i) := by
  have hstep (i : ι) (hi : i ∈ s) :
      (c.χ i : ℤ) * finrank R (K.X i) = (c.χ i : ℤ) * finrank R (K.homology i) +
        ((∑ j ∈ s, (c.χ i : ℤ) * finrank R (LinearMap.range (K.d j i).hom)) +
          ∑ j ∈ s, (c.χ i : ℤ) * finrank R (LinearMap.range (K.d i j).hom)) := by
    rw [K.finrank_X_eq_finrank_homology_add_finrank_range_add_finrank_range i (hrank i hi),
      finrank_range_d_prev_eq_sum K (hprev i hi),
      finrank_range_d_next_eq_sum K (hnext i hi)]
    push_cast
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, add_assoc]
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
  suffices hcancel :
      (∑ i ∈ s, ∑ j ∈ s, (c.χ i : ℤ) * finrank R (LinearMap.range (K.d j i).hom)) +
        (∑ i ∈ s, ∑ j ∈ s, (c.χ i : ℤ) * finrank R (LinearMap.range (K.d i j).hom)) = 0 by
    rw [hcancel, add_zero]
  rw [Finset.sum_comm (s := s) (t := s), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hrel : c.Rel i j
  · rw [c.χ_next hrel, Units.val_neg, neg_mul, neg_add_cancel]
  · rw [K.shape i j hrel, ModuleCat.hom_zero, LinearMap.range_zero, finrank_zero_of_subsingleton]
    simp

/-- If `K.X i` vanishes outside a finite set `s` and has finite rank on `s`, then the signed sums
over `s` of the term finranks and of the homology finranks agree. -/
theorem sum_finrank_X_eq_sum_finrank_homology_of_isZero (s : Finset ι)
    (hrank : ∀ i ∈ s, Module.rank R (K.X i) < Cardinal.aleph0) (hzero : ∀ i ∉ s, IsZero (K.X i)) :
    ∑ i ∈ s, (c.χ i : ℤ) * finrank R (K.X i) =
      ∑ i ∈ s, (c.χ i : ℤ) * finrank R (K.homology i) :=
  K.sum_finrank_X_eq_sum_finrank_homology s hrank
    (fun _ _ h ↦ (hzero _ h).eq_of_src _ _)
    (fun _ _ h ↦ (hzero _ h).eq_of_tgt _ _)

/-- **Euler--Poincaré for a finitely supported complex of arbitrary shape.** Over a ring satisfying
rank--nullity, if every term `K.X i` has finite rank (`Module.rank R (K.X i) < Cardinal.aleph0`)
and `K.X i` is nonzero for only finitely many indices `i`, Mathlib's Euler characteristic of the
terms of `K` equals its homology Euler characteristic. -/
theorem eulerChar_eq_homologyEulerChar (hrank : ∀ i, Module.rank R (K.X i) < Cardinal.aleph0)
    (hK : {i : ι | ¬ IsZero (K.X i)}.Finite) :
    K.eulerChar = K.homologyEulerChar := by
  let s := hK.toFinset
  have hzero (i : ι) (hi : i ∉ s) : IsZero (K.X i) := by
    by_contra h
    exact hi (hK.mem_toFinset.2 h)
  rw [K.eulerChar_eq_sum_finSet_of_finrankSupport_subset s
      ((GradedObject.finrankSupport_subset_iff _ _).2 fun i hi ↦
        ModuleCat.finrank_eq_zero_of_isZero (hzero i hi)),
    K.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset s
      ((GradedObject.finrankSupport_subset_iff _ _).2 fun i hi ↦
        ModuleCat.finrank_eq_zero_of_isZero
          (((K.exactAt_iff i).2 (ShortComplex.exact_of_isZero_X₂ _ (hzero i hi))).isZero_homology))]
  exact K.sum_finrank_X_eq_sum_finrank_homology_of_isZero s (fun i _ ↦ hrank i) hzero

end RankNullity

end HomologicalComplex
