/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.Star.Polarization

/-!
# Star subalgebras of a star-ordered complex algebra and nonnegative elements

In a unital star-ordered complex algebra every element `x` is a complex combination of four
elements `star z * z`, where `z` is `x ± 1` or `x ± I`, by the polarization identity. These `z` lie
in every star subalgebra containing `x`. So inclusion of star subalgebras can be tested on
nonnegative elements.

Similarly, the commutant of a star-closed set consists of the scalars as soon as its nonnegative
elements are scalars. Here `star` need not be compatible with the complex scalars: if `x` lies in
the commutant, then `x + star x` and `I • x + star (I • x)` are scalars, and these determine `x`.

## Main results

* `StarSubalgebra.le_of_forall_nonneg_mem`: inclusion of star subalgebras can be tested on
  nonnegative elements.
* `Set.centralizer_eq_range_algebraMap_of_forall_nonneg_mem`: the commutant of a star-closed set is
  scalar as soon as its nonnegative elements are.
-/

public section

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [PartialOrder A] [StarOrderedRing A]

/-- Inclusion of star subalgebras of a star-ordered complex algebra can be tested on nonnegative
elements. -/
theorem StarSubalgebra.le_of_forall_nonneg_mem [StarModule ℂ A] {S T : StarSubalgebra ℂ A}
    (h : ∀ x ∈ S, 0 ≤ x → x ∈ T) : S ≤ T := by
  intro x hx
  have hsq {z : A} (hz : z ∈ S) : star z * z ∈ T :=
    h _ (mul_mem (star_mem hz) hz) (star_mul_self_nonneg z)
  have hI : Complex.I • (1 : A) ∈ S := S.smul_mem (one_mem S) _
  have h4 := TauCeti.star_mul_polarization 1 x
  rw [star_one, one_mul] at h4
  have hx4 : (4 : ℂ) • x ∈ T := h4 ▸ sub_mem
    (sub_mem (add_mem (hsq (add_mem hx (one_mem S))) (T.smul_mem (hsq (add_mem hx hI)) _))
      (hsq (sub_mem hx (one_mem S))))
    (T.smul_mem (hsq (sub_mem hx hI)) _)
  simpa using T.smul_mem hx4 (4⁻¹ : ℂ)

/-- The commutant of a star-closed subset of a star-ordered complex algebra consists of the scalars
as soon as its nonnegative elements are scalars. -/
theorem Set.centralizer_eq_range_algebraMap_of_forall_nonneg_mem {s : Set A}
    (hs : ∀ x ∈ s, star x ∈ s)
    (h : ∀ x ∈ s.centralizer, 0 ≤ x → x ∈ Set.range (algebraMap ℂ A)) :
    s.centralizer = Set.range (algebraMap ℂ A) := by
  have hsq {z : A} (hz : z ∈ s.centralizer) : star z * z ∈ (⊥ : Subalgebra ℂ A) :=
    Algebra.mem_bot.2 <| h _ (Set.mul_mem_centralizer (Set.star_mem_centralizer' hs hz) hz)
      (star_mul_self_nonneg z)
  have hadd {x : A} (hx : x ∈ s.centralizer) : x + star x ∈ (⊥ : Subalgebra ℂ A) := by
    have hx₁ : x + star x = star (x + 1) * (x + 1) - star x * x - 1 := by
      rw [star_add, star_one]
      noncomm_ring
    rw [hx₁]
    exact sub_mem (sub_mem (hsq (Set.add_mem_centralizer hx Set.one_mem_centralizer)) (hsq hx))
      (one_mem _)
  refine Set.Subset.antisymm (fun x hx => ?_) ?_
  · -- The element `star I` is a scalar `j`.
    obtain ⟨j, hj⟩ : ∃ j, algebraMap ℂ A j = star (algebraMap ℂ A Complex.I) := by
      have hI := sub_mem (hadd (Set.algebraMap_mem_centralizer Complex.I))
        ((⊥ : Subalgebra ℂ A).algebraMap_mem Complex.I)
      rw [add_sub_cancel_left] at hI
      exact Algebra.mem_bot.1 hI
    by_cases hjI : j = Complex.I
    · -- If `star I = I`, then `-1 = star I * I` is nonnegative, so `A` is trivial.
      have h₁ : (0 : A) ≤ -1 := by
        have hI := star_mul_self_nonneg (algebraMap ℂ A Complex.I)
        rwa [← hj, hjI, ← map_mul, Complex.I_mul_I, map_neg, map_one] at hI
      have h₀ : (0 : A) = 1 := le_antisymm zero_le_one (neg_nonneg.1 h₁)
      exact ⟨0, (map_zero _).trans (eq_zero_of_zero_eq_one h₀ x).symm⟩
    · have hstar : star (Complex.I • x) = j • star x := by
        rw [Algebra.smul_def, star_mul, ← hj, ← Algebra.commutes, ← Algebra.smul_def]
      have hx₁ : (Complex.I - j) • x = Complex.I • x + star (Complex.I • x) - j • (x + star x) := by
        rw [hstar, sub_smul, smul_add]
        abel
      have hx₂ : (Complex.I - j) • x ∈ (⊥ : Subalgebra ℂ A) := by
        rw [hx₁]
        exact sub_mem (hadd (Set.smul_mem_centralizer _ hx)) (Subalgebra.smul_mem _ (hadd hx) _)
      have hx₃ := Subalgebra.smul_mem _ hx₂ (Complex.I - j)⁻¹
      rw [inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm hjI))] at hx₃
      exact Algebra.mem_bot.1 hx₃
  · rintro _ ⟨z, rfl⟩
    exact Set.algebraMap_mem_centralizer z
