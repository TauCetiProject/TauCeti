/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import TauCeti.GroupTheory.FiniteAbelian.CosetLaw
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# A large character sum forces a large fiber

For a map from a finite set to a finite additive group, a nontrivial character detects a
fiber larger than the average. More precisely, some fiber has size at least the average
plus the modulus of the character sum divided by the order of the target group.
Applied to a linear functional, this turns a large Fourier coefficient into increased
density on a hyperplane coset.

The estimate follows by subtracting the largest fiber size from all fiber sizes:
the character sums to zero, and all the resulting coefficients have the same sign.
The comparison of character sums with fiber counts uses
`MonoidHom.norm_sum_comp_sub_card_mul_sum_le`.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, Lemmas 6.2.7–6.2.8, for the density increment argument.
-/

public section

namespace Finset

/-- A nontrivial character sum along a map to a finite group forces a fiber whose size
exceeds the average by at least the modulus of the sum divided by the group order. -/
theorem exists_card_add_norm_sum_le_card_mul_card_filter {ι H : Type*}
    [AddGroup H] [Fintype H] [DecidableEq H] (A : Finset ι) (f : ι → H)
    (ψ : AddChar H ℂ) (hψ : ψ ≠ 0) :
    ∃ c : H, (#A : ℝ) + ‖∑ a ∈ A, ψ (f a)‖ ≤
      Fintype.card H * (#{a ∈ A | f a = c} : ℝ) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨0, by simp⟩
  have hcard : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_ne_zero
  obtain ⟨c, _, hc⟩ := univ.exists_max_image (fun c ↦ #{a ∈ A | f a = c}) univ_nonempty
  let m := #{a ∈ A | f a = c}
  have hle (j : H) : (#{a ∈ A | f a = j} : ℝ) ≤ m := by
    exact_mod_cast hc j (mem_univ j)
  have hsum : ∑ j : H, (#{a ∈ A | f a = j} : ℝ) = #A := by
    norm_cast
    simpa using sum_card_fiberwise_eq_card_filter A univ f
  have hzero : ∑ j : Multiplicative H, ψ.toMonoidHom j = 0 := by
    rw [← Equiv.sum_comp Multiplicative.ofAdd]
    exact AddChar.sum_eq_zero_iff_ne_zero.mpr hψ
  have hdiscrepancy : ‖∑ a ∈ A, ψ (f a)‖ ≤
      ∑ j : H, |(#{a ∈ A | f a = j} : ℝ) - m| := by
    have h := ψ.toMonoidHom.norm_sum_comp_sub_card_mul_sum_le A
      (fun a ↦ Multiplicative.ofAdd (f a)) (fun _ ↦ (m : ℝ) / #A)
    simp only [← mul_sum, hzero, mul_zero, sub_zero, div_mul_cancel₀ _ hcard] at h
    rw [← Equiv.sum_comp Multiplicative.ofAdd] at h
    simpa using h
  have hnorm : ‖∑ a ∈ A, ψ (f a)‖ ≤ (Fintype.card H : ℝ) * m - #A := by
    calc
      ‖∑ a ∈ A, ψ (f a)‖ ≤ ∑ j : H, |(#{a ∈ A | f a = j} : ℝ) - m| := hdiscrepancy
      _ = ∑ j : H, ((m : ℝ) - #{a ∈ A | f a = j}) := by
        exact sum_congr rfl fun j _ ↦ by rw [abs_of_nonpos (sub_nonpos.mpr (hle j)), neg_sub]
      _ = (Fintype.card H : ℝ) * m - #A := by
        rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hsum]
  exact ⟨c, by linarith⟩

end Finset
