/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Analysis.Normed.Ring.Multiset
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.RootDifferenceProduct

/-!
# An upper bound for the discriminant from the norms of the roots

The discriminant of a polynomial that splits over a normed field is the product of the differences
of its roots, up to sign and a power of the leading coefficient. So a bound for the norms of the
roots bounds the discriminant. If a polynomial has repeated roots, its discriminant vanishes; then
the product of the differences of the unequal roots takes its place. For a monic polynomial over `ℤ`
it is a nonzero integer. If all complex roots have absolute value at most `r` and `1 ≤ 2 * r`, it
satisfies the same bound.

## Main results

* `Polynomial.Splits.norm_discr_le`: if `f` splits and all its roots have norm at most `r`, then
  `‖f.discr‖ ≤ ‖f.leadingCoeff‖ ^ (2 * n - 2) * (2 * r) ^ (n * (n - 1))`, where
  `n = f.natDegree`.
* `Polynomial.Monic.exists_ne_zero_intCast_eq_prod_map_prod_map_sub_filter_ne_abs_le`: for a
  monic polynomial over `ℤ` whose complex roots have absolute value at most `r`, where
  `1 ≤ 2 * r`, the product of the differences of the unequal complex roots is a nonzero integer of
  absolute value at most `(2 * r) ^ (n * (n - 1))`, where `n` is the degree.

## References

* J. Lee, arXiv:2002.04420v3, §3.2, equation (11).
-/

public section

open Polynomial

namespace Polynomial.Splits

variable {K : Type*} [NormedField K]

/-- If `f` splits over a normed field and all its roots have norm at most `r`, then
`‖f.discr‖ ≤ ‖f.leadingCoeff‖ ^ (2 * n - 2) * (2 * r) ^ (n * (n - 1))`, where
`n = f.natDegree`. -/
theorem norm_discr_le {f : K[X]} (hf : f.Splits) {r : ℝ} (hr : ∀ x ∈ f.roots, ‖x‖ ≤ r) :
    ‖f.discr‖ ≤ ‖f.leadingCoeff‖ ^ (2 * f.natDegree - 2) *
      (2 * r) ^ (f.natDegree * (f.natDegree - 1)) := by
  classical
  rcases eq_or_ne f 0 with rfl | hf0
  · have h0 : (0 : K[X]).discr = 1 := by rw [← C_0, discr_C]
    simp [h0]
  have hdeg : (f.roots.map fun x ↦ X - C x).prod.natDegree = f.natDegree := by
    rw [natDegree_multiset_prod_X_sub_C_eq_card, hf.natDegree_eq_card_roots]
  have hdiscr : f.discr = f.leadingCoeff ^ (2 * f.natDegree - 2) *
      (f.roots.map fun x ↦ X - C x).prod.discr := by
    conv_lhs => rw [hf.eq_prod_roots]
    rw [discr_C_mul _ (leadingCoeff_ne_zero.2 hf0), hdeg]
  have h : ‖(f.roots.map fun x ↦ X - C x).prod.discr‖ ≤
      (2 * r) ^ (f.natDegree * (f.natDegree - 1)) := by
    have h := f.roots.norm_prod_map_prod_map_sub_erase_le hr
    rw [Multiset.prod_map_prod_map_sub_erase_eq_neg_one_pow_mul_discr,
      ← hf.natDegree_eq_card_roots] at h
    simpa using h
  rw [hdiscr, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Polynomial.Splits

/-- Let `P` be a monic polynomial over `ℤ` whose complex roots have absolute value at most `r`,
where `1 ≤ 2 * r`. The product of `x - y` over the ordered pairs of complex roots with `x ≠ y`,
counted with multiplicity, is a nonzero integer of absolute value at most `(2 * r) ^ (n * (n - 1))`,
where `n = P.natDegree`. -/
theorem Polynomial.Monic.exists_ne_zero_intCast_eq_prod_map_prod_map_sub_filter_ne_abs_le
    {P : ℤ[X]} (hP : P.Monic) {r : ℝ} (hr : 1 ≤ 2 * r) (hroots : ∀ x ∈ P.aroots ℂ, ‖x‖ ≤ r) :
    ∃ z : ℤ, z ≠ 0 ∧ (z : ℂ) =
        ((P.aroots ℂ).map fun x ↦ (((P.aroots ℂ).filter (x ≠ ·)).map fun y ↦ x - y).prod).prod ∧
      |(z : ℝ)| ≤ (2 * r) ^ (P.natDegree * (P.natDegree - 1)) := by
  have hs := IsAlgClosed.splits (P.map (algebraMap ℤ ℂ))
  have : IsIntegrallyClosedIn ℤ ℚ := (isIntegrallyClosed_iff_isIntegrallyClosedIn ℚ).1 inferInstance
  obtain ⟨z, hz0, hz⟩ := hP.exists_ne_zero_algebraMap_eq_prod_map_prod_map_sub_filter_ne (K := ℚ) hs
  rw [eq_intCast] at hz
  refine ⟨z, hz0, hz, ?_⟩
  have hcard : (P.aroots ℂ).card = P.natDegree := by
    rw [aroots_def, ← hs.natDegree_eq_card_roots, hP.natDegree_map]
  simpa [← hz, hcard] using (P.aroots ℂ).norm_prod_map_prod_map_sub_filter_ne_le hr hroots
