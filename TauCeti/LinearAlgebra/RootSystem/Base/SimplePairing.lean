/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.Tactic.LinearCombination

/-!
# Distinct simple roots pair nonpositively

Let `b` be a base of a root pairing over a partially ordered commutative ring in which addition
is monotone and `0 ≤ 1`. For distinct simple roots `αᵢ` and `αⱼ`, the root
`sⱼ αᵢ = αᵢ - ⟨αᵢ, αⱼ^∨⟩ αⱼ` is a combination of simple roots whose coefficients all have one
sign. Its coefficient on `αᵢ` is `1`, so its coefficient `-⟨αᵢ, αⱼ^∨⟩`
on `αⱼ` is nonnegative: `⟨αᵢ, αⱼ^∨⟩ ≤ 0` (`RootPairing.Base.pairing_le_zero_of_ne`). The comparison
of coefficients needs no order on the ring
(`RootPairing.Base.one_eq_and_neg_pairing_eq_of_root_sub_eq_smul_sum`).

Mathlib's `RootPairing.Base.pairingIn_le_zero_of_ne` is the integral form of this for a finite
crystallographic root pairing over a domain. Here the root pairing need be neither finite nor
crystallographic.

## Main results

* `RootPairing.Base.one_eq_and_neg_pairing_eq_of_root_sub_eq_smul_sum`: the coefficients of
  `αᵢ - ⟨αᵢ, αⱼ^∨⟩ αⱼ` on `αᵢ` and `αⱼ`, over any commutative ring.
* `RootPairing.Base.pairing_le_zero_of_ne`: distinct simple roots pair nonpositively.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Springer
  (1972), §10.1.
-/

public section

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

/-- **The coefficients of a reflected simple root.** If `αᵢ ≠ αⱼ` are simple roots and
`αᵢ - ⟨αᵢ, αⱼ^∨⟩ αⱼ = c • ∑ₗ fₗ αₗ`, a multiple of a sum of simple roots, then `1 = c fᵢ` and
`-⟨αᵢ, αⱼ^∨⟩ = c fⱼ`, because the simple roots are linearly independent. -/
theorem one_eq_and_neg_pairing_eq_of_root_sub_eq_smul_sum {i j : ι} (hij : i ≠ j)
    (hi : i ∈ b.support) (hj : j ∈ b.support) {c : R} {f : ι → ℕ}
    (h : P.root i - P.pairing i j • P.root j = c • ∑ l ∈ b.support, f l • P.root l) :
    1 = c * f i ∧ -P.pairing i j = c * f j := by
  classical
  have h := linearIndepOn_finset_iff.mp b.linearIndepOn_root
    (fun l ↦ (if l = i then 1 else 0) - (if l = j then P.pairing i j else 0) - c * f l) <| by
      simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', hi, hj, ↓reduceIte, mul_smul, ← Finset.smul_sum,
        Nat.cast_smul_eq_nsmul, ← h, sub_self]
  have hi' := h i hi
  have hj' := h j hj
  simp only [hij, hij.symm, ↓reduceIte, sub_zero, zero_sub] at hi' hj'
  exact ⟨by linear_combination hi', by linear_combination hj'⟩

/-- **Distinct simple roots pair nonpositively.** The root `sⱼ αᵢ = αᵢ - ⟨αᵢ, αⱼ^∨⟩ αⱼ` is a
combination of simple roots with coefficients all of one sign; its coefficient on `αᵢ` is `1`, so
its coefficient `-⟨αᵢ, αⱼ^∨⟩` on `αⱼ` is nonnegative. -/
theorem pairing_le_zero_of_ne [PartialOrder R] [IsOrderedAddMonoid R] [ZeroLEOneClass R] {i j : ι}
    (hij : i ≠ j) (hi : i ∈ b.support) (hj : j ∈ b.support) :
    P.pairing i j ≤ 0 := by
  obtain ⟨f, -, hf⟩ := b.exists_root_eq_sum_nat_or_neg (P.reflectionPerm j i)
  rw [root_reflectionPerm, reflection_apply_root] at hf
  rcases hf with hf | hf
  · have h : P.pairing i j = -(f j : R) := by
      linear_combination -(b.one_eq_and_neg_pairing_eq_of_root_sub_eq_smul_sum hij hi hj (c := 1)
        (by rw [hf, one_smul])).2
    rw [h]
    exact neg_nonpos.mpr (Nat.cast_nonneg' _)
  · -- The coefficient `1 = -fᵢ` on `αᵢ` forces `1 ≤ 0`, so `R` is trivial.
    have h : (1 : R) + f i = 0 := by
      linear_combination (b.one_eq_and_neg_pairing_eq_of_root_sub_eq_smul_sum hij hi hj (c := -1)
        (by rw [hf, neg_one_smul])).1
    have h₁ : (1 : R) ≤ 0 := h ▸ le_add_of_nonneg_right (Nat.cast_nonneg' _)
    exact (eq_of_zero_eq_one (le_antisymm zero_le_one h₁) _ _).le

end RootPairing.Base
