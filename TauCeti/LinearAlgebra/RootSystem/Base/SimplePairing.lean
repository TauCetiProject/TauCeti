/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Span.AddMonoidHom

/-!
# Pairings with the simple roots of a base

A root pairing with a base is crystallographic (`RootPairing.Base.isCrystallographic`): all pairings
`⟨αᵢ, αⱼ^∨⟩` are integers, because roots and coroots are integer combinations of the simple ones.
So integrality need not be assumed of a root pairing given with a base.

Let `b` be a base of a root pairing over a partially ordered commutative ring in which addition
is monotone and `0 ≤ 1`. For distinct simple roots `αᵢ` and `αⱼ`, the root
`sⱼ αᵢ = αᵢ - ⟨αᵢ, αⱼ^∨⟩ αⱼ` is a combination of simple roots whose coefficients all have one
sign. Its coefficient on `αᵢ` is `1`, so its coefficient `-⟨αᵢ, αⱼ^∨⟩`
on `αⱼ` is nonnegative: `⟨αᵢ, αⱼ^∨⟩ ≤ 0` (`RootPairing.Base.pairing_le_zero_of_ne`).

Mathlib's `RootPairing.Base.pairingIn_le_zero_of_ne` is the integral form of this for a finite
crystallographic root pairing over a domain. Here the root pairing need not be finite, the ring need
not be a domain, and integrality is not a hypothesis.

## Main results

* `RootPairing.Base.isCrystallographic`: a root pairing with a base is crystallographic.
* `RootPairing.Base.pairing_le_zero_of_ne`: distinct simple roots pair nonpositively.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Springer
  (1972), §10.1.
-/

public section

namespace RootPairing.Base

/-- **A root pairing with a base is crystallographic**, over any commutative ring: every pairing
`⟨αᵢ, αⱼ^∨⟩` is an integer, so `[P.IsCrystallographic]` need not be assumed when a base is given. -/
theorem isCrystallographic {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base) :
    P.IsCrystallographic := by
  classical
  have hroot (i : ι) : ∃ f : b.support → ℤ, ∑ k, f k • P.root k = P.root i :=
    (Submodule.mem_span_image_finset_iff_exists_fun ℤ).mp (b.root_mem_span_int i)
  -- for `αⱼ` simple, `αᵢ` and `sⱼ αᵢ = αᵢ - ⟨αᵢ, αⱼ^∨⟩ αⱼ` have integer coordinates
  have hsimple (i : ι) (j : b.support) : ∃ z : ℤ, P.pairing i j = z := by
    obtain ⟨f, hf⟩ := hroot i
    obtain ⟨g, hg⟩ := hroot (P.reflectionPerm j i)
    have h : ∑ k : b.support, (if k = j then P.pairing i j else 0) • P.root k =
        ∑ k : b.support, ((f k - g k : ℤ) : R) • P.root k := by
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Int.cast_smul_eq_zsmul, sub_smul, Finset.sum_sub_distrib, hf, hg, root_reflectionPerm,
        reflection_apply_root]
      abel
    exact ⟨f j - g j, by
      simpa using Fintype.linearIndependent_iffₛ.mp b.linearIndepOn_root _ _ h j⟩
  -- the other coroots are integer combinations of the simple ones
  refine ⟨fun i j ↦ ?_⟩
  obtain ⟨z, hz⟩ := Submodule.exists_intCast_eq_of_mem_span_int (f := P.toLinearMap (P.root i))
    (Set.forall_mem_image.mpr fun k hk ↦ by simpa using hsimple i ⟨k, hk⟩) (b.coroot_mem_span_int j)
  exact ⟨z, by simpa using hz.symm⟩

variable {ι R M N : Type*} [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R] [ZeroLEOneClass R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
  (b : P.Base)

/-- **Distinct simple roots pair nonpositively.** The root `sⱼ αᵢ = αᵢ - ⟨αᵢ, αⱼ^∨⟩ αⱼ` is a
combination of simple roots with coefficients all of one sign; its coefficient on `αᵢ` is `1`, so
its coefficient `-⟨αᵢ, αⱼ^∨⟩` on `αⱼ` is nonnegative. -/
theorem pairing_le_zero_of_ne {i j : ι} (hij : i ≠ j) (hi : i ∈ b.support) (hj : j ∈ b.support) :
    P.pairing i j ≤ 0 := by
  classical
  obtain ⟨f, -, hf⟩ := b.exists_root_eq_sum_nat_or_neg (P.reflectionPerm j i)
  rw [root_reflectionPerm, reflection_apply_root] at hf
  -- The coefficients on `αᵢ` and `αⱼ` of `αᵢ - ⟨αᵢ, αⱼ^∨⟩ αⱼ = c • ∑ₗ fₗ αₗ`, for `c = ±1`.
  have key {c : R} (hc : P.root i - P.pairing i j • P.root j =
      c • ∑ l ∈ b.support, f l • P.root l) : 1 = c * f i ∧ -P.pairing i j = c * f j := by
    have h := linearIndepOn_finset_iff.mp b.linearIndepOn_root
      (fun l ↦ (if l = i then 1 else 0) - (if l = j then P.pairing i j else 0) - c * f l) <| by
        simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', hi, hj, ↓reduceIte, mul_smul, ← Finset.smul_sum,
          Nat.cast_smul_eq_nsmul, ← hc, sub_self]
    have hi' := h i hi
    have hj' := h j hj
    simp only [hij, hij.symm, ↓reduceIte, sub_zero, zero_sub] at hi' hj'
    exact ⟨by linear_combination hi', by linear_combination hj'⟩
  rcases hf with hf | hf
  · have h : P.pairing i j = -(f j : R) := by
      linear_combination -(key (c := 1) (by rw [hf, one_smul])).2
    rw [h]
    exact neg_nonpos.mpr (Nat.cast_nonneg' _)
  · -- The coefficient `1 = -fᵢ` on `αᵢ` forces `1 ≤ 0`, so `R` is trivial.
    have h : (1 : R) + f i = 0 := by
      linear_combination (key (c := -1) (by rw [hf, neg_one_smul])).1
    have h₁ : (1 : R) ≤ 0 := h ▸ le_add_of_nonneg_right (Nat.cast_nonneg' _)
    exact (eq_of_zero_eq_one (le_antisymm zero_le_one h₁) _ _).le

end RootPairing.Base
