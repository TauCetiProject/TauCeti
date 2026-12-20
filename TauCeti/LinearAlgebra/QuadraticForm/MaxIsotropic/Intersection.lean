/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.MaxIsotropic.Card
import TauCeti.LinearAlgebra.Submodule.Basic

/-!
# The intersection-dimension generating function

Let `(V, Q)` be a weakly metabolic quadratic space of dimension `2n` over a finite field with `q`
elements, and fix a maximal isotropic subspace `W`. This file proves that
`∑_Z z ^ dim (Z ∩ W) = ∏_{i < n} (z + q ^ i)`, the sum running over all maximal isotropic
subspaces `Z`, for `z` in any commutative semiring. Dividing by the number `∏_{i < n} (q ^ i + 1)`
of maximal isotropic subspaces, the dimension of `Z ∩ W` for a uniformly random `Z` is distributed
as a sum of independent Bernoulli variables with parameters `1 / (q ^ i + 1)`, `i < n`. This is the
finite law in Poonen and Rains' model for Selmer groups.

The proof inducts on `n` through reduction by a line `X ⊆ W`. Reduction lowers `dim (Z ∩ W)` by
`dim (Z ∩ X)` (`QuadraticMap.finrank_isotropicReduction_inf_add_finrank_inf`), which is `1` for the
unique member of each fibre containing `X` and `0` for the other `q ^ (n - 1)` members.

## Main results

* `QuadraticMap.IsWeaklyMetabolic.finsum_pow_finrank_inf_eq_prod`: the generating function
  `∑_Z z ^ dim (Z ∩ W) = ∏_{i < n} (z + q ^ i)`.
* `QuadraticMap.IsWeaklyMetabolic.finsum_pow_finrank_inf_div_ncard_eq_prod`: its normalized form,
  the probability generating function `∏_{i < n} (z + q ^ i) / (q ^ i + 1)` of `dim (Z ∩ W)` for a
  uniformly random `Z`.

## References

* B. Poonen and E. Rains, *Random maximal isotropic subspaces and Selmer groups*,
  J. Amer. Math. Soc. 25 (2012), §2.1, Proposition 2.6(c),(d) and Remark 2.7.
-/

public section

open Module

namespace QuadraticMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q : QuadraticForm K V}

/-- In the fibre of reduction by an isotropic line `X` over `U`, only the canonical lift of `U`
contains `X`, so `∑_Z z ^ dim (Z ∩ X) = z + q ^ (n - 1)` over the fibre. -/
private theorem IsWeaklyMetabolic.sum_fiber_pow_finrank_inf [Finite K] {R : Type*}
    [CommSemiring R] [Fintype Q.maxIsotropicSubspaces] (hQ : Q.IsWeaklyMetabolic) {n : ℕ}
    (hV : finrank K V = 2 * n) {X : Submodule K V} (hX : Q.IsTotallyIsotropic X)
    (hX1 : finrank K X = 1) (U : (Q.orthogonalQuotientForm X hX).maxIsotropicSubspaces)
    (z : R) :
    ∑ Z with Q.isotropicReduction hX Z = U, z ^ finrank K ↥((Z : Submodule K V) ⊓ X) =
      z + (Nat.card K : R) ^ (n - 1) := by
  classical
  set s := Finset.univ.filter fun Z ↦ Q.isotropicReduction hX Z = U
  set L := Q.isotropicReductionLift hX U
  have hL : L ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    isotropicReduction_isotropicReductionLift hX U⟩
  have hcard : s.card = Nat.card K ^ (n - 1) + 1 := by
    rw [← hQ.natCard_isotropicReduction_fiber_of_finrank_eq_one hX U hV hX1,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- the lift meets `X` in `X`, every other member of the fibre meets it in `0`
  have hLX : finrank K ↥((L : Submodule K V) ⊓ X) = 1 := by
    rw [inf_eq_right.mpr (le_isotropicReductionLift hX U), hX1]
  have hZX : ∀ Z ∈ s.erase L, finrank K ↥((Z : Submodule K V) ⊓ X) = 0 := by
    intro Z hZ
    obtain ⟨hZL, hZ⟩ := Finset.mem_erase.mp hZ
    have hXZ : ¬ X ≤ Z := fun hXZ ↦ hZL <|
      (isotropicReductionLift_isotropicReduction_of_le hX Z hXZ).symm.trans
        (congrArg (Q.isotropicReductionLift hX) (Finset.mem_filter.mp hZ).2)
    rw [inf_comm, ((Submodule.isAtom_iff_finrank_eq_one.mpr hX1).not_le_iff_disjoint.mp
      hXZ).eq_bot, finrank_bot]
  -- the other `q ^ (n - 1)` members each contribute `1`
  have hrest : ∑ Z ∈ s.erase L, z ^ finrank K ↥((Z : Submodule K V) ⊓ X) =
      (Nat.card K : R) ^ (n - 1) := by
    rw [Finset.sum_congr rfl fun Z hZ ↦ by rw [hZX Z hZ, pow_zero], Finset.sum_const,
      Finset.card_erase_of_mem hL, hcard]
    simp
  rw [← Finset.add_sum_erase s _ hL, hLX, pow_one, hrest]

/-- **The intersection-dimension generating function.** Let `(V, Q)` be weakly metabolic of
dimension `2n` over a finite field with `q` elements and `W` a maximal isotropic subspace. Then
`∑_Z z ^ dim (Z ∩ W) = ∏_{i < n} (z + q ^ i)`, the sum running over all maximal isotropic
subspaces `Z`, for every `z` in a commutative semiring. -/
theorem IsWeaklyMetabolic.finsum_pow_finrank_inf_eq_prod [Finite K] {R : Type*} [CommSemiring R]
    (hQ : Q.IsWeaklyMetabolic) {n : ℕ} (hV : finrank K V = 2 * n) {W : Submodule K V}
    (hW : Q.IsMaxIsotropic W) (z : R) :
    ∑ᶠ Z : Q.maxIsotropicSubspaces, z ^ finrank K ↥((Z : Submodule K V) ⊓ W) =
      ∏ i ∈ Finset.range n, (z + (Nat.card K : R) ^ i) := by
  classical
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := Module.finrank_zero_iff.mp hV
    -- every summand is `1`, and there is exactly one maximal isotropic subspace
    have := Fintype.ofFinite Q.maxIsotropicSubspaces
    simp only [Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _), pow_zero,
      finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_one]
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hQ.ncard_maxIsotropicSubspaces hV,
      Finset.prod_range_zero, Finset.prod_range_zero, Nat.cast_one]
  | succ n ih =>
    -- reduce by an isotropic line `X = K ∙ v` inside `W`
    obtain ⟨v, hvW, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show W ≠ ⊥ by
      rintro rfl
      simpa using hQ.finrank_eq hV hW)
    have hXW : K ∙ v ≤ W := (Submodule.span_singleton_le_iff_mem v W).mpr hvW
    have hX : Q.IsTotallyIsotropic (K ∙ v) := hW.isTotallyIsotropic.mono hXW
    have hX1 : finrank K (K ∙ v) = 1 := finrank_span_singleton hv
    have hdim : finrank K (Q.polarBilin.SymplecticNormal (K ∙ v)) = 2 * n := by
      have := hQ.finrank_symplecticNormal_add_two_mul_finrank hX
      omega
    let W' : Q.maxIsotropicSubspaces := ⟨W, mem_maxIsotropicSubspaces.mpr hW⟩
    have hW' := mem_maxIsotropicSubspaces.mp (Q.isotropicReduction hX W').property
    have := Fintype.ofFinite Q.maxIsotropicSubspaces
    have := Fintype.ofFinite (Q.orthogonalQuotientForm _ hX).maxIsotropicSubspaces
    -- sum over the fibres of the reduction, each contributing the factor `z + q ^ n`
    rw [Finset.prod_range_succ, ← ih (hQ.orthogonalQuotientForm hX) hdim hW',
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      ← Finset.sum_fiberwise Finset.univ (Q.isotropicReduction hX), Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    have hfib := hQ.sum_fiber_pow_finrank_inf hV hX hX1 U z
    rw [Nat.add_sub_cancel] at hfib
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z hZ ↦ ?_
    rw [← pow_add, ← finrank_isotropicReduction_inf_add_finrank_inf hX (W := W') hXW Z,
      (Finset.mem_filter.mp hZ).2]

/-- **The law of the intersection dimension.** Let `(V, Q)` be weakly metabolic of dimension `2n`
over a finite field with `q` elements and `W` a maximal isotropic subspace. For a uniformly random
maximal isotropic subspace `Z`, the probability generating function of `dim (Z ∩ W)` is
`∏_{i < n} (z + q ^ i) / (q ^ i + 1)`: the law of a sum of independent Bernoulli variables with
parameters `1 / (q ^ i + 1)`, `i < n`. -/
theorem IsWeaklyMetabolic.finsum_pow_finrank_inf_div_ncard_eq_prod [Finite K] {R : Type*}
    [Semifield R] (hQ : Q.IsWeaklyMetabolic) {n : ℕ} (hV : finrank K V = 2 * n)
    {W : Submodule K V} (hW : Q.IsMaxIsotropic W) (z : R) :
    (∑ᶠ Z : Q.maxIsotropicSubspaces, z ^ finrank K ↥((Z : Submodule K V) ⊓ W)) /
        Q.maxIsotropicSubspaces.ncard =
      ∏ i ∈ Finset.range n, (z + (Nat.card K : R) ^ i) / ((Nat.card K : R) ^ i + 1) := by
  rw [hQ.finsum_pow_finrank_inf_eq_prod hV hW, hQ.ncard_maxIsotropicSubspaces hV, Nat.cast_prod,
    ← Finset.prod_div_distrib]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]

end QuadraticMap
