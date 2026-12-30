/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.LocalDegree
public import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Basic
import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Pullback

/-!
# Local slope sums above a place

For a Galois extension of number fields, the places above one place form an orbit.
If conjugation permutes a finite family of weights with their multiplicities, the sum of
their values divided by the local degree depends only on the place downstairs.
For rational global weights one takes the value of each weight at the chosen place.
For finitely supported coefficients and any section of restriction,
`hasFiniteSupport_sum_div_localDegree` gives finite support of the local totals.
Under the same permutation hypothesis, over a division semiring of characteristic zero,
`finrank_mul_finsum_sum_div_localDegree` identifies the extension degree times their sum
with the weighted sum of the degrees upstairs. For global weights this gives the product
formula `finsum_sum_div_localDegree_eq_zero` for every such section.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), (10.3), p. 48,
  and Corollary 14.3, p. 70.
-/

public section

open scoped Pointwise

namespace TauCeti.GlobalNumberFields.Place

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

/-- The sum of slopes with multiplicity is independent of the place over the base place.
Each automorphism need only admit a permutation preserving the weights and multiplicities.
The permutations need not define an action on the index type. -/
theorem sum_div_localDegree_eq_of_under_eq {ι R : Type*} [Fintype ι]
    [AddCommMonoidWithOne R] [Div R]
    (a : ι → Place L → R) (m : ι → ℕ)
    (hinv : ∀ σ : L ≃ₐ[K] L, ∃ e : Equiv.Perm ι,
      (∀ i, m (e i) = m i) ∧ ∀ i v, a (e i) (σ • v) = a i v)
    {v w : Place L} (h : under K v = under K w) :
    ∑ i, m i • (a i v / localDegree K v) = ∑ i, m i • (a i w / localDegree K w) := by
  obtain ⟨σ, rfl⟩ := exists_smul_eq_of_under_eq h
  obtain ⟨e, hm, ha⟩ := hinv σ
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  rw [hm, ha, localDegree_smul]

variable {ι : Type*} [Fintype ι] {w : Place K → Place L}

omit [IsGalois K L] in
/-- For an injective choice of places, a finite family of finitely supported coefficients
has finitely supported local slope totals with arbitrary natural multiplicities. -/
theorem hasFiniteSupport_sum_div_localDegree {R : Type*} [DivisionSemiring R]
    (a : ι → Place L →₀ R) (m : ι → ℕ) (hw : Function.Injective w) :
    Function.HasFiniteSupport fun u ↦ ∑ i, m i • (a i (w u) / localDegree K (w u)) := by
  simp only [div_eq_mul_inv, nsmul_eq_mul]
  apply Function.HasFiniteSupport.sum
  intro i
  exact Function.HasFiniteSupport.mul_right _ <|
    ((a i).hasFiniteSupport.fun_comp_of_injective hw).mul_left _

open Filter.TendstoCofinite in
/-- For finitely supported coefficients permuted with their multiplicities by conjugation,
any section of restriction gives a total which, multiplied by the extension degree, equals
the sum of the original degrees with multiplicity. -/
theorem finrank_mul_finsum_sum_div_localDegree {R : Type*} [DivisionSemiring R] [CharZero R]
    (a : ι → Place L →₀ R) (m : ι → ℕ)
    (hinv : ∀ σ : L ≃ₐ[K] L, ∃ e : Equiv.Perm ι,
      (∀ i, m (e i) = m i) ∧ ∀ i v, a (e i) (σ • v) = a i v)
    (hw : Function.LeftInverse (under K) w) :
    (Module.finrank K L : R) * (∑ᶠ u, ∑ i, m i • (a i (w u) / localDegree K (w u))) =
      ∑ i, m i • (a i).degree := by
  classical
  -- Keep the coefficient calculation with the degree comparison to share the local family x.
  have h := hasFiniteSupport_sum_div_localDegree a m hw.injective
  rw [Function.HasFiniteSupport] at h
  let x := Finsupp.ofSupportFinite _ h
  have he : weightedPullback R (under K) (localDegree K) x = ∑ i, m i • a i := by
    ext v
    have hd : (localDegree K v : R) ≠ 0 := by
      apply Nat.cast_ne_zero.mpr
      cases v with
      | inl p =>
        have : CharZero K := (algebraMap K L).charZero
        have : NumberField K := NumberField.of_tower ℚ L K
        rw [localDegree_inl]
        exact (NumberField.FinitePlace.localDegree_pos (K := K) _).ne'
      | inr v =>
        exact right_ne_zero_of_mul (by
          rw [mult_mul_localDegree_inr]
          exact NumberField.InfinitePlace.mult_pos.ne')
    rw [weightedPullback_apply, sum_apply]
    simp only [x, Finsupp.ofSupportFinite_coe]
    rw [sum_div_localDegree_eq_of_under_eq (fun i ↦ a i) m hinv (hw (under K v)),
      Nat.cast_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_apply, smul_mul_assoc, div_mul_cancel₀ _ hd]
  have ht := congrArg Finsupp.degree he
  rw [degree_weightedPullback, map_sum] at ht
  have hx : (∑ᶠ u, x u) = x.degree := by
    rw [Finsupp.degree_apply, finsum_eq_sum_of_support_subset x x.fun_support_eq.subset]
  rw [← hx] at ht
  simpa only [x, Finsupp.ofSupportFinite_coe, map_nsmul] using ht

/-- For a finite family of global weights permuted with their multiplicities by conjugation,
the total of the local slopes with multiplicity is zero for any section of restriction. -/
theorem finsum_sum_div_localDegree_eq_zero (a : ι → globalWeight L) (m : ι → ℕ)
    (hinv : ∀ σ : L ≃ₐ[K] L, ∃ e : Equiv.Perm ι,
      (∀ i, m (e i) = m i) ∧ ∀ i v, (a (e i)).val (σ • v) = (a i).val v)
    (hw : Function.LeftInverse (under K) w) :
    (∑ᶠ u, ∑ i, m i • ((a i).val (w u) / localDegree K (w u))) = 0 := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  have h : (Module.finrank K L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  apply mul_left_cancel₀ h
  rw [finrank_mul_finsum_sum_div_localDegree (fun i ↦ (a i).val) m hinv hw, mul_zero]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [((mem_globalWeight L _).mp (a i).property).1, smul_zero]

end TauCeti.GlobalNumberFields.Place
