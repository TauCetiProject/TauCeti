/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Sharp Lipschitz bounds for Hermitian Ky Fan sums

The sum of the largest `k` eigenvalues of a Hermitian matrix is stable under perturbations
even when the eigenvalues at the cutoff coincide. Weyl's bound
`Matrix.IsHermitian.abs_eigenvalues₀_sub_le_norm` controls each summand in the Euclidean
operator norm. Translating by the identity moves all summands by one, so the resulting
constant is optimal (`Matrix.lipschitzWith_prefixSum_eigenvalues₀_iff`).

We use `TauCeti.prefixSum` on the decreasing list of eigenvalues. Once `k` reaches the
dimension this sums the entire list, so the optimal constant stops growing.
-/

public section

open TauCeti
open scoped Matrix.Norms.L2Operator NNReal

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A B : Matrix ι ι 𝕜}

/-- A scalar shift of a Hermitian matrix translates its Ky Fan sum by the shift times
the number of eigenvalues being summed. -/
theorem IsHermitian.prefixSum_eigenvalues₀_add_smul_one (hA : A.IsHermitian) (t : ℝ) (k : ℕ) :
    prefixSum k (hA.add (isHermitian_one.smul (IsSelfAdjoint.all t))).eigenvalues₀ =
      prefixSum k hA.eigenvalues₀ + (min k (Fintype.card ι) : ℕ) * t := by
  rw [hA.eigenvalues₀_add_smul_one t, prefixSum_add]
  congr 1
  rw [← prefixSum_min, prefixSum_eq_sum_castLE (min_le_right _ _)]
  simp

/-- Weyl's perturbation bound summed over the largest `k` eigenvalues. -/
theorem IsHermitian.abs_prefixSum_eigenvalues₀_sub_le_norm (hA : A.IsHermitian)
    (hB : B.IsHermitian) (k : ℕ) :
    |prefixSum k hA.eigenvalues₀ - prefixSum k hB.eigenvalues₀| ≤
      (min k (Fintype.card ι) : ℕ) * ‖A - B‖ := by
  rw [← prefixSum_sub, ← prefixSum_min, prefixSum_eq_sum_castLE (min_le_right _ _)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Pi.sub_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      hA.abs_eigenvalues₀_sub_le_norm hB (Fin.castLE (min_le_right k (Fintype.card ι)) i)

/-- The Ky Fan sum is Lipschitz in the Euclidean operator norm, without a gap hypothesis. -/
theorem lipschitzWith_prefixSum_eigenvalues₀ (k : ℕ) :
    LipschitzWith (min k (Fintype.card ι) : ℕ)
      (fun A : {A : Matrix ι ι 𝕜 // A.IsHermitian} ↦ prefixSum k A.property.eigenvalues₀) := by
  refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
  simpa only [Subtype.dist_eq, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_natCast] using
    A.property.abs_prefixSum_eigenvalues₀_sub_le_norm B.property k

/-- The optimal Lipschitz constant of the Ky Fan sum in operator norm is the number of
summands, including for the empty matrix. -/
theorem lipschitzWith_prefixSum_eigenvalues₀_iff (k : ℕ) {K : ℝ≥0} :
    LipschitzWith K
      (fun A : {A : Matrix ι ι 𝕜 // A.IsHermitian} ↦ prefixSum k A.property.eigenvalues₀) ↔
      (min k (Fintype.card ι) : ℕ) ≤ K := by
  refine ⟨fun h ↦ ?_, (lipschitzWith_prefixSum_eigenvalues₀ k).weaken⟩
  cases isEmpty_or_nonempty ι with
  | inl hι => simp
  | inr hι =>
    have h₀ : (0 : Matrix ι ι 𝕜).IsHermitian := isHermitian_zero
    have h₁ := h₀.add (isHermitian_one.smul (IsSelfAdjoint.all (1 : ℝ)))
    have bound := h.dist_le_mul ⟨_, h₁⟩ ⟨_, h₀⟩
    rw [h₀.prefixSum_eigenvalues₀_add_smul_one 1 k] at bound
    rw [← NNReal.coe_le_coe]
    simpa only [Subtype.dist_eq, dist_eq_norm, one_smul, zero_add, sub_zero, norm_one,
      mul_one, add_sub_cancel_left, Real.norm_eq_abs, Nat.abs_cast, NNReal.coe_natCast] using bound

end Matrix
