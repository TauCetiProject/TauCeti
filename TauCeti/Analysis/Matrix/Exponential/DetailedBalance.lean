/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.LinearAlgebra.Matrix.DetailedBalance
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Stationarity and detailed balance for matrix exponentials

For continuous-time Markov chains, stationarity and detailed balance for a generator are
equivalent to the corresponding transition laws. Exponential intertwining proves preservation,
and differentiating the exponential line at zero recovers the generator identities.

The [symmetry of the semigroup][symmetry] in Axiom Math's CycleCutoff is the uniform-weight
case of the detailed-balance identity.

[symmetry]: https://github.com/AxiomMath/CycleCutoff/blob/4e849131d4de455192aaae9ef510b90a1e81fb2b/CycleCutoff/Generator/SemigroupSymmetric.lean#L33-L41
-/

public section

open Filter NormedSpace
open scoped Matrix Matrix.Norms.Operator Topology

namespace Matrix

section Stationarity

variable {n 𝕜 R : Type*} [Fintype n] [DecidableEq n]

section

variable [NontriviallyNormedField 𝕜] [CharZero 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R]
  [CompleteSpace R]

/-- Stationarity for the generator is equivalent to being fixed by the transition
operators along any germ with unique derivative at zero when the exponential series has
positive radius. -/
theorem vecMul_eq_zero_iff_eventuallyEq_vecMul_exp_smul
    {Q : Matrix n n R} {π : n → R} {s : Set 𝕜}
    (hr : 0 < (expSeries 𝕜 (Matrix n n R)).radius) (hs : UniqueDiffWithinAt 𝕜 s 0) :
    π ᵥ* Q = 0 ↔ (fun t : 𝕜 ↦ π ᵥ* exp (t • Q)) =ᶠ[𝓝[s] 0] fun _ ↦ π := by
  -- Replicate over the same index to use `hr` for both matrices.
  -- Row replication is injective when the index is nonempty.
  obtain _ | _ := isEmpty_or_nonempty n
  · exact ⟨fun _ ↦ Eventually.of_forall fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ Subsingleton.elim _ _⟩
  have he := mul_eq_mul_iff_eventuallyEq_exp_smul_mul
    (A := (0 : Matrix n n R)) (B := Q) (X := replicateRow n π) hr hr hs
  rw [Matrix.zero_mul, ← replicateRow_vecMul] at he
  constructor
  · intro h
    have hzero : (0 : Matrix n n R) = replicateRow n (π ᵥ* Q) := by
      rw [h, replicateRow_zero]
    filter_upwards [he.mp hzero] with t ht
    rw [smul_zero, exp_zero, Matrix.one_mul, ← replicateRow_vecMul, replicateRow_inj] at ht
    exact ht.symm
  · intro h
    have hzero := he.mpr (by
      filter_upwards [h] with t ht
      rw [smul_zero, exp_zero, Matrix.one_mul, ← replicateRow_vecMul, ht])
    exact (replicateRow_eq_zero _).mp hzero.symm

end

/-- A real row vector is stationary for the generator exactly when it is fixed by all
nonnegative-time transition operators. -/
theorem vecMul_eq_zero_iff_forall_vecMul_exp_smul (Q : Matrix n n ℝ) (π : n → ℝ) :
    π ᵥ* Q = 0 ↔ ∀ t : ℝ, 0 ≤ t → π ᵥ* exp (t • Q) = π := by
  refine ⟨fun h t _ ↦ vecMul_exp_smul_eq_self_of_vecMul_eq_zero h t, fun h ↦ ?_⟩
  have hr : 0 < (expSeries ℝ (Matrix n n ℝ)).radius := expSeries_radius_pos ℝ _
  exact (vecMul_eq_zero_iff_eventuallyEq_vecMul_exp_smul (Q := Q) (π := π)
    hr (uniqueDiffWithinAt_Ioi (0 : ℝ))).mpr
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ h t ht.le)

end Stationarity

section DetailedBalance

variable {n R : Type*}

section Exponential

variable [Fintype n] [DecidableEq n]

/-- Exponentiating a matrix preserves its detailed-balance weights. -/
theorem HasDetailedBalance.exp [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    {Q : Matrix n n R} {π : n → R} (h : Q.HasDetailedBalance π) :
    (exp Q).HasDetailedBalance π := by
  rw [hasDetailedBalance_iff_diagonal_mul_eq_transpose_mul]
  have hQ : SemiconjBy (diagonal π) Q Qᵀ :=
    hasDetailedBalance_iff_diagonal_mul_eq_transpose_mul.mp h
  -- When there is no rational algebra structure, the exponential is the identity.
  obtain _ | ⟨⟨ratAlgebra⟩⟩ := isEmpty_or_nonempty (Algebra ℚ (Matrix n n R))
  · simp
  let +nondep : Algebra ℚ (Matrix n n R) := ratAlgebra
  rw [exp_eq_tsum_rat, transpose_tsum]
  by_cases hs : Summable (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • Q ^ k)
  · refine SemiconjBy.tsum_right _ hs hs.matrix_transpose fun k ↦ ?_
    have ht : (((k.factorial⁻¹ : ℚ) • Q ^ k)ᵀ) = (k.factorial⁻¹ : ℚ) • (Qᵀ ^ k) := by
      rw [← transpose_pow]
      exact map_rat_smul (transposeAddEquiv n n R) _ _
    rw [ht]
    exact (hQ.pow_right k).smul_right _
  · have ht := summable_matrix_transpose.not.mpr hs
    simp only [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable ht,
      Matrix.mul_zero, Matrix.zero_mul]

/-- The exponential line of a matrix preserves its detailed-balance weights at every
time. -/
theorem HasDetailedBalance.exp_smul {S : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] [SMul S R] [SMulCommClass S R R]
    {Q : Matrix n n R} {π : n → R} (h : Q.HasDetailedBalance π) (t : S) :
    (NormedSpace.exp (t • Q)).HasDetailedBalance π :=
  (h.smul t).exp

variable {𝕜 : Type*} [NormedCommRing R] [CompleteSpace R]
  [NontriviallyNormedField 𝕜] [CharZero 𝕜] [NormedAlgebra 𝕜 R]

/-- Detailed balance is determined by the weights of the exponential line on
any germ with unique derivative at zero when the exponential series has positive radius. -/
theorem hasDetailedBalance_iff_eventually_hasDetailedBalance_exp_smul
    {Q : Matrix n n R} {π : n → R} {s : Set 𝕜}
    (hr : 0 < (expSeries 𝕜 (Matrix n n R)).radius) (hs : UniqueDiffWithinAt 𝕜 s 0) :
    Q.HasDetailedBalance π ↔
      ∀ᶠ t : 𝕜 in 𝓝[s] 0, (NormedSpace.exp (t • Q)).HasDetailedBalance π := by
  let : Algebra ℚ R := Algebra.compHom R (algebraMap ℚ 𝕜)
  refine ⟨fun h ↦ Eventually.of_forall h.exp_smul, fun h ↦ ?_⟩
  rw [hasDetailedBalance_iff_diagonal_mul_eq_transpose_mul]
  symm
  apply mul_eq_mul_of_eventuallyEq_exp_smul_mul hr hr hs
  filter_upwards [h] with t ht
  symm
  rw [← transpose_smul, exp_transpose]
  exact hasDetailedBalance_iff_diagonal_mul_eq_transpose_mul.mp ht

end Exponential

/-- On a real matrix, generator detailed balance is equivalent to detailed balance
of every nonnegative-time exponential, without sign restrictions on the weights. -/
theorem detailedBalance_iff_forall_exp_smul [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (π : n → ℝ) :
    Q.HasDetailedBalance π ↔ ∀ t : ℝ, 0 ≤ t → (NormedSpace.exp (t • Q)).HasDetailedBalance π := by
  refine ⟨fun h t _ ↦ h.exp_smul t, fun h ↦ ?_⟩
  have hr : 0 < (expSeries ℝ (Matrix n n ℝ)).radius := expSeries_radius_pos ℝ _
  exact (hasDetailedBalance_iff_eventually_hasDetailedBalance_exp_smul (Q := Q) (π := π)
    hr (uniqueDiffWithinAt_Ioi (0 : ℝ))).mpr
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ h t ht.le)

end DetailedBalance

end Matrix
