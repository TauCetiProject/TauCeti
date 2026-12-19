/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Sums of operators with orthogonal ranges

Pythagoras bounds the norm of a finite sum of operators with pairwise orthogonal ranges
by the square root of the sum of their squared operator norms. In particular, a sum of
`N` such operators of norm at most `C` has norm at most `√N * C`.

These estimates apply to the orthogonal-range pieces in projection averaging arguments.
Neither the source nor the target needs to be complete.

On a Hilbert space, star-orthogonal operators `S ⋆⟂ T` have orthogonal ranges
(`ContinuousLinearMap.inner_apply_apply_eq_zero_of_isStarOrtho`). For pairwise star-orthogonal
star projections `Pᵢ` this gives Bessel's inequality `∑ᵢ ‖Pᵢ x‖² ≤ ‖x‖²`
(`ContinuousLinearMap.sum_norm_apply_sq_le_of_isStarProjection`). Hence a combination
`∑ᵢ cᵢ • Pᵢ` with `‖cᵢ‖ ≤ M` has norm at most `M`
(`ContinuousLinearMap.norm_sum_smul_le_of_isStarProjection`, with the extended-norm form
`ContinuousLinearMap.eNorm_sum_smul_le_of_isStarProjection`), over either scalar field, and the
series `∑ᵢ Pᵢ x` converges unconditionally for an arbitrary index type
(`ContinuousLinearMap.summable_apply_of_isStarProjection`). The combination acts as
multiplication by `cᵢ` on the range of each `Pᵢ` and vanishes on the orthogonal complement of
their sum; with unimodular coefficients it is a partial isometry.
-/

public section

open scoped Function InnerProductSpace NNReal StarRing

namespace ContinuousLinearMap

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The norm of a sum of operators with orthogonal ranges is bounded by the square root
of the sum of their squared norms. Only indices in `s` need have orthogonal ranges. -/
theorem norm_sum_le_sqrt_sum_norm_sq_of_orthogonal (T : ι → E →L[𝕜] F) (s : Finset ι)
    (hT : (s : Set ι).Pairwise fun i j ↦ ∀ x y, ⟪T i x, T j y⟫_𝕜 = 0) :
    ‖∑ i ∈ s, T i‖ ≤ Real.sqrt (∑ i ∈ s, ‖T i‖ ^ 2) := by
  refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖∑ i ∈ s, T i x‖ ^ 2 ≤ (∑ i ∈ s, ‖T i‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
      (fun i hi j hj hij ↦ hT hi hj hij x x), Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) ((T i).le_opNorm x) 2
  have hs : 0 ≤ ∑ i ∈ s, ‖T i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [sum_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  simpa [mul_pow, Real.sq_sqrt hs] using hsq

/-- A sum of `N` operators with pairwise orthogonal ranges and norms at most `C` has
norm at most `√N * C`, including the empty sum. -/
theorem norm_sum_le_sqrt_card_mul_of_orthogonal (T : ι → E →L[𝕜] F) (s : Finset ι)
    (hT : (s : Set ι).Pairwise fun i j ↦ ∀ x y, ⟪T i x, T j y⟫_𝕜 = 0)
    {C : ℝ} (hbound : ∀ i ∈ s, ‖T i‖ ≤ C) :
    ‖∑ i ∈ s, T i‖ ≤ Real.sqrt s.card * C := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  have hC : 0 ≤ C := (norm_nonneg (T i)).trans (hbound i hi)
  refine (norm_sum_le_sqrt_sum_norm_sq_of_orthogonal T s hT).trans ?_
  have hsum : ∑ i ∈ s, ‖T i‖ ^ 2 ≤ (s.card : ℝ) * C ^ 2 := by
    simpa using Finset.sum_le_sum (s := s) fun i hi ↦
      pow_le_pow_left₀ (norm_nonneg _) (hbound i hi) 2
  calc Real.sqrt (∑ i ∈ s, ‖T i‖ ^ 2)
      ≤ Real.sqrt ((s.card : ℝ) * C ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt s.card * C := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hC]

section StarProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Star-orthogonal operators on a Hilbert space have orthogonal ranges: if `S ⋆⟂ T`, then
`⟪S x, T y⟫ = 0`. -/
theorem inner_apply_apply_eq_zero_of_isStarOrtho {S T : H →L[𝕜] H} (h : S ⋆⟂ T) (x y : H) :
    ⟪S x, T y⟫_𝕜 = 0 := by
  have h0 : (star S) (T y) = 0 := by simpa using congr($(h.symm.star_mul_eq_zero) y)
  rw [← adjoint_inner_right, ← star_eq_adjoint, h0, inner_zero_right]

/-- **Bessel's inequality for orthogonal projections.** If the `P i`, `i ∈ s`, are pairwise
star-orthogonal star projections, then `∑ i ∈ s, ‖P i x‖ ^ 2 ≤ ‖x‖ ^ 2`. -/
theorem sum_norm_apply_sq_le_of_isStarProjection {s : Finset ι} {P : ι → H →L[𝕜] H}
    (hP : ∀ i ∈ s, IsStarProjection (P i)) (hPo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on P))
    (x : H) : ∑ i ∈ s, ‖P i x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := 𝕜)
    (v := fun i ↦ P i x) fun i hi j hj hij ↦
      inner_apply_apply_eq_zero_of_isStarOrtho (hPo hi hj hij) x x, ← sum_apply]
  have hle := (le_opNorm (∑ i ∈ s, P i) x).trans
    (mul_le_of_le_one_left (norm_nonneg x) (IsStarProjection.sum hP hPo).norm_le)
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- **Combinations of orthogonal projections.** If the `P i`, `i ∈ s`, are pairwise
star-orthogonal star projections on a Hilbert space and every coefficient satisfies
`‖c i‖ ≤ M`, then `‖∑ i ∈ s, c i • P i‖ ≤ M`. -/
theorem norm_sum_smul_le_of_isStarProjection {s : Finset ι} {P : ι → H →L[𝕜] H}
    (hP : ∀ i ∈ s, IsStarProjection (P i)) (hPo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on P))
    {c : ι → 𝕜} {M : ℝ} (hM : 0 ≤ M) (hc : ∀ i ∈ s, ‖c i‖ ≤ M) :
    ‖∑ i ∈ s, c i • P i‖ ≤ M := by
  refine opNorm_le_bound _ hM fun x ↦ ?_
  have horth : (s : Set ι).Pairwise fun i j ↦ ⟪(c i • P i) x, (c j • P j) x⟫_𝕜 = 0 :=
    fun i hi j hj hij ↦ by
      simp [inner_smul_left, inner_smul_right,
        inner_apply_apply_eq_zero_of_isStarOrtho (hPo hi hj hij)]
  have hsq : ‖(∑ i ∈ s, c i • P i) x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [sum_apply, TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero horth, mul_pow]
    calc ∑ i ∈ s, ‖(c i • P i) x‖ ^ 2 ≤ ∑ i ∈ s, M ^ 2 * ‖P i x‖ ^ 2 :=
          Finset.sum_le_sum fun i hi ↦ by
            rw [smul_apply, norm_smul, mul_pow]
            gcongr
            exact hc i hi
      _ ≤ M ^ 2 * ‖x‖ ^ 2 := by
        rw [← Finset.mul_sum]
        gcongr
        exact sum_norm_apply_sq_le_of_isStarProjection hP hPo x
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- The extended-norm form of `ContinuousLinearMap.norm_sum_smul_le_of_isStarProjection`: a
combination `∑ i ∈ s, c i • P i` of pairwise star-orthogonal star projections with `‖c i‖ ≤ M`
satisfies `‖∑ i ∈ s, c i • P i‖ₑ ≤ M`. -/
theorem eNorm_sum_smul_le_of_isStarProjection {s : Finset ι} {P : ι → H →L[𝕜] H}
    (hP : ∀ i ∈ s, IsStarProjection (P i)) (hPo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on P))
    {c : ι → 𝕜} {M : ℝ≥0} (hc : ∀ i ∈ s, ‖c i‖ ≤ M) : ‖∑ i ∈ s, c i • P i‖ₑ ≤ M := by
  rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
  exact norm_sum_smul_le_of_isStarProjection hP hPo M.coe_nonneg hc

/-- **Orthogonal projections are summable.** If the `P i` are pairwise star-orthogonal star
projections on a Hilbert space, then for every `x` the series `∑ i, P i x` converges
unconditionally. No countability of the index type is needed. -/
theorem summable_apply_of_isStarProjection {P : ι → H →L[𝕜] H}
    (hP : ∀ i, IsStarProjection (P i)) (hPo : Pairwise ((· ⋆⟂ ·) on P)) (x : H) :
    Summable fun i ↦ P i x :=
  (TauCeti.summable_iff_summable_norm_sq_of_pairwise_inner_eq_zero (𝕜 := 𝕜)
    fun _ _ hij ↦ inner_apply_apply_eq_zero_of_isStarOrtho (hPo hij) x x).2 <|
      summable_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦
        sum_norm_apply_sq_le_of_isStarProjection (fun i _ ↦ hP i) (hPo.set_pairwise s) x

end StarProjection

end ContinuousLinearMap
