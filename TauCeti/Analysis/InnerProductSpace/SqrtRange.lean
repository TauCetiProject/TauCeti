/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.DouglasFactorization
import TauCeti.Analysis.InnerProductSpace.Gram.Factor
import TauCeti.Analysis.Real.Inequalities

/-!
# The range of the square root of a positive operator

For a positive bounded operator `C` on a Hilbert space `E` over `𝕜 = ℝ` or `ℂ`, this file studies
the range of the square root `C^{1/2} = cfc Real.sqrt C`. When `E` is a real Hilbert space and `C`
is the covariance operator of a Gaussian measure on `E`, this range is the Cameron–Martin space of
the measure.

Since `‖C^{1/2} x‖² = ⟪C x, x⟫`, Douglas's lemma describes the range by quadratic forms. It
contains `y` exactly when `|⟪y, x⟫|² ≤ K ⟪C x, x⟫` for some `K` and every `x`, and
`C₁^{1/2} E ⊆ C₂^{1/2} E` exactly when `⟪C₁ x, x⟫ ≤ K ⟪C₂ x, x⟫` for some `K` and every `x`.
For the Gram operator `K† K` of an operator `K`, the range of `(K† K)^{1/2}` is the range of `K†`;
in the regularization of ill-posed equations `K x = y` this makes the source condition
`x = (K† K)^{1/2} w` the same as `x = K† z`.

## Main definitions

* `ContinuousLinearMap.sqrtRange C`: the range of `C^{1/2}`, a submodule of `E`.

## Main results

* `ContinuousLinearMap.topologicalClosure_sqrtRange`: the closure of the range of `C^{1/2}` is the
  orthogonal complement of its kernel.
* `ContinuousLinearMap.IsPositive.range_le_sqrtRange`: the range of `C^{1/2}` contains the range of
  `C`.
* `ContinuousLinearMap.IsPositive.mem_sqrtRange_iff_exists_sq_norm_inner_le`: membership in
  `sqrtRange C` as a bound by the quadratic form of `C`.
* `ContinuousLinearMap.IsPositive.sqrtRange_le_sqrtRange_iff`: inclusion of two such ranges as a
  bound between the quadratic forms.
* `ContinuousLinearMap.sqrtRange_adjoint_comp_self`: the range of `(K† K)^{1/2}` is the range of
  `K†`.
* `ContinuousLinearMap.IsPositive.mem_sqrtRange_iff_summable_of_apply_self_eq_smul`: if
  `C bᵢ = aᵢ bᵢ` in a Hilbert basis `b` with `aᵢ > 0`, the range of `C^{1/2}` consists of the `y`
  with `∑ ‖⟪bᵢ, y⟫‖² / aᵢ < ∞`.
* `ContinuousLinearMap.IsPositive.sqrtRange_le_sqrtRange_iff_of_apply_self_eq_smul`: for `C₁` and
  `C₂` diagonal in one Hilbert basis, inclusion of the ranges of their square roots as a bound
  between their eigenvalues.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  Lemma 6.15, p. 531.
* R. G. Douglas, *On majorization, factorization, and range inclusion of operators on Hilbert
  space*, Proc. Amer. Math. Soc. 17 (1966), 413–415.
-/

public section

open RCLike
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- The range of the square root `C^{1/2} = cfc Real.sqrt C` of an operator `C` on a Hilbert
space. It is meant for positive `C`; for the covariance operator of a Gaussian measure on a real
Hilbert space it is the Cameron–Martin space of the measure. -/
noncomputable def sqrtRange (C : E →L[𝕜] E) : Submodule 𝕜 E :=
  (cfc Real.sqrt C).range

theorem sqrtRange_def (C : E →L[𝕜] E) : C.sqrtRange = (cfc Real.sqrt C).range :=
  (rfl)

theorem mem_sqrtRange_iff {C : E →L[𝕜] E} {y : E} :
    y ∈ C.sqrtRange ↔ ∃ x, cfc Real.sqrt C x = y :=
  .rfl

/-- The values of `C^{1/2}` lie in its range. -/
@[simp]
theorem cfc_sqrt_apply_mem_sqrtRange (C : E →L[𝕜] E) (x : E) :
    cfc Real.sqrt C x ∈ C.sqrtRange :=
  mem_sqrtRange_iff.2 ⟨x, rfl⟩

/-- The closure of the range of `C^{1/2}` is the orthogonal complement of its kernel, since
`C^{1/2}` is self-adjoint. -/
theorem topologicalClosure_sqrtRange (C : E →L[𝕜] E) :
    C.sqrtRange.topologicalClosure = (cfc Real.sqrt C).kerᗮ := by
  rw [sqrtRange_def, orthogonal_ker, IsSelfAdjoint.cfc.adjoint_eq]

/-- The range of `C^{1/2}` is orthogonal to its kernel. -/
theorem sqrtRange_le_orthogonal_ker (C : E →L[𝕜] E) :
    C.sqrtRange ≤ (cfc Real.sqrt C).kerᗮ :=
  C.sqrtRange.le_topologicalClosure.trans_eq C.topologicalClosure_sqrtRange

/-- The square root of the operator `0` has range `0`. -/
@[simp]
theorem sqrtRange_zero : (0 : E →L[𝕜] E).sqrtRange = ⊥ := by
  rw [sqrtRange_def, cfc_apply_zero, Real.sqrt_zero, map_zero]
  exact LinearMap.range_zero

namespace IsPositive

variable {C C₁ C₂ : E →L[𝕜] E}

/-- The values of a positive operator `C = C^{1/2} C^{1/2}` lie in the range of `C^{1/2}`. -/
theorem apply_mem_sqrtRange (hC : C.IsPositive) (x : E) : C x ∈ C.sqrtRange := by
  have h := DFunLike.congr_fun hC.adjoint_comp_cfc_sqrt x
  rw [IsSelfAdjoint.cfc.adjoint_eq] at h
  exact mem_sqrtRange_iff.2 ⟨_, h⟩

/-- The range of a positive operator `C` is contained in the range of `C^{1/2}`. -/
theorem range_le_sqrtRange (hC : C.IsPositive) : C.range ≤ C.sqrtRange := by
  rintro _ ⟨x, rfl⟩
  exact hC.apply_mem_sqrtRange x

/-- For a positive operator `C`, a vector `y` lies in the range of `C^{1/2}` exactly when the
functional `⟪y, ·⟫` is bounded by the quadratic form of `C`: `|⟪y, x⟫|² ≤ K ⟪C x, x⟫` for some
`K` and every `x`. -/
theorem mem_sqrtRange_iff_exists_sq_norm_inner_le (hC : C.IsPositive) {y : E} :
    y ∈ C.sqrtRange ↔ ∃ K : ℝ, ∀ x, ‖⟪y, x⟫_𝕜‖ ^ 2 ≤ K * re ⟪C x, x⟫_𝕜 := by
  have key : y ∈ C.sqrtRange ↔ (toSpanSingleton 𝕜 y).range ≤ (cfc Real.sqrt C).range := by
    rw [sqrtRange_def, toLinearMap_toSpanSingleton, LinearMap.range_toSpanSingleton,
      Submodule.span_singleton_le_iff_mem]
  rw [key, range_le_range_iff_exists_norm_adjoint_le]
  have hadj (x : E) : ‖adjoint (toSpanSingleton 𝕜 y) x‖ = ‖⟪y, x⟫_𝕜‖ := by
    rw [adjoint_toSpanSingleton]
    simp
  have hself : adjoint (cfc Real.sqrt C) = cfc Real.sqrt C := IsSelfAdjoint.cfc.adjoint_eq
  simp_rw [hadj, hself, ← hC.sq_norm_cfc_sqrt_apply]
  exact Real.exists_le_mul_iff_exists_sq_le_mul_sq (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _

/-- For positive operators `C₁` and `C₂`, the range of `C₁^{1/2}` is contained in the range of
`C₂^{1/2}` exactly when `⟪C₁ x, x⟫ ≤ K ⟪C₂ x, x⟫` for some `K` and every `x`. -/
theorem sqrtRange_le_sqrtRange_iff (h₁ : C₁.IsPositive) (h₂ : C₂.IsPositive) :
    C₁.sqrtRange ≤ C₂.sqrtRange ↔
      ∃ K : ℝ, ∀ x, re ⟪C₁ x, x⟫_𝕜 ≤ K * re ⟪C₂ x, x⟫_𝕜 := by
  rw [sqrtRange_def, sqrtRange_def, range_le_range_iff_exists_norm_adjoint_le]
  have hself (C : E →L[𝕜] E) : adjoint (cfc Real.sqrt C) = cfc Real.sqrt C :=
    IsSelfAdjoint.cfc.adjoint_eq
  simp_rw [hself, ← h₁.sq_norm_cfc_sqrt_apply,
    ← h₂.sq_norm_cfc_sqrt_apply]
  exact Real.exists_le_mul_iff_exists_sq_le_mul_sq (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _

end IsPositive

section HilbertBasis

variable {ι : Type*} (b : HilbertBasis ι 𝕜 E) {C C₁ C₂ : E →L[𝕜] E} {a a₁ a₂ : ι → ℝ}

omit [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
/-- The quadratic form of a self-adjoint operator `C` that multiplies each vector `b i` of a Hilbert
basis by a real `a i` is `re ⟪C x, x⟫ = ∑ a i ‖⟪b i, x⟫‖²`. -/
theorem hasSum_re_inner_apply_self_of_apply_self_eq_smul (hC : IsSelfAdjoint C)
    (hCb : ∀ i, C (b i) = (a i : 𝕜) • b i) (x : E) :
    HasSum (fun i ↦ a i * ‖⟪b i, x⟫_𝕜‖ ^ 2) (re ⟪C x, x⟫_𝕜) := by
  have h := (b.hasSum_inner_mul_inner (C x) x).mapL (reCLM : 𝕜 →L[ℝ] ℝ)
  rw [reCLM_apply] at h
  convert h using 1
  funext i
  rw [← adjoint_inner_right, hC.adjoint_eq, hCb, inner_smul_right, mul_assoc,
    ← inner_conj_symm x (b i), RCLike.conj_mul, ← ofReal_pow, ← ofReal_mul, ofReal_re]

/-- For a positive operator `C` that multiplies each vector `b i` of a Hilbert basis by `a i > 0`,
the range of `C^{1/2}` consists of the `y` with `∑ ‖⟪b i, y⟫‖² / a i < ∞`. -/
theorem IsPositive.mem_sqrtRange_iff_summable_of_apply_self_eq_smul (hC : C.IsPositive)
    (ha : ∀ i, 0 < a i) (hCb : ∀ i, C (b i) = (a i : 𝕜) • b i) {y : E} :
    y ∈ C.sqrtRange ↔ Summable fun i ↦ ‖⟪b i, y⟫_𝕜‖ ^ 2 / a i := by
  -- In the basis `b`, `C^{1/2}` multiplies the `i`-th coordinate by `√(a i)`.
  have hcoord (x : E) (i : ι) : ⟪b i, cfc Real.sqrt C x⟫_𝕜 = √(a i) * ⟪b i, x⟫_𝕜 := by
    have hself : adjoint (cfc Real.sqrt C) = cfc Real.sqrt C := IsSelfAdjoint.cfc.adjoint_eq
    rw [← adjoint_inner_left, hself, hC.isSelfAdjoint.cfc_apply_of_apply_eq_smul _ (hCb i),
      inner_smul_left, conj_ofReal]
  have hsqrt (i : ι) : (√(a i) : 𝕜) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (ha i))
  refine ⟨?_, fun hs ↦ ?_⟩
  · intro hy
    obtain ⟨x, rfl⟩ := mem_sqrtRange_iff.1 hy
    refine (b.summable_norm_inner_sq x).congr fun i ↦ ?_
    symm
    rw [hcoord, norm_mul, norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (ha i).le, mul_div_cancel_left₀ _ (ha i).ne']
  · -- The preimage has the coordinates `⟪b i, y⟫ / √(a i)`, which are square summable.
    have hmem : Memℓp (fun i ↦ (√(a i) : 𝕜)⁻¹ * ⟪b i, y⟫_𝕜) 2 := by
      refine memℓp_gen (hs.congr fun i ↦ ?_)
      rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_inv, norm_ofReal,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt (ha i).le,
        inv_mul_eq_div]
    refine mem_sqrtRange_iff.2
      ⟨b.repr.symm ⟨_, hmem⟩, b.repr.injective (lp.ext (funext fun i ↦ ?_))⟩
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, hcoord,
      ← HilbertBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    exact mul_inv_cancel_left₀ (hsqrt i) _

/-- For positive operators `C₁` and `C₂` that multiply each vector `b i` of a Hilbert basis by
reals `a₁ i` and `a₂ i`, the range of `C₁^{1/2}` is contained in the range of `C₂^{1/2}` exactly
when `a₁ i ≤ K a₂ i` for some `K` and every `i`. -/
theorem IsPositive.sqrtRange_le_sqrtRange_iff_of_apply_self_eq_smul (h₁ : C₁.IsPositive)
    (h₂ : C₂.IsPositive) (hC₁b : ∀ i, C₁ (b i) = (a₁ i : 𝕜) • b i)
    (hC₂b : ∀ i, C₂ (b i) = (a₂ i : 𝕜) • b i) :
    C₁.sqrtRange ≤ C₂.sqrtRange ↔ ∃ K : ℝ, ∀ i, a₁ i ≤ K * a₂ i := by
  rw [h₁.sqrtRange_le_sqrtRange_iff h₂]
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨K, fun i ↦ ?_⟩, fun ⟨K, hK⟩ ↦ ⟨K, fun x ↦ ?_⟩⟩
  · have hre (C : E →L[𝕜] E) (c : ℝ) (hC : C (b i) = (c : 𝕜) • b i) :
        re ⟪C (b i), b i⟫_𝕜 = c := by
      rw [hC, inner_smul_left, conj_ofReal, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp
    simpa only [hre C₁ (a₁ i) (hC₁b i), hre C₂ (a₂ i) (hC₂b i)] using hK (b i)
  · refine hasSum_le (fun i ↦ ?_) (hasSum_re_inner_apply_self_of_apply_self_eq_smul b
      h₁.isSelfAdjoint hC₁b x) ((hasSum_re_inner_apply_self_of_apply_self_eq_smul b
      h₂.isSelfAdjoint hC₂b x).mul_left K)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK i) (sq_nonneg _)

end HilbertBasis

/-- The range of the square root `(K† K)^{1/2}` of the Gram operator of a bounded operator
`K : E → F` between Hilbert spaces is the range of `K†`. -/
@[simp]
theorem sqrtRange_adjoint_comp_self {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (K : E →L[𝕜] F) : (adjoint K ∘L K).sqrtRange = (adjoint K).range := by
  -- `‖((K† K)^{1/2})† x‖ = ‖(K†)† x‖ = ‖K x‖`, so Douglas's lemma gives both inclusions.
  have hnorm (x : E) : ‖adjoint (cfc Real.sqrt (adjoint K ∘L K)) x‖ = ‖adjoint (adjoint K) x‖ := by
    rw [IsSelfAdjoint.cfc.adjoint_eq, adjoint_adjoint]
    exact adjoint_comp_self_eq_adjoint_comp_self_iff.1
      K.isPositive_adjoint_comp_self.adjoint_comp_cfc_sqrt x
  rw [sqrtRange_def]
  exact le_antisymm (range_le_range_iff_exists_norm_adjoint_le.2 ⟨1, fun x ↦ (hnorm x).trans_le
    (one_mul _).ge⟩) (range_le_range_iff_exists_norm_adjoint_le.2 ⟨1, fun x ↦ (hnorm x).ge.trans
    (one_mul _).ge⟩)

end ContinuousLinearMap
