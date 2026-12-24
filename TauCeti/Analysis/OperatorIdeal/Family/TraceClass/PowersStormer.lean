/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Operator.Compact.FunctionalCalculus

/-!
# The Powers–Størmer inequality

For positive operators `A` and `B` on a real or complex Hilbert space, the Hilbert–Schmidt distance
of `A` and `B` is controlled by the trace-norm distance of their squares:

`‖A - B‖_HS² ≤ ‖A² - B²‖₁`.

Applied to square roots, `‖h^{1/2} - k^{1/2}‖_HS² ≤ ‖h - k‖₁` for positive `h` and `k`. The
inequality turns trace-norm estimates for density operators into Hilbert–Schmidt estimates for their
square roots: if a unitary `u` almost commutes with a density operator `h` in trace norm, it almost
commutes with `h^{1/2}` in Hilbert–Schmidt norm.

If `A² - B²` is trace class it is compact, and so is `A - B`, since the functional calculus
preserves compact perturbations. Along an orthonormal basis of eigenvectors `x` of `A - B`, with
eigenvalues `μ`, the diagonal entries of `A² - B²` are `μ ⟪x, (A + B) x⟫`, of absolute value at
least `μ²`, and the trace norm dominates every diagonal sum.

## Main results

* `ContinuousLinearMap.IsPositive.hilbertSchmidtEnergy_sub_le`: `‖A - B‖_HS² ≤ ‖A² - B²‖₁` in
  `ℝ≥0∞`, for all positive `A` and `B`.
* `ContinuousLinearMap.IsPositive.sq_hilbertSchmidtNorm_sub_le`: the same for the real-valued norms,
  when `A² - B²` is trace class.
* `ContinuousLinearMap.IsPositive.hilbertSchmidtEnergy_cfc_sqrt_sub_le`:
  `‖A^{1/2} - B^{1/2}‖_HS² ≤ ‖A - B‖₁` in `ℝ≥0∞`, for all positive `A` and `B`.

## References

* R. T. Powers and E. Størmer, *Free states of the canonical anticommutation relations*, Comm.
  Math. Phys. 16 (1970), 1–33, Lemma 4.1.
-/

public section

open scoped InnerProductSpace ENNReal ComplexOrder

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {ι : Type*} {A B : E →L[𝕜] E}

omit [CompleteSpace E] in
/-- At a unit eigenvector `x` of `A - B` with eigenvalue `μ`, the diagonal entry of `A² - B²` is
`μ ⟪x, (A + B) x⟫`, which has absolute value at least `μ²` since `±(A - B) ≤ A + B`. -/
private theorem norm_sq_le_norm_inner_mul_self_sub_mul_self (hA : A.IsPositive)
    (hB : B.IsPositive) {x : E} (hx : ‖x‖ = 1) {μ : 𝕜} (hμ : (A - B) x = μ • x) :
    ‖(A - B) x‖ ^ 2 ≤ ‖⟪x, (A * A - B * B) x⟫_𝕜‖ := by
  set a := RCLike.re ⟪x, A x⟫_𝕜
  set b := RCLike.re ⟪x, B x⟫_𝕜
  have ha : ⟪x, A x⟫_𝕜 = (a : 𝕜) := (hA.isSymmetric.coe_re_inner_self_apply x).symm
  have hb : ⟪x, B x⟫_𝕜 = (b : 𝕜) := (hB.isSymmetric.coe_re_inner_self_apply x).symm
  have ha0 : 0 ≤ a := hA.re_inner_nonneg_right x
  have hb0 : 0 ≤ b := hB.re_inner_nonneg_right x
  -- The eigenvalue is `⟪x, A x⟫ - ⟪x, B x⟫`.
  have hμab : μ = ((a - b : ℝ) : 𝕜) := by
    have h : ⟪x, (A - B) x⟫_𝕜 = μ := by
      rw [hμ, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]; simp
    rw [← h, sub_apply, inner_sub_right, ha, hb, RCLike.ofReal_sub]
  have hAx : A x = B x + μ • x := by rw [← hμ, sub_apply, add_sub_cancel]
  -- Hence `⟪x, (A² - B²) x⟫ = ‖A x‖² - ‖B x‖² = μ (⟪x, A x⟫ + ⟪x, B x⟫)`.
  have hinner : ⟪x, (A * A - B * B) x⟫_𝕜 = (((a - b) * (a + b) : ℝ) : 𝕜) := by
    have hAA : ⟪x, A (A x)⟫_𝕜 = ⟪A x, A x⟫_𝕜 := (hA.isSymmetric x (A x)).symm
    have hBB : ⟪x, B (B x)⟫_𝕜 = ⟪B x, B x⟫_𝕜 := (hB.isSymmetric x (B x)).symm
    have hBx : ⟪B x, x⟫_𝕜 = (b : 𝕜) := (hB.isSymmetric x x).trans hb
    rw [sub_apply, inner_sub_right, mul_apply_eq_comp, mul_apply_eq_comp, hAA, hBB, hAx]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hBx, hb,
      inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) x, hx, hμab, RCLike.conj_ofReal]
    push_cast
    ring
  rw [hinner, RCLike.norm_ofReal, abs_mul, abs_of_nonneg (add_nonneg ha0 hb0), hμ, norm_smul, hx,
    mul_one, hμab, RCLike.norm_ofReal, sq]
  gcongr
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- **The Powers–Størmer inequality.** For positive operators `A` and `B` on a Hilbert space,
`‖A - B‖_HS² ≤ ‖A² - B²‖₁` in `ℝ≥0∞`, with no finiteness hypothesis. -/
theorem IsPositive.hilbertSchmidtEnergy_sub_le (hA : A.IsPositive) (hB : B.IsPositive)
    (b : HilbertBasis ι 𝕜 E) :
    (A - B).hilbertSchmidtEnergy b ≤ (A * A - B * B).nuclearENorm := by
  by_cases htop : (A * A - B * B).nuclearENorm = ∞
  · exact htop ▸ le_top
  -- `A - B = √(A²) - √(B²)` is compact, as `A² - B²` is.
  have hAB : IsCompactOperator (A - B) := by
    let : NormedAlgebra ℝ (E →L[𝕜] E) := .restrictScalars ℝ 𝕜 _
    have : IsScalarTower ℝ 𝕜 (E →L[𝕜] E) := .of_algebraMap_eq' rfl
    have hsqrt {C : E →L[𝕜] E} (hC : C.IsPositive) : cfc Real.sqrt (C * C) = C := by
      have hsa : IsSelfAdjoint C := hC.isSelfAdjoint
      conv_lhs => rw [← cfc_id' ℝ C, ← cfc_mul (fun x : ℝ ↦ x) (fun x ↦ x) C]
      rw [← cfc_comp' Real.sqrt (fun x : ℝ ↦ x * x) C]
      conv_rhs => rw [← cfc_id' ℝ C]
      exact cfc_congr fun x hx ↦
        Real.sqrt_mul_self (spectrum_nonneg_of_nonneg (nonneg_iff_isPositive.2 hC) hx)
    have hsa {C : E →L[𝕜] E} (hC : C.IsPositive) : IsSelfAdjoint (C * C) := by
      simpa [hC.isSelfAdjoint.star_eq] using IsSelfAdjoint.star_mul_self C
    have h := (isCompactOperator_of_nuclearENorm_ne_top htop).cfc_sub_cfc
      Real.continuous_sqrt.continuousOn (hsa hA) (hsa hB)
    rwa [hsqrt hA, hsqrt hB] at h
  obtain ⟨s, c, μ, hc, hμ⟩ := exists_hilbertBasis_forall_hasEigenvector hAB
    (hA.isSymmetric.sub hB.isSymmetric)
  rw [hilbertSchmidtEnergy_indep _ b c, hilbertSchmidtEnergy_def]
  refine (tsum_le_tsum fun i ↦ ?_).trans
    (tsum_enorm_inner_le_nuclearENorm _ c.orthonormal c.orthonormal)
  have h := norm_sq_le_norm_inner_mul_self_sub_mul_self hA hB (c.orthonormal.1 i)
    (hc ▸ (hμ i).apply_eq_smul)
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

/-- **The Powers–Størmer inequality in real form.** `‖A - B‖_HS² ≤ ‖A² - B²‖₁` for positive
operators `A` and `B` whose squares differ by a trace-class operator. -/
theorem IsPositive.sq_hilbertSchmidtNorm_sub_le (hA : A.IsPositive) (hB : B.IsPositive)
    (h : (A * A - B * B).nuclearENorm ≠ ∞) :
    (A - B).hilbertSchmidtNorm ^ 2 ≤ (A * A - B * B).nuclearENorm.toReal := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [sq_hilbertSchmidtNorm _ b]
  exact ENNReal.toReal_mono h (hA.hilbertSchmidtEnergy_sub_le hB b)

/-- **The Powers–Størmer inequality for square roots.** For positive operators `A` and `B`,
`‖A^{1/2} - B^{1/2}‖_HS² ≤ ‖A - B‖₁` in `ℝ≥0∞`, with no finiteness hypothesis. Here
`A^{1/2} = cfc Real.sqrt A`. -/
theorem IsPositive.hilbertSchmidtEnergy_cfc_sqrt_sub_le [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] (hA : A.IsPositive) (hB : B.IsPositive)
    (b : HilbertBasis ι 𝕜 E) :
    (cfc Real.sqrt A - cfc Real.sqrt B).hilbertSchmidtEnergy b ≤ (A - B).nuclearENorm := by
  have hpos (C : E →L[𝕜] E) : (cfc Real.sqrt C).IsPositive :=
    nonneg_iff_isPositive.1 (cfc_nonneg fun x _ ↦ Real.sqrt_nonneg x)
  have hsq {C : E →L[𝕜] E} (hC : C.IsPositive) : cfc Real.sqrt C * cfc Real.sqrt C = C := by
    have h := hC.adjoint_comp_cfc_sqrt
    rwa [(hpos C).isSelfAdjoint.adjoint_eq] at h
  simpa only [hsq hA, hsq hB] using (hpos A).hilbertSchmidtEnergy_sub_le (hpos B) b

end ContinuousLinearMap
