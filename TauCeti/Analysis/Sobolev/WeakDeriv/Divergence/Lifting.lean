/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.Analysis.Sobolev.D1p0.Basic
import TauCeti.Analysis.InnerProductSpace.WeakSolution
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Lifting the weak divergence in L²

Let `Ω` be an open set of finite Haar measure in a real inner product space of finite positive
dimension. Every scalar `q ∈ L²(Ω)` is the weak divergence of a field `R q`, with `R` linear
and bounded in the graph norm of `H(div)`.
There is no mean-zero constraint on `q` because the normal trace of the field is free.
This is the continuous lifting used to prove the discrete inf-sup condition for Raviart–Thomas
elements. A bounded commuting projection that fixes the pressure preserves the divergence
of its lift.

The negative gradient is the formal adjoint of divergence. The Poincaré inequality for test
functions gives the lower bound required by
`LinearMap.exists_continuousLinearMap_inner_apply_eq_of_mul_norm_le`. The resulting lift belongs
to `TauCeti.d1p0Submodule`, the closure of the test gradients.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Lemma 51.2, p. 381, and Lemma 51.10, p. 387.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure E} {Ω : Opens E}

/-- A square-integrable vector field has weak divergence `q` precisely when its inner products
with test gradients are the negatives of the inner products of `q` with the tests. -/
theorem hasWeakDivergenceOn_iff_inner_gradientTestFunctionLp [CompleteSpace E]
    [OpensMeasurableSpace E] [IsLocallyFiniteMeasure μ]
    {v : Lp E 2 (μ.restrict Ω)} {q : Lp ℝ 2 (μ.restrict Ω)} :
    HasWeakDivergenceOn μ Ω v q ↔ ∀ φ : 𝓓(Ω, ℝ),
      ⟪v, gradientTestFunctionLp 2 φ⟫_ℝ = -⟪q, testFunctionLp 2 φ⟫_ℝ := by
  rw [hasWeakDivergenceOn_iff, and_iff_right (Lp.locallyIntegrableOn v (by norm_num)),
    and_iff_right (Lp.locallyIntegrableOn q (by norm_num))]
  refine forall_congr' fun φ ↦ ?_
  have hv : ⟪v, gradientTestFunctionLp 2 φ⟫_ℝ = ∫ x, ⟪v x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_)
    · filter_upwards [gradientTestFunctionLp_apply_ae (mu := μ) 2 φ] with x hx
      rw [hx]
    · rw [Function.notMem_support.1 fun h ↦ hx (support_gradient_testFunction_subset φ h),
        inner_zero_right]
  have hq : ⟪q, testFunctionLp 2 φ⟫_ℝ = ∫ x, φ x • q x ∂μ := by
    rw [L2.inner_def, ← setIntegral_smul_eq_integral_smul (w := ⇑q) φ]
    refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := μ) 2 φ] with x hx
    simp [hx]
  simp only [hv, hq, smul_eq_mul]

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- If `c ‖φ‖₂ ≤ ‖∇φ‖₂` for test functions, weak divergence has a linear right inverse
of operator norm at most `1 / c` taking values in the closure of the test gradients. -/
theorem exists_hasWeakDivergenceOn_of_mul_norm_le [IsFiniteMeasureOnCompacts μ] {c : ℝ} (hc : 0 < c)
    (h : ∀ φ : 𝓓(Ω, ℝ), c * ‖testFunctionLp (mu := μ) 2 φ‖ ≤
      ‖gradientTestFunctionLp (mu := μ) 2 φ‖) :
    ∃ R : Lp ℝ 2 (μ.restrict Ω) →L[ℝ] Lp E 2 (μ.restrict Ω), ‖R‖ ≤ c⁻¹ ∧
      ∀ q, HasWeakDivergenceOn μ Ω (R q) q ∧ R q ∈ d1p0Submodule μ Ω 2 := by
  obtain ⟨R, hR, hrange, hpair⟩ :=
    LinearMap.exists_continuousLinearMap_inner_apply_eq_of_mul_norm_le
      (gradientTestFunctionLpₗ μ Ω 2) (-(testFunctionLpₗ μ Ω 2)) hc (by simpa using h)
  refine ⟨R, hR, fun q ↦ ⟨hasWeakDivergenceOn_iff_inner_gradientTestFunctionLp.2
    (fun φ ↦ ?_), ?_⟩⟩
  · simpa using hpair q φ
  · have hq := hrange q
    rw [Submodule.orthogonal_orthogonal_eq_closure, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe, LinearMap.coe_range] at hq
    rw [← SetLike.mem_coe, coe_d1p0Submodule]
    rwa [funext (gradientTestFunctionLpₗ_apply (mu := μ) (Omega := Ω) 2)] at hq

variable [μ.IsAddHaarMeasure] [Nontrivial E]

/-- **Bounded lifting into H(div).** On an open set of finite measure, there is a
linear right inverse of weak divergence on all of `L²`, bounded in the graph norm and with
range in the closure of the test gradients. -/
theorem exists_hasWeakDivergenceOn_of_measure_ne_top (hΩ : μ Ω ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∃ R : Lp ℝ 2 (μ.restrict Ω) →L[ℝ] Lp E 2 (μ.restrict Ω),
      ∀ q, HasWeakDivergenceOn μ Ω (R q) q ∧ R q ∈ d1p0Submodule μ Ω 2 ∧
        ‖R q‖ ^ 2 + ‖q‖ ^ 2 ≤ C ^ 2 * ‖q‖ ^ 2 := by
  obtain ⟨S, hS⟩ :=
    W1p.exists_forall_enorm_le_mul_enorm_gradient_of_measure_ne_top (p := 2) (by simp) hΩ
  have hpos : 0 < (S : ℝ) + 1 := by positivity
  have htest (φ : 𝓓(Ω, ℝ)) : ((S : ℝ) + 1)⁻¹ * ‖testFunctionLp (mu := μ) 2 φ‖ ≤
      ‖gradientTestFunctionLp (mu := μ) 2 φ‖ := by
    rw [inv_mul_le_iff₀ hpos, ← W1p.value_ofTestFunctionₗ, ← W1p.gradient_ofTestFunctionₗ]
    refine (W1p.norm_value_le _).trans ?_
    have h := hS _ (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _))
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) h
  obtain ⟨R, -, hdiv⟩ := exists_hasWeakDivergenceOn_of_mul_norm_le (inv_pos.2 hpos) htest
  refine ⟨Real.sqrt (‖R‖ ^ 2 + 1), by positivity, R, fun q ↦ ⟨(hdiv q).1, (hdiv q).2, ?_⟩⟩
  rw [Real.sq_sqrt (by positivity), add_mul, one_mul, ← mul_pow]
  exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm q) 2) _

end TauCeti
