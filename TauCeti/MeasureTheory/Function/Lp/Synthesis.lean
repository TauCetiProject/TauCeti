/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.Integral.Bochner.SimpleFunc
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Lp.Weak.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Approximation of finite synthesis operators

A finite tuple of scalar functions acts on a tuple of vectors by pointwise linear
combination. An approximation of the coefficient tuple in the Euclidean-valued
`Lᵖ` seminorm controls the error simultaneously for all vector tuples of bounded
`ℓ²` norm. For simple coefficients at exponent two, weighting the rows by the square
roots of their fibre masses gives an exact matrix model on an arbitrary measure space.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω}

/-- Perturbing the coefficient tuple by at most `δ` in Euclidean-valued `Lᵖ` increases
the synthesis seminorm by at most `δ` times the `ℓ²` norm of the vector tuple. -/
theorem eLpNorm_sum_smul_le_add_of_eLpNorm_sub_le {p δ : ℝ≥0∞} (hp : 1 ≤ p)
    {F G : Ω → EuclideanSpace 𝕜 ι} (h : eLpNorm (F - G) p μ ≤ δ) (x : ι → E) :
    eLpNorm (fun ω ↦ ∑ i, F ω i • x i) p μ ≤
      eLpNorm (fun ω ↦ ∑ i, G ω i • x i) p μ + δ * ENNReal.ofReal ‖WithLp.toLp 2 x‖ := by
  let L := (EuclideanSpace.basisFun ι 𝕜).toBasis.constrL x
  have hL : ‖L‖ ≤ ‖WithLp.toLp 2 x‖ := by
    refine L.opNorm_le_bound (norm_nonneg _) fun a ↦ ?_
    rw [EuclideanSpace.basisFun_toBasis_constrL_apply]
    exact (TauCeti.norm_sum_smul_le_weakLpNorm_mul (p := 2) (q := 2) x a).trans
      (mul_le_mul_of_nonneg_right (TauCeti.weakLpNorm_le_norm 2 x) (norm_nonneg _))
  have he := L.eLpNorm_comp_le (u := F - G) (p := p) (μ := μ)
  rw [← ofReal_norm] at he
  have hsum := eLpNorm_add_le (μ := μ) (f := fun ω ↦ L (G ω))
    (g := fun ω ↦ L ((F - G) ω)) hp
  have heq : (fun ω ↦ L (G ω)) + (fun ω ↦ L ((F - G) ω)) = fun ω ↦ L (F ω) := by
    ext ω
    simp
  rw [heq] at hsum
  rw [mul_comm δ]
  simpa only [L, EuclideanSpace.basisFun_toBasis_constrL_apply] using
    hsum.trans (add_le_add le_rfl (he.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hL) h)))

/-- A positive scalar lower bound makes synthesis injective at zero on vector tuples.
Testing against continuous linear functionals requires no completeness assumption. -/
theorem eq_zero_of_eLpNorm_sum_smul_eq_zero {p B : ℝ≥0∞} {f : ι → Ω → 𝕜} {x : ι → E}
    (hB : B ≠ 0) (h : ∀ a : EuclideanSpace 𝕜 ι,
      B * ENNReal.ofReal ‖a‖ ≤ eLpNorm (fun ω ↦ ∑ i, f i ω * a i) p μ)
    (h0 : eLpNorm (fun ω ↦ ∑ i, f i ω • x i) p μ = 0) : x = 0 := by
  funext i
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun φ ↦ ?_
  let a : EuclideanSpace 𝕜 ι := WithLp.toLp 2 fun j ↦ φ (x j)
  have hφ := φ.eLpNorm_comp_le (u := fun ω ↦ ∑ j, f j ω • x j) (μ := μ) (p := p)
  rw [h0, mul_zero] at hφ
  simp only [map_sum, map_smul, smul_eq_mul] at hφ
  have ha : a = 0 := by simpa [hB] using (h a).trans hφ
  simpa [a] using congrArg (fun v : EuclideanSpace 𝕜 ι ↦ v i) ha

/-- The `L²` seminorm of synthesis with simple coefficients is the `ℓ²` norm of the
row combinations weighted by square roots of fibre masses. The rows depend only on
the coefficient tuple, so the same matrix works for scalar and vector synthesis. -/
theorem SimpleFunc.eLpNorm_two_sum_smul_eq (H : SimpleFunc Ω (EuclideanSpace 𝕜 ι))
    (hH : MemLp H 2 μ) (x : ι → E) :
    eLpNorm (fun ω ↦ ∑ i, H ω i • x i) 2 μ =
      ENNReal.ofReal ‖WithLp.toLp 2 (fun c : H.range ↦
        ∑ i, (√(μ.real (H ⁻¹' {c.val})) • c.val) i • x i)‖ := by
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  have := IsScalarTower.restrictScalars ℝ 𝕜 E
  let L := (EuclideanSpace.basisFun ι 𝕜).toBasis.constrL x
  have he := ((L.restrictScalars ℝ).comp_memLp' hH).eLpNorm_two_eq_ofReal_sqrt_integral
  simp only [Function.comp_def] at he
  rw [H.integral_norm_sq_comp_eq_sum hH (L.restrictScalars ℝ)] at he
  simpa only [PiLp.norm_eq_of_L2, WithLp.ofLp_toLp,
    ContinuousLinearMap.coe_restrictScalars', L, EuclideanSpace.basisFun_toBasis_constrL_apply]
    using he

end MeasureTheory
