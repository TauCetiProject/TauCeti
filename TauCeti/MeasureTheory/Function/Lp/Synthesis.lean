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
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Approximation of finite synthesis operators

A finite tuple of scalar functions acts on a tuple of vectors by pointwise linear
combination. An approximation of the coefficient tuple in the Euclidean-valued
`Lᵖ` seminorm controls the error simultaneously for all vector tuples of bounded
`ℓ²` norm. For simple coefficients at exponent two, weighting the rows by the square
roots of their fibre masses gives an exact matrix model on an arbitrary measure space.

By duality, a bound for scalar synthesis from `ℓ²` to `Lᵖ` is also a bound for the map from the
conjugate space `L^q` to `ℓ²` that sends a function to its integrals against the conjugated
coefficients (`MeasureTheory.ofReal_norm_toLp_integral_conj_mul_le`).
-/

public section

open scoped ENNReal NNReal ComplexConjugate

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

/-- The `L²` seminorm of a square-integrable simple function after a continuous linear map `L` is
the `ℓ²` norm of the images under `L` of its values, weighted by square roots of fibre masses. The
weighted values do not depend on `L`. -/
theorem SimpleFunc.eLpNorm_two_comp_eq {F : Type*} [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (H : SimpleFunc Ω E) (hH : MemLp H 2 μ) (L : E →L[ℝ] F) :
    eLpNorm (fun ω ↦ L (H ω)) 2 μ =
      ENNReal.ofReal ‖WithLp.toLp 2 (fun c : H.range ↦ L (√(μ.real (H ⁻¹' {c.val})) • c.val))‖ := by
  have he := (L.comp_memLp' hH).eLpNorm_two_eq_ofReal_sqrt_integral
  simp only [Function.comp_def] at he
  rw [he, H.integral_norm_sq_comp_eq_sum hH L, PiLp.norm_eq_of_L2]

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
  simpa only [ContinuousLinearMap.coe_restrictScalars', L,
    EuclideanSpace.basisFun_toBasis_constrL_apply] using
    H.eLpNorm_two_comp_eq hH (L.restrictScalars ℝ)

/-- A bound `A` for synthesis with the scalar functions `f i` from `ℓ²` to `Lᵖ(μ)` is also a bound
for the seminorm of each `f i`. -/
theorem eLpNorm_le_of_eLpNorm_sum_mul_le {p : ℝ≥0∞} {f : ι → Ω → 𝕜} {A : ℝ≥0}
    (h : ∀ a : EuclideanSpace 𝕜 ι,
      eLpNorm (fun ω ↦ ∑ i, f i ω * a i) p μ ≤ A * ENNReal.ofReal ‖a‖) (i : ι) :
    eLpNorm (f i) p μ ≤ A := by
  classical
  simpa [PiLp.single_apply] using h (PiLp.single 2 i 1)

/-- A bound for synthesis with the scalar functions `f i` from `ℓ²` to `Lᵖ(μ)` implies that each
`f i` lies in `Lᵖ(μ)`. -/
theorem memLp_of_eLpNorm_sum_mul_le {p : ℝ≥0∞} (hp : p ≠ 0) {f : ι → Ω → 𝕜} {A : ℝ≥0}
    (h : ∀ a : EuclideanSpace 𝕜 ι,
      eLpNorm (fun ω ↦ ∑ i, f i ω * a i) p μ ≤ A * ENNReal.ofReal ‖a‖) (i : ι) :
    MemLp (f i) p μ :=
  (memLp_iff_eLpNorm_of_ne_zero hp).2
    ((eLpNorm_le_of_eLpNorm_sum_mul_le h i).trans_lt ENNReal.coe_lt_top)

/-- **Duality of synthesis and coefficients.** If synthesis with the scalar functions `f i` maps
`ℓ²` to `Lᵖ(μ)` with norm at most `A`, then the coefficient map `u ↦ (∫ conj (f i) u)ᵢ` maps the
conjugate space `L^q(μ)` to `ℓ²` with norm at most `A`. For an orthonormal family in `L²(μ)` and
`A = 1` this is Bessel's inequality. -/
theorem ofReal_norm_toLp_integral_conj_mul_le {p q : ℝ≥0∞} [p.HolderConjugate q] {f : ι → Ω → 𝕜}
    {A : ℝ≥0} (h : ∀ a : EuclideanSpace 𝕜 ι,
      eLpNorm (fun ω ↦ ∑ i, f i ω * a i) p μ ≤ A * ENNReal.ofReal ‖a‖) {u : Ω → 𝕜}
    (hu : MemLp u q μ) :
    ENNReal.ofReal ‖WithLp.toLp 2 fun i ↦ ∫ ω, conj (f i ω) * u ω ∂μ‖ ≤ A * eLpNorm u q μ := by
  have hf (i : ι) : MemLp (f i) p μ :=
    memLp_of_eLpNorm_sum_mul_le (ENNReal.HolderConjugate.ne_zero p q) h i
  set a : EuclideanSpace 𝕜 ι := WithLp.toLp 2 fun i ↦ ∫ ω, conj (f i ω) * u ω ∂μ
  -- Test the coefficient vector against itself.
  have hsq : ((‖a‖ ^ 2 : ℝ) : 𝕜) = ∫ ω, conj (∑ i, f i ω * a i) * u ω ∂μ := by
    have hint (i : ι) : Integrable (fun ω ↦ conj (a i) * (conj (f i ω) * u ω)) μ :=
      ((hf i).star.integrable_mul hu).const_mul _
    have hexp (ω : Ω) : conj (∑ i, f i ω * a i) * u ω =
        ∑ i, conj (a i) * (conj (f i ω) * u ω) := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; ring
    simp only [hexp]
    rw [integral_finsetSum _ fun i _ ↦ hint i, EuclideanSpace.norm_sq_eq, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, RCLike.ofReal_pow, ← RCLike.conj_mul]
  have hle : ENNReal.ofReal ‖a‖ * ENNReal.ofReal ‖a‖ ≤
      A * eLpNorm u q μ * ENNReal.ofReal ‖a‖ := by
    calc
      _ = ‖∫ ω, conj (∑ i, f i ω * a i) • u ω ∂μ‖ₑ := by
        simp only [smul_eq_mul]
        rw [← hsq, ← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _), sq,
          ENNReal.ofReal_mul (norm_nonneg _)]
      _ ≤ eLpNorm (fun ω ↦ conj (∑ i, f i ω * a i)) p μ * eLpNorm u q μ :=
        TauCeti.enorm_integral_smul_le
      _ ≤ _ := by
        have hm : AEStronglyMeasurable (fun ω ↦ ∑ i, f i ω * a i) μ :=
          Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hf i).aestronglyMeasurable.mul_const _
        have hs : eLpNorm (fun ω ↦ conj (∑ i, f i ω * a i)) p μ =
            eLpNorm (fun ω ↦ ∑ i, f i ω * a i) p μ :=
          eLpNorm_congr_norm_ae (RCLike.continuous_conj.comp_aestronglyMeasurable hm) hm
            (.of_forall fun ω ↦ RCLike.norm_conj _)
        rw [hs, mul_right_comm]
        exact mul_le_mul' (h a) le_rfl
  rcases eq_or_ne (ENNReal.ofReal ‖a‖) 0 with h0 | h0
  · exact h0.trans_le zero_le
  · exact (ENNReal.mul_le_mul_iff_left h0 ENNReal.ofReal_ne_top).1 hle

end MeasureTheory
