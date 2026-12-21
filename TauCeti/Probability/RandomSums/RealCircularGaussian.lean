/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.RandomSums.Norm
import TauCeti.Analysis.InnerProductSpace.Evaluation
import TauCeti.Analysis.Normed.Module.GaussianSum.Complex
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Probability.Distributions.Gaussian.EuclideanNorm
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.RandomSums.Norm.Orthogonal

/-!
# The optimal circular-to-real Gaussian comparison constant

In a complex normed space, a sum with independent standard circular Gaussian coefficients has
moment norm `Γₚ(x)` at most `√2` times the moment norm `Gₚ(x)` of the sum with independent real
standard Gaussian coefficients, for every `p ≥ 1`. This file shows that `√2` is the least
multiplier valid for all finite families in all complex normed spaces, at every finite exponent
`p ≥ 1`; the test families showing this live in Banach spaces.

The test spaces are the spaces `(ℝⁿ →L[ℝ] ℂ) →L[ℝ] ℂ`, and the test family is the evaluation at
the standard basis vectors `eᵢ` of `ℝⁿ`. A real coefficient vector `g` then has synthesis norm
at most `‖g‖₂`. For a circular coefficient vector `(g + i h) / √2`, evaluate the synthesis at
the real-linear contraction `y ↦ ⟪u, y⟫ - i ⟪v, y⟫`, where `u = g / ‖g‖₂` and `v` is the
normalized projection of `h` orthogonal to `u`. This gives the lower bound
`(‖g‖₂ + ‖h‖₂ - |⟪u, h⟫|) / √2`. Since `h` is independent of `u`, the correction `|⟪u, h⟫|` has
mean at most one, while `‖g‖₂ / √n` tends to one in every finite moment norm by the law of large
numbers. Comparing the two growth rates gives the ratio `2 / √2 = √2` in the limit.

For orthogonal `u` and `v` of norm at most one, Bessel's inequality makes
`y ↦ ⟪u, y⟫ - i ⟪v, y⟫` a contraction, at which the test family takes the values `uⱼ - i vⱼ`.

## Main results

* `TauCeti.forall_lawNorm_properComplexGaussianScalar_le_mul_lawNorm_gaussianReal_iff`: a
  multiplier `C` satisfies `Γₚ(x) ≤ C Gₚ(x)` on every complex normed space exactly when
  `√2 ≤ C`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14 (comparison of real and circular Gaussian sums).
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace TauCeti

open Probability

/-! ### The evaluation test space -/

section Euclidean

variable {n : ℕ}

/-- The standard evaluation family `eᵢ ↦ (L ↦ L eᵢ)` in `(ℝⁿ →L[ℝ] ℂ) →L[ℝ] ℂ`. Its complex
combination with real coefficients `a` is evaluation at `a`. -/
private theorem sum_ofReal_smul_apply_single (a : Fin n → ℝ) :
    ∑ i, (a i : ℂ) • ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i (1 : ℝ)) =
      ContinuousLinearMap.apply ℝ ℂ (WithLp.toLp 2 a) := by
  ext L
  simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    Complex.real_smul] using congrArg L
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (WithLp.toLp 2 a))

/-- With real coefficients the evaluation family has synthesis norm at most the Euclidean norm
of the coefficients. -/
private theorem norm_sum_ofReal_smul_apply_single_le (a : Fin n → ℝ) :
    ‖∑ i, (a i : ℂ) • ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i (1 : ℝ))‖ ≤
      ‖WithLp.toLp 2 a‖ := by
  rw [sum_ofReal_smul_apply_single]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L ↦ ?_
  rw [ContinuousLinearMap.apply_apply, mul_comm]
  exact L.le_opNorm _

/-- With circular coefficients in real coordinates `g + i h`, the evaluation family has
synthesis norm at least `‖g‖₂ + ‖h‖₂ - |⟪g / ‖g‖₂, h⟫|`. -/
private theorem norm_add_norm_le_norm_sum_ofReal_smul_apply_single (g h : Fin n → ℝ) :
    ‖WithLp.toLp 2 g‖ + ‖WithLp.toLp 2 h‖ ≤
      ‖∑ i, (g i : ℂ) • ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i (1 : ℝ)) +
        Complex.I • ∑ i, (h i : ℂ) •
          ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i (1 : ℝ))‖ +
      |⟪‖WithLp.toLp 2 g‖⁻¹ • WithLp.toLp 2 g, WithLp.toLp 2 h⟫_ℝ| := by
  rw [sum_ofReal_smul_apply_single, sum_ofReal_smul_apply_single]
  exact norm_add_norm_le_norm_apply_add_I_smul_apply _ _

/-- A standard Gaussian vector has mean absolute projection at most one on each vector of norm
at most one. -/
private theorem lintegral_enorm_inner_le_one {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 1) :
    ∫⁻ h : Fin n → ℝ, ‖⟪v, WithLp.toLp 2 h⟫_ℝ‖ₑ ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ≤ 1 := by
  have hsum (h : Fin n → ℝ) : ⟪v, WithLp.toLp 2 h⟫_ℝ = ∑ i, h i • v i := by
    simp [PiLp.inner_apply]
  calc
    ∫⁻ h : Fin n → ℝ, ‖⟪v, WithLp.toLp 2 h⟫_ℝ‖ₑ ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
        (gaussianReal 0 1).lawNorm 1 (fun i ↦ v i) := by
      rw [Measure.lawNorm_def,
        eLpNorm_one_eq_lintegral_eNorm (Continuous.aestronglyMeasurable (by fun_prop))]
      simp_rw [hsum]
    _ ≤ (gaussianReal 0 1).lawNorm 2 (fun i ↦ v i) := Measure.lawNorm_mono_exponent one_le_two _
    _ = ENNReal.ofReal ‖v‖ := by
      rw [Measure.lawNorm_two_eq_ofReal_sqrt (by simp [integral_id_gaussianReal])
        (by simp [Real.norm_eq_abs, integral_sq_gaussianReal]), EuclideanSpace.norm_eq]
    _ ≤ 1 := ENNReal.ofReal_le_one.2 hv

/-- For independent standard Gaussian vectors `g` and `h`, the projection of `h` on the direction
of `g` has mean absolute value at most one. -/
private theorem lintegral_enorm_inner_inv_norm_smul_le_one :
    ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ),
        ‖⟪‖WithLp.toLp 2 z.1‖⁻¹ • WithLp.toLp 2 z.1, WithLp.toLp 2 z.2⟫_ℝ‖ₑ
        ∂((Measure.pi fun _ ↦ gaussianReal 0 1).prod (Measure.pi fun _ ↦ gaussianReal 0 1)) ≤
      1 := by
  have hm : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ‖⟪‖WithLp.toLp 2 z.1‖⁻¹ • WithLp.toLp 2 z.1, WithLp.toLp 2 z.2⟫_ℝ‖ₑ := by
    have h1 : Continuous fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ ‖WithLp.toLp 2 z.1‖ := by fun_prop
    have h2 : Continuous fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ⟪WithLp.toLp 2 z.1, WithLp.toLp 2 z.2⟫_ℝ := by fun_prop
    simp_rw [real_inner_smul_left]
    exact (h1.measurable.inv.mul h2.measurable).eNorm
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ ≤ ∫⁻ _ : Fin n → ℝ, 1 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
      refine lintegral_mono fun g ↦ ?_
      refine lintegral_enorm_inner_le_one (v := ‖WithLp.toLp 2 g‖⁻¹ • WithLp.toLp 2 g) ?_
      exact mem_closedBall_zero_iff.mp (inv_norm_smul_mem_unitClosedBall _)
    _ = 1 := by simp

end Euclidean

/-! ### Reduction to the Euclidean norm of a Gaussian vector -/

section Reduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} {p : ℝ≥0∞}

/-- If real combinations of `x` have norm at most the Euclidean norm of their coefficients, then
the real Gaussian moment norm of `x` is at most the moment norm of `‖g‖₂`. -/
private theorem lawNorm_gaussianReal_le_eLpNorm_norm (x : Fin n → E)
    (hx : ∀ a : Fin n → ℝ, ‖∑ i, (a i : ℂ) • x i‖ ≤ ‖WithLp.toLp 2 a‖) (p : ℝ≥0∞) :
    (gaussianReal 0 1).lawNorm p x ≤ eLpNorm (fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖) p
      (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  rw [Measure.lawNorm_def]
  refine eLpNorm_mono (by fun_prop : Continuous _).aestronglyMeasurable fun g ↦ ?_
  rw [norm_norm]
  simpa only [Complex.coe_smul] using hx g

/-- If circular combinations of `x` in real coordinates `g + i h` have norm at least
`‖g‖₂ + ‖h‖₂ - |⟪g / ‖g‖₂, h⟫|`, then twice the mean of `‖g‖₂` is at most `√2` times the
circular Gaussian moment norm of `x` plus one. -/
private theorem two_mul_eLpNorm_norm_le (x : Fin n → E)
    (hx : ∀ g h : Fin n → ℝ, ‖WithLp.toLp 2 g‖ + ‖WithLp.toLp 2 h‖ ≤
      ‖∑ i, (g i : ℂ) • x i + Complex.I • ∑ i, (h i : ℂ) • x i‖ +
        |⟪‖WithLp.toLp 2 g‖⁻¹ • WithLp.toLp 2 g, WithLp.toLp 2 h⟫_ℝ|) (hp : 1 ≤ p) :
    2 * eLpNorm (fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖) 1 (Measure.pi fun _ ↦ gaussianReal 0 1) ≤
      ENNReal.ofReal √2 * properComplexGaussianScalar.lawNorm p x + 1 := by
  set γ : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  set S : (Fin n → ℝ) × (Fin n → ℝ) → E :=
    fun z ↦ (∑ i, z.1 i • x i) + Complex.I • ∑ i, z.2 i • x i
  have hS :
      ∫⁻ z, ‖S z‖ₑ ∂(γ.prod γ) ≤ ENNReal.ofReal √2 * properComplexGaussianScalar.lawNorm p x := by
    calc
      ∫⁻ z, ‖S z‖ₑ ∂(γ.prod γ) = ENNReal.ofReal √2 * properComplexGaussianScalar.lawNorm 1 x := by
        rw [Measure.lawNorm_def, eLpNorm_complexGaussianSum_eq_inv_sqrt_two_mul, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
          ENNReal.ofReal_one, one_mul, eLpNorm_one_eq_lintegral_eNorm (by fun_prop)]
      _ ≤ ENNReal.ofReal √2 * properComplexGaussianScalar.lawNorm p x := by
        gcongr
        exact Measure.lawNorm_mono_exponent hp x
  have hfst : ∫⁻ z, ‖WithLp.toLp 2 z.1‖ₑ ∂(γ.prod γ) =
      eLpNorm (fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖) 1 γ := by
    rw [eLpNorm_one_eq_lintegral_eNorm (by fun_prop),
      ← (measurePreserving_fst (μ := γ) (ν := γ)).lintegral_comp (by fun_prop)]
    simp
  have hsnd : ∫⁻ z, ‖WithLp.toLp 2 z.2‖ₑ ∂(γ.prod γ) =
      eLpNorm (fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖) 1 γ := by
    rw [eLpNorm_one_eq_lintegral_eNorm (by fun_prop),
      ← (measurePreserving_snd (μ := γ) (ν := γ)).lintegral_comp (by fun_prop)]
    simp
  calc
    2 * eLpNorm (fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖) 1 γ =
        ∫⁻ z, (‖WithLp.toLp 2 z.1‖ₑ + ‖WithLp.toLp 2 z.2‖ₑ) ∂(γ.prod γ) := by
      rw [lintegral_add_left (by fun_prop), hfst, hsnd, two_mul]
    _ ≤ ∫⁻ z, (‖S z‖ₑ + ‖⟪‖WithLp.toLp 2 z.1‖⁻¹ • WithLp.toLp 2 z.1, WithLp.toLp 2 z.2⟫_ℝ‖ₑ)
        ∂(γ.prod γ) := by
      refine lintegral_mono fun z ↦ ?_
      simp only [← ofReal_norm]
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
        ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa only [S, Complex.coe_smul, Real.norm_eq_abs] using hx z.1 z.2
    _ = ∫⁻ z, ‖S z‖ₑ ∂(γ.prod γ) +
        ∫⁻ z, ‖⟪‖WithLp.toLp 2 z.1‖⁻¹ • WithLp.toLp 2 z.1, WithLp.toLp 2 z.2⟫_ℝ‖ₑ
          ∂(γ.prod γ) := lintegral_add_left (by fun_prop) _
    _ ≤ _ := add_le_add hS lintegral_enorm_inner_inv_norm_smul_le_one

end Reduction

/-! ### The optimal constant -/

universe u

variable {p : ℝ≥0∞}

/-- On the evaluation test space associated with `ℝⁿ`, lifted to any universe, the mean of the
Euclidean norm of a standard Gaussian vector in `ℝⁿ` is controlled by its `p`-th moment norm and any
circular-to-real Gaussian multiplier valid on that space. -/
private theorem two_mul_eLpNorm_norm_le_of_forall_lawNorm_le (hp : 1 ≤ p) (C : ℝ≥0)
    (h : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) (x : Fin n → E),
      properComplexGaussianScalar.lawNorm p x ≤ C * (gaussianReal 0 1).lawNorm p x) (n : ℕ) :
    2 * eLpNorm (fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖) 1 (Measure.pi fun _ ↦ gaussianReal 0 1) ≤
      ENNReal.ofReal √2 * C * eLpNorm (fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖) p
        (Measure.pi fun _ ↦ gaussianReal 0 1) + 1 := by
  -- The evaluation test family, lifted to the universe of the statement.
  let y : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) →L[ℝ] ℂ :=
    fun i ↦ ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i (1 : ℝ))
  let x : Fin n → ULift.{u} ((EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) →L[ℝ] ℂ) :=
    fun i ↦ ULift.up (y i)
  have hsum (c : Fin n → ℂ) : ∑ i, c i • x i = ULift.up (∑ i, c i • y i) := by
    have h := map_sum (ULift.moduleEquiv.{_, _, u} (R := ℂ)).symm (fun i ↦ c i • y i) Finset.univ
    simp only [map_smul, ULift.moduleEquiv_symm_apply] at h
    exact h.symm
  have hR (a : Fin n → ℝ) : ‖∑ i, (a i : ℂ) • x i‖ ≤ ‖WithLp.toLp 2 a‖ := by
    rw [hsum, ULift.norm_up]
    exact norm_sum_ofReal_smul_apply_single_le a
  have hC (g h : Fin n → ℝ) : ‖WithLp.toLp 2 g‖ + ‖WithLp.toLp 2 h‖ ≤
      ‖∑ i, (g i : ℂ) • x i + Complex.I • ∑ i, (h i : ℂ) • x i‖ +
        |⟪‖WithLp.toLp 2 g‖⁻¹ • WithLp.toLp 2 g, WithLp.toLp 2 h⟫_ℝ| := by
    rw [hsum, hsum, ULift.norm_def]
    simp only [ULift.add_down, ULift.smul_down]
    exact norm_add_norm_le_norm_sum_ofReal_smul_apply_single g h
  calc
    _ ≤ ENNReal.ofReal √2 * properComplexGaussianScalar.lawNorm p x + 1 :=
      two_mul_eLpNorm_norm_le x hC hp
    _ ≤ ENNReal.ofReal √2 * (C * (gaussianReal 0 1).lawNorm p x) + 1 := by
      gcongr
      exact h _ n x
    _ ≤ ENNReal.ofReal √2 * (C * eLpNorm (fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖) p
        (Measure.pi fun _ ↦ gaussianReal 0 1)) + 1 := by
      gcongr
      exact lawNorm_gaussianReal_le_eLpNorm_norm x hR p
    _ = _ := by rw [mul_assoc]

/-- **Optimal circular-to-real Gaussian comparison.** Fix a finite exponent `p ≥ 1`.
A multiplier `C ≥ 0` satisfies `Γₚ(x) ≤ C * Gₚ(x)` for every finite family `x` in every complex
normed space, where `Γₚ` and `Gₚ` are the moment norms of the sums with independent standard
circular and real standard Gaussian coefficients, exactly when `√2 ≤ C`.

Sufficiency is the comparison `Γₚ ≤ √2 Gₚ`. For necessity, on the evaluation test spaces
associated with `ℝⁿ` the real Gaussian norm is at most `‖g‖₂`, whose `p`-th moment norm grows
like `√n`, while the circular Gaussian norm has mean at least `(2 E‖g‖₂ - 1) / √2`. -/
theorem forall_lawNorm_properComplexGaussianScalar_le_mul_lawNorm_gaussianReal_iff
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (C : ℝ≥0) :
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) (x : Fin n → E),
      properComplexGaussianScalar.lawNorm p x ≤ C * (gaussianReal 0 1).lawNorm p x) ↔
      √2 ≤ (C : ℝ) := by
  constructor
  · intro h
    set N : ℝ≥0∞ → ℕ → ℝ≥0∞ := fun q n ↦ eLpNorm (fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖) q
      (Measure.pi fun _ ↦ gaussianReal 0 1)
    set a : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (√n)⁻¹
    -- Normalized by `√n`, the moment norms of `‖g‖₂` tend to one.
    have hN {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ∞) : Tendsto (fun n ↦ a n * N q n) atTop (𝓝 1) := by
      refine (tendsto_eLpNorm_inv_sqrt_mul_norm_pi_gaussianReal hq hq').congr fun n ↦ ?_
      have hm : AEStronglyMeasurable (WithLp.toLp 2)
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
        fun_prop
      rw [eLpNorm_const_mul_norm (by positivity) hm, ← eLpNorm_norm _ hm]
    have ha : Tendsto a atTop (𝓝 0) := by
      simpa [a, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    have hlow : Tendsto (fun n ↦ 2 * (a n * N 1 n)) atTop (𝓝 2) := by
      simpa using ENNReal.Tendsto.const_mul (hN le_rfl ENNReal.one_ne_top)
        (Or.inr ENNReal.ofNat_ne_top)
    have hup : Tendsto (fun n ↦ ENNReal.ofReal √2 * C * (a n * N p n) + a n) atTop
        (𝓝 (ENNReal.ofReal √2 * C)) := by
      simpa using (ENNReal.Tendsto.const_mul (hN hp hp') (Or.inr (by finiteness))).add ha
    have hle : (2 : ℝ≥0∞) ≤ ENNReal.ofReal √2 * C := by
      refine le_of_tendsto_of_tendsto' hlow hup fun n ↦ ?_
      calc
        2 * (a n * N 1 n) = a n * (2 * N 1 n) := mul_left_comm _ _ _
        _ ≤ a n * (ENNReal.ofReal √2 * C * N p n + 1) := by
          gcongr
          exact two_mul_eLpNorm_norm_le_of_forall_lawNorm_le hp C h n
        _ = ENNReal.ofReal √2 * C * (a n * N p n) + a n := by ring
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2),
      ← ENNReal.ofReal_ofNat, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2),
      Real.sqrt_pos.2 (zero_lt_two : (0 : ℝ) < 2)]
  · intro hC E _ _ n x
    calc
      properComplexGaussianScalar.lawNorm p x ≤
          ENNReal.ofReal √2 * (gaussianReal 0 1).lawNorm p x := by
        simpa only [Measure.lawNorm_def] using eLpNorm_complexGaussianSum_le_sqrt_two_mul x hp
      _ ≤ C * (gaussianReal 0 1).lawNorm p x := by
        gcongr
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hC

end TauCeti
