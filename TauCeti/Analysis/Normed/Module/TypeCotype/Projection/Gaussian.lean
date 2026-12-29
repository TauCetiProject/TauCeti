/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.RademacherProjection
public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Projection
public import TauCeti.Probability.RandomSums.CoefficientLaw
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Fourier.BooleanCube.Norm
import TauCeti.Analysis.Fourier.BooleanCube.Plancherel
import TauCeti.Analysis.Normed.Module.GaussianSum.LawNorm
import TauCeti.Analysis.Normed.Module.RademacherSum.Projection
import TauCeti.Analysis.Normed.Module.TypeCotype.Length
import TauCeti.Analysis.Normed.Operator.Dense.Range
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Synthesis
import TauCeti.MeasureTheory.Function.SimpleFunc.Norm
import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Probability.RandomSums.Norm.Orthogonal
import TauCeti.Probability.RandomSums.Norm.Symmetric
import TauCeti.Probability.RandomSums.Realization
import TauCeti.Topology.Instances.ENNReal

/-!
# Gaussian type two bounds first-order projections

Let `τ = tau E g 2 2` be the Gaussian type-two constant of a normed space `E` over `𝕜 = ℝ` or `ℂ`.
This file bounds the coefficients of a function `F ∈ L²(μ; E)` against scalar functions `f i`, and
hence the projections onto random sums with independent Gaussian, sign or phase coordinates.

* If synthesis with the `f i` maps `ℓ²` to `L²(μ)` with norm at most `A`, then the Gaussian norm of
  the tuple of coefficients `∫ conj (f i) • F` is at most `τ * A * ‖F‖₂`
  (`MeasureTheory.Measure.IsStandardGaussianLaw.lawNorm_integral_conj_smul_le`). For an orthonormal
  family `A = 1`. This is the companion for coefficients of the synthesis bounds in
  `TauCeti.Analysis.Normed.Module.TypeCotype.Synthesis.Gaussian`.
* For independent standard Gaussian coordinates `a i`, the projection
  `F ↦ ∑ i, a i ⊗ ∫ conj (a i) • F` of `L²(μ; E)` has norm at most `τ`
  (`MeasureTheory.Measure.IsStandardGaussianLaw.enorm_finiteBiorthogonalProjection_le_tau`).
* More generally, let the coordinates be independent with a common centered law of second absolute
  moment one. If `c` times the norm of each of their sums is at most that of the Gaussian sum with
  the same vectors, then `c` times the norm of the projection is at most `τ`
  (`MeasureTheory.Measure.IsStandardGaussianLaw.mul_enorm_finiteBiorthogonalProjection_le_tau`).
* For independent coordinates with a common unit law, such as random signs over `ℝ` or uniform
  phases over `ℂ`, the norm of this projection times the first absolute moment of a standard
  Gaussian is at most `τ`
  (`MeasureTheory.Measure.IsUnitLaw.eLpNorm_one_mul_enorm_finiteBiorthogonalProjection_le_tau`).
* The same bound holds for the first-order Rademacher projection on `E`-valued functions on the
  cube `ι → ZMod 2`, and here `E` need not be complete
  (`TauCeti.eLpNorm_one_mul_eLpNorm_rademacherProjection_le_tau_mul`).

All these bounds are independent of the number of coordinates. Thus a space of Gaussian type two is
K-convex, with explicit constants at exponent two.

For a simple function `F` the first bound compares Gaussian sums by their covariances: a scalar
test of the coefficients is at most `A` times the same test of the values of `F`, weighted by the
square roots of the masses of the fibres.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.21–7.4.22, pp. 123–124.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory TauCeti.TypeCotype
open scoped ENNReal NNReal ComplexConjugate

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω}
  {g ν : Measure 𝕜}

/-- Gaussian covariance domination by a simple function. If every scalar test of the tuple `y` is
bounded in `ℓ²` by `A` times the `L²` norm of the same test of `H`, then Gaussian type two bounds
the Gaussian norm of `y` by the `L²` norm of `H`. -/
private theorem IsStandardGaussianLaw.lawNorm_le_of_forall_dual_simpleFunc
    (hg : IsStandardGaussianLaw g) (H : SimpleFunc Ω E) (hH : MemLp H 2 μ) {y : ι → E} {A : ℝ≥0}
    (h : ∀ φ : StrongDual 𝕜 E, ENNReal.ofReal ‖WithLp.toLp 2 fun i ↦ φ (y i)‖ ≤
      A * eLpNorm (fun ω ↦ φ (H ω)) 2 μ) :
    lawNorm g 2 y ≤ tau E g 2 2 * A * eLpNorm H 2 μ := by
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  have := IsScalarTower.restrictScalars ℝ 𝕜 E
  -- The values of `H`, weighted by the square roots of the masses of the fibres.
  let v (c : H.range) : E := √(μ.real (H ⁻¹' {c.val})) • c.val
  have hv : eLpNorm H 2 μ = ENNReal.ofReal ‖WithLp.toLp 2 v‖ :=
    H.eLpNorm_two_comp_eq hH (.id ℝ E)
  have hcov : lawNorm g 2 y ≤ A * lawNorm g 2 v := by
    rw [← one_mul (lawNorm g 2 y), ← ENNReal.coe_one]
    refine hg.mul_lawNorm_le_mul_lawNorm_of_forall_dual 2 y v fun φ ↦ ?_
    have hφ : eLpNorm (fun ω ↦ φ (H ω)) 2 μ = ENNReal.ofReal ‖WithLp.toLp 2 fun c ↦ φ (v c)‖ :=
      H.eLpNorm_two_comp_eq hH (φ.restrictScalars ℝ)
    rw [NNReal.coe_one, one_mul, ← ENNReal.ofReal_le_coe_mul_ofReal_iff (norm_nonneg _), ← hφ]
    exact h φ
  calc
    lawNorm g 2 y ≤ A * (tau E g 2 2 * ENNReal.ofReal ‖WithLp.toLp 2 v‖) :=
      hcov.trans (mul_le_mul_right (typeAt_card_le_iff.1 (typeAt_le_tau _) v) _)
    _ = _ := by rw [hv]; ring

/-- A crude bound for the coefficients, which depends on the number of coordinates. It controls the
error when a function is approximated in `L²`. -/
private theorem IsStandardGaussianLaw.lawNorm_integral_conj_smul_le_sum_mul [NormedSpace ℝ E]
    (hg : IsStandardGaussianLaw g) (f : ι → Ω → 𝕜) (F : Ω → E) :
    lawNorm g 2 (fun i ↦ ∫ ω, conj (f i ω) • F ω ∂μ) ≤
      (∑ i, eLpNorm (f i) 2 μ) * eLpNorm F 2 μ := by
  have := hg.isProbabilityMeasure
  refine (lawNorm_le_eLpNorm_mul_sum_eNorm one_le_two _).trans ?_
  rw [hg.eLpNorm_id_two, one_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ (TauCeti.enorm_integral_smul_le (p := 2) (q := 2)).trans
    (mul_le_mul' (eLpNorm_conj (f i) 2 μ).le le_rfl)

/-- **Gaussian type two bounds the coefficients of a vector-valued function.** Suppose synthesis
with the scalar functions `f i` maps `ℓ²` to `L²(μ)` with norm at most `A`; for an orthonormal
family `A = 1`. Then the Gaussian norm of the coefficients `∫ conj (f i) • F` is at most `A` times
the Gaussian type-two constant times the `L²` norm of `F`. The constant may be infinite. -/
theorem IsStandardGaussianLaw.lawNorm_integral_conj_smul_le [NormedSpace ℝ E] [CompleteSpace E]
    (hg : IsStandardGaussianLaw g) {f : ι → Ω → 𝕜} {A : ℝ≥0}
    (h : ∀ a : EuclideanSpace 𝕜 ι,
      eLpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 μ ≤ A * ENNReal.ofReal ‖a‖) {F : Ω → E}
    (hF : MemLp F 2 μ) :
    lawNorm g 2 (fun i ↦ ∫ ω, conj (f i ω) • F ω ∂μ) ≤ tau E g 2 2 * A * eLpNorm F 2 μ := by
  have := hg.isProbabilityMeasure
  have hf (i : ι) : MemLp (f i) 2 μ := memLp_of_eLpNorm_sum_mul_le two_ne_zero h i
  have hint {G : Ω → E} (hG : MemLp G 2 μ) (i : ι) :
      Integrable (fun ω ↦ conj (f i ω) • G ω) μ := (hf i).star.integrable_smul hG
  -- The estimate for simple functions, from the scalar estimate for each test.
  have hsimple (H : SimpleFunc Ω E) (hH : MemLp H 2 μ) :
      lawNorm g 2 (fun i ↦ ∫ ω, conj (f i ω) • H ω ∂μ) ≤ tau E g 2 2 * A * eLpNorm H 2 μ := by
    refine hg.lawNorm_le_of_forall_dual_simpleFunc H hH fun φ ↦ ?_
    have hφ (i : ι) : φ (∫ ω, conj (f i ω) • H ω ∂μ) = ∫ ω, conj (f i ω) * φ (H ω) ∂μ := by
      rw [← φ.integral_comp_comm (hint hH i)]
      simp only [map_smul, smul_eq_mul]
    simp only [hφ]
    exact ofReal_norm_toLp_integral_conj_mul_le h (φ.comp_memLp' hH)
  rcases eq_or_ne (tau E g 2 2 * A) ∞ with htop | htop
  · rw [htop]
    exact (hg.lawNorm_integral_conj_smul_le_sum_mul f F).trans (mul_le_mul' le_top le_rfl)
  -- Approximate `F` by simple functions; the coefficients converge by Hölder's inequality.
  set S := ∑ i, eLpNorm (f i) 2 μ
  have hS : S ≠ ∞ := ENNReal.sum_ne_top.2 fun i _ ↦ (hf i).eLpNorm_ne_top
  refine ENNReal.le_of_forall_pos_le_add_ofReal_mul (C := tau E g 2 2 * A + S)
    (ENNReal.add_ne_top.2 ⟨htop, hS⟩) fun ε hε ↦ ?_
  obtain ⟨H, hFH, hH⟩ :=
    hF.exists_simpleFunc_eLpNorm_sub_lt (by simp) (ENNReal.ofReal_pos.2 hε).ne'
  have hsplit : (fun i ↦ ∫ ω, conj (f i ω) • F ω ∂μ) =
      (fun i ↦ ∫ ω, conj (f i ω) • H ω ∂μ) + fun i ↦ ∫ ω, conj (f i ω) • (F - ⇑H) ω ∂μ := by
    funext i
    rw [Pi.add_apply, ← integral_add (hint hH i) (hint (hF.sub hH) i)]
    simp only [Pi.sub_apply, ← smul_add, add_sub_cancel]
  have hH' : eLpNorm H 2 μ ≤ eLpNorm F 2 μ + ENNReal.ofReal ε := by
    have h := eLpNorm_sub_le (f := F) (g := F - ⇑H) (μ := μ) one_le_two
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add le_rfl hFH.le)
  have herr : lawNorm g 2 (fun i ↦ ∫ ω, conj (f i ω) • (F - ⇑H) ω ∂μ) ≤ S * ENNReal.ofReal ε :=
    (hg.lawNorm_integral_conj_smul_le_sum_mul f _).trans (mul_le_mul' le_rfl hFH.le)
  rw [hsplit]
  calc
    _ ≤ tau E g 2 2 * A * eLpNorm H 2 μ + S * ENNReal.ofReal ε :=
      (lawNorm_add_le one_le_two _ _).trans (add_le_add (hsimple H hH) herr)
    _ ≤ tau E g 2 2 * A * (eLpNorm F 2 μ + ENNReal.ofReal ε) + S * ENNReal.ofReal ε := by gcongr
    _ = _ := by ring

section Projection

variable [NormedSpace ℝ E] [CompleteSpace E] {a : ι → Lp 𝕜 2 μ}

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- Without coordinates the projection is zero. This case is separate because then the law of the
coordinates need not be a probability measure. -/
private theorem enorm_finiteBiorthogonalProjection_of_isEmpty [IsEmpty ι] :
    ‖TauCeti.finiteBiorthogonalProjection a a (E := E)‖ₑ = 0 := by
  have h : TauCeti.finiteBiorthogonalProjection a a (E := E) = 0 := by
    ext1 F
    simp [TauCeti.finiteBiorthogonalProjection_apply]
  rw [h, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]

/-- **Gaussian type two bounds the projection onto sums dominated by Gaussian sums.** Let the
coordinates `a i` be independent with a common centered law `ν` of second absolute moment one. If
`c` times the `L²` norm of every sum with coefficients of law `ν` is at most that of the Gaussian
sum with the same vectors, then `c` times the norm of the projection
`F ↦ ∑ i, a i ⊗ ∫ conj (a i) • F` of `L²(μ; E)` is at most the Gaussian type-two constant of
`E`. -/
theorem IsStandardGaussianLaw.mul_enorm_finiteBiorthogonalProjection_le_tau
    (hg : IsStandardGaussianLaw g) (h0 : ∫ z, z ∂ν = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (ha : ∀ i, HasLaw (a i) ν μ) {c : ℝ≥0∞}
    (hc : ∀ x : ι → E, c * lawNorm ν 2 x ≤ lawNorm g 2 x) :
    c * ‖TauCeti.finiteBiorthogonalProjection a a (E := E)‖ₑ ≤ tau E g 2 2 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · rw [enorm_finiteBiorthogonalProjection_of_isEmpty, mul_zero]
    exact zero_le
  have : IsProbabilityMeasure ν := (ha i).isProbabilityMeasure_iff.1 hi.isProbabilityMeasure
  have hsyn (b : EuclideanSpace 𝕜 ι) :
      eLpNorm (fun ω ↦ ∑ i, a i ω * b i) 2 μ ≤ (1 : ℝ≥0) * ENNReal.ofReal ‖b‖ := by
    have h := hi.eLpNorm_sum_smul_eq_lawNorm ha 2 b.ofLp
    simp only [smul_eq_mul] at h
    rw [h, lawNorm_two_eq_ofReal_sqrt h0 h2, EuclideanSpace.norm_eq, ENNReal.coe_one, one_mul]
  have hP (F : Lp E 2 μ) :
      c * ‖TauCeti.finiteBiorthogonalProjection a a F‖ₑ ≤ tau E g 2 2 * ‖F‖ₑ := by
    have h := hg.lawNorm_integral_conj_smul_le hsyn (Lp.memLp F)
    rw [ENNReal.coe_one, mul_one, ← Lp.eNorm_def] at h
    refine le_trans ?_ ((hc _).trans h)
    rw [← hi.eLpNorm_sum_smul_eq_lawNorm ha, Lp.eNorm_def]
    exact mul_le_mul' le_rfl
      (eLpNorm_congr_ae (TauCeti.coeFn_finiteBiorthogonalProjection a a F)).le
  rw [ContinuousLinearMap.opENorm_eq_iSup_of_denseRange _ denseRange_id, ENNReal.mul_iSup]
  exact iSup_le fun F ↦ by
    rw [← mul_div_assoc]
    exact ENNReal.div_le_of_le_mul (hP F)

/-- **Gaussian type two bounds the Gaussian projection.** For independent coordinates `a i` with a
common standard Gaussian law, the projection `F ↦ ∑ i, a i ⊗ ∫ conj (a i) • F` of `L²(μ; E)` onto
the Gaussian sums has norm at most the Gaussian type-two constant of `E`, for every number of
coordinates. -/
theorem IsStandardGaussianLaw.enorm_finiteBiorthogonalProjection_le_tau
    (hg : IsStandardGaussianLaw g) (hi : iIndepFun (fun i ↦ ⇑(a i)) μ)
    (ha : ∀ i, HasLaw (a i) g μ) :
    ‖TauCeti.finiteBiorthogonalProjection a a (E := E)‖ₑ ≤ tau E g 2 2 := by
  have := hg.isProbabilityMeasure
  simpa only [one_mul] using hg.mul_enorm_finiteBiorthogonalProjection_le_tau (c := 1)
    hg.integral_id hg.integral_norm_sq hi ha fun x ↦ (one_mul _).le

/-- **Gaussian type two bounds the projection onto sums with unit coordinates.** For independent
coordinates `a i` with a common unit law, such as random signs over `ℝ` or uniform phases over `ℂ`,
the norm of the projection `F ↦ ∑ i, a i ⊗ ∫ conj (a i) • F` of `L²(μ; E)`, multiplied by the first
absolute moment of a standard Gaussian, is at most the Gaussian type-two constant of `E`. -/
theorem IsUnitLaw.eLpNorm_one_mul_enorm_finiteBiorthogonalProjection_le_tau
    (hν : IsUnitLaw ν) (hg : IsStandardGaussianLaw g)
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (ha : ∀ i, HasLaw (a i) ν μ) :
    eLpNorm id 1 g * ‖TauCeti.finiteBiorthogonalProjection a a (E := E)‖ₑ ≤ tau E g 2 2 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · rw [enorm_finiteBiorthogonalProjection_of_isEmpty, mul_zero]
    exact zero_le
  have : IsProbabilityMeasure ν := (ha i).isProbabilityMeasure_iff.1 hi.isProbabilityMeasure
  have := hg.isProbabilityMeasure
  refine hg.mul_enorm_finiteBiorthogonalProjection_le_tau hν.integral_id hν.integral_norm_sq hi ha
    fun x ↦ ?_
  -- The comparison is stated for the Borel σ-algebra `RCLike.measurableSpace`.
  obtain rfl : ‹MeasurableSpace 𝕜› = RCLike.measurableSpace := BorelSpace.measurable_eq
  exact eLpNorm_one_mul_lawNorm_le hν hg.symmetricLaw one_le_two x

end Projection

end MeasureTheory.Measure

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Gaussian type two bounds the first-order Rademacher projection.** On `E`-valued functions on
the cube `ι → ZMod 2` with its uniform `L²` norm, the norm of the first-order projection, multiplied
by the first absolute moment of a standard Gaussian, is at most the Gaussian type-two constant of
`E`, for every number of coordinates. The space `E` need not be complete. -/
theorem eLpNorm_one_mul_eLpNorm_rademacherProjection_le_tau_mul (f : (ι → ZMod 2) → E) :
    eLpNorm id 1 (gaussianReal 0 1) *
        eLpNorm (rademacherProjection f) 2 (uniformOn Set.univ) ≤
      tau E (gaussianReal 0 1) 2 2 * eLpNorm f 2 (uniformOn Set.univ) := by
  have hg := isStandardGaussianLaw_gaussianReal
  -- Every scalar test satisfies Bessel's inequality for the Walsh characters of degree one.
  have hφ (φ : StrongDual ℝ E) :
      ENNReal.ofReal ‖WithLp.toLp 2 fun i ↦ φ (walshCoeff f {i})‖ ≤
        (1 : ℝ≥0) * eLpNorm (fun x ↦ φ (f x)) 2 (uniformOn Set.univ) := by
    have hcoeff (S : Finset ι) : φ (walshCoeff f S) = walshCoeff (fun x ↦ φ (f x)) S :=
      (φ : E →ₗ[ℝ] ℝ).map_walshCoeff f S
    have h2 := eLpNorm_uniformOn_univ_eq_ofReal_cubeNorm two_pos fun x ↦ φ (f x)
    rw [ENNReal.ofReal_ofNat] at h2
    rw [h2, ENNReal.coe_one, one_mul]
    refine ENNReal.ofReal_le_ofReal
      ((pow_le_pow_iff_left₀ (norm_nonneg _) (cubeNorm_nonneg _ _) two_ne_zero).1 ?_)
    rw [cubeNorm_two_sq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, hcoeff]
    rw [expect_sq_eq_sum_sq_walshCoeff, ← Finset.sum_image (s := Finset.univ) (g := fun i ↦ {i})
      (f := fun S ↦ walshCoeff (fun x ↦ φ (f x)) S ^ 2) Finset.singleton_injective.injOn]
    exact Finset.sum_le_univ_sum_of_nonneg fun S ↦ sq_nonneg _
  have hy : lawNorm (gaussianReal 0 1) 2 (fun i ↦ walshCoeff f {i}) ≤
      tau E (gaussianReal 0 1) 2 2 * (1 : ℝ≥0) * eLpNorm f 2 (uniformOn Set.univ) :=
    hg.lawNorm_le_of_forall_dual_simpleFunc (.ofFinite f) .of_discrete hφ
  have hP : eLpNorm (rademacherProjection f) 2 (uniformOn Set.univ) =
      lawNorm Probability.rademacherMeasure 2 fun i ↦ walshCoeff f {i} := by
    have h := eLpNorm_rademacherProjection_eq_ofReal_rademacherMoment two_pos f
    rwa [← Measure.lawNorm_rademacherMeasure two_pos, ENNReal.ofReal_ofNat] at h
  rw [hP]
  refine (eLpNorm_one_mul_lawNorm_le Measure.isUnitLaw_rademacherMeasure hg.symmetricLaw
    one_le_two _).trans ?_
  simpa only [ENNReal.coe_one, mul_one] using hy

end TauCeti
