/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.Integral.OddSymmetric
public import TauCeti.Analysis.Normed.Lp.PiLp.Sign
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Symmetry of Gaussian measures

A centered Gaussian measure on a real separable Banach space is invariant under negation.
Consequently, an odd function of a Gaussian vector centered at its mean has integral zero.
This applies in particular to odd products of centered linear observables, without assuming
independence or a nonsingular covariance.
The standard real Gaussian product law is also invariant under planar reflections, linear isometry
equivalences intertwine scaled standard Gaussian measures on finite-dimensional real inner product
spaces (`TauCeti.Probability.map_linearIsometryEquiv_map_smul_stdGaussian`), centered real
Gaussian laws assign equal mass to opposite half-lines (giving positive-variance half-line mass
`2⁻¹`), and centered real Gaussian laws and their independent products are invariant under
multiplication by deterministic scalars of unit modulus.
For a centered Gaussian measure `μ` and `|a| ≤ 1`, the vector `a X + √(1 - a²) Y` again has law
`μ` for independent `X` and `Y` with law `μ`
(`ProbabilityTheory.IsGaussian.map_smul_add_sqrt_smul_eq_self`), since it is the first coordinate
of a rotation of `(X, Y)`; with `a = e^{-t}` this is the invariance of a centered Gaussian law under
the Ornstein–Uhlenbeck (Mehler) transition.
In particular, the standard Gaussian measure of a set and integrals against it are invariant under
linear isometry equivalences (`LinearIsometryEquiv.stdGaussian_image`,
`LinearIsometryEquiv.integral_comp_stdGaussian`), such as the
coordinate sign changes `PiLp.sign` of `EuclideanSpace ℝ ι`, so a standard
Gaussian integral may be replaced by the integral of the average of the integrand over all sign
changes (`TauCeti.Probability.integral_eq_integral_expect_sign`).
-/

public section

noncomputable section

open MeasureTheory

namespace ProbabilityTheory.IsGaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- A Gaussian measure with mean zero is invariant under negation. -/
@[simp]
theorem map_neg_eq_self (μ : Measure E) [IsGaussian μ] (hμ : (∫ x, x ∂μ) = 0) :
    μ.map (fun x ↦ -x) = μ := by
  apply Measure.ext_of_charFunDual
  ext L
  calc
    _ = charFunDual μ (-L) := by
      rw [charFunDual_apply, charFunDual_apply,
        integral_map (by fun_prop) (by fun_prop)]
      simp
    _ = _ := by
      simp only [charFunDual_eq, integral_complex_ofReal, FunLike.coe_neg, Pi.neg_apply,
        integral_neg, variance_neg, integral_dual, hμ, map_zero, neg_zero]

/-- An odd function of a Gaussian vector centered at its mean has integral zero.
The statement also holds for nonintegrable functions, with the usual Bochner integral
totalization. -/
theorem integral_comp_sub_eq_zero_of_odd (μ : Measure E) [IsGaussian μ]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : Function.Odd f) : (∫ x, f (x - μ[id]) ∂μ) = 0 := by
  let ν := μ.map (fun x ↦ x - μ[id])
  have hν : ν[id] = 0 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [id_eq]
    rw [integral_sub integrable_fun_id (integrable_const _), integral_const]
    simp
  have : ν.IsNegInvariant := ⟨map_neg_eq_self ν hν⟩
  calc
    _ = ∫ x, f x ∂ν := by
      simpa only [ν, MeasurableEquiv.coe_addRight, sub_eq_add_neg] using
        (integral_map_equiv (μ := μ) (MeasurableEquiv.addRight (-μ[id])) f).symm
    _ = 0 := integral_eq_zero_of_odd (Filter.Eventually.of_forall hf)

section Mehler

variable {μ : Measure E} [IsGaussian μ]

/-- **Mehler's interpolation.** For a centred Gaussian measure `μ`, `|a| ≤ 1` and independent
vectors `X` and `Y` with law `μ`, the vector `a X + √(1 - a²) Y` again has law `μ`. This is the
first coordinate of the rotation of angle `arccos a`, under which `μ.prod μ` is invariant
(`ProbabilityTheory.IsGaussian.map_rotation_eq_self`). -/
theorem map_smul_add_sqrt_smul_eq_self (hμ : μ[id] = 0) {a : ℝ} (ha : |a| ≤ 1) :
    (μ.prod μ).map (fun q ↦ a • q.1 + √(1 - a ^ 2) • q.2) = μ := by
  have hf : (fun q : E × E ↦ a • q.1 + √(1 - a ^ 2) • q.2) =
      Prod.fst ∘ ContinuousLinearMap.rotation (Real.arccos a) := by
    funext q
    simp only [Function.comp_apply, ContinuousLinearMap.rotation_apply,
      Real.cos_arccos (abs_le.1 ha).1 (abs_le.1 ha).2, Real.sin_arccos]
  rw [hf, ← Measure.map_map measurable_fst (ContinuousLinearMap.rotation _).continuous.measurable,
    map_rotation_eq_self hμ, Measure.map_fst_prod, measure_univ, one_smul]

/-- The integral form of `ProbabilityTheory.IsGaussian.map_smul_add_sqrt_smul_eq_self`:
`E f(a X + √(1 - a²) Y) = E f(X)` for `|a| ≤ 1` and independent vectors `X` and `Y` with the same
centred Gaussian law `μ`. -/
theorem integral_comp_smul_add_sqrt_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hμ : μ[id] = 0) {a : ℝ} (ha : |a| ≤ 1) {f : E → F} (hf : AEStronglyMeasurable f μ) :
    ∫ q, f (a • q.1 + √(1 - a ^ 2) • q.2) ∂μ.prod μ = ∫ x, f x ∂μ := by
  have h := map_smul_add_sqrt_smul_eq_self hμ ha
  rw [← h] at hf
  rw [← integral_map (by fun_prop) hf, h]

end Mehler

end ProbabilityTheory.IsGaussian

namespace TauCeti.Probability

open ProbabilityTheory Real Set
open scoped NNReal ENNReal

/-- Every centered real Gaussian law is invariant under negation. -/
instance isNegInvariant_gaussianReal_zero (v : ℝ≥0) : (gaussianReal 0 v).IsNegInvariant :=
  ⟨by simp [Measure.neg_def]⟩

/-- Every centered multivariate Gaussian law is invariant under negation, also for a degenerate
covariance matrix. -/
instance isNegInvariant_multivariateGaussian_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) : (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).IsNegInvariant :=
  ⟨IsGaussian.map_neg_eq_self _ integral_id_multivariateGaussian⟩

/-- A nondegenerate centered real Gaussian law assigns measure `2⁻¹` to `(0, ∞)`. -/
@[simp] theorem gaussianReal_zero_Ioi_zero {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Ioi 0) = 2⁻¹ :=
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  (gaussianReal 0 v).measure_Ioi_zero_eq_inv_two (measure_singleton 0)

/-- A nondegenerate centered real Gaussian law assigns measure `2⁻¹` to `(-∞, 0)`. -/
@[simp] theorem gaussianReal_zero_Iio_zero {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Iio 0) = 2⁻¹ :=
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  (gaussianReal 0 v).measure_Iio_zero_eq_inv_two (measure_singleton 0)

/-- A nondegenerate centered real Gaussian law assigns measure `2⁻¹` to `[0, ∞)`. -/
@[simp] theorem gaussianReal_zero_Ici_zero {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Ici 0) = 2⁻¹ :=
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  (gaussianReal 0 v).measure_Ici_zero_eq_inv_two (measure_singleton 0)

/-- A nondegenerate centered real Gaussian law assigns measure `2⁻¹` to `(-∞, 0]`. -/
@[simp] theorem gaussianReal_zero_Iic_zero {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Iic 0) = 2⁻¹ :=
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  (gaussianReal 0 v).measure_Iic_zero_eq_inv_two (measure_singleton 0)

/-- A nondegenerate centered real Gaussian variable is positive with probability neither zero nor
one, so the indicator of this event is not almost surely constant. -/
theorem _root_.ProbabilityTheory.HasLaw.not_ae_eq_const_indicator_pos {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (hv : v ≠ 0) (c : ℝ) :
    ¬ ({ω | 0 < X ω}.indicator 1 : Ω → ℝ) =ᵐ[P] fun _ ↦ c := fun h ↦ by
  have h₂ : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  by_cases hc : c = 0
  · refine h₂ ((gaussianReal_zero_Ioi_zero hv).symm.trans ?_)
    rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi]
    exact measure_eq_zero_iff_ae_notMem.2 <| h.mono fun ω hω (hlt : 0 < X ω) ↦ by
      simp [hlt, hc] at hω
  · refine h₂ ((gaussianReal_zero_Iio_zero hv).symm.trans ?_)
    rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iio]
    refine measure_eq_zero_iff_ae_notMem.2 <| h.mono fun ω hω (hlt : X ω < 0) ↦ hc ?_
    simpa [hlt.not_gt] using hω.symm

/-- The standard Gaussian product law is invariant under reflection across a line. -/
theorem measurePreserving_reflection_gaussianReal (θ : ℝ) :
    MeasurePreserving
      (fun p : ℝ × ℝ => (cos θ * p.1 + sin θ * p.2, sin θ * p.1 - cos θ * p.2))
      (Measure.prod (gaussianReal 0 1) (gaussianReal 0 1))
      (Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
  have hrot : MeasurePreserving (ContinuousLinearMap.rotation θ : ℝ × ℝ →L[ℝ] ℝ × ℝ)
      (Measure.prod (gaussianReal 0 1) (gaussianReal 0 1))
      (Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) :=
    ⟨by fun_prop, IsGaussian.map_rotation_eq_self (μ := gaussianReal 0 1)
      (by simp [integral_id_gaussianReal]) _⟩
  have hneg : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, by simp⟩
  convert ((MeasurePreserving.id (gaussianReal 0 1)).prod hneg).comp hrot using 1
  funext p
  simp [ContinuousLinearMap.rotation_apply, sub_eq_add_neg, add_comm]

/-- A rotated coordinate of two independent standard Gaussians is standard Gaussian. -/
theorem measurePreserving_rot_fst_gaussianReal (θ : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ => cos θ * p.1 + sin θ * p.2)
      (Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) (gaussianReal 0 1) :=
  (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).comp
    (measurePreserving_reflection_gaussianReal θ)

/-- Every linear isometry equivalence between finite-dimensional real inner product spaces
intertwines scaled standard Gaussian measures; in particular, a linear isometry self-equivalence
preserves every scaled standard Gaussian measure. -/
theorem map_linearIsometryEquiv_map_smul_stdGaussian {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : E ≃ₗᵢ[ℝ] F) (c : ℝ) :
    ((stdGaussian E).map (fun x ↦ c • x)).map f = (stdGaussian F).map (fun y ↦ c • y) := by
  rw [Measure.map_map f.continuous.measurable (by fun_prop),
    show f ∘ (fun x : E ↦ c • x) = (fun y : F ↦ c • y) ∘ f from funext (map_smul f c),
    ← Measure.map_map (by fun_prop) f.continuous.measurable, stdGaussian_map f]

end TauCeti.Probability

namespace LinearIsometryEquiv

open ProbabilityTheory

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- A linear isometry equivalence between finite-dimensional real inner product spaces carries the
standard Gaussian measure of the source to that of the target. -/
theorem measurePreserving_stdGaussian (f : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving f (stdGaussian E) (stdGaussian F) :=
  ⟨f.continuous.measurable, stdGaussian_map f⟩

/-- **Isometry invariance of the standard Gaussian measure.** For a linear isometry equivalence
`f : E ≃ₗᵢ[ℝ] F`, `γ_F(f(U)) = γ_E(U)` for every set `U`. This is the image form of Mathlib's
pushforward identity `ProbabilityTheory.stdGaussian_map`. -/
@[simp]
theorem stdGaussian_image (f : E ≃ₗᵢ[ℝ] F) (s : Set E) :
    stdGaussian F (f '' s) = stdGaussian E s := by
  rw [f.image_eq_preimage_symm, ← f.symm.coe_toMeasurableEquiv]
  exact f.symm.measurePreserving_stdGaussian.measure_preimage_equiv s

/-- Integrals against the standard Gaussian measure are invariant under linear isometry
equivalences between finite-dimensional real inner product spaces. -/
theorem integral_comp_stdGaussian {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E ≃ₗᵢ[ℝ] F) (φ : F → G) :
    ∫ x, φ (f x) ∂stdGaussian E = ∫ y, φ y ∂stdGaussian F :=
  f.measurePreserving_stdGaussian.integral_comp f.toHomeomorph.measurableEmbedding φ

end LinearIsometryEquiv

open ProbabilityTheory TauCeti.Probability in
open scoped InnerProductSpace in
/-- **Rotation invariance of the standard Gaussian law.** The coordinates of a standard Gaussian
vector in an orthonormal basis `e` are independent standard Gaussian variables. -/
theorem OrthonormalBasis.measurePreserving_inner_toLp_pi_gaussianReal {ι κ : Type*} [Fintype ι]
    [Fintype κ] (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ κ)) :
    MeasurePreserving (fun (c : κ → ℝ) (j : ι) ↦ ⟪e j, WithLp.toLp 2 c⟫_ℝ)
      (Measure.pi fun _ : κ ↦ gaussianReal 0 1) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have h : (fun (c : κ → ℝ) (j : ι) ↦ ⟪e j, WithLp.toLp 2 c⟫_ℝ) =
      WithLp.ofLp ∘ e.repr ∘ WithLp.toLp 2 := by
    funext c j
    simp only [Function.comp_apply, e.repr_apply_apply]
  rw [h]
  exact measurePreserving_ofLp_stdGaussian.comp
    (e.repr.measurePreserving_stdGaussian.comp measurePreserving_toLp_pi_gaussianReal)

namespace TauCeti.Probability

open ProbabilityTheory

section Sign

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- A standard Gaussian integral equals the standard Gaussian integral of the average of the
integrand over all coordinate sign changes. -/
theorem integral_eq_integral_expect_sign [DecidableEq ι] {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : Integrable φ (stdGaussian (EuclideanSpace ℝ ι))) :
    ∫ g, φ g ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ g, 𝔼 ε : ι → ℤˣ, φ (PiLp.sign (𝕜 := ℝ) ε g) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have hint (ε : ι → ℤˣ) :
      Integrable (fun g ↦ φ (PiLp.sign (𝕜 := ℝ) ε g)) (stdGaussian (EuclideanSpace ℝ ι)) :=
    ((PiLp.sign (𝕜 := ℝ) ε).measurePreserving_stdGaussian.integrable_comp_emb
      (PiLp.sign (𝕜 := ℝ) ε).toHomeomorph.measurableEmbedding).2 hφ
  simp_rw [Finset.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ fun ε _ ↦ hint ε]
  simp [LinearIsometryEquiv.integral_comp_stdGaussian]

end Sign

end TauCeti.Probability

namespace ProbabilityTheory

open scoped NNReal

/-- Multiplying a centered real Gaussian random variable by a scalar of unit modulus preserves its
law. -/
theorem HasLaw.gaussianReal_const_mul_of_abs_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    {c : ℝ} (hc : |c| = 1) :
    HasLaw (fun ω ↦ c * X ω) (gaussianReal 0 v) P := by
  have hc2 : NNReal.mk (c ^ 2) (sq_nonneg c) = 1 :=
    NNReal.eq (by simp [← sq_abs, hc])
  simpa [hc2] using gaussianReal_const_mul hX c

/-- Multiplying independent centered real Gaussian random variables by deterministic signs `η i`
with `|η i| = 1` preserves their joint product law. -/
theorem iIndepFun.hasLaw_pi_mul_gaussianReal_of_abs_eq_one {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {g : ι → Ω → ℝ} {σ : ι → ℝ≥0}
    (hindep : iIndepFun g P) (hlaw : ∀ i, HasLaw (g i) (gaussianReal 0 (σ i)) P)
    {η : ι → ℝ} (hη : ∀ i, |η i| = 1) :
    HasLaw (fun ω i ↦ η i * g i ω) (Measure.pi fun i ↦ gaussianReal 0 (σ i)) P :=
  (hindep.comp (fun i x ↦ η i * x) fun _ ↦ by fun_prop).hasLaw_pi fun i ↦
    (hlaw i).gaussianReal_const_mul_of_abs_eq_one (hη i)

end ProbabilityTheory
