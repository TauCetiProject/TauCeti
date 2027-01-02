/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DenoisingDiffusion.NoiseKernel
public import TauCeti.Probability.Kernel.Invariance
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Probability.Distributions.Gaussian.Conditional.BayesUpdate
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# The Ornstein–Uhlenbeck kernels and semigroup

The Ornstein–Uhlenbeck semigroup on `EuclideanSpace ℝ ι` moves a point towards the origin and
blurs it with Gaussian noise, in such a way that the standard Gaussian law `γ` stays fixed. At
time `t ≥ 0` its kernel `ouKernel t` sends `x` to the Gaussian law with mean `e^(-t) • x` and
covariance `(1 - e^(-2t)) • 1`; it is the variance-preserving noising kernel with signal level
`e^(-2t)`. The semigroup acts on a function `f` by averaging against these kernels,
`ouSemigroup t f x = ∫ y, f y ∂(ouKernel t x)`; it is Mehler's averaging operator
`f ↦ (x ↦ ∫ z, f (e^(-t) • x + √(1 - e^(-2t)) • z) ∂γ)`.

For negative times the noise level `1 - e^(-2t)` is negative, its real square root is `0`, and
`ouKernel t x` is the point mass at `e^(-t) • x`. The statements that fail for this extension
assume `0 ≤ t`.

## Main definitions

* `TauCeti.Probability.ouKernel`: the Ornstein–Uhlenbeck transition kernel at time `t`.
* `TauCeti.Probability.ouSemigroup`: the Ornstein–Uhlenbeck semigroup acting on real functions.

## Main statements

* `TauCeti.Probability.ouKernel_apply`: `ouKernel t x` is the Gaussian law with mean
  `e^(-t) • x` and covariance `(1 - e^(-2t)) • 1`.
* `TauCeti.Probability.hasLaw_inner_ouKernel`: under `ouKernel t x` the linear functional `⟪v, ·⟫`
  has law `N(e^(-t) ⟪v, x⟫, max ((1 - e^(-2t)) ‖v‖²) 0)`.
* `TauCeti.Probability.hasLaw_eval_ouKernel`: under `ouKernel t x` the `i`-th coordinate has law
  `N(e^(-t) x i, max (1 - e^(-2t)) 0)`, which is a point mass for `t ≤ 0`.
* `TauCeti.Probability.ouKernel_comp`: the kernels form a semigroup,
  `ouKernel s ∘ₖ ouKernel t = ouKernel (s + t)` for `s, t ≥ 0`, with `ouKernel 0 = Kernel.id`.
* `TauCeti.Probability.invariant_ouKernel`: the standard Gaussian law is invariant.
* `TauCeti.Probability.multivariateGaussian_smul_one_bind_ouKernel`: isotropic Gaussian laws stay
  isotropic Gaussian laws.
* `TauCeti.Probability.integral_ouKernel_eq_integral_stdGaussian`: Mehler's form of integrals
  against the kernel, and so of the semigroup.
* `TauCeti.Probability.continuous_ouSemigroup_apply`: for a continuous `g` of at most polynomial
  growth, `t ↦ P_t g x` is continuous.
* `TauCeti.Probability.abs_ouSemigroup_le`, `TauCeti.Probability.continuous_ouSemigroup`: the
  semigroup preserves the bounds of a bounded function, and maps bounded continuous functions to
  continuous functions.
* `TauCeti.Probability.ouSemigroup_ouSemigroup`: the semigroup law on functions.
* `TauCeti.Probability.ouSemigroup_mono`, `TauCeti.Probability.ouSemigroup_const`: the semigroup
  is positive and fixes constants.
* `TauCeti.Probability.eLpNorm_ouSemigroup_le_eLpNorm`: for `t ≥ 0` the semigroup is a
  contraction of `L^p(γ)` for every `1 ≤ p ≤ ∞`.
* `TauCeti.Probability.ouSemigroup_inner`, `TauCeti.Probability.ouSemigroup_inner_sq`: linear
  functions are eigenfunctions, `ouSemigroup t ⟪v, ·⟫ = e^(-t) ⟪v, ·⟫`, and for `t ≥ 0`
  `ouSemigroup t ⟪v, ·⟫² = e^(-2t) ⟪v, ·⟫² + (1 - e^(-2t)) ‖v‖²`.
* `TauCeti.Probability.ouSemigroup_exp_mul_inner`,
  `TauCeti.Probability.eLpNorm_ouSemigroup_exp_mul_inner`: the semigroup maps the exponential
  `exp (c ⟪v, ·⟫)` of a linear function to a constant multiple of `exp (c e^(-t) ⟪v, ·⟫)`, and
  the `L^p(γ)` norm of the result, at every real time `t`.

## References

* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), Lemma 2.22 and Example 8.13.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), Remark 11.14
  and Proposition 11.15.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- The Ornstein–Uhlenbeck transition kernel at time `t`: the noising kernel with signal level
`e^(-2t)`, which for `t ≥ 0` sends `x` to the Gaussian law with mean `e^(-t) • x` and covariance
`(1 - e^(-2t)) • 1`. -/
noncomputable def ouKernel (t : ℝ) : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  noiseKernel (Real.exp (-2 * t))

/-- The Ornstein–Uhlenbeck semigroup at time `t`: the average of `f` against `ouKernel t x`. It is
`0` where `f` is not integrable against that law. -/
noncomputable def ouSemigroup (t : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    ℝ :=
  ∫ y, f y ∂ouKernel t x

/-- The Ornstein–Uhlenbeck kernel at time `t` is the noising kernel with signal level
`e^(-2t)`. -/
theorem ouKernel_eq_noiseKernel (t : ℝ) :
    ouKernel (ι := ι) t = noiseKernel (Real.exp (-2 * t)) := (rfl)

/-- The Ornstein–Uhlenbeck semigroup averages `f` against the kernel. -/
theorem ouSemigroup_def (t : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    ouSemigroup t f x = ∫ y, f y ∂ouKernel t x := (rfl)

/-- Every Ornstein–Uhlenbeck kernel is a Markov kernel. -/
instance (t : ℝ) : IsMarkovKernel (ouKernel (ι := ι) t) := by
  rw [ouKernel_eq_noiseKernel]
  infer_instance

/-- Along the Mehler path `e^(-s) • x + √(1 - e^(-2s)) • z`, a polynomial weight in the point is a
polynomial weight in `z`, once the signal level `e^(-s)` is at most `R`. -/
theorem one_add_norm_exp_neg_smul_add_sqrt_smul_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {s R : ℝ} (hs : Real.exp (-s) ≤ R) (x z : E) :
    1 + ‖Real.exp (-s) • x + √(1 - Real.exp (-2 * s)) • z‖ ≤ (2 + R * ‖x‖) * (1 + ‖z‖) := by
  refine (one_add_norm_smul_add_smul_le (A := R) (B := 1) ?_ ?_ le_rfl z).trans_eq (by ring)
  · rwa [Real.norm_of_nonneg (Real.exp_pos _).le]
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 (by linarith [Real.exp_pos (-2 * s)])

/-- The Ornstein–Uhlenbeck kernel at `x` is the standard Gaussian law pushed forward by
`z ↦ e^(-t) • x + √(1 - e^(-2t)) • z`. -/
theorem ouKernel_apply_eq_map (t : ℝ) (x : EuclideanSpace ℝ ι) :
    ouKernel t x = (stdGaussian (EuclideanSpace ℝ ι)).map
      (fun z ↦ Real.exp (-t) • x + √(1 - Real.exp (-2 * t)) • z) := by
  rw [ouKernel_eq_noiseKernel, noiseKernel_apply_eq_map, Real.sqrt_exp_neg_two_mul]

/-- The Ornstein–Uhlenbeck kernel at `x` is the Gaussian law with mean `e^(-t) • x` and covariance
`(1 - e^(-2t)) • 1`. For `t < 0` both sides are the point mass at `e^(-t) • x`. -/
theorem ouKernel_apply [DecidableEq ι] (t : ℝ) (x : EuclideanSpace ℝ ι) :
    ouKernel t x =
      multivariateGaussian (Real.exp (-t) • x) ((1 - Real.exp (-2 * t)) • 1) := by
  rw [ouKernel_eq_noiseKernel, noiseKernel_apply, Real.sqrt_exp_neg_two_mul]

/-- For `t ≤ 0` there is no noise, and the Ornstein–Uhlenbeck kernel at `x` is the point mass at
`e^(-t) • x`. -/
theorem ouKernel_apply_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : EuclideanSpace ℝ ι) :
    ouKernel t x = Measure.dirac (Real.exp (-t) • x) := by
  have hσ : √(1 - Real.exp (-2 * t)) = 0 :=
    Real.sqrt_eq_zero'.2 (sub_nonpos.2 (Real.one_le_exp (by linarith)))
  rw [ouKernel_apply_eq_map, hσ]
  simp [Measure.map_const]

/-- Under the Ornstein–Uhlenbeck kernel started at `x`, the linear functional `⟪v, ·⟫` is a real
Gaussian variable with mean `e^(-t) ⟪v, x⟫` and variance `(1 - e^(-2t)) ‖v‖²`, truncated to `0` for
`t ≤ 0`, where there is no noise. -/
theorem hasLaw_inner_ouKernel (t : ℝ) (v x : EuclideanSpace ℝ ι) :
    HasLaw (fun y ↦ ⟪v, y⟫) (gaussianReal (Real.exp (-t) * ⟪v, x⟫)
      ((1 - Real.exp (-2 * t)) * ‖v‖ ^ 2).toNNReal) (ouKernel t x) := by
  classical
  rcases le_total 0 t with ht | ht
  · have hS : ((1 - Real.exp (-2 * t)) • (1 : Matrix ι ι ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))
    refine ⟨by fun_prop, ?_⟩
    rw [ouKernel_apply, map_inner_multivariateGaussian _ _ hS]
    simp [inner_smul_right]
  · refine ⟨by fun_prop, ?_⟩
    rw [ouKernel_apply_of_nonpos ht, Measure.map_dirac' (by fun_prop),
      Real.toNNReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (Real.one_le_exp (by linarith))) (sq_nonneg _)),
      gaussianReal_zero_var, inner_smul_right]

/-- Under the Ornstein–Uhlenbeck kernel started at `x`, the `i`-th coordinate is a real Gaussian
variable with mean `e^(-t) x i` and variance `1 - e^(-2t)`, truncated to `0` for `t ≤ 0`, where
there is no noise. -/
theorem hasLaw_eval_ouKernel (t : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    HasLaw (fun y : EuclideanSpace ℝ ι ↦ y i)
      (gaussianReal (Real.exp (-t) * x i) (1 - Real.exp (-2 * t)).toNNReal) (ouKernel t x) := by
  classical
  simpa [EuclideanSpace.inner_single_left] using
    hasLaw_inner_ouKernel t (EuclideanSpace.single i 1) x

/-- Every Ornstein–Uhlenbeck law `ouKernel t x` is Gaussian; for `t ≤ 0` it is a point mass. -/
instance (t : ℝ) (x : EuclideanSpace ℝ ι) : IsGaussian (ouKernel t x) := by
  rw [ouKernel_eq_noiseKernel]
  infer_instance

/-- At time `0` the Ornstein–Uhlenbeck kernel is the identity kernel. -/
@[simp]
theorem ouKernel_zero : ouKernel (ι := ι) 0 = Kernel.id := by
  ext1 x
  simp [ouKernel_apply_of_nonpos le_rfl, Kernel.id_apply]

/-- The Ornstein–Uhlenbeck kernels form a semigroup: running the process for time `t` and then
for time `s` is running it for time `s + t`. -/
theorem ouKernel_comp {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ouKernel (ι := ι) s ∘ₖ ouKernel t = ouKernel (s + t) := by
  rw [ouKernel_eq_noiseKernel, ouKernel_eq_noiseKernel, ouKernel_eq_noiseKernel,
    noiseKernel_comp (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by linarith)), ← Real.exp_add]
  congr 2
  ring

/-- For `t ≥ 0` the standard Gaussian law is invariant under the Ornstein–Uhlenbeck kernel. -/
theorem invariant_ouKernel {t : ℝ} (ht : 0 ≤ t) :
    (ouKernel (ι := ι) t).Invariant (stdGaussian (EuclideanSpace ℝ ι)) :=
  stdGaussian_bind_noiseKernel (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))

/-- The Ornstein–Uhlenbeck kernels keep isotropic Gaussian laws Gaussian: the mean is multiplied by
`e^(-t)`, and the variance `v` moves to `e^(-2t) v + (1 - e^(-2t))`. -/
theorem multivariateGaussian_smul_one_bind_ouKernel [DecidableEq ι] {t : ℝ} (ht : 0 ≤ t)
    (m : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 ≤ v) :
    (multivariateGaussian m (v • 1)).bind (ouKernel t) =
      multivariateGaussian (Real.exp (-t) • m)
        ((Real.exp (-2 * t) * v + (1 - Real.exp (-2 * t))) • 1) := by
  have h1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  have h := congrArg (fun κ ↦ κ m) (gaussianKernel_comp (ι := ι) (c := 1) (v := v)
    (c' := √(Real.exp (-2 * t))) hv (sub_nonneg.2 h1))
  simp only [Kernel.comp_apply, gaussianKernel_apply, one_smul, mul_one,
    Real.sqrt_exp_neg_two_mul, he] at h
  rw [ouKernel_eq_noiseKernel, noiseKernel_eq_gaussianKernel, Real.sqrt_exp_neg_two_mul]
  exact h

/-- Integrals against the Ornstein–Uhlenbeck kernel in Mehler's form: as Bochner integrals, the
integral of `g` against `ouKernel t x` equals that of `z ↦ g (e^(-t) • x + √(1 - e^(-2t)) • z)`
against the standard Gaussian law, for every `g`. When `F` is complete and `g` is integrable, both
sides are the expectation of `g (e^(-t) • x + √(1 - e^(-2t)) • z)` for `z` standard Gaussian;
for `g = f` real-valued the left side is `ouSemigroup t f x` (`ouSemigroup_def`). -/
theorem integral_ouKernel_eq_integral_stdGaussian {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (t : ℝ) (g : EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) :
    ∫ y, g y ∂ouKernel t x = ∫ z, g (Real.exp (-t) • x + √(1 - Real.exp (-2 * t)) • z)
      ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rw [ouKernel_eq_noiseKernel, integral_noiseKernel_eq_integral_stdGaussian,
    Real.sqrt_exp_neg_two_mul]

/-- **Continuity in time of the Ornstein–Uhlenbeck semigroup.** If `g` is continuous and
`‖g y‖ ≤ D (1 + ‖y‖) ^ k` for every `y`, then `t ↦ P_t g x` is continuous on `ℝ`. -/
theorem continuous_ouSemigroup_apply {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) {D : ℝ}
    {k : ℕ} (hgD : ∀ y, ‖g y‖ ≤ D * (1 + ‖y‖) ^ k) (x : EuclideanSpace ℝ ι) :
    Continuous fun t ↦ ouSemigroup t g x := by
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (hgD 0)
  simp_rw [ouSemigroup_def, integral_ouKernel_eq_integral_stdGaussian]
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  -- Near `t₀` the signal level `e^(-t)` stays below `R = e^(1 - t₀)` and the noise level `σ_t`
  -- below `1`, so the integrand is dominated by a polynomial weight in `z`.
  set R := Real.exp (1 - t₀)
  refine continuousAt_of_dominated
    (bound := fun z ↦ D * (2 + R * ‖x‖) ^ k * (1 + ‖z‖) ^ k)
    (.of_forall fun t ↦ (hg.comp (by fun_prop)).aestronglyMeasurable) ?_
    ((IsGaussian.integrable_one_add_norm_pow k).const_mul _)
    (.of_forall fun z ↦ (hg.comp (by fun_prop)).continuousAt)
  filter_upwards [Ioi_mem_nhds (sub_one_lt t₀)] with t ht
  refine .of_forall fun z ↦ (hgD _).trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr
  exact one_add_norm_exp_neg_smul_add_sqrt_smul_le
    (Real.exp_le_exp.2 (by linarith [Set.mem_Ioi.1 ht])) x z

/-- **Continuity in space of the Ornstein–Uhlenbeck semigroup.** It maps bounded continuous
functions to continuous functions. -/
theorem continuous_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (t : ℝ) : Continuous (ouSemigroup t f) := by
  rw [funext (ouSemigroup_def t f)]
  simp only [integral_ouKernel_eq_integral_stdGaussian]
  exact continuous_of_dominated (bound := fun _ ↦ C)
    (fun x ↦ (hf.comp (by fun_prop)).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun z ↦ hC _) (integrable_const _)
    (ae_of_all _ fun z ↦ hf.comp (by fun_prop))

/-- For `t ≤ 0` the Ornstein–Uhlenbeck semigroup is the rescaling `f ↦ f (e^(-t) • ·)`. -/
theorem ouSemigroup_of_nonpos {t : ℝ} (ht : t ≤ 0) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ouSemigroup t f x = f (Real.exp (-t) • x) := by
  rw [ouSemigroup_def, ouKernel_apply_of_nonpos ht, integral_dirac]

/-- At time `0` the Ornstein–Uhlenbeck semigroup is the identity. -/
@[simp]
theorem ouSemigroup_zero (f : EuclideanSpace ℝ ι → ℝ) : ouSemigroup 0 f = f := by
  ext x
  simp [ouSemigroup_of_nonpos le_rfl]

/-- The semigroup law on functions: `P_t (P_s f) = P_(s + t) f` at every point where `f` is
integrable against `ouKernel (s + t) x`. -/
theorem ouSemigroup_ouSemigroup {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : Integrable f (ouKernel (s + t) x)) :
    ouSemigroup t (ouSemigroup s f) x = ouSemigroup (s + t) f x := by
  rw [← ouKernel_comp hs ht] at hf
  simp only [ouSemigroup_def, ← ouKernel_comp hs ht, Kernel.integral_comp hf]

/-- The Ornstein–Uhlenbeck semigroup fixes constants. -/
@[simp]
theorem ouSemigroup_const (t c : ℝ) :
    ouSemigroup t (fun _ : EuclideanSpace ℝ ι ↦ c) = fun _ ↦ c := by
  ext x
  simp [ouSemigroup_def]

/-- The Ornstein–Uhlenbeck semigroup commutes with scalar multiplication. -/
@[simp]
theorem ouSemigroup_smul (t c : ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    ouSemigroup t (c • f) = c • ouSemigroup t f := by
  ext x
  simp [ouSemigroup_def, integral_const_mul]

/-- The Ornstein–Uhlenbeck semigroup commutes with negation. -/
@[simp]
theorem ouSemigroup_neg (t : ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    ouSemigroup t (-f) = -ouSemigroup t f := by
  ext x
  simp [ouSemigroup_def, integral_neg]

/-- The Ornstein–Uhlenbeck semigroup is additive on functions integrable against the kernel. -/
theorem ouSemigroup_add {t : ℝ} {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : Integrable f (ouKernel t x)) (hg : Integrable g (ouKernel t x)) :
    ouSemigroup t (f + g) x = ouSemigroup t f x + ouSemigroup t g x :=
  integral_add hf hg

/-- The Ornstein–Uhlenbeck semigroup commutes with subtraction of functions integrable against
the kernel. -/
theorem ouSemigroup_sub {t : ℝ} {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : Integrable f (ouKernel t x)) (hg : Integrable g (ouKernel t x)) :
    ouSemigroup t (f - g) x = ouSemigroup t f x - ouSemigroup t g x :=
  integral_sub hf hg

/-- The Ornstein–Uhlenbeck semigroup maps nonnegative functions to nonnegative functions. -/
theorem ouSemigroup_nonneg (t : ℝ) {f : EuclideanSpace ℝ ι → ℝ} (hf : 0 ≤ f) :
    0 ≤ ouSemigroup t f :=
  fun _ ↦ integral_nonneg hf

/-- The Ornstein–Uhlenbeck semigroup preserves the order of functions integrable against the
kernel. -/
theorem ouSemigroup_mono {t : ℝ} {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : Integrable f (ouKernel t x)) (hg : Integrable g (ouKernel t x)) (hfg : f ≤ g) :
    ouSemigroup t f x ≤ ouSemigroup t g x :=
  integral_mono hf hg hfg

/-- The Ornstein–Uhlenbeck semigroup maps strongly measurable functions to strongly measurable
functions. -/
@[fun_prop]
theorem _root_.MeasureTheory.StronglyMeasurable.ouSemigroup {f : EuclideanSpace ℝ ι → ℝ}
    (hf : StronglyMeasurable f) (t : ℝ) : StronglyMeasurable (ouSemigroup t f) := by
  rw [funext (ouSemigroup_def t f)]
  exact hf.integral_kernel

/-- If `f` takes its values in an interval `[a, b]`, so does its image under the Ornstein–Uhlenbeck
semigroup. -/
theorem ouSemigroup_mem_Icc {t a b : ℝ} {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : AEMeasurable f (ouKernel t x)) (hab : ∀ y, f y ∈ Set.Icc a b) :
    ouSemigroup t f x ∈ Set.Icc a b := by
  rw [ouSemigroup_def]
  exact (convex_Icc a b).integral_mem isClosed_Icc (ae_of_all _ hab)
    (.of_mem_Icc a b hf (ae_of_all _ hab))

/-- The Ornstein–Uhlenbeck semigroup preserves the bounds of a bounded function. -/
theorem abs_ouSemigroup_le {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) (t : ℝ)
    (x : EuclideanSpace ℝ ι) : |ouSemigroup t f x| ≤ C := by
  rw [ouSemigroup_def]
  simpa using norm_integral_le_of_norm_le_const (μ := ouKernel t x)
    (ae_of_all _ fun y ↦ (Real.norm_eq_abs (f y)).trans_le (hC y))

/-- For `t ≥ 0` the Ornstein–Uhlenbeck semigroup preserves the mean under the standard Gaussian
law. -/
theorem integral_ouSemigroup {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Integrable f (stdGaussian (EuclideanSpace ℝ ι))) :
    ∫ x, ouSemigroup t f x ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι) :=
  (invariant_ouKernel ht).integral_integral hf

/-- For `t ≥ 0` the Ornstein–Uhlenbeck semigroup is a contraction of `L^p` of the standard
Gaussian law, for every `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_ouSemigroup_le_eLpNorm {t : ℝ} (ht : 0 ≤ t) (f : EuclideanSpace ℝ ι → ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (ouSemigroup t f) p (stdGaussian (EuclideanSpace ℝ ι)) ≤
      eLpNorm f p (stdGaussian (EuclideanSpace ℝ ι)) :=
  (invariant_ouKernel ht).eLpNorm_integral_le_eLpNorm hp

/-- For `t ≥ 0` the Ornstein–Uhlenbeck semigroup maps `L^p` of the standard Gaussian law to
itself, for every `1 ≤ p ≤ ∞`. -/
theorem memLp_ouSemigroup {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ ι → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hf : MemLp f p (stdGaussian (EuclideanSpace ℝ ι))) :
    MemLp (ouSemigroup t f) p (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  exact (memLp_iff_eLpNorm_of_ne_zero hp0).2 ((eLpNorm_ouSemigroup_le_eLpNorm ht f hp).trans_lt
    ((memLp_iff_eLpNorm_of_ne_zero hp0).1 hf))

/-- Linear functions are eigenfunctions of the Ornstein–Uhlenbeck semigroup with eigenvalue
`e^(-t)`, at every real time `t`. -/
theorem ouSemigroup_inner (t : ℝ) (v x : EuclideanSpace ℝ ι) :
    ouSemigroup t (fun y ↦ ⟪v, y⟫) x = Real.exp (-t) * ⟪v, x⟫ := by
  have hint := (memLp_inner_stdGaussian v 1 ENNReal.one_ne_top).integrable le_rfl
  simp_rw [ouSemigroup_def, integral_ouKernel_eq_integral_stdGaussian, inner_add_right,
    inner_smul_right]
  rw [integral_add (integrable_const _) (hint.const_mul _), integral_const_mul (r := √_),
    integral_inner_stdGaussian]
  simp

/-- The square of a linear function under the Ornstein–Uhlenbeck semigroup: for `t ≥ 0`,
`P_t ⟪v, ·⟫² = e^(-2t) ⟪v, ·⟫² + (1 - e^(-2t)) ‖v‖²`, so its mean under the standard Gaussian
law stays `‖v‖²`. -/
theorem ouSemigroup_inner_sq {t : ℝ} (ht : 0 ≤ t) (v x : EuclideanSpace ℝ ι) :
    ouSemigroup t (fun y ↦ ⟪v, y⟫ ^ 2) x =
      Real.exp (-2 * t) * ⟪v, x⟫ ^ 2 + (1 - Real.exp (-2 * t)) * ‖v‖ ^ 2 := by
  have hint := (memLp_inner_stdGaussian v 1 ENNReal.one_ne_top).integrable le_rfl
  have hint₂ := (memLp_inner_stdGaussian v 2 ENNReal.ofNat_ne_top).integrable_sq
  have hσ : √(1 - Real.exp (-2 * t)) ^ 2 = 1 - Real.exp (-2 * t) :=
    Real.sq_sqrt (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))
  set σ := √(1 - Real.exp (-2 * t))
  have hexp : (fun z ↦ ⟪v, Real.exp (-t) • x + σ • z⟫ ^ 2) = fun z ↦
      (Real.exp (-t) * ⟪v, x⟫) ^ 2 + 2 * Real.exp (-t) * ⟪v, x⟫ * σ * ⟪v, z⟫ +
        σ ^ 2 * ⟪v, z⟫ ^ 2 := by
    ext z
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    ring
  have hlin : Integrable (fun z ↦ (Real.exp (-t) * ⟪v, x⟫) ^ 2 +
      2 * Real.exp (-t) * ⟪v, x⟫ * σ * ⟪v, z⟫) (stdGaussian (EuclideanSpace ℝ ι)) :=
    (integrable_const _).add (hint.const_mul _)
  rw [ouSemigroup_def, integral_ouKernel_eq_integral_stdGaussian, hexp,
    integral_add hlin (hint₂.const_mul _), integral_add (integrable_const _) (hint.const_mul _),
    integral_const_mul, integral_const_mul, integral_inner_stdGaussian,
    integral_sq_inner_stdGaussian, hσ]
  simp [mul_pow, Real.exp_neg_sq]

/-- The Ornstein–Uhlenbeck semigroup maps the exponential `exp (c ⟪v, ·⟫)` of a linear function to
`exp (c e^(-t) ⟪v, ·⟫ + max (1 - e^(-2t)) 0 · c² ‖v‖² / 2)`, at every real time `t`. The noise
coefficient `max (1 - e^(-2t)) 0` is `1 - e^(-2t)` for `t ≥ 0` and `0` for `t ≤ 0`. -/
theorem ouSemigroup_exp_mul_inner (t c : ℝ) (v x : EuclideanSpace ℝ ι) :
    ouSemigroup t (fun y ↦ Real.exp (c * ⟪v, y⟫)) x =
      Real.exp (c * Real.exp (-t) * ⟪v, x⟫ +
        max (1 - Real.exp (-2 * t)) 0 * c ^ 2 * ‖v‖ ^ 2 / 2) := by
  rw [ouSemigroup_def, integral_ouKernel_eq_integral_stdGaussian]
  set σ := √(1 - Real.exp (-2 * t)) with hσ
  have hsplit (z : EuclideanSpace ℝ ι) :
      Real.exp (c * ⟪v, Real.exp (-t) • x + σ • z⟫) =
        Real.exp (c * Real.exp (-t) * ⟪v, x⟫) * Real.exp (c * σ * ⟪v, z⟫) := by
    rw [← Real.exp_add, inner_add_right, inner_smul_right, inner_smul_right]
    ring_nf
  simp_rw [hsplit]
  rw [integral_const_mul, integral_exp_mul_inner_stdGaussian, ← Real.exp_add, mul_pow, hσ,
    Real.sq_sqrt']
  ring_nf

/-- The `L^p(γ)` norm of the image of `exp (c ⟪v, ·⟫)` under the Ornstein–Uhlenbeck semigroup,
for `0 < p < ∞` and every real time `t`:
`‖P_t exp (c ⟪v, ·⟫)‖_p = exp ((max (1 - e^(-2t)) 0 + p e^(-2t)) c² ‖v‖² / 2)`. -/
theorem eLpNorm_ouSemigroup_exp_mul_inner (t c : ℝ) (v : EuclideanSpace ℝ ι) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    eLpNorm (ouSemigroup t fun y ↦ Real.exp (c * ⟪v, y⟫)) p
        (stdGaussian (EuclideanSpace ℝ ι)) =
      .ofReal (Real.exp ((max (1 - Real.exp (-2 * t)) 0 + p.toReal * Real.exp (-2 * t)) *
        c ^ 2 * ‖v‖ ^ 2 / 2)) := by
  have hfun : ouSemigroup t (fun y ↦ Real.exp (c * ⟪v, y⟫)) =
      Real.exp (max (1 - Real.exp (-2 * t)) 0 * c ^ 2 * ‖v‖ ^ 2 / 2) •
        fun y ↦ Real.exp (c * Real.exp (-t) * ⟪v, y⟫) := by
    ext y
    rw [ouSemigroup_exp_mul_inner, Pi.smul_apply, smul_eq_mul, ← Real.exp_add, add_comm]
  rw [hfun, eLpNorm_const_smul, eLpNorm_exp_mul_inner_stdGaussian _ _ hp0 hp,
    Real.eNorm_eq_ofReal (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, mul_pow, Real.exp_neg_sq]
  ring_nf

end TauCeti.Probability
