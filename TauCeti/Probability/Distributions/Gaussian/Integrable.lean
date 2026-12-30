/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.Taylor.Integrable

/-!
# Integrability of functions of polynomial growth against Gaussian measures

A Gaussian measure on a separable Banach space has finite moments of every order, by Fernique's
theorem (Mathlib's `ProbabilityTheory.IsGaussian.memLp_id`). In particular every almost everywhere
strongly measurable function bounded by `a + b ‖x‖ + c ‖x‖²` is integrable
(`ProbabilityTheory.IsGaussian.integrable_of_norm_le_quadratic`). This covers the test functions
with bounded second derivative of Gaussian integration by parts and interpolation, and their first
and second derivatives. The products `L x • x` with a continuous linear functional `L`, whose
integrals are the covariance vectors of the measure, are integrable as well
(`ProbabilityTheory.IsGaussian.integrable_dual_smul_id`).

More generally, `ProbabilityTheory.HasGaussianLaw.memLp_comp_of_norm_le` shows that a function
of polynomial growth of a Gaussian random variable has moments of every finite order; in particular
a function of polynomial growth is integrable for a Gaussian measure
(`ProbabilityTheory.IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow`), for instance the
polynomial weights `(1 + ‖x‖) ^ n` (`ProbabilityTheory.IsGaussian.integrable_one_add_norm_pow`),
the compositions `G ∘ p` of a function `G` of polynomial growth with a continuous seminorm `p`,
which again have every finite moment if they are almost everywhere strongly measurable
(`ProbabilityTheory.IsGaussian.memLp_comp_seminorm_of_norm_le`,
`ProbabilityTheory.IsGaussian.integrable_comp_seminorm_of_norm_le`), for instance the powers of `p`
(`ProbabilityTheory.IsGaussian.integrable_seminorm_pow`),
the mixed moments `u ^ i * v ^ j` of two such functions
(`ProbabilityTheory.IsGaussian.integrable_pow_mul_pow_of_norm_le`), the values `L x (g x)` of a
family of continuous linear maps on a direction field
(`ProbabilityTheory.IsGaussian.integrable_clm_apply_of_norm_le`), and, in finite dimension, a
second derivative of polynomial growth
(`ProbabilityTheory.IsGaussian.integrable_iteratedFDeriv_two_of_norm_le`). A function of temperate
growth has moments of every finite order for a Gaussian measure
(`Function.HasTemperateGrowth.memLp_of_isGaussian`).

On `ℝ`, a function whose derivatives `h, h′, …, h^(k)` are differentiable and whose `(k + 1)`-st
derivative is bounded differs from its Taylor polynomial of order `k` at `0` by at most a constant
times `|x|^(k+1)`, by the Lagrange form of the remainder. The finite moment of order `k + 1`
therefore makes the function integrable for every Gaussian measure on `ℝ`
(`ProbabilityTheory.IsGaussian.integrable_of_iteratedDeriv_mem_Icc`). These are
the smooth test functions of Stein's method for higher derivatives.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory.IsGaussian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
  {μ : Measure E} [IsGaussian μ]

/-- A function of at most quadratic growth is integrable for a Gaussian measure. -/
theorem integrable_of_norm_le_quadratic {g : E → F} (hg : AEStronglyMeasurable g μ) (a b c : ℝ)
    (h : ∀ x, ‖g x‖ ≤ a + b * ‖x‖ + c * ‖x‖ ^ 2) : Integrable g μ := by
  have h₁ : Integrable (fun x : E ↦ ‖x‖) μ := IsGaussian.integrable_id.norm
  have h₂ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
    simpa using (IsGaussian.memLp_two_id (μ := μ)).integrable_norm_pow (p := 2) (by norm_num)
  exact Integrable.mono' (((integrable_const a).add (h₁.const_mul b)).add (h₂.const_mul c))
    hg (ae_of_all _ h)

/-- The product of a continuous linear functional with the identity is integrable for a Gaussian
measure. -/
theorem integrable_dual_smul_id (μ : Measure E) [IsGaussian μ] (L : StrongDual ℝ E) :
    Integrable (fun x ↦ L x • x) μ :=
  memLp_one_iff_integrable.1 ((memLp_dual μ L 2 (by simp)).smul (memLp_two_fun_id (μ := μ)))

/-- A Lipschitz function is integrable under a Gaussian measure. -/
theorem integrable_of_lipschitzWith {K : ℝ≥0} {g : E → F} (hg : LipschitzWith K g) :
    Integrable g μ := by
  have hbound : ∀ x, ‖g x‖ ≤ ‖g 0‖ + (K : ℝ) * ‖x‖ := by
    intro x
    calc
      ‖g x‖ ≤ ‖g x - g 0‖ + ‖g 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (K : ℝ) * ‖x - 0‖ + ‖g 0‖ := by gcongr; exact hg.norm_sub_le x 0
      _ = ‖g 0‖ + (K : ℝ) * ‖x‖ := by simp [add_comm]
  exact IsGaussian.integrable_of_norm_le_quadratic hg.continuous.aestronglyMeasurable _ _ 0
    (fun x => by simpa using hbound x)

end ProbabilityTheory.IsGaussian

namespace ProbabilityTheory.HasGaussianLaw

open scoped ENNReal

variable {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace E] [SecondCountableTopology E] [NormedAddCommGroup F] {X : Ω → E}

/-- A function of polynomial growth of a Gaussian random variable lies in `Lᵖ` for every
finite `p`, provided the composition is almost everywhere strongly measurable. -/
theorem memLp_comp_of_norm_le (hX : HasGaussianLaw X P) {g : E → F}
    (hg : AEStronglyMeasurable (g ∘ X) P) {C : ℝ} {m : ℕ}
    (hgC : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ m) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (g ∘ X) p P := by
  have := hX.isProbabilityMeasure
  -- The polynomial weight has every finite moment by Fernique's theorem.
  have hpow : MemLp (fun ω ↦ (1 + ‖X ω‖) ^ m) p P := by
    rcases eq_or_ne m 0 with rfl | hm
    · simpa using memLp_const (1 : ℝ)
    have h1 : MemLp (fun ω ↦ 1 + ‖X ω‖) (p * m) P :=
      (memLp_const 1).add (hX.memLp (ENNReal.mul_ne_top hp (by simp))).norm
    have h2 := h1.norm_rpow_div (q := m) (Or.inr (by simpa using hm)) (by simp)
    rw [ENNReal.mul_div_cancel_right (by simpa using hm) (by simp)] at h2
    refine h2.congr_norm (((continuous_const.add continuous_norm).pow m).comp_aestronglyMeasurable
      hX.aemeasurable.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    have h0 : 0 ≤ 1 + ‖X ω‖ := by positivity
    simp [Real.norm_of_nonneg h0]
  exact hpow.of_le_mul hg (ae_of_all _ fun ω ↦ (hgC _).trans (by
    rw [Real.norm_of_nonneg (by positivity)]))

end ProbabilityTheory.HasGaussianLaw

namespace ProbabilityTheory.IsGaussian

section PolynomialGrowth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
  {μ : Measure E} [IsGaussian μ]

/-- A function of polynomial growth is integrable for a Gaussian measure. -/
theorem integrable_of_norm_le_mul_one_add_norm_pow {g : E → F} (hg : AEStronglyMeasurable g μ)
    {C : ℝ} {m : ℕ} (hgC : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ m) : Integrable g μ :=
  memLp_one_iff_integrable.1 (hasGaussianLaw_id.memLp_comp_of_norm_le hg hgC ENNReal.one_ne_top)

/-- The polynomial weight `(1 + ‖x‖) ^ n` is integrable for a Gaussian measure. -/
theorem integrable_one_add_norm_pow (n : ℕ) : Integrable (fun x : E ↦ (1 + ‖x‖) ^ n) μ :=
  integrable_of_norm_le_mul_one_add_norm_pow (C := 1) (m := n) (by fun_prop)
    (fun x ↦ by simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖x‖)])

open scoped ENNReal in
/-- If `G` has polynomial growth on `[0, ∞)` and `p` is a continuous seminorm, then `G ∘ p` has
moments of every finite order for a Gaussian measure, provided it is almost everywhere strongly
measurable. An instance is the seminorm itself. -/
theorem memLp_comp_seminorm_of_norm_le {p : Seminorm ℝ E} (hp : Continuous p) {G : ℝ → F}
    (hG : AEStronglyMeasurable (fun x ↦ G (p x)) μ) {C : ℝ} {m : ℕ}
    (hGC : ∀ t, 0 ≤ t → ‖G t‖ ≤ C * (1 + t) ^ m) {q : ℝ≥0∞} (hq : q ≠ ∞) :
    MemLp (fun x ↦ G (p x)) q μ := by
  obtain ⟨B, hB, hpB⟩ := Seminorm.bound_of_continuous_normedSpace p hp
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hGC 0 le_rfl)
  refine hasGaussianLaw_id.memLp_comp_of_norm_le (g := fun x ↦ G (p x)) hG
    (C := C * (1 + B) ^ m) (m := m) (fun x ↦ ?_) hq
  have h0 := apply_nonneg p x
  refine (hGC _ h0).trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr
  nlinarith [hpB x, norm_nonneg x]

/-- If `G` has polynomial growth on `[0, ∞)` and `p` is a continuous seminorm, then `G ∘ p` is
integrable for a Gaussian measure, provided it is almost everywhere strongly measurable. -/
theorem integrable_comp_seminorm_of_norm_le {p : Seminorm ℝ E} (hp : Continuous p) {G : ℝ → F}
    (hG : AEStronglyMeasurable (fun x ↦ G (p x)) μ) {C : ℝ} {m : ℕ}
    (hGC : ∀ t, 0 ≤ t → ‖G t‖ ≤ C * (1 + t) ^ m) : Integrable (fun x ↦ G (p x)) μ :=
  memLp_one_iff_integrable.1 (memLp_comp_seminorm_of_norm_le hp hG hGC ENNReal.one_ne_top)

/-- The powers of a continuous seminorm are integrable for a Gaussian measure. -/
theorem integrable_seminorm_pow {p : Seminorm ℝ E} (hp : Continuous p) (n : ℕ) :
    Integrable (fun x ↦ p x ^ n) μ :=
  integrable_comp_seminorm_of_norm_le hp (G := fun t ↦ t ^ n) (C := 1) (m := n) (by fun_prop)
    fun t ht ↦ by
      rw [one_mul, Real.norm_of_nonneg (pow_nonneg ht n)]
      exact pow_le_pow_left₀ ht (by linarith) n

/-- Products of powers `u ^ i * v ^ j` of two real functions of polynomial growth are integrable
for a Gaussian measure: these are the mixed moments of functions of polynomial growth. -/
theorem integrable_pow_mul_pow_of_norm_le {u v : E → ℝ} (hu : AEStronglyMeasurable u μ)
    (hv : AEStronglyMeasurable v μ) {A B : ℝ} {k l : ℕ} (huA : ∀ x, ‖u x‖ ≤ A * (1 + ‖x‖) ^ k)
    (hvB : ∀ x, ‖v x‖ ≤ B * (1 + ‖x‖) ^ l) (i j : ℕ) :
    Integrable (fun x ↦ u x ^ i * v x ^ j) μ := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (huA 0)
  refine integrable_of_norm_le_mul_one_add_norm_pow ((hu.pow i).mul (hv.pow j))
    (C := A ^ i * B ^ j) (m := k * i + l * j) fun x ↦ ?_
  rw [norm_mul, norm_pow, norm_pow]
  calc ‖u x‖ ^ i * ‖v x‖ ^ j ≤ (A * (1 + ‖x‖) ^ k) ^ i * (B * (1 + ‖x‖) ^ l) ^ j :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (huA x) i)
          (pow_le_pow_left₀ (norm_nonneg _) (hvB x) j) (by positivity) (by positivity)
    _ = A ^ i * B ^ j * (1 + ‖x‖) ^ (k * i + l * j) := by ring

/-- If a family `L` of continuous linear maps and a function `g` both grow at most polynomially,
then `x ↦ L x (g x)` is integrable for a Gaussian measure. For instance, `L` is the derivative of
a function and `g` a direction field. -/
theorem integrable_clm_apply_of_norm_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace ℝ F] {L : E → G →L[ℝ] F} {g : E → G} (hL : AEStronglyMeasurable L μ)
    (hg : AEStronglyMeasurable g μ) {C D : ℝ} {m k : ℕ} (hLC : ∀ x, ‖L x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hgD : ∀ x, ‖g x‖ ≤ D * (1 + ‖x‖) ^ k) : Integrable (fun x ↦ L x (g x)) μ :=
  integrable_of_norm_le_mul_one_add_norm_pow (C := C * D) (m := m + k)
    ((ContinuousLinearMap.id ℝ (G →L[ℝ] F)).aestronglyMeasurable_comp₂ hL hg) fun x ↦
      ((L x).le_opNorm _).trans
        ((mul_le_mul (hLC x) (hgD x) (norm_nonneg _) ((norm_nonneg _).trans (hLC x))).trans_eq
          (by ring))

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- If the second derivative of `f` grows at most polynomially, `‖D²f(x)‖ ≤ C (1 + ‖x‖) ^ m`, then
`D²f = iteratedFDeriv ℝ 2 f` is integrable for a Gaussian measure on a finite-dimensional space.
No differentiability is assumed: `D²f` is always measurable. -/
theorem integrable_iteratedFDeriv_two_of_norm_le [FiniteDimensional ℝ E] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : E → F} {C : ℝ} {m : ℕ}
    (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C * (1 + ‖x‖) ^ m) :
    Integrable (iteratedFDeriv ℝ 2 f) μ := by
  have h : iteratedFDeriv ℝ 2 f =
      (TauCeti.continuousMultilinearCurryFin2 ℝ E F).symm ∘ fderiv ℝ (fderiv ℝ f) := by
    ext1 x
    simp [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two]
  refine integrable_of_norm_le_mul_one_add_norm_pow ?_ hf₂
  rw [h]
  exact (TauCeti.continuousMultilinearCurryFin2 ℝ E F).symm.continuous.comp_aestronglyMeasurable
    (measurable_fderiv ℝ (fderiv ℝ f)).aestronglyMeasurable

/-- A function bounded by a product of polynomial weights is integrable against the product
of two Gaussian measures. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.integrable_prod_of_isGaussian_of_norm_le
    {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D] [CompleteSpace D]
    [SecondCountableTopology D] {ν : Measure D} [IsGaussian ν] {f : E × D → F}
    (hf : AEStronglyMeasurable f (μ.prod ν)) {M : ℝ} {m n : ℕ}
    (h : ∀ q, ‖f q‖ ≤ M * ((1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) ^ n)) :
    Integrable f (μ.prod ν) :=
  (((integrable_one_add_norm_pow m).mul_prod (integrable_one_add_norm_pow n)).const_mul M).mono'
    hf (.of_forall h)

end PolynomialGrowth

/-- A function on `ℝ` whose derivatives `h, h′, …, h^(k)` are differentiable and whose
`(k + 1)`-st derivative takes values in `[a, b]` is integrable for every Gaussian measure on `ℝ`:
by the Lagrange form of the remainder it differs from its Taylor polynomial of order `k` at `0` by
at most `max (-a) b |x|^(k+1) / (k+1)!`. -/
theorem integrable_of_iteratedDeriv_mem_Icc {μ : Measure ℝ} [IsGaussian μ] {h : ℝ → ℝ} {k : ℕ}
    {a b : ℝ} (hd : ∀ j ≤ k, Differentiable ℝ (iteratedDeriv j h))
    (hab : ∀ x, iteratedDeriv (k + 1) h x ∈ Set.Icc a b) : Integrable h μ := by
  refine (IsGaussian.memLp_id μ (k + 1 : ℕ) (by simp)).integrable_comp_of_abs_iteratedDeriv_le
    hd (M := max (-a) b) ?_
  intro x
  exact abs_le.mpr ⟨(neg_le.mpr (le_max_left _ _)).trans (hab x).1,
    (hab x).2.trans (le_max_right _ _)⟩

end ProbabilityTheory.IsGaussian

namespace Function.HasTemperateGrowth

open ProbabilityTheory
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F}

/-- A function of temperate growth has finite moments of every order under a Gaussian measure. -/
theorem memLp_of_isGaussian (hf : f.HasTemperateGrowth) (μ : Measure E) [IsGaussian μ] {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp f p μ := by
  obtain ⟨k, C, hC⟩ := hf.2 0
  exact IsGaussian.hasGaussianLaw_id.memLp_comp_of_norm_le
    hf.1.continuous.aestronglyMeasurable (by simpa using hC) hp

/-- A function of temperate growth is integrable under a Gaussian measure. -/
theorem integrable_of_isGaussian (hf : f.HasTemperateGrowth) (μ : Measure E) [IsGaussian μ] :
    Integrable f μ :=
  memLp_one_iff_integrable.1 (hf.memLp_of_isGaussian μ ENNReal.one_ne_top)

end Function.HasTemperateGrowth
