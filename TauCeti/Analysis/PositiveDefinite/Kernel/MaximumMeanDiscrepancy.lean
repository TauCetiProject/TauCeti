/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
import TauCeti.Analysis.InnerProductSpace.UnitVector
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# The maximum mean discrepancy

Let `k : X → X → ℝ` be a positive-definite kernel with canonical feature map
`Φ = hk.kolmogorovFeature` into its Kolmogorov space `H` and kernel mean embedding
`m μ = ∫ Φ dμ`. The *maximum mean discrepancy* of two measures is the distance of their mean
embeddings, `MMD(μ, ν) = ‖m μ - m ν‖`. It is a pseudometric on measures, and it vanishes exactly
when the two mean embeddings agree. It need not separate probability measures: for the constant
kernel `1` all their mean embeddings coincide.

When `Φ` is integrable for `μ` and `ν`, every `f ∈ H` integrates against `μ` through the
embedding, `⟪f, m μ⟫ = ∫ ⟪f, Φ x⟫ dμ`
(`Matrix.PosSemidef.inner_kernelMeanEmbedding_eq_integral_inner`), so the MMD is the integral
probability metric of the unit ball of `H`:

`MMD(μ, ν) = ⨆ ‖f‖ ≤ 1, (∫ ⟪f, Φ x⟫ dμ - ∫ ⟪f, Φ x⟫ dν)`.

The *witness function* `m μ - m ν` is the function `x ↦ ∫ k x y dμ - ∫ k x y dν`, in the sense
that `⟪Φ x, m μ - m ν⟫ = ∫ k x y dμ - ∫ k x y dν`
(`Matrix.PosSemidef.inner_kolmogorovFeature_kernelMeanEmbedding_sub`), and the supremum is
attained at the normalized witness `MMD(μ, ν)⁻¹ • (m μ - m ν)`. Since `MMD(μ, ν) ^ 2` unfolds to
`‖m μ - m ν‖ ^ 2`, its double integral form `∫∫ k dμ dμ - 2 ∫∫ k dμ dν + ∫∫ k dν dν` is
`Matrix.PosSemidef.norm_kernelMeanEmbedding_sub_sq`.

Without integrability the Bochner integral defining `m μ` is the junk value `0`, so the statements
that relate the MMD to integrals carry `Integrable hk.kolmogorovFeature μ`; the metric properties
need no hypothesis.

## Main definitions

* `Matrix.PosSemidef.mmd`: the maximum mean discrepancy `‖m μ - m ν‖`.

## Main results

* `Matrix.PosSemidef.mmd_eq_dist`: `MMD(μ, ν) = dist (m μ) (m ν)`; hence `mmd_nonneg`,
  `mmd_self`, `mmd_comm`, `mmd_triangle` and `mmd_eq_zero_iff`.
* `Matrix.PosSemidef.mmd_dirac_dirac`: `MMD(δ x, δ y) = ‖Φ x - Φ y‖`; with the simp set of the
  Kolmogorov space, `simp` evaluates `MMD(δ x, δ y) ^ 2` to `k x x - 2 * k x y + k y y`.
* `Matrix.PosSemidef.abs_integral_inner_sub_integral_inner_le`: the unit-ball bound
  `|∫ ⟪f, Φ⟫ dμ - ∫ ⟪f, Φ⟫ dν| ≤ ‖f‖ * MMD(μ, ν)`.
* `Matrix.PosSemidef.mmd_eq_iSup_integral_inner_sub`: the MMD is the supremum over the unit ball.
* `Matrix.PosSemidef.integral_inner_normalize_sub_integral_inner_normalize_eq_mmd`: the
  normalized witness `NormedSpace.normalize (m μ - m ν)` attains the supremum.
* `Matrix.PosSemidef.mmd_eq_iSup`: the integral form of the mean embedding, the unit-ball
  supremum, the witness function and the normalized witness, bundled in one statement.
* `MeasureTheory.abs_integral_integral_sub_two_mul_add_sub_le`: if two kernels differ by at most `ε`
  almost everywhere, their double integral forms `∫∫ k dμ dμ - 2 ∫∫ k dν dμ + ∫∫ k dν dν` at two
  probability measures differ by at most `4 ε`. The kernels need only be measurable in the second
  variable, and their integrals over it in the first. This holds for kernels which are measurable
  for the product measure
  (`MeasureTheory.AEStronglyMeasurable.abs_integral_integral_sub_two_mul_add_sub_le`), and for
  bounded kernels which are continuous in each variable
  (`MeasureTheory.abs_integral_integral_sub_two_mul_add_sub_le_of_continuous`).

## References

* A. Berlinet and C. Thomas-Agnan, *Reproducing Kernel Hilbert Spaces in Probability and
  Statistics*, Kluwer, 2004, §4.6, p. 210.
* A. Gretton, K. M. Borgwardt, M. J. Rasch, B. Schölkopf and A. Smola, *A kernel two-sample test*,
  J. Mach. Learn. Res. 13 (2012), 723--773, Lemmas 4 and 6.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Matrix.PosSemidef

variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}

/-- The *maximum mean discrepancy* `‖m μ - m ν‖` of two measures, the distance of their kernel
mean embeddings. It is meaningful when the feature map is integrable for both measures (otherwise
the embedding of that measure is the junk value `0`). -/
def mmd (hk : Matrix.PosSemidef k) (μ ν : Measure X) : ℝ :=
  ‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖

/-- The defining formula of the MMD. -/
theorem mmd_def (hk : Matrix.PosSemidef k) (μ ν : Measure X) :
    hk.mmd μ ν = ‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖ :=
  (rfl)

/-! ### Metric properties -/

/-- The MMD is the distance of the mean embeddings in the Kolmogorov space. -/
theorem mmd_eq_dist (hk : Matrix.PosSemidef k) (μ ν : Measure X) :
    hk.mmd μ ν = dist (hk.kernelMeanEmbedding μ) (hk.kernelMeanEmbedding ν) := by
  rw [mmd_def, dist_eq_norm]

/-- The MMD is nonnegative. -/
@[simp]
theorem mmd_nonneg (hk : Matrix.PosSemidef k) (μ ν : Measure X) : 0 ≤ hk.mmd μ ν := by
  rw [mmd_def]
  exact norm_nonneg _

/-- The MMD of a measure with itself is `0`. -/
@[simp]
theorem mmd_self (hk : Matrix.PosSemidef k) (μ : Measure X) : hk.mmd μ μ = 0 := by
  simp [mmd]

/-- The MMD is symmetric. -/
theorem mmd_comm (hk : Matrix.PosSemidef k) (μ ν : Measure X) : hk.mmd μ ν = hk.mmd ν μ := by
  rw [mmd_def, mmd_def, norm_sub_rev]

/-- The triangle inequality for the MMD. -/
theorem mmd_triangle (hk : Matrix.PosSemidef k) (μ ν ρ : Measure X) :
    hk.mmd μ ρ ≤ hk.mmd μ ν + hk.mmd ν ρ := by
  simpa only [mmd_eq_dist] using dist_triangle _ _ _

/-- The MMD vanishes exactly when the two mean embeddings agree. -/
@[simp]
theorem mmd_eq_zero_iff (hk : Matrix.PosSemidef k) {μ ν : Measure X} :
    hk.mmd μ ν = 0 ↔ hk.kernelMeanEmbedding μ = hk.kernelMeanEmbedding ν := by
  rw [mmd, norm_sub_eq_zero_iff]

/-- The MMD from the zero measure is the norm of the mean embedding. -/
@[simp]
theorem mmd_zero_right (hk : Matrix.PosSemidef k) (μ : Measure X) :
    hk.mmd μ 0 = ‖hk.kernelMeanEmbedding μ‖ := by
  simp [mmd]

/-- The MMD from the zero measure is the norm of the mean embedding. -/
@[simp]
theorem mmd_zero_left (hk : Matrix.PosSemidef k) (ν : Measure X) :
    hk.mmd 0 ν = ‖hk.kernelMeanEmbedding ν‖ := by
  simp [mmd]

/-- Scaling both measures by `c` scales the MMD by `c.toReal`. -/
@[simp]
theorem mmd_smul_measure (hk : Matrix.PosSemidef k) (c : ENNReal) (μ ν : Measure X) :
    hk.mmd (c • μ) (c • ν) = c.toReal * hk.mmd μ ν := by
  simp [mmd, ← smul_sub, norm_smul]

/-! ### Closed forms -/

/-- The MMD of two Dirac masses is the distance of the feature vectors of their points. -/
@[simp]
theorem mmd_dirac_dirac [MeasurableSingletonClass X] (hk : Matrix.PosSemidef k) (x y : X) :
    hk.mmd (Measure.dirac x) (Measure.dirac y) =
      ‖hk.kolmogorovFeature x - hk.kolmogorovFeature y‖ := by
  simp [mmd]

/-! ### The unit-ball supremum and the witness function -/

/-- **The unit-ball bound.** The integrals of `x ↦ ⟪f, Φ x⟫` against `μ` and `ν` differ by at
most `‖f‖ * MMD(μ, ν)`. -/
theorem abs_integral_inner_sub_integral_inner_le (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν)
    (f : hk.KolmogorovSpace) :
    |∫ x, ⟪f, hk.kolmogorovFeature x⟫_ℝ ∂μ - ∫ x, ⟪f, hk.kolmogorovFeature x⟫_ℝ ∂ν| ≤
      ‖f‖ * hk.mmd μ ν := by
  rw [hk.integral_inner_sub_integral_inner hμ hν, mmd_def]
  exact abs_real_inner_le_norm _ _

/-- **The MMD is an integral probability metric**: it is the supremum, over the closed unit ball
of the Kolmogorov space, of the differences `∫ ⟪f, Φ x⟫ dμ - ∫ ⟪f, Φ x⟫ dν`. -/
theorem mmd_eq_iSup_integral_inner_sub (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν) :
    hk.mmd μ ν = ⨆ f : {f : hk.KolmogorovSpace // ‖f‖ ≤ 1},
      (∫ x, ⟪f.val, hk.kolmogorovFeature x⟫_ℝ ∂μ - ∫ x, ⟪f.val, hk.kolmogorovFeature x⟫_ℝ ∂ν) := by
  simp only [hk.integral_inner_sub_integral_inner hμ hν, mmd_def]
  exact TauCeti.norm_eq_iSup_real_inner _

/-- **The normalized witness attains the supremum**: integrated against `μ` and `ν`, the
normalized witness `w = NormedSpace.normalize (m μ - m ν) = MMD(μ, ν)⁻¹ • (m μ - m ν)` gives
`∫ ⟪w, Φ⟫ dμ - ∫ ⟪w, Φ⟫ dν = MMD(μ, ν)`. When the MMD is `0` both sides vanish, since then
`w = 0`. -/
theorem integral_inner_normalize_sub_integral_inner_normalize_eq_mmd (hk : Matrix.PosSemidef k)
    {μ ν : Measure X} (hμ : Integrable hk.kolmogorovFeature μ)
    (hν : Integrable hk.kolmogorovFeature ν) :
    ∫ x, ⟪NormedSpace.normalize (hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν),
        hk.kolmogorovFeature x⟫_ℝ ∂μ -
      ∫ x, ⟪NormedSpace.normalize (hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν),
        hk.kolmogorovFeature x⟫_ℝ ∂ν = hk.mmd μ ν := by
  rw [hk.integral_inner_sub_integral_inner hμ hν, mmd_def, NormedSpace.normalize]
  exact TauCeti.real_inner_inv_norm_smul_self _

/-- **The MMD and its witness**: the integral form of the mean embedding, the unit-ball
supremum form of the MMD, the witness function, and, when the MMD is nonzero, the normalized
witness, a unit vector attaining the supremum. -/
theorem mmd_eq_iSup (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν) :
    (∀ f : hk.KolmogorovSpace,
      ⟪f, hk.kernelMeanEmbedding μ⟫_ℝ = ∫ x, ⟪f, hk.kolmogorovFeature x⟫_ℝ ∂μ) ∧
    hk.mmd μ ν = ⨆ f : {f : hk.KolmogorovSpace // ‖f‖ ≤ 1},
      (∫ x, ⟪f.val, hk.kolmogorovFeature x⟫_ℝ ∂μ - ∫ x, ⟪f.val, hk.kolmogorovFeature x⟫_ℝ ∂ν) ∧
    (∀ x, ⟪hk.kolmogorovFeature x, hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν⟫_ℝ =
      ∫ y, k x y ∂μ - ∫ y, k x y ∂ν) ∧
    (hk.mmd μ ν ≠ 0 →
      ‖(hk.mmd μ ν)⁻¹ • (hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν)‖ = 1 ∧
      ∫ x, ⟪(hk.mmd μ ν)⁻¹ • (hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν),
          hk.kolmogorovFeature x⟫_ℝ ∂μ -
        ∫ x, ⟪(hk.mmd μ ν)⁻¹ • (hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν),
          hk.kolmogorovFeature x⟫_ℝ ∂ν = hk.mmd μ ν) :=
  ⟨hk.inner_kernelMeanEmbedding_eq_integral_inner hμ, hk.mmd_eq_iSup_integral_inner_sub hμ hν,
    hk.inner_kolmogorovFeature_kernelMeanEmbedding_sub hμ hν,
    fun h ↦ by
      have h₁ := NormedSpace.norm_normalize (sub_ne_zero.mpr (hk.mmd_eq_zero_iff.not.mp h))
      have h₂ := hk.integral_inner_normalize_sub_integral_inner_normalize_eq_mmd hμ hν
      rw [NormedSpace.normalize, ← mmd_def] at h₁ h₂
      exact ⟨h₁, h₂⟩⟩

end Matrix.PosSemidef

namespace MeasureTheory

open Function

variable {X : Type*} [MeasurableSpace X] {k l : X → X → ℝ}

/-- **Stability of the squared MMD under a perturbation of the kernel.** Let two kernels be
measurable in the second variable, with integrals over it that are measurable in the first. If they
differ by at most `ε` almost everywhere, their double integral forms
`∫∫ k dμ dμ - 2 ∫∫ k dν dμ + ∫∫ k dν dν` at two probability measures differ by at most `4 ε`. For
positive semidefinite kernels with integrable feature maps these are the squared maximum mean
discrepancies. The kernels need not be measurable for the product measure. -/
theorem abs_integral_integral_sub_two_mul_add_sub_le {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hk : ∀ᵐ x ∂(μ + ν), AEStronglyMeasurable (k x) (μ + ν))
    (hkμ : AEStronglyMeasurable (fun x ↦ ∫ y, k x y ∂μ) μ)
    (hkν : AEStronglyMeasurable (fun x ↦ ∫ y, k x y ∂ν) (μ + ν))
    (hl : ∀ᵐ x ∂(μ + ν), AEStronglyMeasurable (l x) (μ + ν))
    (hlμ : AEStronglyMeasurable (fun x ↦ ∫ y, l x y ∂μ) μ)
    (hlν : AEStronglyMeasurable (fun x ↦ ∫ y, l x y ∂ν) (μ + ν)) {ε : ℝ}
    (h : ∀ᵐ x ∂(μ + ν), ∀ᵐ y ∂(μ + ν), |k x y - l x y| ≤ ε) :
    |(∫ x, ∫ y, k x y ∂μ ∂μ - 2 * ∫ x, ∫ y, k x y ∂ν ∂μ + ∫ x, ∫ y, k x y ∂ν ∂ν) -
      (∫ x, ∫ y, l x y ∂μ ∂μ - 2 * ∫ x, ∫ y, l x y ∂ν ∂μ + ∫ x, ∫ y, l x y ∂ν ∂ν)| ≤ 4 * ε := by
  simp only [aestronglyMeasurable_add_measure_iff, ae_add_measure_iff, ← Real.norm_eq_abs]
    at hk hkν hl hlν h
  have h₁ := norm_integral_integral_sub_le (hk.1.mono fun _ hx ↦ hx.1)
    (hl.1.mono fun _ hx ↦ hx.1) hkμ hlμ (h.1.mono fun _ hx ↦ hx.1)
  have h₂ := norm_integral_integral_sub_le (hk.1.mono fun _ hx ↦ hx.2)
    (hl.1.mono fun _ hx ↦ hx.2) hkν.1 hlν.1 (h.1.mono fun _ hx ↦ hx.2)
  have h₃ := norm_integral_integral_sub_le (hk.2.mono fun _ hx ↦ hx.2)
    (hl.2.mono fun _ hx ↦ hx.2) hkν.2 hlν.2 (h.2.mono fun _ hx ↦ hx.2)
  simp only [probReal_univ, mul_one, Real.norm_eq_abs, abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

/-- The stability of the squared MMD under a perturbation of the kernel, for kernels which are
measurable for the square of `μ + ν`. -/
theorem AEStronglyMeasurable.abs_integral_integral_sub_two_mul_add_sub_le {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hk : AEStronglyMeasurable (uncurry k) ((μ + ν).prod (μ + ν)))
    (hl : AEStronglyMeasurable (uncurry l) ((μ + ν).prod (μ + ν))) {ε : ℝ}
    (h : ∀ᵐ x ∂(μ + ν), ∀ᵐ y ∂(μ + ν), |k x y - l x y| ≤ ε) :
    |(∫ x, ∫ y, k x y ∂μ ∂μ - 2 * ∫ x, ∫ y, k x y ∂ν ∂μ + ∫ x, ∫ y, k x y ∂ν ∂ν) -
      (∫ x, ∫ y, l x y ∂μ ∂μ - 2 * ∫ x, ∫ y, l x y ∂ν ∂μ + ∫ x, ∫ y, l x y ∂ν ∂ν)| ≤ 4 * ε := by
  have hk' := hk
  have hl' := hl
  rw [Measure.prod_add] at hk' hl'
  rw [aestronglyMeasurable_add_measure_iff] at hk' hl'
  exact MeasureTheory.abs_integral_integral_sub_two_mul_add_sub_le hk.prodMk_left
    (hk'.1.integral_prod_right'.mono_measure (Measure.le_add_right le_rfl))
    hk'.2.integral_prod_right' hl.prodMk_left
    (hl'.1.integral_prod_right'.mono_measure (Measure.le_add_right le_rfl))
    hl'.2.integral_prod_right' h

/-- The stability of the squared MMD under a perturbation of the kernel, for bounded kernels which
are continuous in each variable. They need not be measurable for the product measure. -/
theorem abs_integral_integral_sub_two_mul_add_sub_le_of_continuous [TopologicalSpace X]
    [FirstCountableTopology X] [OpensMeasurableSpace X] {C C' ε : ℝ}
    (hk : ∀ x, Continuous (k x)) (hk' : ∀ y, Continuous fun x ↦ k x y) (hkC : ∀ x y, |k x y| ≤ C)
    (hl : ∀ x, Continuous (l x)) (hl' : ∀ y, Continuous fun x ↦ l x y) (hlC : ∀ x y, |l x y| ≤ C')
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ᵐ x ∂(μ + ν), ∀ᵐ y ∂(μ + ν), |k x y - l x y| ≤ ε) :
    |(∫ x, ∫ y, k x y ∂μ ∂μ - 2 * ∫ x, ∫ y, k x y ∂ν ∂μ + ∫ x, ∫ y, k x y ∂ν ∂ν) -
      (∫ x, ∫ y, l x y ∂μ ∂μ - 2 * ∫ x, ∫ y, l x y ∂ν ∂μ + ∫ x, ∫ y, l x y ∂ν ∂ν)| ≤ 4 * ε := by
  -- The integral over the second variable is continuous in the first.
  have hi {f : X → X → ℝ} {B : ℝ} (hf : ∀ x, Continuous (f x)) (hf' : ∀ y, Continuous fun x ↦ f x y)
      (hB : ∀ x y, |f x y| ≤ B) (ρ : Measure X) [IsFiniteMeasure ρ] :
      Continuous fun x ↦ ∫ y, f x y ∂ρ :=
    continuous_of_dominated (fun x ↦ (hf x).aestronglyMeasurable) (fun x ↦ .of_forall (hB x))
      (integrable_const B) (.of_forall hf')
  exact abs_integral_integral_sub_two_mul_add_sub_le
    (.of_forall fun x ↦ (hk x).aestronglyMeasurable) (hi hk hk' hkC μ).aestronglyMeasurable
    (hi hk hk' hkC ν).aestronglyMeasurable (.of_forall fun x ↦ (hl x).aestronglyMeasurable)
    (hi hl hl' hlC μ).aestronglyMeasurable (hi hl hl' hlC ν).aestronglyMeasurable h

end MeasureTheory
