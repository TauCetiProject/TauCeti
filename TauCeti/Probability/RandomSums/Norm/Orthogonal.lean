/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.RandomSums.Norm.Double
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.TailComparison
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.RandomSums.Bochner

/-!
# Second moments of random sums by orthogonality

Independent coefficients with a common centered law `ν` of finite second moment are orthogonal
in `L²` (`TauCeti.integral_comp_eval_mul_comp_eval`). Consequently a random sum in an inner
product space has second moment `‖ξ‖₂² ∑ᵢ ‖xᵢ‖²`, where `‖ξ‖₂ = eLpNorm id 2 ν` is the `L²` norm
(root mean square) of the law, the square root of its second moment `∫ ‖z‖² ∂ν`:
`MeasureTheory.Measure.lawNorm_two_eq` states this as the identity
`lawNorm ν 2 x = ‖ξ‖₂ ‖x‖_ℓ²` of the random norm, and `MeasureTheory.integral_norm_sum_smul_sq`
gives the underlying integral identity. A repeated vector spans a single line, so the
same identity holds for repeated vectors in every normed space
(`MeasureTheory.Measure.lawNorm_two_const`), where the norm of the repeated tuple is `n ^ (1 / 2)`
times that of the vector (`MeasureTheory.Measure.lawNorm_two_const_eq_card_rpow`). For a law with
second absolute moment one the random
norm at moment two is the Euclidean norm `√(∑ᵢ ‖xᵢ‖²)` itself
(`MeasureTheory.Measure.lawNorm_two_eq_ofReal_sqrt`). It depends only on the norms of the vectors,
so it does not change if the vectors are multiplied by scalars of norm one, and it is the same for
all these laws, for example for real signs, uniform phases and standard Gaussians
(`MeasureTheory.Measure.lawNorm_two_rademacherMeasure_smul`). For every centered law with finite
nonzero second moment, two random norms at moment two compare as the Euclidean norms of the tuples
(`MeasureTheory.Measure.lawNorm_two_le_lawNorm_two_iff`).
Orthogonality in the row and in the column coefficients gives
`doubleNorm ν 2 x = ‖ξ‖₂² ‖x‖_ℓ²` for the double random norm of an array
(`MeasureTheory.Measure.doubleNorm_two_eq`).
With function coefficients, `MeasureTheory.eLpNorm_lawNorm_two_smul` identifies the spatial
`L²` norm of this random `L²` norm with the `ℓ²` norm of the individual spatial `L²` norms,
times the scalar law’s `L²` norm (the square root of its second moment).

The same identity holds for the `L²` norm of the random sum over the product of the spatial space
and the coefficient space (`MeasureTheory.eLpNorm_two_sum_smul_smul_prod`).

The scalar second moments of a random sum in a topological vector space are the values of the
covariance form `f ↦ ∑ᵢ ‖f xᵢ‖²` on the dual, times the second moment of the law. If that moment
is not zero, then the law of the sum determines this form
(`MeasureTheory.sum_norm_sq_dual_eq_of_identDistrib`), and a comparison of the probabilities of all
symmetric convex Borel sets gives the reverse comparison of the forms
(`MeasureTheory.sum_norm_sq_dual_le_of_forall_measure_preimage_le`).

The coefficient field is `ℝ` or `ℂ`, the law is any centered probability measure with finite
second moment, and no completeness of the target is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.2, pp. 21–22, and §7.1, pp. 54–55.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜]
  {ι : Type*} [Fintype ι] {ν : Measure 𝕜} [IsProbabilityMeasure ν]

/-- **Orthogonality of random sums.** For independent coefficients of a centered law with finite
second moment, the second moment of a random sum in an inner product space is the second moment
of the law times the sum of the squared norms of the vectors. The σ-algebra on `𝕜` is arbitrary. -/
theorem integral_norm_sum_smul_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (x : ι → H) :
    ∫ z, ‖∑ i, z i • x i‖ ^ 2 ∂(Measure.pi fun _ : ι ↦ ν) =
      (∫ z, ‖z‖ ^ 2 ∂ν) * ∑ i, ‖x i‖ ^ 2 := by
  let := InnerProductSpace.rclikeToReal 𝕜 H
  have hinner (z : ι → 𝕜) (i j : ι) : ⟪z i • x i, z j • x j⟫_ℝ =
      RCLike.re (conj (z i) * z j * ⟪x i, x j⟫_𝕜) := by
    rw [real_inner_eq_re_inner 𝕜, inner_smul_left, inner_smul_right, mul_assoc]
  have hint (i j : ι) : Integrable (fun z : ι → 𝕜 ↦ conj (z i) * z j * ⟪x i, x j⟫_𝕜)
      (Measure.pi fun _ ↦ ν) := by
    have hmem (k : ι) : MemLp (fun z : ι → 𝕜 ↦ z k) 2 (Measure.pi fun _ ↦ ν) :=
      hν.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) k)
    exact ((hmem i).star.integrable_mul (hmem j)).mul_const _
  rw [TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero
    (fun i _ j _ ↦ by simpa only [hinner] using (hint i j).re), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [norm_smul, mul_pow, integral_mul_const]
    exact congrArg (· * ‖x i‖ ^ 2)
      (integral_comp_eval (μ := fun _ : ι ↦ ν) (i := i) (f := fun z : 𝕜 ↦ ‖z‖ ^ 2)
        (hν.aestronglyMeasurable.norm.pow 2))
  · intro i _ j _ hij
    simp_rw [hinner]
    classical
    rw [integral_re (hint i j), integral_mul_const,
      TauCeti.integral_comp_eval_mul_comp_eval (fun _ ↦ ν) hij (fun z : 𝕜 ↦ conj z) (fun z ↦ z),
      h0, mul_zero, smul_zero, zero_mul, map_zero]

namespace Measure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Orthogonality of random sums**, in random-norm form. For a centered coefficient law with
finite second moment, the random norm at moment two of a tuple in an inner product space is the
`L²` norm `eLpNorm id 2 ν` of the law times the Euclidean norm of the tuple. The σ-algebra on `𝕜`
is arbitrary. -/
theorem lawNorm_two_eq [MeasurableSpace 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (x : ι → H) :
    lawNorm ν 2 x = eLpNorm id 2 ν * ENNReal.ofReal ‖WithLp.toLp 2 x‖ := by
  rw [lawNorm_def, (hν.sum_smul_pi x).eLpNorm_two_eq_ofReal_sqrt_integral,
    hν.eLpNorm_two_eq_ofReal_sqrt_integral, integral_norm_sum_smul_sq hν h0, PiLp.norm_eq_of_L2,
    Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  simp only [id_eq]

/-- **Orthogonality of double random sums.** For a centered coefficient law with finite second
moment, the double random norm at moment two of an array in an inner product space is the square
of the `L²` norm `eLpNorm id 2 ν` of the law times the Euclidean norm of the array. -/
theorem doubleNorm_two_eq {κ : Type*} [Fintype κ] (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0)
    (x : ι × κ → H) :
    doubleNorm ν 2 x = eLpNorm id 2 ν ^ 2 * ENNReal.ofReal ‖WithLp.toLp 2 x‖ := by
  let y (i : ι) : PiLp 2 fun _ : κ ↦ H := WithLp.toLp 2 fun j ↦ x (i, j)
  have hrow (a : ι → 𝕜) :
      eLpNorm (fun b : κ → 𝕜 ↦ ∑ i, ∑ j, (a i * b j) • x (i, j)) 2 (Measure.pi fun _ ↦ ν) =
        eLpNorm id 2 ν * ‖∑ i, a i • y i‖ₑ := by
    have hy : WithLp.toLp 2 (fun j ↦ ∑ i, a i • x (i, j)) = ∑ i, a i • y i := by
      ext j
      simp [y]
    rw [← ofReal_norm, ← hy, ← lawNorm_two_eq hν h0, lawNorm_def]
    congr 1 with b
    rw [Finset.sum_comm]
    simp only [Finset.smul_sum, smul_smul, mul_comm]
  have hy : ‖WithLp.toLp 2 y‖ = ‖WithLp.toLp 2 x‖ := by
    simp only [PiLp.norm_eq_of_L2, y, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fintype.sum_prod_type]
  rw [doubleNorm_def, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm
    (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable]
  simp only [hrow]
  rw [eLpNorm_const_mul_ennreal_of_pos two_pos,
    eLpNorm_eNorm _ (hν.sum_smul_pi y).aestronglyMeasurable, ← lawNorm_def, lawNorm_two_eq hν h0,
    hy, sq, mul_assoc]

/-- For a centered unimodular probability law, the double random norm at moment two of an
array in an inner product space is its Euclidean norm. -/
theorem doubleNorm_two_eq_ofReal_norm {κ : Type*} [Fintype κ] (hν : ∀ᵐ z ∂ν, ‖z‖ = 1)
    (h0 : ∫ z, z ∂ν = 0) (x : ι × κ → H) :
    doubleNorm ν 2 x = ENNReal.ofReal ‖WithLp.toLp 2 x‖ := by
  have h1 : eLpNorm id 2 ν = 1 := by
    simpa using eLpNorm_eq_ofReal_of_ae_norm_eq aestronglyMeasurable_id hν two_ne_zero
      (IsProbabilityMeasure.ne_zero ν)
  rw [doubleNorm_two_eq (.of_bound aestronglyMeasurable_id 1 (hν.mono fun _ hz ↦ hz.le)) h0,
    h1, one_pow, one_mul]

/-- A repeated vector in any normed space has random norm at moment two equal to the `L²` norm
`eLpNorm id 2 ν` of the law times the Euclidean norm of the repeated tuple. -/
theorem lawNorm_two_const {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (x : E) :
    lawNorm ν 2 (fun _ : ι ↦ x) =
      eLpNorm id 2 ν * ENNReal.ofReal ‖WithLp.toLp 2 (fun _ : ι ↦ x)‖ := by
  rw [show lawNorm ν 2 (fun _ : ι ↦ x) = lawNorm ν 2 (fun _ : ι ↦ (1 : 𝕜) • x) by simp,
    lawNorm_smul_const, lawNorm_two_eq hν h0, mul_assoc, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  congr 2
  have h1 := PiLp.norm_toLp_const (ι := ι) (p := 2) ENNReal.ofNat_ne_top (1 : 𝕜)
  have hx := PiLp.norm_toLp_const (ι := ι) (p := 2) ENNReal.ofNat_ne_top x
  rw [norm_one, mul_one, ← Function.const_def] at h1
  rw [← Function.const_def] at hx
  rw [h1, hx]

/-- A vector repeated `n` times in any normed space has random norm at moment two equal to
`n ^ (1 / 2)` times the `L²` norm `eLpNorm id 2 ν` of the law and the norm of the vector. -/
theorem lawNorm_two_const_eq_card_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (x : E) :
    lawNorm ν 2 (fun _ : ι ↦ x) =
      eLpNorm id 2 ν * ((Fintype.card ι : ℝ≥0∞) ^ (2 : ℝ)⁻¹ * ‖x‖ₑ) := by
  have h := PiLp.norm_toLp_const (ι := ι) (p := 2) ENNReal.ofNat_ne_top x
  rw [← Function.const_def] at h
  rw [lawNorm_two_const hν h0, h, ENNReal.ofReal_mul (by positivity), ofReal_norm,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  simp

/-- For a centred law with second absolute moment one, the random norm at moment two of a tuple
in an inner product space is its Euclidean norm `√(∑ᵢ ‖xᵢ‖²)`. The σ-algebra on `𝕜` need
only contain the open sets. -/
theorem lawNorm_two_eq_ofReal_sqrt [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] {ν : Measure 𝕜}
    [IsProbabilityMeasure ν] (h0 : ∫ z, z ∂ν = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (x : ι → H) :
    ν.lawNorm 2 x = ENNReal.ofReal √(∑ i, ‖x i‖ ^ 2) := by
  have hmem : MemLp id 2 ν := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2
    (by simpa using Integrable.of_integral_ne_zero (h2 ▸ one_ne_zero))
  rw [lawNorm_two_eq hmem h0, hmem.eLpNorm_two_eq_ofReal_sqrt_integral]
  simp only [PiLp.norm_eq_of_L2, id_eq, h2, Real.sqrt_one, ENNReal.ofReal_one, one_mul]

/-- In an inner product space, factors of norm one do not change the random norm at moment two, and
this norm is the same for real signs and for every centred law with second absolute moment one on
the scalar field. The law may be taken with respect to any Borel σ-algebra on `𝕜`. -/
theorem lawNorm_two_rademacherMeasure_smul [NormedSpace ℝ H] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {ν : Measure 𝕜} [IsProbabilityMeasure ν] (h0 : ∫ z, z ∂ν = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (x : ι → H) {z : ι → 𝕜} (hz : ∀ i, ‖z i‖ = 1) :
    lawNorm TauCeti.Probability.rademacherMeasure 2 (fun i ↦ z i • x i) = lawNorm ν 2 x := by
  -- Replace the given real structure by that of the inner product, through signs in `𝕜`. Every real
  -- structure is compatible with the action of `𝕜`, by the instance `Real.isScalarTower`.
  rw [← lawNorm_map_ofReal (𝕜 := 𝕜)]
  clear ‹NormedSpace ℝ H›
  let := InnerProductSpace.rclikeToReal 𝕜 H
  rw [lawNorm_map_ofReal, lawNorm_two_eq_ofReal_sqrt isUnitLaw_rademacherMeasure.integral_id
      isUnitLaw_rademacherMeasure.integral_norm_sq, lawNorm_two_eq_ofReal_sqrt h0 h2]
  simp [norm_smul, hz]

/-- For a centred law with nonzero second absolute moment, the random norms at moment two of two
tuples in an inner product space compare exactly as the sums of their squared norms: the second
moment of the law is a common factor. The numbers of vectors may differ. A nonzero Bochner integral
`∫ ‖z‖ ^ 2 ∂ν` includes that the second moment is finite. -/
theorem lawNorm_two_le_lawNorm_two_iff {κ : Type*} [Fintype κ] [MeasurableSpace 𝕜]
    [OpensMeasurableSpace 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν] (h0 : ∫ z, z ∂ν = 0)
    (h2 : ∫ z, ‖z‖ ^ 2 ∂ν ≠ 0) (x : ι → H) (y : κ → H) :
    ν.lawNorm 2 x ≤ ν.lawNorm 2 y ↔ ∑ i, ‖x i‖ ^ 2 ≤ ∑ j, ‖y j‖ ^ 2 := by
  have hmem : MemLp id 2 ν := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2
    (by simpa using Integrable.of_integral_ne_zero h2)
  have hpos : 0 < ∫ z, ‖z‖ ^ 2 ∂ν := (integral_nonneg fun _ ↦ sq_nonneg _).lt_of_ne' h2
  have hne : eLpNorm id 2 ν ≠ 0 := by
    rw [hmem.eLpNorm_two_eq_ofReal_sqrt_integral]
    simpa using hpos
  rw [lawNorm_two_eq hmem h0, lawNorm_two_eq hmem h0,
    ENNReal.mul_le_mul_iff_right hne hmem.eLpNorm_ne_top,
    ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2,
    Real.sqrt_le_sqrt_iff (by positivity)]

end Measure

/-- **Orthogonality with function coefficients.** The spatial `L²` norm of the random
`L²` norm in an inner product space is the scalar law’s `L²` norm (the square root of its second
moment) times the `ℓ²` norm of the individual spatial `L²` norms. The spatial measure is arbitrary,
and the functions need only be almost everywhere strongly measurable; infinite norms are allowed. -/
theorem eLpNorm_lawNorm_two_smul {Ω H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {μ : Measure Ω}
    (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0)
    {f : ι → Ω → 𝕜} (hf : ∀ i, AEStronglyMeasurable (f i) μ) (x : ι → H) :
    eLpNorm (fun ω ↦ ν.lawNorm 2 (fun i ↦ f i ω • x i)) 2 μ =
      eLpNorm id 2 ν * eLpNorm (fun i ↦ eLpNorm (f i) 2 μ * ‖x i‖ₑ) 2 Measure.count := by
  classical
  have hF : AEStronglyMeasurable
      (fun ω ↦ WithLp.toLp 2 (fun i ↦ f i ω • x i)) μ :=
    AEStronglyMeasurable.of_eval_piLp fun i ↦ (hf i).smul_const (x i)
  simp_rw [Measure.lawNorm_two_eq hν h0, ofReal_norm]
  rw [eLpNorm_const_mul_ennreal hF.eNorm.aestronglyMeasurable, eLpNorm_eNorm _ hF,
    ← eLpNorm_count_eLpNorm_eval_piLp]
  congr 2
  funext i
  exact (hf i).eLpNorm_smul_const (x i) 2

/-- **Orthogonality on the product space.** For independent coefficients of a centered law with
finite second moment, the `L²` norm of `(ω, z) ↦ ∑ i, z i • f i ω • x i` over the product of the
spatial and the coefficient space is the scalar law’s `L²` norm times the `ℓ²` norm of the
individual norms `‖f i‖₂ ‖x i‖`. The law may be taken with respect to any Borel σ-algebra on `𝕜`. -/
theorem eLpNorm_two_sum_smul_smul_prod {Ω H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {μ : Measure Ω}
    {ν : Measure 𝕜} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0)
    {f : ι → Ω → 𝕜} (hf : ∀ i, AEStronglyMeasurable (f i) μ) (x : ι → H) :
    eLpNorm (fun z : Ω × (ι → 𝕜) ↦ ∑ i, z.2 i • f i z.1 • x i) 2
        (μ.prod (Measure.pi fun _ : ι ↦ ν)) =
      eLpNorm id 2 ν * eLpNorm (fun i ↦ eLpNorm (f i) 2 μ * ‖x i‖ₑ) 2 Measure.count := by
  -- `eLpNorm_lawNorm_two_smul` is stated for the Borel σ-algebra `RCLike.measurableSpace`.
  obtain rfl : ‹MeasurableSpace 𝕜› = RCLike.measurableSpace :=
    BorelSpace.measurable_eq.trans (@BorelSpace.measurable_eq 𝕜 _ RCLike.measurableSpace _).symm
  rw [eLpNorm_sum_smul_prod_eq_eLpNorm_lawNorm hν.aestronglyMeasurable fun i ↦
    (hf i).smul_const (x i), eLpNorm_lawNorm_two_smul hν h0 hf]

section Dual

variable {κ E : Type*} [Fintype κ] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] {g : Measure 𝕜} [IsProbabilityMeasure g]

/-- **Set probabilities determine covariance domination.** Take independent coefficients with a
centered law of finite nonzero second moment. If the sum over `y` is at most as likely as the sum
over `x` to lie in each symmetric convex Borel set, then the covariance form of `x` is at most that
of `y`. The law need be neither Gaussian nor normalized: it may for instance be the law of twice a
random sign. -/
theorem sum_norm_sq_dual_le_of_forall_measure_preimage_le [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (h0 : ∫ z, z ∂g = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂g ≠ 0) (x : ι → E) (y : κ → E)
    (h : ∀ C : Set E, MeasurableSet[borel E] C → Convex ℝ C → (∀ v ∈ C, -v ∈ C) →
      (Measure.pi fun _ : κ ↦ g) ((fun z ↦ ∑ j, z j • y j) ⁻¹' C) ≤
        (Measure.pi fun _ : ι ↦ g) ((fun z ↦ ∑ i, z i • x i) ⁻¹' C))
    (f : StrongDual 𝕜 E) : ∑ i, ‖f (x i)‖ ^ 2 ≤ ∑ j, ‖f (y j)‖ ^ 2 := by
  borelize E
  have hg : AEStronglyMeasurable id g := aestronglyMeasurable_id
  -- Inverse images of balls under `f` compare the tails of the scalar sums.
  refine (Measure.lawNorm_two_le_lawNorm_two_iff h0 h2 (f ∘ x) (f ∘ y)).1 ?_
  rw [Measure.lawNorm_def, Measure.lawNorm_def]
  refine (TauCeti.eLpNorm_le_rpow_inv_mul_of_measure_lt_le (C := 1) (hg.sum_smul_pi (f ∘ x))
    (hg.sum_smul_pi (f ∘ y)) (fun t _ ↦ ?_) 2).trans_eq (by simp)
  rw [one_mul]
  refine (hg.sum_smul_pi (f ∘ x)).norm.aemeasurable.measure_lt_le_of_measure_le_le ?_
  simpa [Set.preimage, Metric.mem_closedBall, _root_.map_sum] using
    h (f ⁻¹' Metric.closedBall 0 t)
      (Metric.isClosed_closedBall.preimage f.continuous).measurableSet
      ((convex_closedBall (0 : 𝕜) t).linear_preimage (f.restrictScalars ℝ).toLinearMap)
      (fun v hv ↦ by simpa [Metric.mem_closedBall] using hv)

/-- Two finite sums with the same distribution, over independent coefficients with a centered law
of finite nonzero second moment, have the same covariance form. The numbers of summands may
differ, and the law need be neither Gaussian nor normalized. -/
theorem sum_norm_sq_dual_eq_of_identDistrib [MeasurableSpace E] [OpensMeasurableSpace E]
    (h0 : ∫ z, z ∂g = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂g ≠ 0) {x : ι → E} {y : κ → E}
    (h : ProbabilityTheory.IdentDistrib (fun z : ι → 𝕜 ↦ ∑ i, z i • x i)
      (fun z : κ → 𝕜 ↦ ∑ j, z j • y j) (Measure.pi fun _ ↦ g) (Measure.pi fun _ ↦ g))
    (f : StrongDual 𝕜 E) : ∑ i, ‖f (x i)‖ ^ 2 = ∑ j, ‖f (y j)‖ ^ 2 := by
  have hl : g.lawNorm 2 (f ∘ x) = g.lawNorm 2 (f ∘ y) := by
    -- The norm of `f` is Borel even when the σ-algebra on `𝕜` is larger than the Borel one.
    have hn := (h.comp f.continuous.norm.measurable).eLpNorm_eq 2
    simp only [Function.comp_def, _root_.map_sum, map_smul] at hn
    have hg : AEStronglyMeasurable id g := aestronglyMeasurable_id
    rw [eLpNorm_norm _ (hg.sum_smul_pi fun i ↦ f (x i)),
      eLpNorm_norm _ (hg.sum_smul_pi fun j ↦ f (y j))] at hn
    rw [Measure.lawNorm_def, Measure.lawNorm_def]
    exact hn
  exact ((Measure.lawNorm_two_le_lawNorm_two_iff h0 h2 _ _).1 hl.le).antisymm
    ((Measure.lawNorm_two_le_lawNorm_two_iff h0 h2 _ _).1 hl.ge)

end Dual

end MeasureTheory
