/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Average
public import TauCeti.Analysis.Fourier.Haar.HilbertBound
import TauCeti.Analysis.SpecificLimits.ZPow

/-!
# Logarithmic random-grid representations of Haar convolution averages

For a bounded measurable generator supported in `[0, 1)`, averaging consecutive shift
generations over the random dyadic grid and then integrating the base dilation with weight
`dr/r` on `[1, 2]` gives exactly the continuous convolution average of its Haar correlation
between the corresponding dyadic endpoints. The identity
holds at every spatial point of a locally integrable Banach-valued input. In particular,
normalizing the dilation integral to a probability introduces the factor `1 / log 2`.

For the Petermichl generator, the spatial annular Hilbert integral is `-8/π` times this integral,
up to the explicit convolution cutoff error. These finite-window identities allow convergence of
averaged random shifts to be passed to continuous scales without an interchange of infinite sums.
For `f ∈ Lᵖ`, the error tends to zero almost everywhere when `1 ≤ p < ∞` and in
`Lᵖ` norm when `1 < p < ∞`, as the integer cutoffs tend independently to minus and plus infinity.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (Petermichl's representation).
-/

public noncomputable section

open MeasureTheory Set ContinuousLinearMap Filter
open scoped Convolution Topology ENNReal

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {f : ℝ → X}

private theorem inv_smul_integral_sum_randomHaarShiftGeneration
    {k : ℝ → ℝ} {M : ℝ} (hk : Measurable k) (hM : ∀ t, ‖k t‖ ≤ M)
    (hks : Function.support k ⊆ Ico 0 1) (hf : LocallyIntegrable f)
    (m n : ℤ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    r⁻¹ • (∫ ω, ∑ j ∈ Finset.Ico m n,
      randomHaarShiftGeneration k f r j ω x ∂randomDyadicGridLaw) =
    ∑ j ∈ Finset.Ico m n, (2 : ℝ) ^ j • (((2 : ℝ) ^ j * r)⁻¹ •
      ((fun y ↦ ((2 : ℝ) ^ j * r)⁻¹ *
        shiftCorrelation k (((2 : ℝ) ^ j * r)⁻¹ * y)) ⋆[lsmul ℝ ℝ] f) x) := by
  have hgrid := integral_sum_randomHaarShiftGeneration hr
    hk hM hks hf (Finset.Ico m n) id (fun _ ↦ (1 : ℝ)) x
  simp only [one_smul, id_eq] at hgrid
  rw [hgrid, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_smul]
  have hscale : (2 : ℝ) ^ j * ((2 : ℝ) ^ j * r)⁻¹ = r⁻¹ := by field_simp
  rw [hscale]
  congr 2
  ext y
  rw [div_eq_mul_inv, mul_comm y]

/-- For a bounded measurable generator supported in `[0, 1)`, the finite grid average is
integrable against the logarithmic dilation weight for locally integrable inputs. -/
theorem intervalIntegrable_inv_smul_integral_sum_randomHaarShiftGeneration
    {k : ℝ → ℝ} {M : ℝ} (hk : Measurable k) (hM : ∀ t, ‖k t‖ ≤ M)
    (hks : Function.support k ⊆ Ico 0 1) (hf : LocallyIntegrable f) (m n : ℤ) (x : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ r⁻¹ •
      ∫ ω, ∑ j ∈ Finset.Ico m n,
        randomHaarShiftGeneration k f r j ω x ∂randomDyadicGridLaw)
      volume 1 2 := by
  let g : ℝ → X := fun t ↦ t⁻¹ •
    ((fun y ↦ t⁻¹ * shiftCorrelation k (t⁻¹ * y)) ⋆[lsmul ℝ ℝ] f) x
  have hi (j : ℤ) : IntervalIntegrable (fun r ↦ (2 : ℝ) ^ j • g ((2 : ℝ) ^ j * r))
      volume 1 2 :=
    TauCeti.intervalIntegral.intervalIntegrable_zpow_smul_comp_mul (by norm_num)
      (intervalIntegrable_inv_smul_convolution
        (stronglyMeasurable_shiftCorrelation hk.stronglyMeasurable).measurable
        (norm_shiftCorrelation_le hM)
        (support_shiftCorrelation_subset hks) (by positivity) (by positivity) hf x)
  apply (IntervalIntegrable.sum (Finset.Ico m n) (fun j _ ↦ hi j)).congr_uIoo
  intro r hr
  have hrpos : 0 < r := (by norm_num : (0 : ℝ) < min 1 2).trans hr.1
  dsimp only
  simp only [Finset.sum_apply]
  exact (inv_smul_integral_sum_randomHaarShiftGeneration
    hk hM hks hf m n hrpos x).symm

/-- Logarithmic integration of the grid average of consecutive generations of a bounded
measurable generator supported in `[0, 1)` unfolds to a continuous scale integral.
Integer endpoints may be negative. -/
theorem integral_inv_smul_integral_sum_randomHaarShiftGeneration
    {k : ℝ → ℝ} {M : ℝ} (hk : Measurable k) (hM : ∀ t, ‖k t‖ ≤ M)
    (hks : Function.support k ⊆ Ico 0 1) (hf : LocallyIntegrable f)
    {m n : ℤ} (hmn : m ≤ n) (x : ℝ) :
    (∫ r in (1 : ℝ)..2, r⁻¹ •
      ∫ ω, ∑ j ∈ Finset.Ico m n,
        randomHaarShiftGeneration k f r j ω x ∂randomDyadicGridLaw) =
    ∫ t in (2 : ℝ) ^ m..(2 : ℝ) ^ n, t⁻¹ •
      ((fun y ↦ t⁻¹ * shiftCorrelation k (t⁻¹ * y)) ⋆[lsmul ℝ ℝ] f) x := by
  let g : ℝ → X := fun t ↦ t⁻¹ •
    ((fun y ↦ t⁻¹ * shiftCorrelation k (t⁻¹ * y)) ⋆[lsmul ℝ ℝ] f) x
  have hi (j : ℤ) : IntervalIntegrable g volume ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)) :=
    intervalIntegrable_inv_smul_convolution
      (stronglyMeasurable_shiftCorrelation hk.stronglyMeasurable).measurable
      (norm_shiftCorrelation_le hM)
      (support_shiftCorrelation_subset hks) (by positivity) (by positivity) hf x
  rw [← TauCeti.intervalIntegral.integral_sum_zpow_smul_comp_mul
    (by norm_num : (0 : ℝ) < 2) g hmn (fun j _ ↦ hi j)]
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
  intro r hr
  dsimp only
  exact inv_smul_integral_sum_randomHaarShiftGeneration
    hk hM hks hf m n (zero_lt_one.trans hr.1) x

/-- The exact finite-window random-grid representation of the annular Hilbert integral,
with its convolution cutoff error and its sign and normalization. -/
theorem integral_inv_smul_integral_sum_randomHaarShiftGeneration_add_hilbert
    (hf : LocallyIntegrable f) {m n : ℤ} (hmn : m ≤ n) (x : ℝ) :
    (∫ r in (1 : ℝ)..2, r⁻¹ •
      ∫ ω, ∑ j ∈ Finset.Ico m n,
        randomHaarShiftGeneration petermichlGenerator f r j ω x ∂randomDyadicGridLaw) +
      (Real.pi / 8) • (∫ y in {y | (2 : ℝ) ^ m ≤ |y| ∧ |y| ≤ (2 : ℝ) ^ n},
        (Real.pi * y)⁻¹ • f (x - y)) =
    ((fun y ↦ (∫ t in (2 : ℝ) ^ m..(2 : ℝ) ^ n,
        petermichlCorrelation (y / t) / t ^ 2) +
      if (2 : ℝ) ^ m ≤ |y| ∧ |y| < (2 : ℝ) ^ n then 1 / (8 * y) else 0)
        ⋆[lsmul ℝ ℝ] f) x := by
  rw [integral_inv_smul_integral_sum_randomHaarShiftGeneration
    measurable_petermichlGenerator norm_petermichlGenerator_le
    support_petermichlGenerator_subset hf hmn, ← petermichlCorrelation_def]
  exact integral_inv_smul_convolution_petermichlCorrelation_add_hilbert
    (by positivity) (zpow_le_zpow_right₀ (by norm_num) hmn) hf x

/-- The `dr/r` integral over `[1, 2]` of the grid-averaged Petermichl shifts and `-π/8`
times the annular Hilbert integral have the same almost-everywhere asymptotics for `f ∈ Lᵖ`,
`1 ≤ p < ∞`. Both integer cutoffs vary independently; no UMD assumption is needed. -/
theorem ae_tendsto_integral_inv_smul_integral_sum_randomHaarShiftGeneration_add_hilbert
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hf : MemLp f p volume) :
    ∀ᵐ x, Tendsto (fun mn : ℤ × ℤ ↦
      (∫ r in (1 : ℝ)..2, r⁻¹ •
        ∫ ω, ∑ j ∈ Finset.Ico mn.1 mn.2,
          randomHaarShiftGeneration petermichlGenerator f r j ω x ∂randomDyadicGridLaw) +
        (Real.pi / 8) • (∫ y in {y | (2 : ℝ) ^ mn.1 ≤ |y| ∧ |y| ≤ (2 : ℝ) ^ mn.2},
          (Real.pi * y)⁻¹ • f (x - y))) (atBot ×ˢ atTop) (𝓝 0) := by
  have hlow : Tendsto (fun m : ℤ ↦ (2 : ℝ) ^ m) atBot (𝓝[>] 0) :=
    tendsto_zpow_atBot_nhdsGT_zero_of_one_lt (by norm_num)
  have hhigh := tendsto_zpow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [ae_tendsto_convolution_integral_dilate_petermichlCorrelation_add
    hp hp_top hf] with x hx
  apply (hx.comp (hlow.prodMap hhigh)).congr'
  filter_upwards [(eventually_le_atBot (0 : ℤ)).prod_mk (eventually_ge_atTop (0 : ℤ))]
    with mn hmn
  exact (integral_inv_smul_integral_sum_randomHaarShiftGeneration_add_hilbert
    (hf.locallyIntegrable hp) (hmn.1.trans hmn.2) x).symm

/-- The error between the `dr/r` integral over `[1, 2]` of the grid-averaged Petermichl shifts
and `-π/8` times the annular Hilbert integral vanishes in Bochner `Lᵖ` for `f ∈ Lᵖ`,
`1 < p < ∞`, with independently varying integer cutoffs. -/
theorem tendsto_eLpNorm_integral_inv_smul_integral_sum_randomHaarShiftGeneration_add_hilbert
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hf : MemLp f p volume) :
    Tendsto (fun mn : ℤ × ℤ ↦ eLpNorm (fun x ↦
      (∫ r in (1 : ℝ)..2, r⁻¹ •
        ∫ ω, ∑ j ∈ Finset.Ico mn.1 mn.2,
          randomHaarShiftGeneration petermichlGenerator f r j ω x ∂randomDyadicGridLaw) +
        (Real.pi / 8) • (∫ y in {y | (2 : ℝ) ^ mn.1 ≤ |y| ∧ |y| ≤ (2 : ℝ) ^ mn.2},
          (Real.pi * y)⁻¹ • f (x - y))) p volume) (atBot ×ˢ atTop) (𝓝 0) := by
  have hlow : Tendsto (fun m : ℤ ↦ (2 : ℝ) ^ m) atBot (𝓝[>] 0) :=
    tendsto_zpow_atBot_nhdsGT_zero_of_one_lt (by norm_num)
  have hhigh := tendsto_zpow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  apply ((tendsto_eLpNorm_convolution_integral_dilate_petermichlCorrelation_add
    hp hp_top hf).comp (hlow.prodMap hhigh)).congr'
  filter_upwards [(eventually_le_atBot (0 : ℤ)).prod_mk (eventually_ge_atTop (0 : ℤ))]
    with mn hmn
  exact eLpNorm_congr_ae (.of_forall fun x ↦
    (integral_inv_smul_integral_sum_randomHaarShiftGeneration_add_hilbert
      (hf.locallyIntegrable hp.le) (hmn.1.trans hmn.2) x).symm)

end TauCeti
