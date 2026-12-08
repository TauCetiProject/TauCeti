/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Dyadic.Weight
public import TauCeti.Analysis.PDE.HeatKernel.Fourier
public import TauCeti.Analysis.Sobolev.Homogeneous
public import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.PDE.HeatKernel.HomogeneousSobolev
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Dyadic heat energies and the homogeneous seminorms of order `1/2` and `3/2`

Let `E` be a finite-dimensional real inner product space with Lebesgue measure. For `k ∈ ℤ` let
`τ_k = 1 / (8π² 4^k)` (`TauCeti.dyadicHeatTime`), so that the symbol of `e^{2τ_k Δ}` and of
`(e^{τ_k Δ})^* e^{τ_k Δ}` is `exp(-(‖ξ‖ / 2^k)²)`. For `f ∈ L²` and `N ∈ ℕ` this file studies

* the **dyadic heat energy** `Q_N(f) = ∑_{|k| ≤ N} 2^k (‖f‖² - ‖e^{τ_k Δ} f‖²)`
  (`TauCeti.dyadicHeatEnergy`), and
* the **dyadic heat difference** `A_N f = ∑_{|k| ≤ N} 2^k (f - e^{2τ_k Δ} f)`
  (`TauCeti.dyadicHeatDiff`), a bounded operator on `L²`.

On the Fourier side both are given by the dyadic heat weight `w_N` of
`TauCeti.Analysis.PDE.HeatKernel.Dyadic.Weight`: `Q_N(f) = ∫ w_N(‖ξ‖) ‖f̂(ξ)‖²`
(`TauCeti.ofReal_dyadicHeatEnergy`) and `(A_N f)^ = w_N(‖ξ‖) f̂`
(`TauCeti.coeFn_fourier_dyadicHeatDiff`). Since `w_N(r) ≤ 4r` and `w_N(r) ≥ (1 - e⁻¹) r / 2` for
large `N`, the energies `Q_N(f)` are bounded by `|f|²_{\dot H^{1/2}}` and their supremum controls
`|f|²_{\dot H^{1/2}}` from above (`TauCeti.ofReal_dyadicHeatEnergy_le`,
`TauCeti.le_iSup_ofReal_dyadicHeatEnergy`, both from the monotone convergence statement
`TauCeti.ofReal_mul_lintegral_le_iSup_lintegral_dyadicHeatWeight`). Applied to the partial
derivatives of a field with an `L²` gradient, the same weights control `|f|²_{\dot H^{3/2}}`
(`TauCeti.le_iSup_ofReal_sum_dyadicHeatEnergy`).

Each `Q_N(f)` is a finite combination of `L²` norms of heat flows, and `Q_N` is not larger than a
constant times `2^N ‖f‖²`. This is what makes the dyadic energies useful for evolution equations:
they can be computed from `L²` energy equalities, and the supremum over `N` is taken only at the
end (see `TauCeti.Analysis.PDE.Incompressible.LinearStokes.HalfEnergy`).

Real fields are treated through their complexification `TauCeti.complexifyLp`, which commutes
with the heat semigroup (`TauCeti.compLpₗᵢ_heatSemigroup`). This is the convention of `TauCeti` for
the homogeneous seminorms of real fields.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Finset
open scoped ENNReal NNReal FourierTransform LineDeriv RealInnerProductSpace

/-! ### The dyadic heat times -/

/-- The **dyadic heat time** `τ_k = 1 / (8π² 4^k)`. -/
def dyadicHeatTime (k : ℤ) : ℝ≥0 :=
  ⟨1 / (8 * π ^ 2 * ((2 : ℝ) ^ k) ^ 2), by positivity⟩

theorem coe_dyadicHeatTime (k : ℤ) :
    (dyadicHeatTime k : ℝ) = 1 / (8 * π ^ 2 * ((2 : ℝ) ^ k) ^ 2) :=
  (rfl)

/-- The symbol of `e^{2τ_k Δ}` is `exp(-(‖ξ‖ / 2^k)²)`. -/
theorem exp_two_mul_dyadicHeatTime (k : ℤ) (r : ℝ) :
    exp (-(4 * π ^ 2 * ((2 * dyadicHeatTime k : ℝ≥0) : ℝ) * r ^ 2)) = exp (-(r / 2 ^ k) ^ 2) := by
  have hπ : π ≠ 0 := pi_ne_zero
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [NNReal.coe_mul, NNReal.coe_ofNat, coe_dyadicHeatTime]
  congr 1
  field_simp
  ring

/-- The square of the symbol of `e^{τ_k Δ}` is `exp(-(‖ξ‖ / 2^k)²)`. -/
theorem exp_dyadicHeatTime_sq (k : ℤ) (r : ℝ) :
    exp (-(4 * π ^ 2 * (dyadicHeatTime k : ℝ) * r ^ 2)) ^ 2 = exp (-(r / 2 ^ k) ^ 2) := by
  have hπ : π ≠ 0 := pi_ne_zero
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [← exp_natCast_mul, coe_dyadicHeatTime]
  congr 1
  push_cast
  field_simp
  ring

/-! ### Dyadic heat energies and differences -/

section Def

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- The **dyadic heat energy** `Q_N(f) = ∑_{|k| ≤ N} 2^k (‖f‖² - ‖e^{τ_k Δ} f‖²)` of `f ∈ L²`. -/
def dyadicHeatEnergy (N : ℕ) (f : Lp G 2 (volume : Measure E)) : ℝ :=
  ∑ k ∈ Icc (-(N : ℤ)) N, (2 : ℝ) ^ k *
    (‖f‖ ^ 2 - ‖heatSemigroup (p := 2) ENNReal.ofNat_ne_top (dyadicHeatTime k) f‖ ^ 2)

theorem dyadicHeatEnergy_def (N : ℕ) (f : Lp G 2 (volume : Measure E)) :
    dyadicHeatEnergy N f = ∑ k ∈ Icc (-(N : ℤ)) N, (2 : ℝ) ^ k *
      (‖f‖ ^ 2 - ‖heatSemigroup (p := 2) ENNReal.ofNat_ne_top (dyadicHeatTime k) f‖ ^ 2) :=
  (rfl)

/-- The **dyadic heat difference** `A_N f = ∑_{|k| ≤ N} 2^k (f - e^{2τ_k Δ} f)` on `L²`. -/
def dyadicHeatDiff (N : ℕ) : Lp G 2 (volume : Measure E) →L[ℝ] Lp G 2 (volume : Measure E) :=
  ∑ k ∈ Icc (-(N : ℤ)) N, (2 : ℝ) ^ k • (ContinuousLinearMap.id ℝ _ -
    heatSemigroup (p := 2) ENNReal.ofNat_ne_top (2 * dyadicHeatTime k))

theorem dyadicHeatDiff_apply (N : ℕ) (f : Lp G 2 (volume : Measure E)) :
    dyadicHeatDiff N f = ∑ k ∈ Icc (-(N : ℤ)) N, (2 : ℝ) ^ k •
      (f - heatSemigroup (p := 2) ENNReal.ofNat_ne_top (2 * dyadicHeatTime k) f) := by
  simp [dyadicHeatDiff]

/-- Postcomposition with a linear isometry commutes with the dyadic heat differences. -/
@[simp]
theorem compLpₗᵢ_dyadicHeatDiff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (L : G →ₗᵢ[ℝ] H) (N : ℕ) (f : Lp G 2 (volume : Measure E)) :
    L.compLpₗᵢ 2 volume (dyadicHeatDiff N f) = dyadicHeatDiff N (L.compLpₗᵢ 2 volume f) := by
  rw [dyadicHeatDiff_apply, dyadicHeatDiff_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_sub, compLpₗᵢ_heatSemigroup]

/-- Postcomposition with a linear isometry does not change the dyadic heat energies. -/
theorem dyadicHeatEnergy_compLpₗᵢ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (L : G →ₗᵢ[ℝ] H) (N : ℕ) (f : Lp G 2 (volume : Measure E)) :
    dyadicHeatEnergy N (L.compLpₗᵢ 2 volume f) = dyadicHeatEnergy N f := by
  rw [dyadicHeatEnergy, dyadicHeatEnergy]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← compLpₗᵢ_heatSemigroup, LinearIsometry.norm_map, LinearIsometry.norm_map]

/-- The dyadic heat energies are nonnegative. -/
theorem dyadicHeatEnergy_nonneg (N : ℕ) (f : Lp G 2 (volume : Measure E)) :
    0 ≤ dyadicHeatEnergy N f :=
  sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (sub_norm_heatSemigroup_sq_nonneg _ _ f)

/-- The dyadic heat energies increase with `N`. -/
theorem dyadicHeatEnergy_mono (f : Lp G 2 (volume : Measure E)) :
    Monotone fun N ↦ dyadicHeatEnergy N f := by
  intro M N hMN
  simp only [dyadicHeatEnergy_def]
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by simpa using hMN) (by simpa using hMN))
    fun k _ _ ↦ mul_nonneg (by positivity) (sub_norm_heatSemigroup_sq_nonneg _ _ f)

end Def

/-! ### Fourier formulas for complex fields -/

section Fourier

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **The dyadic heat energy on the Fourier side**: `Q_N(f) = ∫ w_N(‖ξ‖) ‖f̂(ξ)‖²`. -/
theorem ofReal_dyadicHeatEnergy (N : ℕ) (f : Lp F 2 (volume : Measure E)) :
    ENNReal.ofReal (dyadicHeatEnergy N f) =
      ∫⁻ ξ, ENNReal.ofReal (dyadicHeatWeight N ‖ξ‖) *
        ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  calc ENNReal.ofReal (dyadicHeatEnergy N f)
      = ∑ k ∈ Icc (-(N : ℤ)) N, ∫⁻ ξ, ENNReal.ofReal ((2 : ℝ) ^ k *
          (1 - exp (-(‖ξ‖ / 2 ^ k) ^ 2))) * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
        rw [dyadicHeatEnergy, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
          mul_nonneg (by positivity) (sub_norm_heatSemigroup_sq_nonneg _ _ f)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ENNReal.ofReal_mul (by positivity), ofReal_norm_sq_sub_norm_heatSemigroup_sq,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ξ ↦ ?_
        rw [exp_dyadicHeatTime_sq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ = _ := by
        rw [← lintegral_finsetSum' _ fun k _ ↦ by fun_prop]
        refine lintegral_congr fun ξ ↦ ?_
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
          mul_nonneg (by positivity)
            (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))), dyadicHeatWeight_def]

/-- **The dyadic heat energies are bounded by the `\dot H^{1/2}` seminorm**:
`Q_N(f) ≤ (2 / π) |f|²_{\dot H^{1/2}}`. -/
theorem ofReal_dyadicHeatEnergy_le (N : ℕ) (f : Lp F 2 (volume : Measure E)) :
    ENNReal.ofReal (dyadicHeatEnergy N f) ≤
      ENNReal.ofReal (2 / π) * Lp.eHomogeneousSobolevNorm f (1 / 2) ^ 2 := by
  rw [ofReal_dyadicHeatEnergy, Lp.eHomogeneousSobolevNorm_sq_eq_lintegral,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← rpow_mul_natCast (by positivity),
    Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, rpow_one]
  gcongr ?_ * _
  refine ENNReal.ofReal_le_ofReal ?_
  refine (dyadicHeatWeight_le N (norm_nonneg ξ)).trans_eq ?_
  rw [div_mul_eq_mul_div, eq_div_iff pi_ne_zero]
  ring

private theorem ofReal_mul_le_iSup {c r : ℝ} (hc : c = (1 - exp (-1)) / 2) (hr : 0 ≤ r) :
    ENNReal.ofReal (c * r) ≤ ⨆ N, ENNReal.ofReal (dyadicHeatWeight N r) := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  obtain ⟨N, hN⟩ := exists_le_dyadicHeatWeight h
  refine le_iSup_of_le N (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hN))
  rw [hc]
  ring

/-- **The dyadic heat weights against a measure on the frequencies.** For every a.e.-measurable
`g ≥ 0`, `(1 - e⁻¹) / (4π) ∫ 2π‖ξ‖ g(ξ) ≤ sup_N ∫ w_N(‖ξ‖) g(ξ)`, by monotone convergence. -/
theorem ofReal_mul_lintegral_le_iSup_lintegral_dyadicHeatWeight {g : E → ℝ≥0∞}
    (hg : AEMeasurable g volume) :
    ENNReal.ofReal ((1 - exp (-1)) / (4 * π)) * ∫⁻ ξ, ENNReal.ofReal (2 * π * ‖ξ‖) * g ξ ≤
      ⨆ N, ∫⁻ ξ, ENNReal.ofReal (dyadicHeatWeight N ‖ξ‖) * g ξ := by
  rw [← lintegral_iSup' (fun N ↦ by fun_prop) (ae_of_all _ fun ξ M N h ↦
      by dsimp only; gcongr; exact dyadicHeatWeight_mono _ h),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ ↦ ?_
  have hc0 : 0 ≤ (1 - exp (-1)) / (4 * π) :=
    div_nonneg (sub_nonneg.2 (exp_le_one_iff.2 (by norm_num))) (by positivity)
  rw [← ENNReal.iSup_mul, ← mul_assoc, ← ENNReal.ofReal_mul hc0]
  gcongr ?_ * _
  refine (le_of_eq ?_).trans (ofReal_mul_le_iSup rfl (norm_nonneg ξ))
  congr 1
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  ring

/-- **The dyadic heat energies control the `\dot H^{1/2}` seminorm**:
`(1 - e⁻¹) / (4π) |f|²_{\dot H^{1/2}} ≤ sup_N Q_N(f)`. -/
theorem le_iSup_ofReal_dyadicHeatEnergy (f : Lp F 2 (volume : Measure E)) :
    ENNReal.ofReal ((1 - exp (-1)) / (4 * π)) * Lp.eHomogeneousSobolevNorm f (1 / 2) ^ 2 ≤
      ⨆ N, ENNReal.ofReal (dyadicHeatEnergy N f) := by
  simp_rw [ofReal_dyadicHeatEnergy]
  refine le_of_eq_of_le ?_ (ofReal_mul_lintegral_le_iSup_lintegral_dyadicHeatWeight
    ((Lp.aestronglyMeasurable _).eNorm.pow_const 2))
  rw [Lp.eHomogeneousSobolevNorm_sq_eq_lintegral]
  congr 1
  refine lintegral_congr fun ξ ↦ ?_
  rw [← rpow_mul_natCast (by positivity), Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, rpow_one]

/-- **The dyadic heat difference on the Fourier side**: `(A_N f)^ = w_N(‖ξ‖) f̂`. -/
theorem coeFn_fourier_dyadicHeatDiff (N : ℕ) (f : Lp F 2 (volume : Measure E)) :
    ⇑(𝓕 (dyadicHeatDiff N f) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ dyadicHeatWeight N ‖ξ‖ • (𝓕 f : Lp F 2 (volume : Measure E)) ξ := by
  set S : ℤ → Lp F 2 (volume : Measure E) := fun k ↦
    heatSemigroup (p := 2) ENNReal.ofNat_ne_top (2 * dyadicHeatTime k) f
  have hF : (𝓕 (dyadicHeatDiff N f) : Lp F 2 (volume : Measure E)) =
      ∑ k ∈ Icc (-(N : ℤ)) N, (2 : ℝ) ^ k •
        ((𝓕 f : Lp F 2 (volume : Measure E)) - 𝓕 (S k)) := by
    rw [dyadicHeatDiff_apply, ← Lp.fourierTransformₗᵢ_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_real_smul _ (Lp.fourierTransformₗᵢ E F).continuous, map_sub,
      Lp.fourierTransformₗᵢ_apply, Lp.fourierTransformₗᵢ_apply]
  have hk (k : ℤ) : ⇑((2 : ℝ) ^ k • ((𝓕 f : Lp F 2 (volume : Measure E)) - 𝓕 (S k))) =ᵐ[volume]
      fun ξ ↦ ((2 : ℝ) ^ k * (1 - exp (-(‖ξ‖ / 2 ^ k) ^ 2))) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ := by
    filter_upwards [Lp.coeFn_smul ((2 : ℝ) ^ k) ((𝓕 f : Lp F 2 (volume : Measure E)) - 𝓕 (S k)),
      Lp.coeFn_sub (𝓕 f : Lp F 2 (volume : Measure E)) (𝓕 (S k)),
      coeFn_fourier_heatSemigroup (2 * dyadicHeatTime k) f] with ξ h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, exp_two_mul_dyadicHeatTime, mul_smul, sub_smul,
      one_smul]
  rw [hF]
  filter_upwards [Lp.coeFn_finsetSum (Icc (-(N : ℤ)) N) fun k ↦ (2 : ℝ) ^ k •
      ((𝓕 f : Lp F 2 (volume : Measure E)) - 𝓕 (S k)),
    (Filter.eventually_all_finset (Icc (-(N : ℤ)) N)).2 fun k _ ↦ hk k] with ξ h₁ h₂
  rw [h₁, Finset.sum_apply, dyadicHeatWeight_def, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k hk ↦ h₂ k hk

/-- The homogeneous seminorms of a dyadic heat difference:
`|A_N f|²_{\dot H^s} = ∫ ((2π‖ξ‖)^s)² w_N(‖ξ‖)² ‖f̂(ξ)‖²`. -/
theorem eHomogeneousSobolevNorm_dyadicHeatDiff_sq (N : ℕ) (s : ℝ)
    (f : Lp F 2 (volume : Measure E)) :
    Lp.eHomogeneousSobolevNorm (dyadicHeatDiff N f) s ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal (((2 * π * ‖ξ‖) ^ s) ^ 2 * dyadicHeatWeight N ‖ξ‖ ^ 2) *
        ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  rw [Lp.eHomogeneousSobolevNorm_sq_eq_lintegral]
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_fourier_dyadicHeatDiff N f] with ξ hξ
  rw [hξ, eNorm_smul, mul_pow, Real.eNorm_of_nonneg (dyadicHeatWeight_nonneg _ _),
    ← ENNReal.ofReal_pow (dyadicHeatWeight_nonneg _ _), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]

end Fourier

/-! ### Real fields with an `L²` gradient -/

section Gradient

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X]

/-- The dyadic heat energies of the partial derivatives on the Fourier side:
`∑ᵢ Q_N(∂ᵢ f) = ∫ w_N(‖ξ‖) (2π‖ξ‖)² ‖f̂(ξ)‖²`. -/
theorem ofReal_sum_dyadicHeatEnergy_apply {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (N : ℕ) {f : Lp X 2 (volume : Measure E)}
    {D : Lp (E →L[ℝ] X) 2 (volume : Measure E)} (hD : HasWeakFDerivOn volume ⊤ f D) :
    ENNReal.ofReal (∑ i, dyadicHeatEnergy N ((ContinuousLinearMap.apply ℝ X (b i)).compLp D)) =
      ∫⁻ ξ, ENNReal.ofReal (dyadicHeatWeight N ‖ξ‖ * (2 * π * ‖ξ‖) ^ 2) *
        ‖(𝓕 (complexifyLp E X f) : Lp (WithLp 2 (Complexification X)) 2
          (volume : Measure E)) ξ‖ₑ ^ 2 := by
  have h (i : ι) : ENNReal.ofReal (dyadicHeatEnergy N
      ((ContinuousLinearMap.apply ℝ X (b i)).compLp D)) =
        ∫⁻ ξ, ENNReal.ofReal (dyadicHeatWeight N ‖ξ‖) *
          ‖(𝓕 (complexifyLp E X ((ContinuousLinearMap.apply ℝ X (b i)).compLp D)) :
            Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
    rw [← dyadicHeatEnergy_compLpₗᵢ (WithLp.complexificationOfRealₗᵢ X) N,
      ofReal_dyadicHeatEnergy]
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ dyadicHeatEnergy_nonneg _ _]
  simp_rw [h]
  rw [← lintegral_finsetSum' _ fun i _ ↦ by fun_prop]
  calc ∫⁻ ξ, ∑ i, ENNReal.ofReal (dyadicHeatWeight N ‖ξ‖) *
        ‖(𝓕 (complexifyLp E X ((ContinuousLinearMap.apply ℝ X (b i)).compLp D)) :
          Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) ξ‖ₑ ^ 2
      = ∫⁻ ξ, ENNReal.ofReal (dyadicHeatWeight N ‖ξ‖) * ∑ i,
          ‖(𝓕 (complexifyLp E X ((ContinuousLinearMap.apply ℝ X (b i)).compLp D)) :
            Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
        simp_rw [Finset.mul_sum]
    _ = _ := by
        refine lintegral_congr_ae ?_
        filter_upwards [Lp.sum_enorm_fourier_apply_sq_ae_eq b _ fun i ↦
          hD.lineDerivOp_toTemperedDistribution_complexifyLp (b i)] with ξ hξ
        rw [hξ, ← mul_assoc, ← ENNReal.ofReal_mul (dyadicHeatWeight_nonneg _ _)]

/-- **The `L²` norm of a dyadic heat difference is controlled by the gradient**:
`‖A_N f‖² ≤ (4 / π²) ∑ᵢ ‖∂ᵢ f‖²`. -/
theorem enorm_dyadicHeatDiff_sq_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (N : ℕ) {f : Lp X 2 (volume : Measure E)} {D : Lp (E →L[ℝ] X) 2 (volume : Measure E)}
    (hD : HasWeakFDerivOn volume ⊤ f D) :
    ‖dyadicHeatDiff N f‖ₑ ^ 2 ≤ ENNReal.ofReal (4 / π ^ 2) *
      ENNReal.ofReal (∑ i, ‖(ContinuousLinearMap.apply ℝ X (b i)).compLp D‖ ^ 2) := by
  rw [← LinearIsometry.eNorm_map (complexifyLp E X), compLpₗᵢ_dyadicHeatDiff,
    ← Lp.eHomogeneousSobolevNorm_zero, eHomogeneousSobolevNorm_dyadicHeatDiff_sq,
    ofReal_sum_norm_apply_sq b hD, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ ↦ ?_
  rw [rpow_zero, one_pow, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr ?_ * _
  refine ENNReal.ofReal_le_ofReal ?_
  have h := dyadicHeatWeight_le N (norm_nonneg ξ)
  have h0 := dyadicHeatWeight_nonneg N ‖ξ‖
  calc dyadicHeatWeight N ‖ξ‖ ^ 2 ≤ (4 * ‖ξ‖) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = _ := by rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]; ring

/-- **The `\dot H^{1/2}` seminorm of a dyadic heat difference is controlled by the dyadic heat
energies of the gradient**: `|A_N f|²_{\dot H^{1/2}} ≤ (2 / π) ∑ᵢ Q_N(∂ᵢ f)`. -/
theorem eHomogeneousSobolevNorm_dyadicHeatDiff_sq_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (N : ℕ) {f : Lp X 2 (volume : Measure E)}
    {D : Lp (E →L[ℝ] X) 2 (volume : Measure E)} (hD : HasWeakFDerivOn volume ⊤ f D) :
    Lp.eHomogeneousSobolevNorm (complexifyLp E X (dyadicHeatDiff N f)) (1 / 2) ^ 2 ≤
      ENNReal.ofReal (2 / π) * ENNReal.ofReal
        (∑ i, dyadicHeatEnergy N ((ContinuousLinearMap.apply ℝ X (b i)).compLp D)) := by
  rw [compLpₗᵢ_dyadicHeatDiff, eHomogeneousSobolevNorm_dyadicHeatDiff_sq,
    ofReal_sum_dyadicHeatEnergy_apply b N hD, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr ?_ * _
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← rpow_mul_natCast (by positivity), Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, rpow_one]
  have h := dyadicHeatWeight_le N (norm_nonneg ξ)
  have h0 := dyadicHeatWeight_nonneg N ‖ξ‖
  have hξ : 0 ≤ 2 * π * ‖ξ‖ := by positivity
  calc 2 * π * ‖ξ‖ * dyadicHeatWeight N ‖ξ‖ ^ 2 ≤
        2 * π * ‖ξ‖ * ((4 * ‖ξ‖) * dyadicHeatWeight N ‖ξ‖) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h h0) hξ
    _ = _ := by rw [div_mul_eq_mul_div, eq_div_iff pi_ne_zero]; ring

/-- **The dyadic heat energies of the gradient control the `\dot H^{3/2}` seminorm**:
`(1 - e⁻¹) / (4π) |f|²_{\dot H^{3/2}} ≤ sup_N ∑ᵢ Q_N(∂ᵢ f)`. -/
theorem le_iSup_ofReal_sum_dyadicHeatEnergy {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {f : Lp X 2 (volume : Measure E)}
    {D : Lp (E →L[ℝ] X) 2 (volume : Measure E)} (hD : HasWeakFDerivOn volume ⊤ f D) :
    ENNReal.ofReal ((1 - exp (-1)) / (4 * π)) *
        Lp.eHomogeneousSobolevNorm (complexifyLp E X f) (3 / 2) ^ 2 ≤
      ⨆ N, ENNReal.ofReal
        (∑ i, dyadicHeatEnergy N ((ContinuousLinearMap.apply ℝ X (b i)).compLp D)) := by
  calc _ = ENNReal.ofReal ((1 - exp (-1)) / (4 * π)) * ∫⁻ ξ, ENNReal.ofReal (2 * π * ‖ξ‖) *
        (ENNReal.ofReal ((2 * π * ‖ξ‖) ^ 2) * ‖(𝓕 (complexifyLp E X f) :
          Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) ξ‖ₑ ^ 2) := by
        rw [Lp.eHomogeneousSobolevNorm_sq_eq_lintegral]
        congr 1
        refine lintegral_congr fun ξ ↦ ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← rpow_mul_natCast (by positivity),
          show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, rpow_natCast]
        congr 2
        ring
    _ ≤ ⨆ N, ∫⁻ ξ, ENNReal.ofReal (dyadicHeatWeight N ‖ξ‖) *
        (ENNReal.ofReal ((2 * π * ‖ξ‖) ^ 2) * ‖(𝓕 (complexifyLp E X f) :
          Lp (WithLp 2 (Complexification X)) 2 (volume : Measure E)) ξ‖ₑ ^ 2) :=
        ofReal_mul_lintegral_le_iSup_lintegral_dyadicHeatWeight (by fun_prop)
    _ = _ := by
        refine iSup_congr fun N ↦ ?_
        rw [ofReal_sum_dyadicHeatEnergy_apply b N hD]
        refine lintegral_congr fun ξ ↦ ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (dyadicHeatWeight_nonneg _ _)]

end Gradient

end TauCeti
