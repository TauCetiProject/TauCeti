/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.HomogeneousLittlewoodPaley
public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
public import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Plane waves and their Littlewood–Paley blocks

For a frequency `ξ` in a finite-dimensional real inner product space `E`, the **plane wave**
`e_ξ(x) = 𝐞 ⟪x, ξ⟫ = exp(2πi ⟪x, ξ⟫)` is a smooth function of temperate growth, and as a tempered
distribution it is the inverse Fourier transform of the Dirac mass at `ξ`
(`TemperedDistribution.fourierInv_delta`). Its spectrum is the single point `ξ`, so it is the
basic example on which the dyadic decomposition can be computed exactly.

* Every Fourier multiplier acts on `e_ξ` by its value at `ξ`; in particular the Littlewood–Paley
  blocks are `Δⱼ e_ξ = ψⱼ(ξ) e_ξ` (`TemperedDistribution.littlewoodPaleyBlock_fourierInv_delta`
  in `TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley`).
  If `2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn`, the plane wave is its own block of index `j + 1` and all
  its other blocks vanish
  (`TemperedDistribution.littlewoodPaleyBlock_fourierInv_delta_of_le_norm_of_norm_le`); for the bump
  with `φ.rIn = 1` and `φ.rOut = 2` this is the frequency `‖ξ‖ = 2^{j+1}`. The index is that of
  the piece `ψ_{j+1} = φ (2^{-(j+1)} ·) - φ (2^{-j} ·)` of the convention here, which is
  supported in the annulus `2^j φ.rIn ≤ ‖ξ‖ ≤ 2^{j+1} φ.rOut`. If `‖ξ‖ ≤ φ.rIn`, the plane wave
  is its own low-frequency block `Δ₀` and has no other block
  (`TemperedDistribution.littlewoodPaleyBlock_fourierInv_delta_of_norm_le` in
  `TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley`). For `ξ = 0` this is the
  constant function `1`, which is the distribution `volume.toTemperedDistribution`
  (`TemperedDistribution.fourierInv_delta_zero` in
  `TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier`): `Δ₀ 1 = 1` and `Δⱼ 1 = 0`
  for `j ≥ 1` (`TemperedDistribution.littlewoodPaleyBlock_toTemperedDistribution_volume` in
  `TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley`), while all its homogeneous
  blocks vanish
  (`TemperedDistribution.homogeneousLittlewoodPaleyBlock_toTemperedDistribution_volume`).
* Differentiation multiplies `e_ξ` by its frequency, `∂_m e_ξ = 2πi ⟪ξ, m⟫ e_ξ`
  (`TemperedDistribution.lineDerivOp_fourierInv_delta`). Since `|e_ξ| = 1`, the plane wave of
  frequency `‖ξ‖ = R` in the direction `m = ξ / R` has `‖∂_m e_ξ‖_∞ = 2π R ‖e_ξ‖_∞`, while its
  spectrum lies in the closed ball of radius `R`. Hence the constant in Bernstein's inequality
  `‖∂_m f‖_∞ ≤ C R ‖m‖ ‖f‖_∞` for functions with spectrum in the ball of radius `R`
  (`TauCeti.exists_lineDerivOp_eq_and_norm_le_of_isVanishingOn_fourier`) is at least `2π`
  (`TauCeti.two_mul_pi_le_of_forall_lineDerivOp_eq_and_norm_le`).
* Derivatives of every order act in the same way,
  `∂_{m₁} ⋯ ∂_{mₖ} e_ξ = (∏ᵢ 2πi ⟪ξ, mᵢ⟫) e_ξ`
  (`TemperedDistribution.iteratedLineDerivOp_fourierInv_delta`). For an orthonormal basis `b` and
  `ξ = R bⱼ`, the spectrum `{ξ}` lies in every annulus `R ≤ ‖ξ‖ ≤ B R` with `1 ≤ B`, the only
  nonzero derivative of order `k` along `b` is `∂_{bⱼ}ᵏ e_ξ = (2πi R)ᵏ e_ξ`, and so
  `‖e_ξ‖_∞ = (2π R)⁻ᵏ ∑ᵢ ‖∂_{b_{i₁}} ⋯ ∂_{b_{iₖ}} e_ξ‖_∞`. Hence the constant `C` in the reverse
  Bernstein inequality `‖f‖_∞ ≤ (C / R)ᵏ ∑ᵢ ‖∂_{b_{i₁}} ⋯ ∂_{b_{iₖ}} f‖_∞` on that annulus
  (`OrthonormalBasis.exists_norm_le_div_pow_mul_sum_norm_of_iteratedLineDerivOp_eq`) is at least
  `(2π)⁻¹`, for one derivative
  (`OrthonormalBasis.inv_two_mul_pi_le_of_forall_norm_le_div_mul_sum_norm`) and for every order
  `k ≥ 1` (`OrthonormalBasis.inv_two_mul_pi_le_of_forall_norm_le_div_pow_mul_sum_norm`): on a
  plane wave the reverse inequality is an equality up to the factor `2π`.

## Main declarations

* `TemperedDistribution.fourierInv_delta`: the inverse Fourier transform of `δ_ξ` is the plane
  wave `e_ξ`.
* `TemperedDistribution.fourierInv_delta_ne_zero`: the plane wave `𝓕⁻ δ_ξ` is nonzero.
* `TemperedDistribution.littlewoodPaleyBlock_fourierInv_delta_of_le_norm_of_norm_le`: a plane wave
  of dyadic frequency `2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn` is its own block `Δ_{j+1}`.
* `TemperedDistribution.homogeneousLittlewoodPaleyBlock_toTemperedDistribution_volume`: the
  homogeneous blocks of the constant `1` vanish.
* `TemperedDistribution.isVanishingOn_fourier_fourierInv_delta`: the spectrum of `𝓕⁻ δ_ξ` is
  contained in `{ξ}`.
* `TemperedDistribution.homogeneousLittlewoodPaleyBlock_fourierInv_delta`: the homogeneous blocks
  `Pⱼ e_ξ = ψⱼ(ξ) e_ξ`, `j ∈ ℤ`, and
  `TemperedDistribution.homogeneousLittlewoodPaleyBlock_fourierInv_delta_of_le_norm_of_norm_le`: a
  plane wave with `2^{j-1} φ.rOut ≤ ‖ξ‖ ≤ 2^j φ.rIn` is its own homogeneous block `Pⱼ`.
* `TemperedDistribution.lineDerivOp_fourierInv_delta`,
  `TemperedDistribution.iteratedLineDerivOp_fourierInv_delta`: the derivatives of a plane wave.
* `TemperedDistribution.smulLeftCLM_fourierChar_inner_fourierInv_delta`: modulation by `e_ξ` maps
  the plane wave `e_η` to `e_{ξ + η}`.
* `TauCeti.two_mul_pi_le_of_forall_lineDerivOp_eq_and_norm_le`: the constant of Bernstein's
  inequality for one derivative in `L^∞` is at least `2π`.
* `OrthonormalBasis.inv_two_mul_pi_le_of_forall_norm_le_div_mul_sum_norm`,
  `OrthonormalBasis.inv_two_mul_pi_le_of_forall_norm_le_div_pow_mul_sum_norm`: the constant of the
  reverse Bernstein inequality on an annulus in `L^∞` is at least `(2π)⁻¹`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Section 2.1 (Bernstein's lemma) and Section 2.2 (the Littlewood–Paley
  decomposition).
-/

public section

open MeasureTheory Metric
open FourierTransform Real
open scoped SchwartzMap LineDeriv RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TemperedDistribution

/-- **The inverse Fourier transform of a Dirac mass is a plane wave.** As tempered distributions,
`𝓕⁻ δ_ξ` is the function `x ↦ 𝐞 ⟪x, ξ⟫`. -/
theorem fourierInv_delta (ξ : E) :
    𝓕⁻ (delta ξ) = (hasTemperateGrowth_fourierChar_inner ξ).toTemperedDistribution := by
  ext f
  simp [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Circle.smul_def, mul_comm]

/-- **A plane wave is nonzero.** The tempered distribution `𝓕⁻ δ_ξ` is nonzero, since its Fourier
transform is `δ_ξ ≠ 0`. -/
theorem fourierInv_delta_ne_zero (ξ : E) : 𝓕⁻ (delta ξ) ≠ 0 := fun h ↦
  delta_ne_zero ξ <| by
    rw [← FourierTransform.fourier_fourierInv_eq (F := 𝓢'(E, ℂ)) (delta ξ), h,
      FourierTransform.fourier_zero]

variable (φ : ContDiffBump (0 : E))

/-- **A plane wave of dyadic frequency is a single block.** If `2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn`,
then the plane wave `𝓕⁻ δ_ξ` is its own block of index `j + 1`, and all its other blocks vanish. -/
theorem littlewoodPaleyBlock_fourierInv_delta_of_le_norm_of_norm_le {j : ℕ} {ξ : E}
    (h₁ : 2 ^ j * φ.rOut ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn) (k : ℕ) :
    littlewoodPaleyBlock ℂ φ k (𝓕⁻ (delta ξ)) = if k = j + 1 then 𝓕⁻ (delta ξ) else 0 := by
  rw [littlewoodPaleyBlock_fourierInv_delta,
    φ.inhomogeneousLittlewoodPaley_eq_ite_of_le_norm_of_norm_le h₁ h₂ k]
  split_ifs <;> simp

/-- **The homogeneous blocks of the constant `1` vanish.** The Fourier transform of the constant
function `1`, the tempered distribution `volume.toTemperedDistribution`, is the Dirac mass at the
origin, which every homogeneous block `Pⱼ` annihilates. -/
@[simp]
theorem homogeneousLittlewoodPaleyBlock_toTemperedDistribution_volume (j : ℤ) :
    homogeneousLittlewoodPaleyBlock ℂ φ j (volume : Measure E).toTemperedDistribution = 0 := by
  refine homogeneousLittlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_zero φ
    (fun ψ hψ ↦ ?_) j
  -- `𝓕 1 ψ = ∫ 𝓕 ψ = ψ 0`, and `ψ 0 = 0` since `ψ` vanishes near the origin.
  have h0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hψ h rfl
  simpa [SchwartzMap.integral_fourier_eq] using h0

/-- **The spectrum of a plane wave lies at its frequency.** The Fourier transform of the plane wave
`𝓕⁻ δ_ξ` vanishes on every set that does not contain `ξ`. -/
theorem isVanishingOn_fourier_fourierInv_delta {ξ : E} {s : Set E} (hξ : ξ ∉ s) :
    Distribution.IsVanishingOn (𝓕 (𝓕⁻ (delta ξ)) : 𝓢'(E, ℂ)) s := by
  rw [FourierTransform.fourier_fourierInv_eq]
  exact (isVanishingOn_delta ξ).mono (Set.subset_compl_singleton_iff.2 hξ)

/-- **The homogeneous blocks of a plane wave.** The homogeneous block `Pⱼ`, `j ∈ ℤ`, multiplies the
plane wave `𝓕⁻ δ_ξ` by the value `ψⱼ(ξ)` of the `j`-th dyadic cutoff. -/
@[simp]
theorem homogeneousLittlewoodPaleyBlock_fourierInv_delta (j : ℤ) (ξ : E) :
    homogeneousLittlewoodPaleyBlock ℂ φ j (𝓕⁻ (delta ξ)) =
      (φ.littlewoodPaley j ξ : ℂ) • 𝓕⁻ (delta ξ) := by
  rw [homogeneousLittlewoodPaleyBlock_apply,
    fourierMultiplierCLM_fourierInv_delta (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)]

/-- **A plane wave of dyadic frequency is a single homogeneous block.** If
`2^{j-1} φ.rOut ≤ ‖ξ‖ ≤ 2^j φ.rIn` for some `j ∈ ℤ`, then the plane wave `𝓕⁻ δ_ξ` is its own
homogeneous block `Pⱼ`, and all its other homogeneous blocks vanish. Unlike the inhomogeneous
blocks, this holds at every dyadic frequency, also at the low frequencies `j ≤ 0`. -/
theorem homogeneousLittlewoodPaleyBlock_fourierInv_delta_of_le_norm_of_norm_le {j : ℤ} {ξ : E}
    (h₁ : 2 ^ (j - 1) * φ.rOut ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ j * φ.rIn) (k : ℤ) :
    homogeneousLittlewoodPaleyBlock ℂ φ k (𝓕⁻ (delta ξ)) = if k = j then 𝓕⁻ (delta ξ) else 0 :=
  homogeneousLittlewoodPaleyBlock_eq_ite_of_isVanishingOn φ
    (isVanishingOn_fourier_fourierInv_delta fun h ↦ h.elim h₁.not_gt h₂.not_gt) k

/-- **The derivatives of a plane wave.** Differentiating the plane wave `𝓕⁻ δ_ξ` in the direction
`m` multiplies it by `2πi ⟪ξ, m⟫`. -/
@[simp]
theorem lineDerivOp_fourierInv_delta (m ξ : E) :
    ∂_{m} (𝓕⁻ (delta ξ)) = (2 * π * Complex.I * ⟪ξ, m⟫) • 𝓕⁻ (delta ξ) := by
  have hg : (fun x : E ↦ ((⟪x, m⟫ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [lineDerivOp_fourierInv_eq, smulLeftCLM_delta hg, smul_smul,
    FourierTransform.fourierInv_smul]

/-- **The derivatives of a plane wave of every order.** Differentiating the plane wave `𝓕⁻ δ_ξ`
in the directions `m₁, …, mₖ` multiplies it by `∏ᵢ 2πi ⟪ξ, mᵢ⟫`. -/
@[simp]
theorem iteratedLineDerivOp_fourierInv_delta {k : ℕ} (m : Fin k → E) (ξ : E) :
    ∂^{m} (𝓕⁻ (delta ξ)) = (∏ i, 2 * π * Complex.I * ⟪ξ, m i⟫) • 𝓕⁻ (delta ξ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, ih, LineDeriv.lineDerivOp_smul,
      lineDerivOp_fourierInv_delta, smul_smul, Fin.prod_univ_succ, mul_comm]
    simp only [Fin.tail]

/-- **Modulation shifts the frequency of a plane wave.** Multiplying the plane wave `𝓕⁻ δ_η` by
the plane wave `x ↦ 𝐞 ⟪x, ξ⟫` gives the plane wave `𝓕⁻ δ_{ξ + η}`. For `η = 0` this is the
plane wave `e_ξ` as the product of `e_ξ` and the constant `1`. -/
theorem smulLeftCLM_fourierChar_inner_fourierInv_delta (ξ η : E) :
    smulLeftCLM ℂ (fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) (𝓕⁻ (delta η)) = 𝓕⁻ (delta (ξ + η)) := by
  rw [fourierInv_delta, fourierInv_delta]
  ext f
  simp [smulLeftCLM_apply_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_fourierChar_inner ξ), inner_add_right,
    AddChar.map_add_eq_mul, mul_assoc, mul_left_comm]

end TemperedDistribution

namespace TauCeti

open TemperedDistribution

/-- The plane wave `x ↦ 𝐞 ⟪x, ξ⟫`, as an element of `L^∞`, is the tempered distribution
`𝓕⁻ δ_ξ`. -/
theorem toTemperedDistribution_toLp_fourierChar_inner (ξ : E) :
    (((memLp_top_fourierChar_inner ξ).toLp _ : Lp ℂ ∞ (volume : Measure E)) : 𝓢'(E, ℂ)) =
      𝓕⁻ (delta ξ) := by
  rw [MemLp.toTemperedDistribution_toLp _ (hasTemperateGrowth_fourierChar_inner ξ),
    fourierInv_delta]

/-- **The constant of Bernstein's inequality is at least `2π`.** Suppose that `C` is a constant in
Bernstein's inequality for one derivative in `L^∞` at a radius `R > 0`: every `f ∈ L^∞` whose
Fourier transform vanishes outside the closed ball of radius `R` has `∂_m f ∈ L^∞` with
`‖∂_m f‖_∞ ≤ C R ‖m‖ ‖f‖_∞`, as `TauCeti.exists_lineDerivOp_eq_and_norm_le_of_isVanishingOn_fourier`
provides. Then `2π ≤ C`: a plane wave `e_ξ` with `‖ξ‖ = R` has `∂_ξ e_ξ = 2πi R² e_ξ`. -/
theorem two_mul_pi_le_of_forall_lineDerivOp_eq_and_norm_le [Nontrivial E] {C R : ℝ} (hR : 0 < R)
    (hC : ∀ f : Lp ℂ ∞ (volume : Measure E),
      Distribution.IsVanishingOn (𝓕 (f : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ)) (closedBall 0 R)ᶜ → ∀ m : E,
      ∃ g : Lp ℂ ∞ (volume : Measure E), ∂_{m} (f : 𝓢'(E, ℂ)) = g ∧
        ‖g‖ ≤ C * R * ‖m‖ * ‖f‖) :
    2 * π ≤ C := by
  obtain ⟨ξ, hξ⟩ := exists_norm_eq E hR.le
  set f : Lp ℂ ∞ (volume : Measure E) := (memLp_top_fourierChar_inner ξ).toLp _
  have hf : (f : 𝓢'(E, ℂ)) = 𝓕⁻ (delta ξ) := toTemperedDistribution_toLp_fourierChar_inner ξ
  have hvan : Distribution.IsVanishingOn (𝓕 (f : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ)) (closedBall 0 R)ᶜ := by
    rw [hf, FourierTransform.fourier_fourierInv_eq]
    exact (isVanishingOn_delta ξ).mono <| Set.compl_subset_compl.2 <|
      Set.singleton_subset_iff.2 (by rw [mem_closedBall_zero_iff, hξ])
  obtain ⟨g, hg, hgC⟩ := hC f hvan ξ
  have hge : g = (2 * π * Complex.I * (R ^ 2 : ℝ)) • f := Lp.toTemperedDistribution_injective <| by
    dsimp only
    rw [← hg, Lp.toTemperedDistribution_smul, hf, lineDerivOp_fourierInv_delta,
      real_inner_self_eq_norm_sq, hξ]
  have hn : ‖2 * π * Complex.I * ((R ^ 2 : ℝ) : ℂ)‖ = 2 * π * R ^ 2 := by
    simp [abs_of_pos Real.pi_pos]
  rw [hge, norm_smul, norm_toLp_fourierChar_inner, hξ, hn] at hgC
  nlinarith [mul_pos hR hR]

/-! ### Sharpness of the reverse Bernstein inequality -/

variable {ι : Type*} [Fintype ι]

/-- A plane wave whose frequency has norm `R` has its spectrum in the annulus `R ≤ ‖ξ‖ ≤ B R`
when `1 ≤ B`. -/
private theorem isVanishingOn_fourier_toLp_fourierChar_inner {B R : ℝ} (hB : 1 ≤ B) {ξ : E}
    (hξ : ‖ξ‖ = R) :
    Distribution.IsVanishingOn
      (𝓕 (((memLp_top_fourierChar_inner ξ).toLp _ : Lp ℂ ∞ (volume : Measure E)) : 𝓢'(E, ℂ)) :
        𝓢'(E, ℂ)) (ball 0 R ∪ (closedBall 0 (B * R))ᶜ) := by
  rw [toTemperedDistribution_toLp_fourierChar_inner, FourierTransform.fourier_fourierInv_eq]
  refine (isVanishingOn_delta ξ).mono (Set.subset_compl_singleton_iff.2 ?_)
  rintro (hx | hx)
  · rw [mem_ball_zero_iff, hξ] at hx
    exact lt_irrefl _ hx
  · rw [Set.mem_compl_iff, mem_closedBall_zero_iff, hξ] at hx
    exact hx (le_mul_of_one_le_left (hξ ▸ norm_nonneg ξ) hB)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Along an orthonormal basis, the frequency `R • b i₀` has `∑ⱼ ‖2πi ⟪R • b i₀, b j⟫‖ = 2π R`. -/
private theorem _root_.OrthonormalBasis.sum_norm_two_mul_pi_mul_I_inner_smul
    (b : OrthonormalBasis ι ℝ E) {R : ℝ} (hR : 0 ≤ R) (i₀ : ι) :
    ∑ j, ‖2 * π * Complex.I * ⟪R • b i₀, b j⟫‖ = 2 * π * R := by
  classical
  simp [real_inner_smul_left, b.inner_eq_ite, apply_ite, abs_of_nonneg hR, abs_of_pos pi_pos]

/-- **The reverse Bernstein inequality for one derivative is sharp up to `2π`.** Let `b` be an
orthonormal basis of `E`, let `1 ≤ B` and `R > 0`, and suppose that `C` is a constant in the
reverse Bernstein inequality in `L^∞` on the annulus `R ≤ ‖ξ‖ ≤ B R`: every `f ∈ L^∞` whose Fourier
transform vanishes on the ball of radius `R` and outside the closed ball of radius `B R`, and whose
derivatives `∂_{bᵢ} f` are the `L^∞` functions `gᵢ`, has `‖f‖_∞ ≤ C R⁻¹ ∑ᵢ ‖gᵢ‖_∞`, as
`OrthonormalBasis.exists_norm_le_div_mul_sum_norm_of_lineDerivOp_eq` provides. Then
`(2π)⁻¹ ≤ C`: the plane wave `e_ξ` with `ξ = R bⱼ` has `∂_{bⱼ} e_ξ = 2πi R e_ξ` and
`∂_{bᵢ} e_ξ = 0` for `i ≠ j`. -/
theorem _root_.OrthonormalBasis.inv_two_mul_pi_le_of_forall_norm_le_div_mul_sum_norm
    [Nontrivial E] (b : OrthonormalBasis ι ℝ E) {B C R : ℝ} (hB : 1 ≤ B) (hR : 0 < R)
    (hC : ∀ (f : Lp ℂ ∞ (volume : Measure E)) (g : ι → Lp ℂ ∞ (volume : Measure E)),
      Distribution.IsVanishingOn (𝓕 (f : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
        (ball 0 R ∪ (closedBall 0 (B * R))ᶜ) →
      (∀ i, ∂_{b i} (f : 𝓢'(E, ℂ)) = g i) → ‖f‖ ≤ C / R * ∑ i, ‖g i‖) :
    (2 * π)⁻¹ ≤ C := by
  obtain ⟨i₀⟩ := b.toBasis.index_nonempty
  have hξ : ‖R • b i₀‖ = R := by simp [norm_smul, abs_of_pos hR]
  set f : Lp ℂ ∞ (volume : Measure E) := (memLp_top_fourierChar_inner (R • b i₀)).toLp _
  have hf : (f : 𝓢'(E, ℂ)) = 𝓕⁻ (delta (R • b i₀)) :=
    toTemperedDistribution_toLp_fourierChar_inner _
  have hf₁ : ‖f‖ = 1 := norm_toLp_fourierChar_inner _
  have h := hC f (fun j ↦ (2 * π * Complex.I * ⟪R • b i₀, b j⟫) • f)
    (isVanishingOn_fourier_toLp_fourierChar_inner hB hξ) fun j ↦ by
      rw [Lp.toTemperedDistribution_smul, hf, lineDerivOp_fourierInv_delta]
  simp_rw [norm_smul, hf₁, mul_one, b.sum_norm_two_mul_pi_mul_I_inner_smul hR.le] at h
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  calc 1 ≤ C / R * (2 * π * R) := h
    _ = 2 * π * C := by field_simp

/-- **The reverse Bernstein inequality is sharp up to `2π`.** Let `b` be an orthonormal basis of
`E`, let `1 ≤ B`, `R > 0` and `k ≠ 0`, and suppose that `C ≥ 0` is a constant in the reverse
Bernstein inequality of order `k` in `L^∞` on the annulus `R ≤ ‖ξ‖ ≤ B R`: every `f ∈ L^∞` whose
Fourier transform vanishes on the ball of radius `R` and outside the closed ball of radius `B R`,
and whose derivatives `∂_{b_{i₀}} ⋯ ∂_{b_{iₖ₋₁}} f` are the `L^∞` functions `gᵢ` for
`i : Fin k → ι`, has `‖f‖_∞ ≤ (C / R) ^ k ∑ᵢ ‖gᵢ‖_∞`, as
`OrthonormalBasis.exists_norm_le_div_pow_mul_sum_norm_of_iteratedLineDerivOp_eq` provides. Then
`(2π)⁻¹ ≤ C`: for the plane wave `e_ξ` with `ξ = R bⱼ` the only nonzero derivative of order `k`
along `b` is `∂_{bⱼ}ᵏ e_ξ = (2πi R) ^ k e_ξ`. -/
theorem _root_.OrthonormalBasis.inv_two_mul_pi_le_of_forall_norm_le_div_pow_mul_sum_norm
    [Nontrivial E] (b : OrthonormalBasis ι ℝ E) {B C R : ℝ} {k : ℕ} (hB : 1 ≤ B) (hC₀ : 0 ≤ C)
    (hk : k ≠ 0) (hR : 0 < R)
    (hC : ∀ (f : Lp ℂ ∞ (volume : Measure E)) (g : (Fin k → ι) → Lp ℂ ∞ (volume : Measure E)),
      Distribution.IsVanishingOn (𝓕 (f : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
        (ball 0 R ∪ (closedBall 0 (B * R))ᶜ) →
      (∀ i, ∂^{⇑b ∘ i} (f : 𝓢'(E, ℂ)) = g i) → ‖f‖ ≤ (C / R) ^ k * ∑ i, ‖g i‖) :
    (2 * π)⁻¹ ≤ C := by
  obtain ⟨i₀⟩ := b.toBasis.index_nonempty
  have hξ : ‖R • b i₀‖ = R := by simp [norm_smul, abs_of_pos hR]
  set f : Lp ℂ ∞ (volume : Measure E) := (memLp_top_fourierChar_inner (R • b i₀)).toLp _
  have hf : (f : 𝓢'(E, ℂ)) = 𝓕⁻ (delta (R • b i₀)) :=
    toTemperedDistribution_toLp_fourierChar_inner _
  have hf₁ : ‖f‖ = 1 := norm_toLp_fourierChar_inner _
  have h := hC f (fun i ↦ (∏ j, 2 * π * Complex.I * ⟪R • b i₀, b (i j)⟫) • f)
    (isVanishingOn_fourier_toLp_fourierChar_inner hB hξ) fun i ↦ by
      rw [Lp.toTemperedDistribution_smul, hf, iteratedLineDerivOp_fourierInv_delta]
      simp only [Function.comp_apply]
  simp_rw [norm_smul, hf₁, mul_one, norm_prod] at h
  -- `∑ᵢ ∏ⱼ ‖cᵢⱼ‖ = (∑ⱼ ‖2πi ⟪R • b i₀, b j⟫‖) ^ k = (2π R) ^ k`.
  rw [← Fintype.sum_pow (fun j ↦ ‖2 * π * Complex.I * ⟪R • b i₀, b j⟫‖),
    b.sum_norm_two_mul_pi_mul_I_inner_smul hR.le, ← mul_pow] at h
  rw [inv_le_iff_one_le_mul₀' (by positivity), ← one_le_pow_iff_of_nonneg (by positivity) hk]
  calc 1 ≤ (C / R * (2 * π * R)) ^ k := h
    _ = (2 * π * C) ^ k := by field_simp

end TauCeti
