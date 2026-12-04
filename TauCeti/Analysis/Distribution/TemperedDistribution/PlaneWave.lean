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

## Main declarations

* `TemperedDistribution.fourierInv_delta`: the inverse Fourier transform of `δ_ξ` is the plane
  wave `e_ξ`.
* `TemperedDistribution.fourierInv_delta_ne_zero`: the plane wave `𝓕⁻ δ_ξ` is nonzero.
* `TemperedDistribution.littlewoodPaleyBlock_fourierInv_delta_of_le_norm_of_norm_le`: a plane wave
  of dyadic frequency `2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn` is its own block `Δ_{j+1}`.
* `TemperedDistribution.homogeneousLittlewoodPaleyBlock_toTemperedDistribution_volume`: the
  homogeneous blocks of the constant `1` vanish.
* `TemperedDistribution.lineDerivOp_fourierInv_delta`: the derivatives of a plane wave.
* `TemperedDistribution.smulLeftCLM_fourierChar_inner_fourierInv_delta`: modulation by `e_ξ` maps
  the plane wave `e_η` to `e_{ξ + η}`.
* `TauCeti.two_mul_pi_le_of_forall_lineDerivOp_eq_and_norm_le`: the constant of Bernstein's
  inequality for one derivative in `L^∞` is at least `2π`.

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

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The Dirac mass is nonzero.** The distribution `δ_ξ` does not vanish on a compactly supported
test function equal to `1` at `ξ`. -/
theorem delta_ne_zero (ξ : E) : delta ξ ≠ 0 := by
  intro h
  let φ : ContDiffBump ξ := ⟨1, 2, one_pos, one_lt_two⟩
  let f : 𝓢(E, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  have hf : f ξ = 1 := by
    -- The `simps` lemma `HasCompactSupport.toSchwartzMap_toFun` is stated for the `toFun` field,
    -- not for the coercion `⇑f`, so `simp` does not fire on `f ξ`; the `show` matches it up to
    -- unfolding the coercion and the composition `Complex.ofReal ∘ φ`.
    rw [show f ξ = (φ ξ : ℂ) from HasCompactSupport.toSchwartzMap_toFun _ _ ξ,
      φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le), Complex.ofReal_one]
  have h0 := congrArg (· f) h
  rw [delta_apply, hf] at h0
  exact one_ne_zero h0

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

/-- **The derivatives of a plane wave.** Differentiating the plane wave `𝓕⁻ δ_ξ` in the direction
`m` multiplies it by `2πi ⟪ξ, m⟫`. -/
@[simp]
theorem lineDerivOp_fourierInv_delta (m ξ : E) :
    ∂_{m} (𝓕⁻ (delta ξ)) = (2 * π * Complex.I * ⟪ξ, m⟫) • 𝓕⁻ (delta ξ) := by
  have hg : (fun x : E ↦ ((⟪x, m⟫ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [lineDerivOp_fourierInv_eq, smulLeftCLM_delta hg, smul_smul,
    FourierTransform.fourierInv_smul]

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

end TauCeti
