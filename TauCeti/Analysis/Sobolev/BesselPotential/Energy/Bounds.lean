/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakLaplacianLp
public import TauCeti.Analysis.Sobolev.BesselPotential.Energy.Basic
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Fourier.Laplacian.Symbol
import TauCeti.Analysis.PDE.HeatKernel.WeakHessian
import TauCeti.Analysis.Sobolev.BesselPotential.FourierWeight
import TauCeti.Analysis.Sobolev.BesselPotential.Holder
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
import TauCeti.Analysis.Sobolev.BesselPotential.TameProduct
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Linfty.Basic

/-!
# Bounds on the `Hˢ` energy of real fields

Two bounds on the `Hˢ` energies `TauCeti.besselEnergy` of real square-integrable fields
`f : E → X`, with `E` a finite-dimensional real inner product space and `X` a real Hilbert space.

* **The `H²` energy from the Laplacian** (`TauCeti.besselEnergy_two_le`): if `X` is
  finite-dimensional, `f` has an `L²` gradient and its distributional Laplacian `Δf` lies in `L²`,
  then
  `‖f‖²_{H²} ≤ 2 ‖f‖₂² + 2 (2π)⁻⁴ ‖Δf‖₂²`. On the Fourier side `Δf` is `-(2π‖ξ‖)²` times `f̂`,
  which is proved from the weak Hessian of `f` given by
  `TauCeti.HasWeakFDerivOn.exists_hasWeakFDerivOn_of_mem_graph_weakLaplacianLp`.
* **The tame product estimate** (`TauCeti.exists_besselEnergy_le_mul`): for `0 < s` and
  `dim E / 2 < σ` there is a constant `C` with `‖⟪e, f⟫ f‖²_{Hˢ} ≤ C ‖f‖²_{H^σ} ‖f‖²_{Hˢ}` for every
  `e ∈ X` with `‖e‖ ≤ 1`. It combines the Kato–Ponce estimate
  `‖u v‖_{Hˢ} ≤ C (‖u‖_∞ ‖v‖_{Hˢ} + ‖u‖_{Hˢ} ‖v‖_∞)`
  (`TemperedDistribution.exists_norm_toBesselPotentialSpace_smul_le`) with the embedding
  `H^σ ⊆ L^∞` (`BesselPotentialSpace.exists_forall_ae_norm_inclusionLp_le`), applied to the
  complexifications of `⟪e, f⟫` and `f`.

These are the estimates of the nonlinear term `u ⊗ u` of the Navier–Stokes equations in `Hˢ`.

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Filter Module TemperedDistribution
open scoped ENNReal NNReal FourierTransform SchwartzMap LineDeriv Laplacian RealInnerProductSpace
  BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- A field of vanishing energy of any real order `s` is zero: the weight `(1 + ‖ξ‖²)ˢ` is positive,
so the Fourier transform of the complexification vanishes almost everywhere. -/
theorem eq_zero_of_besselEnergy_eq_zero {s : ℝ} {f : Lp X 2 (volume : Measure E)}
    (h : besselEnergy s f = 0) : f = 0 := by
  have h₀ : besselEnergy 0 f = 0 := by
    rw [besselEnergy_def, lintegral_eq_zero_iff' (by fun_prop)] at h ⊢
    filter_upwards [h] with ξ hξ
    rw [Pi.zero_apply, mul_eq_zero] at hξ ⊢
    exact .inr (hξ.resolve_left (by rw [ENNReal.ofReal_eq_zero, not_le]; positivity))
  rw [Lp.besselEnergy_zero_left, pow_eq_zero_iff two_ne_zero] at h₀
  exact eNorm_eq_zero.1 h₀

/-! ### The `H²` energy and the Laplacian -/

/-- On the Fourier side the distributional Laplacian of a real field with an `L²` gradient and an
`L²` Laplacian `g` is multiplication by `-(2π‖ξ‖)²`. -/
private theorem laplacian_compLpₗᵢ_complexificationOfRealₗᵢ_eq [FiniteDimensional ℝ X]
    {f g : Lp X 2 (volume : Measure E)} {D : Lp (E →L[ℝ] X) 2 (volume : Measure E)}
    (hD : HasWeakFDerivOn volume ⊤ f D) (hfg : (f, g) ∈ (weakLaplacianLp E X 2).graph) :
    Δ (Lp.toTemperedDistribution ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume f)) =
      Lp.toTemperedDistribution ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume g) := by
  obtain ⟨V, hV, hVm, htr⟩ := hD.exists_hasWeakFDerivOn_of_mem_graph_weakLaplacianLp .rfl hfg
  set b := stdOrthonormalBasis ℝ E
  rw [TemperedDistribution.laplacian_eq_sum b, ← LinearIsometry.toContinuousLinearMap_compLp]
  simp only [hD.lineDerivOp_toTemperedDistribution_compLp_eq (Lp.memLp D) _, Lp.toLp_coeFn,
    hV.lineDerivOp_toTemperedDistribution_compLp_eq hVm]
  simp only [← Lp.toTemperedDistributionCLM_apply]
  rw [← map_sum]
  congr 1
  refine Lp.ext ((coeFn_sum_compLp _ _).trans ?_)
  filter_upwards [MemLp.coeFn_toLp (E := E →L[ℝ] E →L[ℝ] X) hVm, htr b,
    (WithLp.complexificationOfRealₗᵢ X).coeFn_compLpₗᵢ g] with x h₄ h₅ h₆
  rw [h₆, ← h₅, h₄, map_sum]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    LinearIsometry.coe_toContinuousLinearMap]

/-- **The `H²` energy from the Laplacian.** If a real field `f ∈ L²` with values in a
finite-dimensional real Hilbert space has an `L²` gradient and its distributional Laplacian `g`
lies in `L²`, then `‖f‖²_{H²} ≤ 2 ‖f‖₂² + 2 (2π)⁻⁴ ‖g‖₂²`. -/
theorem besselEnergy_two_le [FiniteDimensional ℝ X] {f g : Lp X 2 (volume : Measure E)}
    {D : Lp (E →L[ℝ] X) 2 (volume : Measure E)} (hD : HasWeakFDerivOn volume ⊤ f D)
    (hfg : (f, g) ∈ (weakLaplacianLp E X 2).graph) :
    besselEnergy 2 f ≤ 2 * ‖f‖ₑ ^ 2 + ENNReal.ofReal (2 / (2 * π) ^ 4) * ‖g‖ₑ ^ 2 := by
  have hF := (Lp.laplacian_toTemperedDistribution_eq_iff _ _).1
    (laplacian_compLpₗᵢ_complexificationOfRealₗᵢ_eq hD hfg)
  rw [← Lp.besselEnergy_zero_left f, ← Lp.besselEnergy_zero_left g, besselEnergy_def,
    besselEnergy_def, besselEnergy_def, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [hF] with ξ hξ
  have hsym : ‖((laplacianSymbol ξ : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (4 * π ^ 2 * ‖ξ‖ ^ 2) := by
    rw [← ofReal_norm, Complex.norm_real, laplacianSymbol_apply, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)]
  have key (e : ℝ≥0∞) : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (2 : ℝ)) * e ^ 2 ≤ 2 * e ^ 2 +
      ENNReal.ofReal (2 / (2 * π) ^ 4) * (ENNReal.ofReal (4 * π ^ 2 * ‖ξ‖ ^ 2) * e) ^ 2 := by
    -- The weights: `(1 + ‖ξ‖²)² ≤ 2 + 2 (2π)⁻⁴ (4π²‖ξ‖²)²`.
    have hweight : (1 + ‖ξ‖ ^ 2) ^ (2 : ℝ) ≤
        2 + 2 / (2 * π) ^ 4 * (4 * π ^ 2 * ‖ξ‖ ^ 2) ^ 2 := by
      have h : 2 / (2 * π) ^ 4 * (4 * π ^ 2 * ‖ξ‖ ^ 2) ^ 2 = 2 * (‖ξ‖ ^ 2) ^ 2 := by
        field_simp
        ring
      rw [rpow_two, h]
      nlinarith [sq_nonneg (1 - ‖ξ‖ ^ 2)]
    calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (2 : ℝ)) * e ^ 2
        ≤ ENNReal.ofReal (2 + 2 / (2 * π) ^ 4 * (4 * π ^ 2 * ‖ξ‖ ^ 2) ^ 2) * e ^ 2 := by
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, add_mul, mul_assoc,
            mul_pow (ENNReal.ofReal _) e]
  rw [hξ, eNorm_smul, hsym, rpow_zero, ENNReal.ofReal_one, one_mul, one_mul]
  exact key _

/-! ### The tame product estimate -/

/-- The complexified component `⟪e, f⟫` of a real field `f` whose complexification lies in `Hˢ`
lies in `Hˢ`, with norm at most that of `f` when `‖e‖ ≤ 1`. -/
private theorem exists_memSobolev_component {s : ℝ} {f : Lp X 2 (volume : Measure E)}
    (hf : MemSobolev s 2
      (Lp.toTemperedDistribution ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume f)))
    {e : X} (he : ‖e‖ ≤ 1) :
    ∃ hu : MemSobolev s 2 (Lp.toTemperedDistribution
        ((Complex.ofRealCLM ∘L innerSL ℝ e).compLp f : Lp ℂ 2 (volume : Measure E))),
      ‖hu.toBesselPotentialSpace‖ ≤ ‖hf.toBesselPotentialSpace‖ := by
  set T := BesselPotentialSpace.postcomp E s 2 (innerSL ℂ (WithLp.complexificationOfRealₗᵢ X e))
  have hw : (T hf.toBesselPotentialSpace).toDistr = Lp.toTemperedDistribution
      ((Complex.ofRealCLM ∘L innerSL ℝ e).compLp f : Lp ℂ 2 (volume : Measure E)) :=
    BesselPotentialSpace.toDistr_postcomp_innerSL_complexificationOfRealₗᵢ
      (by
        rw [MemSobolev.toBesselPotentialSpace_toDistr,
          ← LinearIsometry.toContinuousLinearMap_compLp]) e
  have hu := hw ▸ (T hf.toBesselPotentialSpace).memSobolev_toDistr
  refine ⟨hu, ?_⟩
  have hT : hu.toBesselPotentialSpace = T hf.toBesselPotentialSpace :=
    BesselPotentialSpace.ext (by rw [MemSobolev.toBesselPotentialSpace_toDistr, hw])
  rw [hT]
  calc ‖T hf.toBesselPotentialSpace‖ ≤ ‖T‖ * ‖hf.toBesselPotentialSpace‖ := T.le_opNorm _
    _ ≤ 1 * ‖hf.toBesselPotentialSpace‖ := by
        gcongr
        exact (BesselPotentialSpace.norm_postcomp_innerSL_complexificationOfRealₗᵢ_le e).trans he
    _ = ‖hf.toBesselPotentialSpace‖ := one_mul _

omit [CompleteSpace X] in
/-- The complexification of `P = ⟪e, f⟫ f` is the product of the complexified component `⟪e, f⟫`
with any function equal almost everywhere to the complexification of `f`. -/
private theorem compLpₗᵢ_complexificationOfRealₗᵢ_eq_smul {e : X}
    {f P : Lp X 2 (volume : Measure E)} (hP : P =ᵐ[volume] (fun x ↦ ⟪e, f x⟫ • f x))
    {g : Lp (WithLp 2 (Complexification X)) ∞ (volume : Measure E)}
    (hg : (WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume f =ᵐ[volume] g) :
    (WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume P =
      ((Complex.ofRealCLM ∘L innerSL ℝ e).compLp f : Lp ℂ 2 (volume : Measure E)) • g := by
  refine Lp.ext ?_
  filter_upwards [(WithLp.complexificationOfRealₗᵢ X).coeFn_compLpₗᵢ P,
    Lp.coeFn_lpSMul (r := 2) ((Complex.ofRealCLM ∘L innerSL ℝ e).compLp f :
      Lp ℂ 2 (volume : Measure E)) g, hP,
    (Complex.ofRealCLM ∘L innerSL ℝ e).coeFn_compLp f, hg,
    (WithLp.complexificationOfRealₗᵢ X).coeFn_compLpₗᵢ f] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, Pi.smul_apply', ← h₅, h₄, h₆, h₃, map_smul]
  simp [Complex.coe_smul]

/-- The tame product estimate for fields of finite energy. -/
private theorem exists_besselEnergy_le_mul_aux {s σ : ℝ} (hs : 0 < s)
    (hσ : finrank ℝ E / 2 < σ) (hσ0 : 0 ≤ σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : X), ‖e‖ ≤ 1 → ∀ {f P : Lp X 2 (volume : Measure E)},
      P =ᵐ[volume] (fun x ↦ ⟪e, f x⟫ • f x) → besselEnergy s f ≠ ∞ → besselEnergy σ f ≠ ∞ →
        besselEnergy s P ≤ ENNReal.ofReal C * besselEnergy σ f * besselEnergy s f := by
  obtain ⟨Ce, hCe0, hCe⟩ := BesselPotentialSpace.exists_forall_ae_norm_inclusionLp_le
    (E := E) (F := WithLp 2 (Complexification X)) (p := 2) hσ0 (by simpa using hσ)
  obtain ⟨Ct, hCt0, hCt⟩ := exists_norm_toBesselPotentialSpace_smul_le
    (E := E) (H := WithLp 2 (Complexification X)) hs
  refine ⟨(2 * Ct * Ce) ^ 2 + 1, by positivity, fun e he f P hP hfs hfσ ↦ ?_⟩
  have hvs := (besselEnergy_ne_top_iff_memSobolev hs.le f).1 hfs
  have hvσ := (besselEnergy_ne_top_iff_memSobolev hσ0 f).1 hfσ
  set N := ‖hvs.toBesselPotentialSpace‖
  set M := Ce * ‖hvσ.toBesselPotentialSpace‖
  -- `L^∞` bounds from `H^σ ⊆ L^∞`, for `f` and its component `⟪e, f⟫`.
  have hbd : ∀ᵐ x, ‖(WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ 2 volume f x‖ ≤ M := by
    have h := hCe hvσ.toBesselPotentialSpace
    rwa [(BesselPotentialSpace.inclusionLp_eq_iff hσ0).2
      hvσ.toBesselPotentialSpace_toDistr.symm] at h
  have hubd : ∀ᵐ x, ‖((Complex.ofRealCLM ∘L innerSL ℝ e).compLp f :
      Lp ℂ 2 (volume : Measure E)) x‖ ≤ M := by
    filter_upwards [(Complex.ofRealCLM ∘L innerSL ℝ e).coeFn_compLp f, hbd,
      (WithLp.complexificationOfRealₗᵢ X).coeFn_compLpₗᵢ f] with x h₁ h₂ h₃
    rw [h₃, LinearIsometry.norm_map] at h₂
    rw [h₁, ContinuousLinearMap.comp_apply, innerSL_apply_apply, Complex.ofRealCLM_apply,
      Complex.norm_real, Real.norm_eq_abs]
    calc |⟪e, f x⟫| ≤ ‖e‖ * ‖f x‖ := abs_real_inner_le_norm e (f x)
      _ ≤ 1 * ‖f x‖ := by gcongr
      _ ≤ M := by rwa [one_mul]
  have hM : 0 ≤ M := by positivity
  obtain ⟨g, hg, hgn⟩ := exists_ae_eq_norm_le hM hbd
  obtain ⟨v, hv, hvn⟩ := exists_ae_eq_norm_le hM hubd
  obtain ⟨hu, hun⟩ := exists_memSobolev_component hvs he
  -- The Kato–Ponce estimate.
  have hle : ‖(hu.smul_of_ae_eq hs hvs hv hg).toBesselPotentialSpace‖ ≤ 2 * Ct * M * N := by
    refine (hCt hu hvs hv hg).trans ?_
    calc Ct * (‖v‖ * N + ‖hu.toBesselPotentialSpace‖ * ‖g‖) ≤ Ct * (M * N + N * M) := by
          gcongr
      _ = 2 * Ct * M * N := by ring
  calc besselEnergy s P
      = ENNReal.ofReal (‖(hu.smul_of_ae_eq hs hvs hv hg).toBesselPotentialSpace‖ ^ 2) := by
        rw [besselEnergy_def, compLpₗᵢ_complexificationOfRealₗᵢ_eq_smul hP hg,
          ← MemSobolev.ofReal_norm_toBesselPotentialSpace_sq hs.le]
    _ ≤ ENNReal.ofReal (((2 * Ct * Ce) ^ 2 + 1) * ‖hvσ.toBesselPotentialSpace‖ ^ 2 * N ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_)
        have : (2 * Ct * M * N) ^ 2 =
            (2 * Ct * Ce) ^ 2 * ‖hvσ.toBesselPotentialSpace‖ ^ 2 * N ^ 2 := by ring
        rw [this]
        gcongr
        linarith
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          besselEnergy_eq_ofReal_norm_sq hσ0 hvσ, besselEnergy_eq_ofReal_norm_sq hs.le hvs]

/-- **The tame product estimate for the energies.** Let `0 < s` and `dim E / 2 < σ`. There is a
constant `C` such that for every `e ∈ X` with `‖e‖ ≤ 1` and every real field `f ∈ L²` with
`‖f‖_{H^σ} < ∞`, every `P ∈ L²` equal almost everywhere to `⟪e, f⟫ f` has
`‖P‖²_{Hˢ} ≤ C ‖f‖²_{H^σ} ‖f‖²_{Hˢ}`. -/
theorem exists_besselEnergy_le_mul {s σ : ℝ} (hs : 0 < s) (hσ : finrank ℝ E / 2 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : X), ‖e‖ ≤ 1 → ∀ {f P : Lp X 2 (volume : Measure E)},
      P =ᵐ[volume] (fun x ↦ ⟪e, f x⟫ • f x) → besselEnergy σ f ≠ ∞ →
        besselEnergy s P ≤ ENNReal.ofReal C * besselEnergy σ f * besselEnergy s f := by
  have hσ0 : 0 ≤ σ := (by positivity : (0 : ℝ) ≤ finrank ℝ E / 2).trans hσ.le
  obtain ⟨C, hC, hCP⟩ := exists_besselEnergy_le_mul_aux (X := X) hs hσ hσ0
  refine ⟨C, hC, fun e he f P hP hfσ ↦ ?_⟩
  by_cases hfs : besselEnergy s f = ∞
  · by_cases h0 : besselEnergy σ f = 0
    · obtain rfl := eq_zero_of_besselEnergy_eq_zero h0
      have hP0 : P = 0 := Lp.ext <| by
        filter_upwards [hP, Lp.coeFn_zero X 2 (volume : Measure E)] with x h₁ h₂
        rw [h₁, h₂]
        simp
      rw [hP0, besselEnergy_zero_right]
      exact bot_le
    · rw [hfs, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.2 hC).ne' h0)]
      exact le_top
  · exact hCP e he hP hfs hfσ

end TauCeti
