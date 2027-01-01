/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal.Dyadic
public import TauCeti.Analysis.Sobolev.Homogeneous.Basic
import TauCeti.Analysis.Fourier.Bernstein
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.LittlewoodPaley.HomogeneousSobolev
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# The refined and inverse Sobolev inequalities

In dimension d ≥ 3, the critical Lebesgue norm of a square-integrable function in the
homogeneous Sobolev space of order one is controlled by that
seminorm and the supremum of its weighted Littlewood–Paley blocks. Inverting
this estimate shows that a function whose critical Lebesgue norm is bounded away from zero has a
large Littlewood–Paley block at some scale and some point. This is the starting point for the
extraction of profiles.

## Main results

* TauCeti.exists_eLpNorm_le_refined_sobolev: the refined Sobolev inequality.
* TauCeti.exists_inverse_sobolev: the inverse Sobolev inequality.

## References

* P. Gérard, Y. Meyer, F. Oru, *Inégalités de Sobolev précisées*, Séminaire Équations aux dérivées
  partielles (Polytechnique), 1996–1997, exp. no. 4, Théorème 2.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory FourierTransform Filter
open scoped ENNReal NNReal FourierTransform

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The continuous representative of the j-th homogeneous Littlewood–Paley block of a
square-integrable function, given by the inverse Fourier integral of its multiplied Fourier
transform. -/
def littlewoodPaleyContinuousRep (φ : ContDiffBump (0 : V)) (j : ℤ)
    (f : Lp ℂ 2 (volume : Measure V)) (x : V) : ℂ :=
  𝓕⁻ (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) • (𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ) x

theorem littlewoodPaleyContinuousRep_apply (φ : ContDiffBump (0 : V)) (j : ℤ)
    (f : Lp ℂ 2 (volume : Measure V)) (x : V) :
    littlewoodPaleyContinuousRep φ j f x =
      𝓕⁻ (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) • (𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ) x :=
  (rfl)

/-- The Fourier transform of a square-integrable function, multiplied by a Littlewood–Paley
symbol, is integrable. -/
theorem _root_.ContDiffBump.integrable_littlewoodPaley_smul_fourier
    (φ : ContDiffBump (0 : V)) (j : ℤ)
    (f : Lp ℂ 2 (volume : Measure V)) :
    Integrable (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) •
      (𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ) volume :=
  memLp_one_iff_integrable.1
    ((φ.memLp_ofReal_littlewoodPaley j 2 (by simp)).smul (r := 1) (Lp.memLp _))

/-- The Littlewood–Paley multiplier agrees almost everywhere with its continuous representative. -/
theorem _root_.MeasureTheory.Lp.coeFn_fourierMultiplierCLM_littlewoodPaley
    (φ : ContDiffBump (0 : V)) (j : ℤ)
    {m : Lp ℂ ∞ (volume : Measure V)}
    (hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (f : Lp ℂ 2 (volume : Measure V)) :
    Lp.fourierMultiplierCLM ℂ m f =ᵐ[volume] littlewoodPaleyContinuousRep φ j f :=
  Lp.coeFn_fourierMultiplierCLM_of_integrable hm
    (ContDiffBump.integrable_littlewoodPaley_smul_fourier φ j f)

@[fun_prop]
theorem continuous_littlewoodPaleyContinuousRep (φ : ContDiffBump (0 : V)) (j : ℤ)
    (f : Lp ℂ 2 (volume : Measure V)) :
    Continuous (littlewoodPaleyContinuousRep φ j f) :=
  (ContDiffBump.integrable_littlewoodPaley_smul_fourier φ j f).continuous_fourierInv

private theorem exists_iSup_weighted_eNorm_littlewoodPaleyContinuousRep_le
    (φ : ContDiffBump (0 : V)) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure V)) (A : ℝ),
      Lp.eHomogeneousSobolevNorm f 1 ≤ ENNReal.ofReal A →
      (⨆ (j : ℤ) (x : V), ENNReal.ofReal
        (((2 : ℝ) ^ j) ^ (-(((Module.finrank ℝ V : ℝ) - 2) / 2)) *
          ‖littlewoodPaleyContinuousRep φ j f x‖)) ≤ C * ENNReal.ofReal A := by
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  obtain ⟨CB, hCB⟩ := φ.exists_eLpNorm_fourierMultiplierCLM_littlewoodPaley_le
    (F := ℂ) (p := 2) (q := ∞) (by norm_num) le_top
  obtain ⟨CS, hCS⟩ := φ.exists_tsum_sq_rpow_le_mul_eHomogeneousSobolevNorm (F := ℂ) 1
  refine ⟨CB * CS, fun f A hA ↦ iSup_le fun j ↦ iSup_le fun x ↦ ?_⟩
  let m : ℤ → Lp ℂ ∞ (volume : Measure V) := fun i ↦
    (φ.memLp_ofReal_littlewoodPaley i ∞ (by simp)).toLp _
  have hm (i : ℤ) : m i =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley i ξ : ℂ) := MemLp.coeFn_toLp _
  let P := Lp.fourierMultiplierCLM ℂ (m j) f
  have hP : P =ᵐ[volume] littlewoodPaleyContinuousRep φ j f :=
    MeasureTheory.Lp.coeFn_fourierMultiplierCLM_littlewoodPaley φ j (hm j) f
  have hpt : ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ≤ eLpNorm P ∞ volume := by
    rw [eLpNorm_congr_ae hP]
    exact (continuous_littlewoodPaleyContinuousRep φ j f).continuousAt.eNorm_le_eLpNorm_top
  have hB := hCB j (m j) (hm j) f
  have hS : ENNReal.ofReal (((2 : ℝ) ^ j) ^ (1 : ℝ)) * ‖P‖ₑ ≤ CS * ENNReal.ofReal A := by
    calc ENNReal.ofReal (((2 : ℝ) ^ j) ^ (1 : ℝ)) * ‖P‖ₑ
        = ((ENNReal.ofReal (((2 : ℝ) ^ j) ^ (1 : ℝ)) * ‖P‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) :=
          (ENNReal.pow_rpow_inv_natCast (n := 2) (by norm_num) _).symm
      _ ≤ (∑' i : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ i) ^ (1 : ℝ)) *
            ‖Lp.fourierMultiplierCLM ℂ (m i) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) :=
          ENNReal.rpow_le_rpow (le_tsum (f := fun i : ℤ ↦
            (ENNReal.ofReal (((2 : ℝ) ^ i) ^ (1 : ℝ)) *
              ‖Lp.fourierMultiplierCLM ℂ (m i) f‖ₑ) ^ 2) j) (by norm_num)
      _ ≤ CS * Lp.eHomogeneousSobolevNorm f 1 := hCS m hm f
      _ ≤ CS * ENNReal.ofReal A := by gcongr
  have hexp : (2 : ℝ≥0∞).toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹ = (1 / 2 : ℝ) := by norm_num
  rw [hexp] at hB
  have hexp' : d * (1 / 2 : ℝ) + -((d - 2) / 2) = 1 := by ring
  rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
  calc ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-((d - 2) / 2))) *
        ‖littlewoodPaleyContinuousRep φ j f x‖ₑ
      ≤ ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-((d - 2) / 2))) *
        (CB * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (d * (1 / 2 : ℝ))) * ‖P‖ₑ) := by
          gcongr
          rw [Lp.eNorm_def]
          exact hpt.trans hB
    _ = CB * (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (1 : ℝ)) * ‖P‖ₑ) := by
          calc ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-((d - 2) / 2))) *
              (CB * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (d * (1 / 2 : ℝ))) * ‖P‖ₑ)
              = CB * ((ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-((d - 2) / 2))) *
                ENNReal.ofReal (((2 : ℝ) ^ j) ^ (d * (1 / 2 : ℝ)))) * ‖P‖ₑ) := by ac_rfl
            _ = CB * (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (1 : ℝ)) * ‖P‖ₑ) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity),
                add_comm, hexp']
    _ ≤ CB * (CS * ENNReal.ofReal A) := by gcongr
    _ = (CB * CS : ℝ≥0) * ENNReal.ofReal A := by push_cast; ring

private theorem two_rpow_mul_eNorm_littlewoodPaleyContinuousRep_sq_le
    (φ : ContDiffBump (0 : V)) (f : Lp ℂ 2 (volume : Measure V)) (j : ℤ) (x : V) :
    (2 : ℝ≥0∞) ^ ((j : ℝ) * (-((Module.finrank ℝ V : ℝ) - 2))) *
        ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2 ≤
      (⨆ (j : ℤ) (x : V), ENNReal.ofReal
      (((2 : ℝ) ^ j) ^ (-(((Module.finrank ℝ V : ℝ) - 2) / 2)) *
        ‖littlewoodPaleyContinuousRep φ j f x‖)) ^ 2 := by
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  set B := ⨆ (j : ℤ) (x : V), ENNReal.ofReal
    (((2 : ℝ) ^ j) ^ (-((d - 2) / 2)) * ‖littlewoodPaleyContinuousRep φ j f x‖)
  set β : ℝ := d - 2
  have hj : ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-((d - 2) / 2)) *
      ‖littlewoodPaleyContinuousRep φ j f x‖) ≤ B :=
    le_iSup_of_le j (le_iSup (fun y : V ↦ ENNReal.ofReal
      (((2 : ℝ) ^ j) ^ (-((d - 2) / 2)) * ‖littlewoodPaleyContinuousRep φ j f y‖)) x)
  rw [ENNReal.ofReal_mul (by positivity), ofReal_norm, ENNReal.ofReal_two_zpow_rpow] at hj
  have h := pow_le_pow_left hj 2
  rw [mul_pow, ← ENNReal.rpow_natCast ((2 : ℝ≥0∞) ^ _), ← ENNReal.rpow_mul] at h
  convert h using 2
  congr 1
  push_cast
  dsimp only [β]
  ring
private theorem rpow_le_of_div_sq_le {d : ℝ} (hd : 3 ≤ d) {S T K B : ℝ≥0∞}
    (hB0 : B ≠ 0) (hBt : B ≠ ∞)
    (h : S / B ^ 2 ≤ K * (T / B ^ 2) ^ (d / (d - 2))⁻¹) :
    S ^ (d / (d - 2)) ≤ K ^ (d / (d - 2)) * B ^ (4 / (d - 2)) * T := by
  have hdm : 0 < d - 2 := by linarith
  set θ : ℝ := d / (d - 2) with hθdef
  have hθ0 : 0 < θ := div_pos (by linarith) hdm
  have hB2 : B ^ 2 ≠ 0 := pow_ne_zero _ hB0
  have hB2t : B ^ 2 ≠ ∞ := ENNReal.pow_ne_top hBt
  have hpow := ENNReal.rpow_le_rpow h hθ0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ hθ0.ne', ENNReal.rpow_one,
    ENNReal.div_rpow_of_nonneg _ _ hθ0.le] at hpow
  have hpowB0 : (B ^ 2) ^ θ ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    simp [hB2, hB2t]
  have hpowBt : (B ^ 2) ^ θ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg'
    (pos_iff_ne_zero.2 hB2) hB2t
  rw [ENNReal.div_le_iff hpowB0 hpowBt] at hpow
  have hexp : (B ^ 2)⁻¹ * (B ^ 2) ^ θ = B ^ (4 / (d - 2)) := by
    rw [← ENNReal.rpow_natCast B 2, ← ENNReal.rpow_mul, ← ENNReal.rpow_neg,
      ← ENNReal.rpow_add _ _ hB0 hBt]
    congr 1
    rw [hθdef]
    push_cast
    apply mul_right_cancel₀ hdm.ne'
    field_simp
    ring
  refine hpow.trans_eq ?_
  calc K ^ θ * (T / B ^ 2) * (B ^ 2) ^ θ
      = K ^ θ * ((B ^ 2)⁻¹ * (B ^ 2) ^ θ) * T := by
        rw [div_eq_mul_inv]
        ac_rfl
    _ = K ^ θ * B ^ (4 / (d - 2)) * T := by rw [hexp]

private theorem tsum_weighted_sq_littlewoodPaleyContinuousRep_le
    (hd : 3 ≤ Module.finrank ℝ V) (φ : ContDiffBump (0 : V))
    (f : Lp ℂ 2 (volume : Measure V))
    (hB : (⨆ (j : ℤ) (x : V), ENNReal.ofReal
      (((2 : ℝ) ^ j) ^ (-(((Module.finrank ℝ V : ℝ) - 2) / 2)) *
        ‖littlewoodPaleyContinuousRep φ j f x‖)) ≠ ∞) (x : V) :
    let d : ℝ := Module.finrank ℝ V
    let B := ⨆ (j : ℤ) (x : V), ENNReal.ofReal
      (((2 : ℝ) ^ j) ^ (-((d - 2) / 2)) * ‖littlewoodPaleyContinuousRep φ j f x‖)
    (∑' j : ℤ, ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2) ^ (d / (d - 2)) ≤
      ((1 - (2 : ℝ≥0∞) ^ (-(d - 2)))⁻¹ +
        (2 : ℝ≥0∞) ^ ((d - 2) * (d / (d - 2) - 1))) ^ (d / (d - 2)) *
        B ^ (4 / (d - 2)) *
          ∑' j : ℤ, (2 : ℝ≥0∞) ^ ((j : ℝ) * 2) *
            ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2 := by
  intro d B
  have hd' : 3 ≤ d := by dsimp [d]; exact_mod_cast hd
  have hdm : 0 < d - 2 := by linarith
  set β : ℝ := d - 2 with hβdef
  set θ : ℝ := d / (d - 2) with hθdef
  have hθ1 : 1 ≤ θ := by rw [hθdef, le_div_iff₀ hdm]; linarith
  have hθ0 : 0 < θ := lt_of_lt_of_le zero_lt_one hθ1
  set K : ℝ≥0∞ := (1 - (2 : ℝ≥0∞) ^ (-β))⁻¹ + (2 : ℝ≥0∞) ^ (β * (θ - 1))
  set S : ℝ≥0∞ := ∑' j : ℤ, ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2
  set T : ℝ≥0∞ := ∑' j : ℤ, (2 : ℝ≥0∞) ^ ((j : ℝ) * 2) *
    ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2
  have hsq := fun j ↦ two_rpow_mul_eNorm_littlewoodPaleyContinuousRep_sq_le φ f j x
  by_cases hB0 : B = 0
  · have hS0 : S = 0 := ENNReal.tsum_eq_zero_of_forall_two_rpow_mul_le_zero (β := β)
      (u := fun j ↦ ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2) (fun (j : ℤ) ↦ by
        have h : (2 : ℝ≥0∞) ^ ((j : ℝ) * (-β)) *
            ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2 ≤ B ^ 2 := hsq j
        simpa [hB0] using h)
    dsimp only [S, K, T] at *
    rw [hS0, ENNReal.zero_rpow_of_pos hθ0]
    exact zero_le
  let a : ℤ → ℝ≥0∞ := fun j ↦
    (2 : ℝ≥0∞) ^ ((j : ℝ) * (-β)) * ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2 / B ^ 2
  have hB2 : B ^ 2 ≠ 0 := pow_ne_zero _ hB0
  have hB2t : B ^ 2 ≠ ∞ := ENNReal.pow_ne_top hB
  have ha (j : ℤ) : a j ≤ 1 := by
    simpa only [a, ENNReal.div_le_iff hB2 hB2t, one_mul] using hsq j
  have hsum1 : (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β)) = S / B ^ 2 := by
    dsimp only [a, S]
    rw [ENNReal.tsum_two_rpow_mul_div_mul_two_rpow]
    simp
  have hsum2 : (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))) = T / B ^ 2 := by
    dsimp only [a, T]
    rw [ENNReal.tsum_two_rpow_mul_div_mul_two_rpow]
    rw [show -β + β * θ = 2 by rw [hβdef, hθdef, mul_div_cancel₀ _ hdm.ne']; ring]
  have hseq := ENNReal.tsum_mul_two_rpow_le (β := β) (θ := θ) hdm hθ1 a ha
  rw [hsum1, hsum2] at hseq
  exact rpow_le_of_div_sq_le hd' hB0 hB hseq

private theorem exists_tsum_lintegral_two_rpow_mul_littlewoodPaleyContinuousRep_sq_le
    (φ : ContDiffBump (0 : V)) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure V)) (A : ℝ),
      Lp.eHomogeneousSobolevNorm f 1 ≤ ENNReal.ofReal A →
      (∑' j : ℤ, ∫⁻ x, (2 : ℝ≥0∞) ^ ((j : ℝ) * 2) *
        ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2) ≤ C * ENNReal.ofReal A ^ 2 := by
  obtain ⟨CS, hCS⟩ := φ.exists_tsum_sq_rpow_le_mul_eHomogeneousSobolevNorm (F := ℂ) 1
  refine ⟨CS ^ 2, fun f A hA ↦ ?_⟩
  let m : ℤ → Lp ℂ ∞ (volume : Measure V) := fun i ↦
    (φ.memLp_ofReal_littlewoodPaley i ∞ (by simp)).toLp _
  have hm (i : ℤ) : m i =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley i ξ : ℂ) := MemLp.coeFn_toLp _
  have hmeas (j : ℤ) : Measurable (fun x : V ↦
      ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2) :=
    ((continuous_eNorm.comp (continuous_littlewoodPaleyContinuousRep φ j f)).measurable).pow_const 2
  calc (∑' j : ℤ, ∫⁻ x, (2 : ℝ≥0∞) ^ ((j : ℝ) * 2) *
        ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2)
      = ∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (1 : ℝ)) *
          ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ 2 := by
        congr 1
        funext j
        rw [lintegral_const_mul _ (hmeas j), mul_pow]
        congr 1
        · rw [ENNReal.ofReal_two_zpow_rpow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          congr 1
          norm_num
        · rw [Lp.eNorm_def, eLpNorm_congr_ae
            (MeasureTheory.Lp.coeFn_fourierMultiplierCLM_littlewoodPaley φ j (hm j) f),
            eLpNorm_two_sq_eq_lintegral
              (continuous_littlewoodPaleyContinuousRep φ j f).aestronglyMeasurable]
    _ = ((∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (1 : ℝ)) *
          ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) ^ 2 :=
        (ENNReal.rpow_inv_natCast_pow (n := 2) (by norm_num) _).symm
    _ ≤ (CS * ENNReal.ofReal A) ^ 2 := by
        gcongr
        exact (hCS m hm f).trans (by gcongr)
    _ = (CS : ℝ≥0∞) ^ 2 * ENNReal.ofReal A ^ 2 := mul_pow _ _ _

private theorem lintegral_tsum_sq_littlewoodPaleyContinuousRep_le
    (hd : 3 ≤ Module.finrank ℝ V) (φ : ContDiffBump (0 : V)) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure V)) (A : ℝ),
      Lp.eHomogeneousSobolevNorm f 1 ≤ ENNReal.ofReal A →
      (∫⁻ x, (∑' j : ℤ, ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2) ^
        ((Module.finrank ℝ V : ℝ) / ((Module.finrank ℝ V : ℝ) - 2))) ≤
        C * (⨆ (j : ℤ) (x : V), ENNReal.ofReal
          (((2 : ℝ) ^ j) ^ (-(((Module.finrank ℝ V : ℝ) - 2) / 2)) *
            ‖littlewoodPaleyContinuousRep φ j f x‖)) ^
              (4 / ((Module.finrank ℝ V : ℝ) - 2)) * ENNReal.ofReal A ^ 2 := by
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  have hd' : 3 ≤ d := by dsimp [d]; exact_mod_cast hd
  have hdm : 0 < d - 2 := by linarith
  obtain ⟨CF, hCF⟩ := exists_iSup_weighted_eNorm_littlewoodPaleyContinuousRep_le φ
  obtain ⟨CS, hCS⟩ :=
    exists_tsum_lintegral_two_rpow_mul_littlewoodPaleyContinuousRep_sq_le φ
  set K : ℝ≥0∞ := (1 - (2 : ℝ≥0∞) ^ (-(d - 2)))⁻¹ +
    (2 : ℝ≥0∞) ^ ((d - 2) * (d / (d - 2) - 1))
  have hKt : K ≠ ∞ := ENNReal.inv_one_sub_two_rpow_add_two_rpow_ne_top hdm
  have hθ0 : 0 < d / (d - 2) := div_pos (by linarith) hdm
  have hKθ : K ^ (d / (d - 2)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hθ0.le hKt
  refine ⟨(K ^ (d / (d - 2))).toNNReal * CS, fun f A hA ↦ ?_⟩
  set B := ⨆ (j : ℤ) (x : V), ENNReal.ofReal
    (((2 : ℝ) ^ j) ^ (-((d - 2) / 2)) * ‖littlewoodPaleyContinuousRep φ j f x‖)
  have hBt : B ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (hCF f A hA)
  have hmeas (j : ℤ) : Measurable (fun x : V ↦
      ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2) :=
    ((continuous_eNorm.comp (continuous_littlewoodPaleyContinuousRep φ j f)).measurable).pow_const 2
  have hC : K ^ (d / (d - 2)) * B ^ (4 / (d - 2)) ≠ ∞ :=
    ENNReal.mul_ne_top hKθ (ENNReal.rpow_ne_top_of_nonneg (by positivity) hBt)
  have hsum : (∑' j : ℤ, ∫⁻ x, (2 : ℝ≥0∞) ^ ((j : ℝ) * 2) *
      ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2) ≤ (CS : ℝ≥0∞) * ENNReal.ofReal A ^ 2 :=
    hCS f A hA
  calc (∫⁻ x, (∑' j : ℤ, ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2) ^ (d / (d - 2)))
      ≤ ∫⁻ x, K ^ (d / (d - 2)) * B ^ (4 / (d - 2)) *
          ∑' j : ℤ, (2 : ℝ≥0∞) ^ ((j : ℝ) * 2) *
            ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2 :=
        lintegral_mono fun x ↦
          tsum_weighted_sq_littlewoodPaleyContinuousRep_le hd φ f hBt x
    _ = K ^ (d / (d - 2)) * B ^ (4 / (d - 2)) *
          ∑' j : ℤ, ∫⁻ x, (2 : ℝ≥0∞) ^ ((j : ℝ) * 2) *
            ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ hC, lintegral_tsum]
        intro j
        exact ((hmeas j).const_mul _).aemeasurable
    _ ≤ K ^ (d / (d - 2)) * B ^ (4 / (d - 2)) *
          ((CS : ℝ≥0∞) * ENNReal.ofReal A ^ 2) := by gcongr
    _ = ((K ^ (d / (d - 2))).toNNReal * CS : ℝ≥0) * B ^ (4 / (d - 2)) *
          ENNReal.ofReal A ^ 2 := by
        simp only [ENNReal.coe_mul, ENNReal.coe_toNNReal hKθ]
        ac_rfl

private theorem exists_eLpNorm_le_mul_lintegral_tsum_sq_littlewoodPaleyContinuousRep
    (hd : 3 ≤ Module.finrank ℝ V) (φ : ContDiffBump (0 : V)) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure V),
      eLpNorm f (ENNReal.ofReal (2 * (Module.finrank ℝ V : ℝ) /
        ((Module.finrank ℝ V : ℝ) - 2))) volume ≤
      C * (∫⁻ x, (∑' j : ℤ, ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2) ^
        ((Module.finrank ℝ V : ℝ) / ((Module.finrank ℝ V : ℝ) - 2))) ^
          (1 / (2 * (Module.finrank ℝ V : ℝ) / ((Module.finrank ℝ V : ℝ) - 2))) := by
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  have hd' : 3 ≤ d := by dsimp [d]; exact_mod_cast hd
  have hdm : 0 < d - 2 := by linarith
  set D : ℝ := 2 * d / (d - 2) with hD
  have hD0 : 0 < D := by positivity
  have hD1 : 1 < D := by rw [hD, lt_div_iff₀ hdm]; linarith
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨CL, hCL⟩ :=
    exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow
      (F := ℂ) φ (p := ENNReal.ofReal D)
      (by simpa using (ENNReal.ofReal_lt_ofReal_iff hD0).2 hD1) ENNReal.ofReal_ne_top
  refine ⟨CL, fun f ↦ ?_⟩
  let m : ℤ → Lp ℂ ∞ (volume : Measure V) := fun i ↦
    (φ.memLp_ofReal_littlewoodPaley i ∞ (by simp)).toLp _
  have hm (i : ℤ) : m i =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley i ξ : ℂ) := MemLp.coeFn_toLp _
  let S : V → ℝ≥0∞ := fun x ↦ ∑' j : ℤ, ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2
  have hae : ∀ᵐ x ∂(volume : Measure V), ∀ j : ℤ,
      Lp.fourierMultiplierCLM ℂ (m j) f x = littlewoodPaleyContinuousRep φ j f x :=
    ae_all_iff.2 fun j ↦ MeasureTheory.Lp.coeFn_fourierMultiplierCLM_littlewoodPaley φ j (hm j) f
  have hS : Measurable S := Measurable.tsum fun j ↦
    ((continuous_eNorm.comp (continuous_littlewoodPaleyContinuousRep φ j f)).measurable).pow_const 2
  have hSm : Measurable (fun x ↦ S x ^ (2⁻¹ : ℝ)) := hS.pow_const _
  have hnorm : eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM ℂ (m j) f x‖ₑ ^ 2) ^
      (2⁻¹ : ℝ)) (ENNReal.ofReal D) volume =
      eLpNorm (fun x ↦ S x ^ (2⁻¹ : ℝ)) (ENNReal.ofReal D) volume := by
    apply eLpNorm_congr_ae
    filter_upwards [hae] with x hx
    simp [S, hx]
  have hroot : eLpNorm (fun x ↦ S x ^ (2⁻¹ : ℝ)) (ENNReal.ofReal D) volume =
      (∫⁻ x, S x ^ (d / (d - 2))) ^ (1 / D) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hD0)
      ENNReal.ofReal_ne_top hSm.aestronglyMeasurable, ENNReal.toReal_ofReal hD0.le]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    have he : ‖S x ^ (2⁻¹ : ℝ)‖ₑ = S x ^ (2⁻¹ : ℝ) := by simp
    rw [he, ← ENNReal.rpow_mul]
    congr 1
    rw [hD]
    ring
  refine (hCL m hm f).trans_eq ?_
  rw [hnorm, hroot]

/-- **The refined Sobolev inequality.** In dimension d ≥ 3, the critical Lebesgue norm is bounded
by a geometric interpolation between the homogeneous Sobolev seminorm and the supremum of the
weighted continuous Littlewood–Paley blocks. -/
theorem exists_eLpNorm_le_refined_sobolev (hd : 3 ≤ Module.finrank ℝ V)
    (φ : ContDiffBump (0 : V)) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure V)) (A : ℝ),
      Lp.eHomogeneousSobolevNorm f 1 ≤ ENNReal.ofReal A →
      eLpNorm f (ENNReal.ofReal (2 * (Module.finrank ℝ V : ℝ) /
          ((Module.finrank ℝ V : ℝ) - 2))) volume ≤
        C * ENNReal.ofReal A ^ (((Module.finrank ℝ V : ℝ) - 2) / Module.finrank ℝ V) *
          (⨆ (j : ℤ) (x : V), ENNReal.ofReal
            (((2 : ℝ) ^ j) ^ (-(((Module.finrank ℝ V : ℝ) - 2) / 2)) *
              ‖littlewoodPaleyContinuousRep φ j f x‖)) ^
            (2 / (Module.finrank ℝ V : ℝ)) := by
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  have hd' : 3 ≤ d := by dsimp [d]; exact_mod_cast hd
  have hdm : 0 < d - 2 := by linarith
  set D : ℝ := 2 * d / (d - 2) with hD
  obtain ⟨CL, hCL⟩ :=
    exists_eLpNorm_le_mul_lintegral_tsum_sq_littlewoodPaleyContinuousRep hd φ
  obtain ⟨CI, hCI⟩ := lintegral_tsum_sq_littlewoodPaleyContinuousRep_le hd φ
  have hCIt : (CI : ℝ≥0∞) ^ (1 / D) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  refine ⟨CL * ((CI : ℝ≥0∞) ^ (1 / D)).toNNReal, fun f A hA ↦ ?_⟩
  set B := ⨆ (j : ℤ) (x : V), ENNReal.ofReal
    (((2 : ℝ) ^ j) ^ (-((d - 2) / 2)) * ‖littlewoodPaleyContinuousRep φ j f x‖)
  calc eLpNorm f (ENNReal.ofReal D) volume
      ≤ CL * (∫⁻ x, (∑' j : ℤ, ‖littlewoodPaleyContinuousRep φ j f x‖ₑ ^ 2) ^
          (d / (d - 2))) ^ (1 / D) := hCL f
    _ ≤ CL * ((CI : ℝ≥0∞) * B ^ (4 / (d - 2)) * ENNReal.ofReal A ^ 2) ^ (1 / D) := by
        gcongr
        exact hCI f A hA
    _ = ((CL * ((CI : ℝ≥0∞) ^ (1 / D)).toNNReal : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal A ^ ((d - 2) / d) * B ^ (2 / d) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_natCast (ENNReal.ofReal A) 2, ← ENNReal.rpow_mul]
        have e1 : 4 / (d - 2) * (1 / D) = 2 / d := by
          rw [hD]
          field_simp
          ring
        have e2 : (2 : ℕ) * (1 / D) = (d - 2) / d := by
          rw [hD]
          push_cast
          field_simp
        rw [e1, e2]
        simp only [ENNReal.coe_mul, ENNReal.coe_toNNReal hCIt]
        ac_rfl

private theorem toReal_inv_bound_of_le_mul_rpow_mul_rpow
    {d A ε : ℝ} (hd : 3 ≤ d) {C₀ : ℝ≥0} {B : ℝ≥0∞} (hBt : B ≠ ∞)
    (hε : 0 < ε)
    (hmain : ENNReal.ofReal ε ≤ (C₀ : ℝ≥0∞) * ENNReal.ofReal A ^ ((d - 2) / d) *
      B ^ (2 / d)) :
    0 < A ∧ ε ≤ max (C₀ : ℝ) 1 * A ^ ((d - 2) / d) * B.toReal ^ (2 / d) := by
  have hd0 : 0 < d := by linarith
  let C : ℝ := max (C₀ : ℝ) 1
  have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  have hA0 : 0 < A := by
    by_contra h
    have hz : ENNReal.ofReal A = 0 := ENNReal.ofReal_eq_zero.2 (le_of_not_gt h)
    have hp : 0 < (d - 2) / d := div_pos (by linarith) hd0
    rw [hz, ENNReal.zero_rpow_of_pos hp] at hmain
    simp only [mul_zero, zero_mul, nonpos_iff_eq_zero] at hmain
    exact hε0 hmain
  have hreal : ε ≤ C * A ^ ((d - 2) / d) * B.toReal ^ (2 / d) := by
    have hfin : (C₀ : ℝ≥0∞) * ENNReal.ofReal A ^ ((d - 2) / d) * B ^ (2 / d) ≠ ∞ := by
      apply ENNReal.mul_ne_top
      · exact ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by linarith) hd0.le) ENNReal.ofReal_ne_top)
      · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hBt
    have h := ENNReal.toReal_mono hfin hmain
    rw [ENNReal.toReal_ofReal hε.le, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hA0.le] at h
    refine h.trans ?_
    simp only [ENNReal.coe_toReal]
    gcongr
    exact le_max_left _ _
  exact ⟨hA0, hreal⟩

private theorem rpow_div_two_le_of_le_mul_rpow_mul_rpow {d C A ε b : ℝ}
    (hd : 3 ≤ d) (hC : 0 < C) (hA : 0 < A) (hε : 0 < ε) (hb : 0 < b)
    (hreal : ε ≤ C * A ^ ((d - 2) / d) * b ^ (2 / d)) :
    ε ^ (d / 2) ≤ C ^ (d / 2) * A ^ ((d - 2) / 2) * b := by
  have h := Real.rpow_le_rpow hε.le hreal (show 0 ≤ d / 2 by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul hA.le,
    ← Real.rpow_mul hb.le] at h
  have e1 : (d - 2) / d * (d / 2) = (d - 2) / 2 := by field_simp
  have e2 : 2 / d * (d / 2) = 1 := by field_simp
  rwa [e1, e2, Real.rpow_one] at h

/-- **The inverse Sobolev inequality of Gérard–Meyer–Oru.** In dimension d ≥ 3, if a function
has homogeneous Sobolev seminorm at most A and critical Lebesgue norm at least ε > 0, then some
weighted continuous Littlewood–Paley block is at least c A (ε / A) ^ (d / 2) at some point. -/
theorem exists_inverse_sobolev (hd : 3 ≤ Module.finrank ℝ V) (φ : ContDiffBump (0 : V)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (f : Lp ℂ 2 (volume : Measure V)) (A ε : ℝ),
      Lp.eHomogeneousSobolevNorm f 1 ≤ ENNReal.ofReal A → 0 < ε →
      ENNReal.ofReal ε ≤
        eLpNorm f (ENNReal.ofReal (2 * (Module.finrank ℝ V : ℝ) /
          ((Module.finrank ℝ V : ℝ) - 2))) volume →
      ∃ (j : ℤ) (x₀ : V),
        c * A * (ε / A) ^ ((Module.finrank ℝ V : ℝ) / 2) ≤
          ((2 : ℝ) ^ j) ^ (-(((Module.finrank ℝ V : ℝ) - 2) / 2)) *
            ‖littlewoodPaleyContinuousRep φ j f x₀‖ := by
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  have hd' : 3 ≤ d := by dsimp [d]; exact_mod_cast hd
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_le_refined_sobolev hd φ
  obtain ⟨CF, hCF⟩ := exists_iSup_weighted_eNorm_littlewoodPaleyContinuousRep_le φ
  let C : ℝ := max (C₀ : ℝ) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C ^ (-(d / 2)) / 2, by positivity, fun f A ε hA hε hf ↦ ?_⟩
  set B := ⨆ (j : ℤ) (x : V), ENNReal.ofReal
    (((2 : ℝ) ^ j) ^ (-((d - 2) / 2)) * ‖littlewoodPaleyContinuousRep φ j f x‖)
  have hBt : B ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (hCF f A hA)
  obtain ⟨hA0, hreal⟩ := toReal_inv_bound_of_le_mul_rpow_mul_rpow hd' hBt hε
    (hf.trans (hC₀ f A hA))
  have hB0 : 0 < B.toReal := by
    have hn : 0 ≤ B.toReal := ENNReal.toReal_nonneg
    refine lt_of_le_of_ne hn ?_
    intro h
    rw [← h, Real.zero_rpow (by positivity), mul_zero] at hreal
    linarith
  have hraised := rpow_div_two_le_of_le_mul_rpow_mul_rpow hd' hC hA0 hε hB0 hreal
  have hlower : C ^ (-(d / 2)) * A * (ε / A) ^ (d / 2) ≤ B.toReal := by
    calc C ^ (-(d / 2)) * A * (ε / A) ^ (d / 2)
        = (C ^ (d / 2))⁻¹ * (A ^ ((d - 2) / 2))⁻¹ * ε ^ (d / 2) := by
          have hAexp : A / A ^ (d / 2) = (A ^ ((d - 2) / 2))⁻¹ := by
            rw [← Real.rpow_neg hA0.le]
            nth_rw 1 [← Real.rpow_one A]
            rw [← Real.rpow_sub hA0]
            congr 1
            ring
          rw [Real.div_rpow hε.le hA0.le, Real.rpow_neg hC.le, ← hAexp]
          ring
      _ ≤ (C ^ (d / 2))⁻¹ * (A ^ ((d - 2) / 2))⁻¹ *
          (C ^ (d / 2) * A ^ ((d - 2) / 2) * B.toReal) := by gcongr
      _ = B.toReal := by
          have h1 : C ^ (d / 2) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
          have h2 : A ^ ((d - 2) / 2) ≠ 0 := (Real.rpow_pos_of_pos hA0 _).ne'
          field_simp
  have hsel := ENNReal.exists_half_toReal_iSup_iSup_le (u := fun (j : ℤ) (x : V) ↦
    ((2 : ℝ) ^ j) ^ (-((d - 2) / 2)) * ‖littlewoodPaleyContinuousRep φ j f x‖)
    (fun _ _ ↦ by positivity) hBt hB0
  obtain ⟨j, x₀, hj⟩ := hsel
  refine ⟨j, x₀, ?_⟩
  calc C ^ (-(d / 2)) / 2 * A * (ε / A) ^ (d / 2)
      = (C ^ (-(d / 2)) * A * (ε / A) ^ (d / 2)) / 2 := by ring
    _ ≤ B.toReal / 2 := by gcongr
    _ ≤ _ := hj

end TauCeti
