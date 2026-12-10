/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Semilinear.Energy.Solution
public import TauCeti.Analysis.Sobolev.Homogeneous.BesselPotential
public import TauCeti.Analysis.Sobolev.BesselPotential.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The energy of semilinear wave equations

The energy of position and velocity data `(f, g)` is
`E(f,g) = (‖g‖₂² + ‖∇f‖₂² + m²‖f‖₂²)/2 + μ/(p+1) ∫ |f|^{p+1}`.
We use the existing homogeneous Sobolev seminorm for the gradient term, retaining its
Fourier normalization `D = 2π|ξ|`. The potential term is a real Bochner integral.
Outside its integrability domain it takes the usual junk value zero; likewise the real
gradient term is zero when the extended seminorm is infinite.

On `H¹ × L²` the energy is finite and continuous for every energy-subcritical or
energy-critical power. We express the range by `d(1/2 - 1/(p+1)) ≤ 1`: for `d ≥ 3`
this is `p ≤ (d+2)/(d-2)`, and in dimension two it allows every finite `p > 1`.
The topology on `H¹` is that of Mathlib's Bessel-potential space. Its norm weights the
gradient by `(2π)⁻²`, giving the same topology as the energy-space norm.

For defocusing coupling the energy controls the gradient and velocity norms. These
estimates are algebraic and do not require the evolution equation or energy conservation.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, AMS, 2006,
  Section 3.2, equations (3.32)–(3.35).
-/

public section

noncomputable section

open MeasureTheory Set Module
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace LineDeriv Real

namespace TauCeti.NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The potential term `∫ |f|^{p+1}`. It is zero when the integrand is not integrable. -/
def potentialEnergy (p : ℝ) (f : Lp ℂ 2 (volume : Measure E)) : ℝ :=
  ∫ x, ‖f x‖ ^ (p + 1)

theorem potentialEnergy_def (p : ℝ) (f : Lp ℂ 2 (volume : Measure E)) :
    potentialEnergy p f = ∫ x, ‖f x‖ ^ (p + 1) :=
  (rfl)

/-- The energy of the semilinear wave or Klein–Gordon equation, defined on `L²` data.
Its gradient and potential terms have their mathematical values whenever they are finite. -/
def energy (μ m p : ℝ) (f g : Lp ℂ 2 (volume : Measure E)) : ℝ :=
  ‖g‖ ^ 2 / 2 + (Lp.eHomogeneousSobolevNorm f 1).toReal ^ 2 / 2 +
    m ^ 2 * ‖f‖ ^ 2 / 2 + μ / (p + 1) * potentialEnergy p f

theorem energy_def (μ m p : ℝ) (f g : Lp ℂ 2 (volume : Measure E)) :
    energy μ m p f g = ‖g‖ ^ 2 / 2 + (Lp.eHomogeneousSobolevNorm f 1).toReal ^ 2 / 2 +
      m ^ 2 * ‖f‖ ^ 2 / 2 + μ / (p + 1) * potentialEnergy p f :=
  (rfl)

/-- The potential energy is nonnegative, including when its Bochner integral is undefined. -/
theorem potentialEnergy_nonneg (p : ℝ) (f : Lp ℂ 2 (volume : Measure E)) :
    0 ≤ potentialEnergy p f :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _

@[simp]
theorem potentialEnergy_zero {p : ℝ} (hp : p ≠ -1) :
    potentialEnergy p (0 : Lp ℂ 2 (volume : Measure E)) = 0 := by
  simp [potentialEnergy_def, Real.zero_rpow (by intro h; apply hp; linarith : p + 1 ≠ 0)]

/-- Identifying an `L²` function with an `L^{p+1}` function expresses its potential energy
as the `(p+1)`st power of the latter norm. -/
theorem potentialEnergy_eq_norm_rpow {p : ℝ} {q : ℝ≥0∞}
    (hq₀ : q ≠ 0) (hq_top : q ≠ ∞) (hq : q.toReal = p + 1)
    (f : Lp ℂ 2 (volume : Measure E)) (g : Lp ℂ q (volume : Measure E))
    (hfg : (f : E → ℂ) =ᵐ[volume] g) :
    potentialEnergy p f = ‖g‖ ^ (p + 1) := by
  rw [potentialEnergy_def]
  calc ∫ x, ‖f x‖ ^ (p + 1) = ∫ x, ‖g x‖ ^ (p + 1) :=
      integral_congr_ae (hfg.mono fun _ h ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ (p + 1)) h)
    _ = ‖g‖ ^ (p + 1) := by
      simpa only [hq] using Lp.integral_norm_rpow_eq_norm_rpow hq₀ hq_top g

private theorem potentialEnergy_properties_of_memSobolev {p : ℝ} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq_top : q ≠ ∞) (hq : q.toReal = p + 1)
    (hmem : ∀ f : H^{1}(E, ℂ), TemperedDistribution.MemSobolev 0 q f.toDistr) :
    (∀ f : H^{1}(E, ℂ), Integrable fun x ↦
      ‖BesselPotentialSpace.inclusionLp zero_le_one f x‖ ^ (p + 1)) ∧
    Continuous (fun f : H^{1}(E, ℂ) ↦
      potentialEnergy p (BesselPotentialSpace.inclusionLp zero_le_one f)) := by
  have hq₀ : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  let A : H^{1}(E, ℂ) →L[ℂ] Lp ℂ q (volume : Measure E) :=
    (BesselPotentialSpace.inclusionLp le_rfl).comp
      (BesselPotentialSpace.mapCLM (ContinuousLinearMap.id ℂ 𝓢'(E, ℂ)) hmem)
  have hA (f : H^{1}(E, ℂ)) :
      BesselPotentialSpace.inclusionLp zero_le_one f =ᵐ[volume] A f := by
    apply (BesselPotentialSpace.toDistr_eq_toDistr_iff_inclusionLp_ae_eq zero_le_one le_rfl).1
    exact (BesselPotentialSpace.toDistr_mapCLM (ContinuousLinearMap.id ℂ 𝓢'(E, ℂ)) hmem f).symm
  refine ⟨fun f ↦ ?_, ?_⟩
  · have h := (Lp.memLp (A f)).integrable_norm_rpow hq₀ hq_top
    rw [hq] at h
    exact h.congr ((hA f).symm.mono fun _ h ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ (p + 1)) h)
  · have hnorm (f : H^{1}(E, ℂ)) :
        potentialEnergy p (BesselPotentialSpace.inclusionLp zero_le_one f) =
          ‖A f‖ ^ (p + 1) := potentialEnergy_eq_norm_rpow hq₀ hq_top hq _ (A f) (hA f)
    simp_rw [hnorm]
    exact (Real.continuous_rpow_const (hq ▸ ENNReal.toReal_nonneg)).comp A.continuous.norm

private theorem potentialEnergy_sobolev_properties {p : ℝ} (hp : 1 ≤ p)
    (hS : (finrank ℝ E : ℝ) * (1 / 2 - (p + 1)⁻¹) ≤ 1) :
    (∀ f : H^{1}(E, ℂ), Integrable fun x ↦
      ‖BesselPotentialSpace.inclusionLp zero_le_one f x‖ ^ (p + 1)) ∧
    Continuous (fun f : H^{1}(E, ℂ) ↦
      potentialEnergy p (BesselPotentialSpace.inclusionLp zero_le_one f)) := by
  let q : ℝ≥0 := ⟨p + 1, by linarith⟩
  have hq : (1 : ℝ≥0) ≤ q := by
    exact_mod_cast (show (1 : ℝ) ≤ p + 1 by linarith)
  let _ : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
  refine potentialEnergy_properties_of_memSobolev (q := q) ENNReal.coe_ne_top rfl fun f ↦ ?_
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : CompactSpace E := Finite.compactSpace
    let g := BesselPotentialSpace.inclusionLp zero_le_one f
    have hg : MemLp (g : E → ℂ) (q : ℝ≥0∞) volume := by
      have heq : (g : E → ℂ) = fun _ ↦ g 0 := funext fun x ↦ congrArg g (Subsingleton.elim x 0)
      rw [heq]
      exact MeasureTheory.memLp_const _
    exact TemperedDistribution.memSobolev_zero_iff.2 ⟨hg.toLp g,
      (BesselPotentialSpace.toTemperedDistribution_inclusionLp zero_le_one f).symm.trans
        (Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 hg.coeFn_toLp.symm)⟩
  · rcases eq_or_lt_of_le hp with rfl | hp
    · have hqeq : q = 2 := by apply Subtype.ext; norm_num [q, NNReal.coe_ofNat]
      have hqcast : (q : ℝ≥0∞) = 2 := by rw [hqeq, ENNReal.coe_two]
      simpa only [hqcast] using f.memSobolev_toDistr.mono_of_one_lt ENNReal.one_lt_two
        ENNReal.ofNat_ne_top zero_le_one
    let δ : ℝ := finrank ℝ E * (1 / 2 - (p + 1)⁻¹)
    have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos (R := ℝ)
    have hδ : 0 < δ := mul_pos hn (by
      have := (inv_lt_inv₀ (by linarith : 0 < p + 1) (by norm_num : (0 : ℝ) < 2)).2
        (by linarith : (2 : ℝ) < p + 1)
      linarith)
    have he : (q : ℝ)⁻¹ = (2 : ℝ)⁻¹ - δ / finrank ℝ E := by
      have hqr : (q : ℝ) = p + 1 := rfl
      rw [hqr]
      dsimp only [δ]
      rw [mul_div_cancel_left₀ _ hn.ne']
      ring
    have hf : TemperedDistribution.MemSobolev (0 + δ) 2 f.toDistr := by
      simpa only [zero_add] using f.memSobolev_toDistr.mono_of_one_lt ENNReal.one_lt_two
        ENNReal.ofNat_ne_top hS
    let _ : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
    exact hf.of_add_of_inv_eq hδ (by norm_num) he

/-- For every energy-subcritical or energy-critical power, the potential integrand of
an `H¹` function is integrable. The exponent condition also covers every finite power
in dimension two. -/
theorem integrable_potentialEnergy {p : ℝ} (hp : 1 ≤ p)
    (hS : (finrank ℝ E : ℝ) * (1 / 2 - (p + 1)⁻¹) ≤ 1) (f : H^{1}(E, ℂ)) :
    Integrable fun x ↦ ‖BesselPotentialSpace.inclusionLp zero_le_one f x‖ ^ (p + 1) :=
  (potentialEnergy_sobolev_properties hp hS).1 f

/-- Finite homogeneous gradient seminorm for `L²` data suffices for convergence of the
potential integral in the energy-subcritical and energy-critical range. -/
theorem integrable_potentialEnergy_of_eHomogeneousSobolevNorm_ne_top {p : ℝ} (hp : 1 ≤ p)
    (hS : (finrank ℝ E : ℝ) * (1 / 2 - (p + 1)⁻¹) ≤ 1)
    {f : Lp ℂ 2 (volume : Measure E)} (hf : Lp.eHomogeneousSobolevNorm f 1 ≠ ∞) :
    Integrable fun x ↦ ‖f x‖ ^ (p + 1) := by
  have hmem := (Lp.eHomogeneousSobolevNorm_ne_top_iff_memSobolev zero_le_one f).1 hf
  have heq : BesselPotentialSpace.inclusionLp zero_le_one hmem.toBesselPotentialSpace = f := by
    rw [BesselPotentialSpace.inclusionLp_eq_iff,
      TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr]
  simpa only [heq] using integrable_potentialEnergy hp hS hmem.toBesselPotentialSpace

/-- The potential energy is continuous on `H¹` throughout the energy-subcritical and
energy-critical range. -/
theorem continuous_potentialEnergy {p : ℝ} (hp : 1 ≤ p)
    (hS : (finrank ℝ E : ℝ) * (1 / 2 - (p + 1)⁻¹) ≤ 1) :
    Continuous (fun f : H^{1}(E, ℂ) ↦
      potentialEnergy p (BesselPotentialSpace.inclusionLp zero_le_one f)) :=
  (potentialEnergy_sobolev_properties hp hS).2

/-- The energy is continuous on `H¹ × L²`, including at the critical power. -/
theorem continuous_energy (μ m : ℝ) {p : ℝ} (hp : 1 ≤ p)
    (hS : (finrank ℝ E : ℝ) * (1 / 2 - (p + 1)⁻¹) ≤ 1) :
    Continuous (fun fg : H^{1}(E, ℂ) × Lp ℂ 2 (volume : Measure E) ↦
      energy μ m p (BesselPotentialSpace.inclusionLp zero_le_one fg.1) fg.2) := by
  simp only [energy_def]
  exact ((continuous_snd.norm.pow 2 |>.div_const 2).add
    ((BesselPotentialSpace.continuous_eHomogeneousSobolevNorm_inclusionLp_one_sq.comp
      continuous_fst).div_const 2) |>.add
    (((BesselPotentialSpace.inclusionLp zero_le_one).continuous.comp continuous_fst).norm.pow 2
      |>.const_mul (m ^ 2) |>.div_const 2)).add
    ((continuous_potentialEnergy hp hS).comp continuous_fst |>.const_mul (μ / (p + 1)))

/-- With nonnegative coupling and `p ≥ -1`, the energy is nonnegative. No assumption on
the sign of the mass is needed because it enters through its square. -/
theorem energy_nonneg {μ p : ℝ} (hμ : 0 ≤ μ) (hp : -1 ≤ p) (m : ℝ)
    (f g : Lp ℂ 2 (volume : Measure E)) : 0 ≤ energy μ m p f g := by
  rw [energy_def]
  exact add_nonneg (by positivity)
    (mul_nonneg (div_nonneg hμ (by linarith)) (potentialEnergy_nonneg p f))

/-- The defocusing energy controls the squared gradient and velocity norms. -/
theorem gradient_sq_add_norm_sq_le_two_mul_energy {μ p : ℝ} (hμ : 0 ≤ μ) (hp : -1 ≤ p)
    (m : ℝ) (f g : Lp ℂ 2 (volume : Measure E)) :
    (Lp.eHomogeneousSobolevNorm f 1).toReal ^ 2 + ‖g‖ ^ 2 ≤ 2 * energy μ m p f g := by
  have hpot : 0 ≤ μ / (p + 1) * potentialEnergy p f :=
    mul_nonneg (div_nonneg hμ (by linarith)) (potentialEnergy_nonneg p f)
  rw [energy_def]
  nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg ‖f‖)]

/-- With zero displacement the energy is the kinetic energy, for every power. -/
@[simp]
theorem energy_zero_left (μ m p : ℝ) (g : Lp ℂ 2 (volume : Measure E)) :
    energy μ m p 0 g = ‖g‖ ^ 2 / 2 := by
  by_cases hp : p = -1
  · simp [energy_def, hp]
  · simp [energy_def, potentialEnergy_zero hp]

end TauCeti.NLW

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- At each time of an energy-class solution, the potential energy integral converges
throughout the energy-subcritical and energy-critical range. -/
theorem IsNLWSolution.integrable_potentialEnergy {μ m p T : ℝ}
    {u v : ℝ → Lp ℂ 2 (volume : Measure E)} (hu : IsNLWSolution μ m p T u v)
    (hp : 1 ≤ p) (hS : (finrank ℝ E : ℝ) * (1 / 2 - (p + 1)⁻¹) ≤ 1)
    {t : ℝ} (ht : t ∈ Ico 0 T) : Integrable fun x ↦ ‖u t x‖ ^ (p + 1) :=
  NLW.integrable_potentialEnergy_of_eHomogeneousSobolevNorm_ne_top hp hS
    (hu.eHomogeneousSobolevNorm_ne_top t ht)

end TauCeti
