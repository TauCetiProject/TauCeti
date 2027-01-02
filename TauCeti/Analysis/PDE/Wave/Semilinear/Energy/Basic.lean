/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Analysis.Sobolev.Homogeneous.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.HomogeneousEmbedding
import TauCeti.Topology.Instances.ENNReal.ToReal

/-!
# The energy of semilinear wave and Klein–Gordon equations

On a finite-dimensional real inner product space `E` of dimension `d`, the semilinear wave
equation (for `m = 0`) or Klein–Gordon equation (for `m > 0`)

`∂ₜ²u - Δu + m²u + μ|u|^{p-1}u = 0`

for complex-valued `u` has the conserved **energy**

`E(f, g) = ½‖g‖₂² + ½‖∇f‖₂² + ½m²‖f‖₂² + (μ / (p + 1)) ∫ |f|^{p+1}`

at position `f` and velocity `g` (`TauCeti.NLW.energy`). Here `‖∇f‖₂ = |f|_{\dot H^1}` is the
homogeneous Sobolev seminorm `MeasureTheory.Lp.eHomogeneousSobolevNorm f 1`, the `L²` norm of
`2π|ξ| 𝓕 f`. It is finite exactly when `f ∈ H¹`
(`MeasureTheory.Lp.eHomogeneousSobolevNorm_ne_top_iff_memSobolev`), and then its square is the sum
of the squared `L²` norms of the partial derivatives
(`MeasureTheory.Lp.eHomogeneousSobolevNorm_one_sq`). The last term is the **potential term**
`∫ |f|^{p+1}` (`TauCeti.NLW.potentialEnergy`), the `(p + 1)`-th power of the `L^{p+1}` norm of `f`
(`TauCeti.NLW.potentialEnergy_eq_lpNorm_rpow`); the normalized dilation of `L²` by `r > 0`
multiplies it by `r ^ (-d(p - 1)/2)` (`TauCeti.NLW.potentialEnergy_dilateLp`). The sign `μ = 1` is
defocusing and `μ = -1` focusing.

For `1 ≤ p` up to the energy-critical power, `(d - 2)(p + 1) ≤ 2d` (that is
`p ≤ (d + 2)/(d - 2)` when `d ≥ 3`, and every `p` when `d ≤ 2`), Sobolev's embedding
`H¹ ⊆ L^{p+1}` makes both quantities finite and continuous on the energy space `H¹ × L²`:

* `TauCeti.NLW.integrable_norm_rpow_of_eHomogeneousSobolevNorm_ne_top`: `|f|^{p+1}` is integrable
  for `f ∈ H¹`;
* `TauCeti.NLW.exists_potentialEnergy_le`: `∫ |f|^{p+1} ≤ C (‖f‖₂ + ‖∇f‖₂)^{p+1}` for `f ∈ H¹`;
* `TauCeti.NLW.tendsto_potentialEnergy` and `TauCeti.NLW.tendsto_energy`: if `fᵢ → f` in `H¹`,
  that is `fᵢ → f` in `L²` and `‖∇(fᵢ - f)‖₂ → 0`, and `gᵢ → g` in `L²`, then
  `∫ |fᵢ|^{p+1} → ∫ |f|^{p+1}` and `E(fᵢ, gᵢ) → E(f, g)`.

For the defocusing sign `μ ≥ 0` the energy controls the energy norm,
`‖g‖₂² + ‖∇f‖₂² + m²‖f‖₂² ≤ 2E(f, g)` (`TauCeti.NLW.norm_sq_add_toReal_sq_add_le_two_mul_energy`).

## References

* J. Ginibre and G. Velo, The global Cauchy problem for the non linear Klein-Gordon equation,
  *Math. Z.* 189 (1985), 487–505: the energy of the nonlinear Klein–Gordon equation (their energy is
  twice the one here).
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Chapter 3: the energy of the nonlinear wave equation.
-/

public section

noncomputable section

open MeasureTheory Filter Module
open scoped ENNReal NNReal Topology

namespace TauCeti

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The potential term -/

/-- The **potential term** `∫ |f|^{p+1}` of the semilinear wave equation with the power
nonlinearity `μ|u|^{p-1}u`, at position `f ∈ L²(E, ℂ)`. It is a Bochner integral, so it is `0`
when `|f|^{p+1}` is not integrable; for `f ∈ H¹` and `1 ≤ p` at most the energy-critical power,
`(d - 2)(p + 1) ≤ 2d` where `d` is the dimension of `E`, it converges
(`TauCeti.NLW.integrable_norm_rpow_of_eHomogeneousSobolevNorm_ne_top`). -/
def potentialEnergy (p : ℝ) (f : Lp ℂ 2 (volume : Measure E)) : ℝ :=
  ∫ x, ‖(f : E → ℂ) x‖ ^ (p + 1)

/-- Unfolding lemma for `TauCeti.NLW.potentialEnergy`. -/
theorem potentialEnergy_def (p : ℝ) (f : Lp ℂ 2 (volume : Measure E)) :
    potentialEnergy p f = ∫ x, ‖(f : E → ℂ) x‖ ^ (p + 1) :=
  (rfl)

/-- The potential term is nonnegative. -/
theorem potentialEnergy_nonneg (p : ℝ) (f : Lp ℂ 2 (volume : Measure E)) :
    0 ≤ potentialEnergy p f :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- For `p > -1` the potential term is the `(p + 1)`-th power of the `L^{p+1}` norm of `f`. This
holds also when `f ∉ L^{p+1}`, where both sides are `0`. -/
theorem potentialEnergy_eq_lpNorm_rpow {p : ℝ} (hp : -1 < p) (f : Lp ℂ 2 (volume : Measure E)) :
    potentialEnergy p f = lpNorm f (ENNReal.ofReal (p + 1)) volume ^ (p + 1) := by
  have hp1 : 0 < p + 1 := by linarith
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simpa using hp1) ENNReal.ofReal_ne_top
    (Lp.aestronglyMeasurable f), ENNReal.toReal_ofReal hp1.le, ← potentialEnergy_def,
    ← Real.rpow_mul (potentialEnergy_nonneg p f), inv_mul_cancel₀ hp1.ne', Real.rpow_one]

/-- The potential term is homogeneous of degree `p + 1`: `∫ |cf|^{p+1} = |c|^{p+1} ∫ |f|^{p+1}`. -/
theorem potentialEnergy_smul (p : ℝ) (c : ℂ) (f : Lp ℂ 2 (volume : Measure E)) :
    potentialEnergy p (c • f) = ‖c‖ ^ (p + 1) * potentialEnergy p f := by
  rw [potentialEnergy_def, potentialEnergy_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with x hx
  rw [hx, Pi.smul_apply, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

/-- **Dilation law of the potential term.** The normalized dilation
`f ↦ r ^ (-d/2) • f (r⁻¹ • ·)` of `L²` by `r > 0` (`MeasureTheory.Measure.dilateLp`), where `d` is
the dimension of `E`, multiplies `∫ |f|^{p+1}` by `r ^ (-d(p - 1)/2)`. -/
theorem potentialEnergy_dilateLp (p : ℝ) {r : ℝ} (hr : 0 < r) (f : Lp ℂ 2 (volume : Measure E)) :
    potentialEnergy p (Measure.dilateLp volume ℝ 2 r hr f) =
      r ^ (-((finrank ℝ E : ℝ) * (p - 1) / 2)) * potentialEnergy p f := by
  have hae : (fun x ↦ ‖(Measure.dilateLp volume ℝ 2 r hr f : E → ℂ) x‖ ^ (p + 1)) =ᵐ[volume]
      fun x ↦ (r ^ (-((finrank ℝ E : ℝ) / 2))) ^ (p + 1) * ‖(f : E → ℂ) (r⁻¹ • x)‖ ^ (p + 1) := by
    filter_upwards [Measure.coeFn_dilateLp (𝕜 := ℝ) hr f] with x hx
    rw [hx, norm_smul, Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofNat,
      Real.mul_rpow (by positivity) (norm_nonneg _)]
  rw [potentialEnergy_def, integral_congr_ae hae, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun x ↦ ‖(f : E → ℂ) x‖ ^ (p + 1)) hr.le,
    smul_eq_mul, ← potentialEnergy_def, ← mul_assoc, ← Real.rpow_mul hr.le, ← Real.rpow_natCast,
    ← Real.rpow_add hr]
  congr 2
  ring

/-- The potential term of `0` is `0`, for `p ≠ -1`. -/
@[simp]
theorem potentialEnergy_zero {p : ℝ} (hp : p + 1 ≠ 0) :
    potentialEnergy p (0 : Lp ℂ 2 (volume : Measure E)) = 0 := by
  simpa [Real.zero_rpow hp] using potentialEnergy_smul p 0 (0 : Lp ℂ 2 (volume : Measure E))

/-- Sobolev's embedding `H¹ ⊆ L^{p+1}` under the hypotheses of the energy estimates:
`‖f‖_{p+1} ≤ C (‖f‖₂ + ‖∇f‖₂)`, together with `L^{p+1}` membership on `H¹`. -/
private theorem exists_eLpNorm_le {p : ℝ} (hp : 1 ≤ p)
    (hpd : ((finrank ℝ E : ℝ) - 2) * (p + 1) ≤ 2 * finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm f (ENNReal.ofReal (p + 1)) volume ≤ C * (‖f‖ₑ + Lp.eHomogeneousSobolevNorm f 1) ∧
        (Lp.eHomogeneousSobolevNorm f 1 ≠ ∞ → MemLp f (ENNReal.ofReal (p + 1)) volume) := by
  have hq : 2 ≤ (p + 1).toNNReal := by
    rw [← Real.toNNReal_ofNat, Real.toNNReal_le_toNNReal_iff (by linarith)]
    linarith
  have hqd : ((finrank ℝ E : ℝ) - 2 * 1) * ((p + 1).toNNReal : ℝ) ≤ 2 * finrank ℝ E := by
    rwa [mul_one, Real.coe_toNNReal _ (by linarith)]
  obtain ⟨C, hC⟩ := Lp.exists_eLpNorm_le_mul_enorm_add_eHomogeneousSobolevNorm_of_le (F := ℂ) hq hqd
  refine ⟨C, fun f ↦ ⟨?_, fun hf ↦ ?_⟩⟩
  · simpa only [ENNReal.ofNNReal_toNNReal] using hC f
  · simpa only [ENNReal.ofNNReal_toNNReal] using
      Lp.memLp_of_eHomogeneousSobolevNorm_ne_top hq hqd hf

/-- **The potential term converges on `H¹`.** Let `1 ≤ p` with `(d - 2)(p + 1) ≤ 2d`, where `d` is
the dimension of `E`: `p` is at most the energy-critical power `(d + 2)/(d - 2)` when `d ≥ 3`, and
arbitrary when `d ≤ 2`. Then `|f|^{p+1}` is integrable for every `f ∈ L²` with finite
`‖∇f‖₂ = |f|_{\dot H^1}`. -/
theorem integrable_norm_rpow_of_eHomogeneousSobolevNorm_ne_top {p : ℝ} (hp : 1 ≤ p)
    (hpd : ((finrank ℝ E : ℝ) - 2) * (p + 1) ≤ 2 * finrank ℝ E)
    {f : Lp ℂ 2 (volume : Measure E)} (hf : Lp.eHomogeneousSobolevNorm f 1 ≠ ∞) :
    Integrable (fun x ↦ ‖(f : E → ℂ) x‖ ^ (p + 1)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le hp hpd
  simpa [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ p + 1)] using
    ((hC f).2 hf).integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top

/-- **The potential term is bounded on `H¹`.** Let `1 ≤ p` with `(d - 2)(p + 1) ≤ 2d`, where `d` is
the dimension of `E`. Then `∫ |f|^{p+1} ≤ C (‖f‖₂ + ‖∇f‖₂)^{p+1}` for every `f ∈ L²` with finite
`‖∇f‖₂ = |f|_{\dot H^1}`, with `C` independent of `f`. -/
theorem exists_potentialEnergy_le {p : ℝ} (hp : 1 ≤ p)
    (hpd : ((finrank ℝ E : ℝ) - 2) * (p + 1) ≤ 2 * finrank ℝ E) :
    ∃ C : ℝ, ∀ f : Lp ℂ 2 (volume : Measure E), Lp.eHomogeneousSobolevNorm f 1 ≠ ∞ →
      potentialEnergy p f ≤ C * (‖f‖ + (Lp.eHomogeneousSobolevNorm f 1).toReal) ^ (p + 1) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le hp hpd
  refine ⟨(C : ℝ) ^ (p + 1), fun f hf ↦ ?_⟩
  rw [potentialEnergy_eq_lpNorm_rpow (by linarith), ← Real.mul_rpow C.coe_nonneg (by positivity)]
  refine Real.rpow_le_rpow lpNorm_nonneg ?_ (by linarith)
  rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ C * _)]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hC f).1.trans_eq ?_)
  rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg, ofReal_norm, ENNReal.ofReal_toReal hf]

/-- **Continuity of the potential term on `H¹`.** Let `1 ≤ p` with `(d - 2)(p + 1) ≤ 2d`, where
`d` is the dimension of `E`. If `fᵢ → f` in `H¹`, that is `fᵢ → f` in `L²` and
`‖∇(fᵢ - f)‖₂ = |fᵢ - f|_{\dot H^1} → 0`, then `∫ |fᵢ|^{p+1} → ∫ |f|^{p+1}`. -/
theorem tendsto_potentialEnergy {ι : Type*} {l : Filter ι} {p : ℝ} (hp : 1 ≤ p)
    (hpd : ((finrank ℝ E : ℝ) - 2) * (p + 1) ≤ 2 * finrank ℝ E)
    {f : ι → Lp ℂ 2 (volume : Measure E)} {f₀ : Lp ℂ 2 (volume : Measure E)}
    (hf : Tendsto f l (𝓝 f₀))
    (hf' : Tendsto (fun i ↦ Lp.eHomogeneousSobolevNorm (f i - f₀) 1) l (𝓝 0)) :
    Tendsto (fun i ↦ potentialEnergy p (f i)) l (𝓝 (potentialEnergy p f₀)) := by
  set q : ℝ≥0∞ := ENNReal.ofReal (p + 1)
  have hq : 1 ≤ q := by simp [q]; linarith
  obtain ⟨C, hC⟩ := exists_eLpNorm_le hp hpd
  -- `‖fᵢ - f₀‖_{p+1} ≤ C (‖fᵢ - f₀‖₂ + |fᵢ - f₀|_{\dot H^1}) → 0`.
  have hsub : Tendsto (fun i ↦ eLpNorm (⇑(f i) - ⇑f₀) q volume) l (𝓝 0) := by
    have h2 : Tendsto (fun i ↦ ‖f i - f₀‖ₑ) l (𝓝 0) := by
      exact (continuous_eNorm.tendsto' 0 0 eNorm_zero).comp (tendsto_sub_nhds_zero_iff.2 hf)
    have hbound : Tendsto (fun i ↦ (C : ℝ≥0∞) *
        (‖f i - f₀‖ₑ + Lp.eHomogeneousSobolevNorm (f i - f₀) 1)) l (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (h2.add hf') (Or.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ ↦ zero_le) fun i ↦ ?_
    rw [← eLpNorm_congr_ae (Lp.coeFn_sub (f i) f₀)]
    exact (hC _).1
  -- Hence `‖fᵢ‖_{p+1} → ‖f₀‖_{p+1}`, by the triangle inequality in `L^{p+1}`; when
  -- `f₀ ∉ L^{p+1}`, eventually `fᵢ ∉ L^{p+1}` and both potential terms are `0`.
  have hnorm : Tendsto (fun i ↦ lpNorm (f i) q volume) l (𝓝 (lpNorm f₀ q volume)) := by
    refine tendsto_toReal_of_le_add_of_le_add hsub (.of_forall fun i ↦ ?_)
      (.of_forall fun i ↦ ?_)
    · calc eLpNorm (f i) q volume = eLpNorm (⇑f₀ + (⇑(f i) - ⇑f₀)) q volume := by
            rw [add_sub_cancel]
        _ ≤ _ := eLpNorm_add_le hq
    · calc eLpNorm f₀ q volume = eLpNorm (⇑(f i) + (⇑f₀ - ⇑(f i))) q volume := by
            rw [add_sub_cancel]
        _ ≤ _ := eLpNorm_add_le hq
        _ = _ := by rw [eLpNorm_sub_comm]
  simp_rw [potentialEnergy_eq_lpNorm_rpow (by linarith : -1 < p)]
  exact hnorm.rpow_const (Or.inr (by linarith))

/-! ### The energy -/

/-- The **energy** `E(f, g) = ½‖g‖₂² + ½‖∇f‖₂² + ½m²‖f‖₂² + (μ / (p + 1)) ∫ |f|^{p+1}` of the
semilinear wave or Klein–Gordon equation `∂ₜ²u - Δu + m²u + μ|u|^{p-1}u = 0` at position `f` and
velocity `g` in `L²(E, ℂ)`, where `‖∇f‖₂ = |f|_{\dot H^1}`
(`MeasureTheory.Lp.eHomogeneousSobolevNorm`). It is meaningful on the energy space `H¹ × L²` for
`1 ≤ p` at most the energy-critical power, `(d - 2)(p + 1) ≤ 2d` where `d` is the dimension of `E`
(`TauCeti.NLW.tendsto_energy`). Outside this range junk values may enter: when
`|f|_{\dot H^1} = ∞` the gradient term is read as `0`, and when `|f|^{p+1}` is not integrable the
potential term is `0`. -/
def energy (μ m p : ℝ) (f g : Lp ℂ 2 (volume : Measure E)) : ℝ :=
  ‖g‖ ^ 2 / 2 + (Lp.eHomogeneousSobolevNorm f 1).toReal ^ 2 / 2 + m ^ 2 * ‖f‖ ^ 2 / 2 +
    μ / (p + 1) * potentialEnergy p f

/-- Unfolding lemma for `TauCeti.NLW.energy`. -/
theorem energy_def (μ m p : ℝ) (f g : Lp ℂ 2 (volume : Measure E)) :
    energy μ m p f g = ‖g‖ ^ 2 / 2 + (Lp.eHomogeneousSobolevNorm f 1).toReal ^ 2 / 2 +
      m ^ 2 * ‖f‖ ^ 2 / 2 + μ / (p + 1) * potentialEnergy p f :=
  (rfl)

/-- The energy of the zero state is `0`. -/
@[simp]
theorem energy_zero (μ m p : ℝ) : energy μ m p (0 : Lp ℂ 2 (volume : Measure E)) 0 = 0 := by
  rcases eq_or_ne (p + 1) 0 with hp | hp
  · simp [energy_def, hp, Lp.eHomogeneousSobolevNorm_zero_left]
  · simp [energy_def, potentialEnergy_zero hp, Lp.eHomogeneousSobolevNorm_zero_left]

/-- **Coercivity of the defocusing energy.** For `μ ≥ 0` and `p ≥ -1`, the energy controls the
energy norm: `‖g‖₂² + ‖∇f‖₂² + m²‖f‖₂² ≤ 2E(f, g)`. -/
theorem norm_sq_add_toReal_sq_add_le_two_mul_energy {μ : ℝ} (hμ : 0 ≤ μ) (m : ℝ) {p : ℝ}
    (hp : -1 ≤ p) (f g : Lp ℂ 2 (volume : Measure E)) :
    ‖g‖ ^ 2 + (Lp.eHomogeneousSobolevNorm f 1).toReal ^ 2 + m ^ 2 * ‖f‖ ^ 2 ≤
      2 * energy μ m p f g := by
  have := mul_nonneg (div_nonneg hμ (by linarith : (0 : ℝ) ≤ p + 1)) (potentialEnergy_nonneg p f)
  rw [energy_def]
  linarith

/-- For `μ ≥ 0` and `p ≥ -1` the energy is nonnegative. -/
theorem energy_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (m : ℝ) {p : ℝ} (hp : -1 ≤ p)
    (f g : Lp ℂ 2 (volume : Measure E)) : 0 ≤ energy μ m p f g := by
  have := norm_sq_add_toReal_sq_add_le_two_mul_energy hμ m hp f g
  nlinarith [sq_nonneg ‖g‖, sq_nonneg (Lp.eHomogeneousSobolevNorm f 1).toReal,
    mul_nonneg (sq_nonneg m) (sq_nonneg ‖f‖)]

/-- **Continuity of the energy on `H¹ × L²`.** Let `1 ≤ p` with `(d - 2)(p + 1) ≤ 2d`, where `d` is
the dimension of `E`. If `fᵢ → f` in `H¹`, that is `fᵢ → f` in `L²` and
`‖∇(fᵢ - f)‖₂ = |fᵢ - f|_{\dot H^1} → 0`, and `gᵢ → g` in `L²`, then `E(fᵢ, gᵢ) → E(f, g)`. -/
theorem tendsto_energy {ι : Type*} {l : Filter ι} (μ m : ℝ) {p : ℝ} (hp : 1 ≤ p)
    (hpd : ((finrank ℝ E : ℝ) - 2) * (p + 1) ≤ 2 * finrank ℝ E)
    {f g : ι → Lp ℂ 2 (volume : Measure E)} {f₀ g₀ : Lp ℂ 2 (volume : Measure E)}
    (hf : Tendsto f l (𝓝 f₀))
    (hf' : Tendsto (fun i ↦ Lp.eHomogeneousSobolevNorm (f i - f₀) 1) l (𝓝 0))
    (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun i ↦ energy μ m p (f i) (g i)) l (𝓝 (energy μ m p f₀ g₀)) := by
  -- `|fᵢ|_{\dot H^1} → |f₀|_{\dot H^1}`, by the triangle inequality for the seminorm.
  have hgrad : Tendsto (fun i ↦ (Lp.eHomogeneousSobolevNorm (f i) 1).toReal) l
      (𝓝 (Lp.eHomogeneousSobolevNorm f₀ 1).toReal) := by
    refine tendsto_toReal_of_le_add_of_le_add hf' (.of_forall fun i ↦ ?_) (.of_forall fun i ↦ ?_)
    · simpa using Lp.eHomogeneousSobolevNorm_add_le f₀ (f i - f₀) 1
    · have h := Lp.eHomogeneousSobolevNorm_add_le (f i) (-(f i - f₀)) 1
      rw [← neg_one_smul ℂ (f i - f₀), Lp.eHomogeneousSobolevNorm_smul] at h
      simpa using h
  simp_rw [energy_def]
  refine (((((continuous_norm.tendsto _).comp hg).pow 2).div_const 2).add
    ((hgrad.pow 2).div_const 2)).add
    ((((continuous_norm.tendsto _).comp hf).pow 2).const_mul _ |>.div_const 2) |>.add
    ((tendsto_potentialEnergy hp hpd hf hf').const_mul _)

end NLW

end TauCeti
