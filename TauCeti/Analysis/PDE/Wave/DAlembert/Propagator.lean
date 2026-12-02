/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Classical
public import TauCeti.Analysis.PDE.Wave.DAlembert.Basic
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# The wave propagators on the line and the absence of Strichartz estimates

On the real line, `D = √(-Δ)` has the symbol `2π |ξ|`, and the wave propagators `cos(tD)` and
`D⁻¹ sin(tD)` of `TauCeti.Analysis.PDE.Wave.Propagator` are given by d'Alembert's formula
(`TauCeti.PDE.dAlembert`): for Schwartz data `f, g`,

`cos(tD) f (x) = (f(x + t) + f(x - t)) / 2`,  `D⁻¹ sin(tD) g (x) = (1 / 2) ∫_{x - t}^{x + t} g`

almost everywhere (`TauCeti.coeFn_waveCosPropagator_toLp`, `TauCeti.coeFn_waveSinPropagator_toLp`).
This holds because the classical solution `TauCeti.waveSolution f g` of `∂ₜ²u = ∂ₓ²u` with these
data is d'Alembert's formula (`TauCeti.waveSolution_eq_dAlembert`), every classical solution on the
line being given by it (`TauCeti.PDE.eq_dAlembert_of_deriv_deriv_eq`).

d'Alembert's formula gives the bounds of the one-dimensional equation in every `Lʳ`, `1 ≤ r ≤ ∞`,
not only in `L²`:

* `‖cos(tD) f‖_r ≤ ‖f‖_r` (`TauCeti.eLpNorm_waveCosPropagator_toLp_le`), since translations
  preserve the `Lʳ` norm;
* `‖D⁻¹ sin(tD) g‖_r ≤ |t| ‖g‖_r` (`TauCeti.eLpNorm_waveSinPropagator_toLp_le`), by Minkowski's
  integral inequality;
* hence, on any measure `ν` of times, `‖cos(tD) f‖_{L^q(ν; Lʳ)} ≤ ν(ℝ)^{1/q} ‖f‖_r`
  (`TauCeti.eLpNorm_eLpNorm_waveCosPropagator_toLp_le`): `T^{1/q} ‖f‖_r` on `[0, T]`, and
  `‖f‖_r` for `q = ∞` on the whole line.

The equation has **no dispersion**: the dispersive decay exponent `(n - 1) / 2` of the wave
equation in dimension `n` vanishes for `n = 1`. If `f` vanishes outside `(-R, R)` and `|t| ≥ R`,
the two halves of `cos(tD) f` have disjoint supports, so `‖f‖_r ≤ 2 ‖cos(tD) f‖_r`
(`TauCeti.eLpNorm_le_two_mul_eLpNorm_waveCosPropagator_toLp`) and the `Lʳ` norm does not decay.
Consequently there is **no Strichartz estimate with a finite time exponent** on the line:

* on `[0, T]` the mixed norm `‖cos(tD) f‖_{L^q_t Lʳ_x}`, `0 < q < ∞`, is at least
  `(T - R)^{1/q} ‖f‖_r / 2`
  (`TauCeti.ofReal_sub_rpow_mul_eLpNorm_le_two_mul_eLpNorm_eLpNorm_waveCosPropagator_toLp`), so
  no bound independent of `T` holds, and for `r ≥ 1`, together with the upper bound, it grows
  exactly like `T^{1/q}`;
* on the whole time line it is infinite for every nonzero compactly supported Schwartz `f`
  (`TauCeti.eLpNorm_eLpNorm_waveCosPropagator_toLp_eq_top`).

This matches the wave-admissibility condition `2 / q + (n - 1) / r ≤ (n - 1) / 2`, which for
`n = 1` leaves only `q = ∞`, where the bound `‖f‖_r` above holds. The Strichartz estimates in
dimension `n ≥ 2` are in `TauCeti.Analysis.PDE.Wave.Strichartz` and the files built on it.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.4.1 (d'Alembert's formula).
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3 (the dispersive decay of the wave propagators
  and the wave Strichartz estimates).
-/

public section

noncomputable section

open scoped SchwartzMap Laplacian ENNReal Interval
open MeasureTheory Set

namespace TauCeti

section Classical

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **The classical wave solution on the line is d'Alembert's formula.** For Schwartz data `f, g`
on `ℝ`, the inverse Fourier integral `TauCeti.waveSolution f g` equals
`(f(x + t) + f(x - t)) / 2 + (1 / 2) ∫_{x - t}^{x + t} g` at every point. -/
theorem waveSolution_eq_dAlembert (f g : 𝓢(ℝ, F)) (t x : ℝ) :
    waveSolution f g t x = PDE.dAlembert f g t x := by
  have h := PDE.eq_dAlembert_of_deriv_deriv_eq ((contDiff_waveSolution f g).of_le (by simp))
    (fun t x ↦ by
      rw [deriv_deriv_waveSolution, InnerProductSpace.laplacian_eq_iteratedDeriv_real,
        iteratedDeriv_succ, iteratedDeriv_one]) t x
  rw [h, waveSolution_time_zero]
  congr 1
  exact funext (deriv_waveSolution_time_zero f g)

end Classical

section L2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `‖2‖ₑ = 2` in `ℝ`. -/
private theorem enorm_two : ‖(2 : ℝ)‖ₑ = 2 := by
  rw [Real.eNorm_eq_ofReal zero_le_two, ENNReal.ofReal_ofNat]

/-- `‖1 / 2‖ₑ * 2 = 1` in `ℝ`. -/
private theorem enorm_inv_two_mul : ‖(2 : ℝ)⁻¹‖ₑ * 2 = 1 := by
  rw [eNorm_inv two_ne_zero, enorm_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- **The wave propagators on the line are given by d'Alembert's formula.** For Schwartz data
`f, g` on `ℝ`, `cos(tD) f + D⁻¹ sin(tD) g` is represented by `TauCeti.PDE.dAlembert f g t`. -/
theorem waveCosPropagator_add_waveSinPropagator_ae_eq_dAlembert (f g : 𝓢(ℝ, F)) (t : ℝ) :
    ⇑(waveCosPropagator F t (f.toLp 2) + waveSinPropagator F t (g.toLp 2) :
        Lp F 2 (volume : Measure ℝ)) =ᵐ[volume] PDE.dAlembert f g t :=
  (waveSolution_ae_eq_waveCosPropagator_add_waveSinPropagator f g t).symm.trans
    (Filter.EventuallyEq.of_eq (funext (waveSolution_eq_dAlembert f g t)))

/-- **`cos(tD)` on the line** is the average of the two translates by `t`: for a Schwartz function
`f` on `ℝ`, `cos(tD) f (x) = (f(x + t) + f(x - t)) / 2` almost everywhere. -/
theorem coeFn_waveCosPropagator_toLp (f : 𝓢(ℝ, F)) (t : ℝ) :
    ⇑(waveCosPropagator F t (f.toLp 2)) =ᵐ[volume]
      fun x ↦ (2 : ℝ)⁻¹ • (f (x + t) + f (x - t)) := by
  have h0 : (0 : 𝓢(ℝ, F)).toLp 2 = 0 := map_zero (SchwartzMap.toLpCLM ℂ F 2 volume)
  refine (by simpa [h0] using waveCosPropagator_add_waveSinPropagator_ae_eq_dAlembert f 0 t :
    _ =ᵐ[volume] PDE.dAlembert f 0 t).trans (Filter.Eventually.of_forall fun x ↦ ?_)
  exact PDE.dAlembert_zero_right f t x

/-- **`D⁻¹ sin(tD)` on the line** is half the integral over the interval between `x - t` and
`x + t`: for a Schwartz function `g` on `ℝ`, `D⁻¹ sin(tD) g (x) = (1 / 2) ∫_{x - t}^{x + t} g`
almost everywhere. -/
theorem coeFn_waveSinPropagator_toLp (g : 𝓢(ℝ, F)) (t : ℝ) :
    ⇑(waveSinPropagator F t (g.toLp 2)) =ᵐ[volume]
      fun x ↦ (2 : ℝ)⁻¹ • ∫ y in x - t..x + t, g y := by
  have h0 : (0 : 𝓢(ℝ, F)).toLp 2 = 0 := map_zero (SchwartzMap.toLpCLM ℂ F 2 volume)
  refine (by simpa [h0] using waveCosPropagator_add_waveSinPropagator_ae_eq_dAlembert 0 g t :
    _ =ᵐ[volume] PDE.dAlembert 0 g t).trans (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [PDE.dAlembert_def]

/-- **`cos(tD)` is an `Lʳ` contraction on the line**, for every `1 ≤ r ≤ ∞`:
`‖cos(tD) f‖_r ≤ ‖f‖_r` for every Schwartz function `f` on `ℝ` and every time `t`. -/
theorem eLpNorm_waveCosPropagator_toLp_le {r : ℝ≥0∞} (hr : 1 ≤ r) (f : 𝓢(ℝ, F)) (t : ℝ) :
    eLpNorm (waveCosPropagator F t (f.toLp 2)) r volume ≤ eLpNorm f r volume := by
  have h₂ : eLpNorm (fun x ↦ f (x - t)) r volume = eLpNorm f r volume := by
    simpa only [sub_eq_add_neg] using eLpNorm_comp_add_right (mu := volume) (p := r) f (-t)
  rw [eLpNorm_congr_ae (coeFn_waveCosPropagator_toLp f t)]
  calc eLpNorm (fun x ↦ (2 : ℝ)⁻¹ • (f (x + t) + f (x - t))) r volume
      = ‖(2 : ℝ)⁻¹‖ₑ * eLpNorm (fun x ↦ f (x + t) + f (x - t)) r volume :=
        eLpNorm_const_smul (2 : ℝ)⁻¹ (fun x ↦ f (x + t) + f (x - t)) r volume
    _ ≤ ‖(2 : ℝ)⁻¹‖ₑ * (eLpNorm (fun x ↦ f (x + t)) r volume +
          eLpNorm (fun x ↦ f (x - t)) r volume) := by
        gcongr
        exact eLpNorm_add_le (f := fun x ↦ f (x + t)) (g := fun x ↦ f (x - t)) hr
    _ = eLpNorm f r volume := by
        rw [eLpNorm_comp_add_right, h₂, ← two_mul, ← mul_assoc, enorm_inv_two_mul, one_mul]

/-- **The finite-time bound for `D⁻¹ sin(tD)` on the line**, for every `1 ≤ r ≤ ∞`:
`‖D⁻¹ sin(tD) g‖_r ≤ |t| ‖g‖_r` for every Schwartz function `g` on `ℝ`. -/
theorem eLpNorm_waveSinPropagator_toLp_le {r : ℝ≥0∞} (hr : 1 ≤ r) (g : 𝓢(ℝ, F)) (t : ℝ) :
    eLpNorm (waveSinPropagator F t (g.toLp 2)) r volume ≤
      ENNReal.ofReal |t| * eLpNorm g r volume := by
  have hae := coeFn_waveSinPropagator_toLp g t
  have key (x : ℝ) : ‖(2 : ℝ)⁻¹ • ∫ y in x - t..x + t, g y‖ₑ =
      ‖(2 : ℝ)⁻¹ • ∫ s in Ι (-t) t, g (x + s)‖ₑ := by
    rw [eNorm_smul, eNorm_smul, ← ofReal_norm (∫ y in x - t..x + t, g y),
      ← ofReal_norm (∫ s in Ι (-t) t, g (x + s)),
      ← intervalIntegral.norm_integral_eq_norm_integral_uIoc,
      intervalIntegral.integral_comp_add_left, ← sub_eq_add_neg]
  rw [eLpNorm_congr_ae hae]
  calc eLpNorm (fun x ↦ (2 : ℝ)⁻¹ • ∫ y in x - t..x + t, g y) r volume
      ≤ eLpNorm (fun x ↦ (2 : ℝ)⁻¹ • ∫ s in Ι (-t) t, g (x + s)) r volume :=
        eLpNorm_mono_eNorm ((Lp.aestronglyMeasurable _).congr hae) fun x ↦ (key x).le
    _ = ‖(2 : ℝ)⁻¹‖ₑ * eLpNorm (fun x ↦ ∫ s in Ι (-t) t, g (x + s)) r volume :=
        eLpNorm_const_smul (2 : ℝ)⁻¹ (fun x ↦ ∫ s in Ι (-t) t, g (x + s)) r volume
    _ ≤ ‖(2 : ℝ)⁻¹‖ₑ * ∫⁻ s in Ι (-t) t, eLpNorm (fun x ↦ g (x + s)) r volume := by
        gcongr
        exact eLpNorm_integral_le_lintegral_eLpNorm (F := fun x s ↦ g (x + s))
          (g.continuous.comp continuous_add).aestronglyMeasurable
          (fun s ↦ g.continuous.comp (continuous_add_const s)) hr
    _ = ENNReal.ofReal |t| * eLpNorm g r volume := by
        simp_rw [eLpNorm_comp_add_right, setLIntegral_const, Real.volume_uIoc,
          sub_neg_eq_add, ← two_mul, abs_mul, abs_two, ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat, mul_comm (eLpNorm _ r volume), ← mul_assoc, enorm_inv_two_mul,
          one_mul]

/-- **No dispersive decay on the line.** If the Schwartz function `f` vanishes outside `(-R, R)`
and `|t| ≥ R`, then `‖f‖_r ≤ 2 ‖cos(tD) f‖_r` for every exponent `r`: the two translates in
`cos(tD) f = (f(· + t) + f(· - t)) / 2` have disjoint supports, so the `Lʳ` norm of `cos(tD) f`
does not tend to `0` as `|t| → ∞`. -/
theorem eLpNorm_le_two_mul_eLpNorm_waveCosPropagator_toLp {f : 𝓢(ℝ, F)} {R t : ℝ}
    (hf : ∀ z, R ≤ |z| → f z = 0) (ht : R ≤ |t|) (r : ℝ≥0∞) :
    eLpNorm f r volume ≤ 2 * eLpNorm (waveCosPropagator F t (f.toLp 2)) r volume := by
  have key (x : ℝ) : ‖f (x - t)‖ₑ ≤ ‖(2 : ℝ) • ((2 : ℝ)⁻¹ • (f (x + t) + f (x - t)))‖ₑ := by
    rcases lt_or_ge |x - t| R with hx | hx
    · have h2t : R ≤ |x + t| := by
        have := abs_sub_abs_le_abs_sub (2 * t) (-(x - t))
        rw [abs_neg, abs_mul, abs_two, show 2 * t - -(x - t) = x + t by ring] at this
        linarith
      rw [hf _ h2t, zero_add, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    · rw [hf _ hx, eNorm_zero]
      positivity
  calc eLpNorm f r volume = eLpNorm (fun x ↦ f (x - t)) r volume := by
        simpa only [sub_eq_add_neg] using
          (eLpNorm_comp_add_right (mu := volume) (p := r) f (-t)).symm
    _ ≤ eLpNorm (fun x ↦ (2 : ℝ) • ((2 : ℝ)⁻¹ • (f (x + t) + f (x - t)))) r volume :=
        eLpNorm_mono_eNorm (f.continuous.comp (continuous_sub_right t)).aestronglyMeasurable key
    _ = ‖(2 : ℝ)‖ₑ * eLpNorm (fun x ↦ (2 : ℝ)⁻¹ • (f (x + t) + f (x - t))) r volume :=
        eLpNorm_const_smul (2 : ℝ) (fun x ↦ (2 : ℝ)⁻¹ • (f (x + t) + f (x - t))) r volume
    _ = _ := by rw [eLpNorm_congr_ae (coeFn_waveCosPropagator_toLp f t), enorm_two]

/-- The `Lʳ` norms of `cos(tD) f` form an almost everywhere strongly measurable function of `t`, for
every measure on the times. -/
private theorem aestronglyMeasurable_eLpNorm_waveCosPropagator (f : Lp F 2 (volume : Measure ℝ))
    (r : ℝ≥0∞) (ν : Measure ℝ) :
    AEStronglyMeasurable (fun t ↦ eLpNorm (waveCosPropagator F t f) r volume) ν :=
  (MeasureTheory.AEStronglyMeasurable.aemeasurable_eLpNorm_Lp
    (continuous_waveCosPropagator_apply f).aestronglyMeasurable
    (Measure.AbsolutelyContinuous.refl _) r).aestronglyMeasurable

/-- **Mixed-norm bound on the line.** For `1 ≤ r ≤ ∞`, every exponent `q` and every measure `ν` on
the times, `‖cos(tD) f‖_{L^q(ν; Lʳ)} ≤ ν(ℝ)^{1/q} ‖f‖_r` for every Schwartz function `f` on `ℝ`.
For `ν` the Lebesgue measure on `[0, T]` the factor is `T^{1/q}`; for `q = ∞` it is `1`, also on
the whole line. -/
theorem eLpNorm_eLpNorm_waveCosPropagator_toLp_le {r : ℝ≥0∞} (hr : 1 ≤ r) (f : 𝓢(ℝ, F))
    (q : ℝ≥0∞) (ν : Measure ℝ) :
    eLpNorm (fun t ↦ eLpNorm (waveCosPropagator F t (f.toLp 2)) r volume) q ν ≤
      ν univ ^ q.toReal⁻¹ * eLpNorm f r volume := by
  rw [mul_comm, ← smul_eq_mul]
  exact eLpNorm_le_of_ae_eNorm_bound (aestronglyMeasurable_eLpNorm_waveCosPropagator _ r ν)
    (Filter.Eventually.of_forall fun t ↦ eLpNorm_waveCosPropagator_toLp_le hr f t)

/-- **Mixed-norm lower bound on the line.** Let the Schwartz function `f` vanish outside
`(-R, R)` and let `0 < q < ∞`. For every measure `ν` on the times and every measurable set `s` of
times `t` with `|t| ≥ R`, `‖f‖_r ν(s)^{1/q} ≤ 2 ‖cos(tD) f‖_{L^q(ν; Lʳ)}`. -/
theorem eLpNorm_mul_rpow_le_two_mul_eLpNorm_eLpNorm_waveCosPropagator_toLp {f : 𝓢(ℝ, F)}
    {R : ℝ} (hf : ∀ z, R ≤ |z| → f z = 0) (r : ℝ≥0∞) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞)
    (ν : Measure ℝ) {s : Set ℝ} (hs : MeasurableSet s) (hsR : ∀ t ∈ s, R ≤ |t|) :
    eLpNorm f r volume * ν s ^ (1 / q.toReal) ≤
      2 * eLpNorm (fun t ↦ eLpNorm (waveCosPropagator F t (f.toLp 2)) r volume) q ν := by
  rw [← eNorm_eq_self (eLpNorm f r volume), ← eLpNorm_indicator_const hs.nullMeasurableSet hq0 hq,
    ← eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hq0)]
  refine eLpNorm_mono_eNorm ((aestronglyMeasurable_const).indicator hs) fun t ↦ ?_
  by_cases ht : t ∈ s
  · rw [indicator_of_mem ht, eNorm_eq_self, eNorm_eq_self]
    exact eLpNorm_le_two_mul_eLpNorm_waveCosPropagator_toLp hf (hsR t ht) r
  · rw [indicator_of_notMem ht, eNorm_zero]
    positivity

/-- **The mixed norm on `[0, T]` grows like `T^{1/q}`.** Let the Schwartz function `f` vanish
outside `(-R, R)` and let `0 < q < ∞`. Then
`(T - R)^{1/q} ‖f‖_r ≤ 2 ‖cos(tD) f‖_{L^q([0, T]; Lʳ)}`, so no Strichartz estimate
`‖cos(tD) f‖_{L^q([0, T]; Lʳ)} ≤ C ‖f‖` with `C` independent of `T` holds on the line. -/
theorem ofReal_sub_rpow_mul_eLpNorm_le_two_mul_eLpNorm_eLpNorm_waveCosPropagator_toLp
    {f : 𝓢(ℝ, F)} {R : ℝ} (hf : ∀ z, R ≤ |z| → f z = 0) (r : ℝ≥0∞) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq : q ≠ ∞) (T : ℝ) :
    ENNReal.ofReal (T - R) ^ (1 / q.toReal) * eLpNorm f r volume ≤
      2 * eLpNorm (fun t ↦ eLpNorm (waveCosPropagator F t (f.toLp 2)) r volume) q
        (volume.restrict (Icc 0 T)) := by
  rcases lt_or_ge R 0 with hR | hR
  · have h0 : ⇑f = 0 := funext fun z ↦ hf z (hR.le.trans (abs_nonneg z))
    simp [h0]
  rw [mul_comm]
  convert eLpNorm_mul_rpow_le_two_mul_eLpNorm_eLpNorm_waveCosPropagator_toLp hf r hq0 hq _
    measurableSet_Icc (s := Icc R T) fun t ht ↦ ht.1.trans (le_abs_self t) using 3
  rw [Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc, max_eq_left hR, min_self,
    Real.volume_Icc]

/-- **No Strichartz estimate with a finite time exponent on the line.** For every nonzero
compactly supported Schwartz function `f` on `ℝ`, every exponent `r ≠ 0` and every `0 < q < ∞`,
the mixed norm `‖cos(tD) f‖_{L^q_t Lʳ_x}` over the whole time line is infinite. -/
theorem eLpNorm_eLpNorm_waveCosPropagator_toLp_eq_top {f : 𝓢(ℝ, F)}
    (hf : HasCompactSupport f) (hf0 : f ≠ 0) {r : ℝ≥0∞} (hr : r ≠ 0) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq : q ≠ ∞) :
    eLpNorm (fun t ↦ eLpNorm (waveCosPropagator F t (f.toLp 2)) r volume) q volume = ∞ := by
  obtain ⟨R, -, hfR⟩ := hf.exists_pos_le_norm
  have hf' : eLpNorm f r volume ≠ 0 := by
    rw [Ne, eLpNorm_eq_zero_iff hr]
    exact fun h ↦ hf0 (SchwartzMap.ext (congrFun
      ((f.continuous.ae_eq_iff_eq volume continuous_zero).1 h)))
  have h := eLpNorm_mul_rpow_le_two_mul_eLpNorm_eLpNorm_waveCosPropagator_toLp
    (fun z hz ↦ hfR z hz) r hq0 hq volume measurableSet_Ici (s := Ici R)
    fun t ht ↦ (mem_Ici.1 ht).trans (le_abs_self t)
  rw [Real.volume_Ici, ENNReal.top_rpow_of_pos (one_div_pos.2 (ENNReal.toReal_pos hq0 hq)),
    ENNReal.mul_top hf', top_le_iff, ENNReal.mul_eq_top] at h
  simpa using h

end L2

end TauCeti
