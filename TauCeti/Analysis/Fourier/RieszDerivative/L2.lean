/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszDerivative.Basic
public import TauCeti.Analysis.Sobolev.Homogeneous.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.SingularWeight

/-!
# Riesz derivatives in `L²`

The Riesz derivative on `L²` is the possibly unbounded Fourier multiplier with symbol
`(2 * Real.pi * ‖ξ‖) ^ s`. The relation `MeasureTheory.Lp.IsRieszDerivOf` records its graph:
its domain consists exactly of the functions with finite homogeneous Sobolev seminorm of
order `s`. For nonnegative orders this is the Bessel-potential space `H^{s,2}`.

For Schwartz inputs the weighted Fourier transform is square integrable when
`s > -dim E / 2`. In this range the inverse Fourier integral defining `SchwartzMap.rieszDeriv`
represents the unique `L²` Riesz derivative, and Plancherel identifies its norm with the
weighted Fourier norm. The negative orders in this range are allowed by the local
square integrability of the singular symbol at the origin.

For `s ≥ 0` the symbol `(2π‖ξ‖) ^ s` is at most `(2π) ^ s (1 + ‖ξ‖ ^ 2) ^ (s / 2)`, so the `L²`
Riesz derivative is bounded by the Bessel potential:
`‖D^s f‖_{L²} ≤ (2π) ^ s ‖J^s f‖_{L²}`
(`MeasureTheory.Lp.IsRieszDerivOf.eNorm_le_of_besselPotential_eq`).

At order `2` the symbol is `4π² ‖ξ‖²`, so the Riesz derivative is `-Δ`:
`MeasureTheory.Lp.laplacian_toTemperedDistribution_eq_iff_isRieszDerivOf_neg`. By Plancherel,
`‖Δf‖₂ = 4π² ‖ ‖ξ‖² 𝓕 f ‖₂` (`MeasureTheory.Lp.norm_laplacian_eq`).

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V,
  §3 (fractional powers and their Fourier multipliers).
-/

public section

noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal Laplacian SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace MeasureTheory.Lp

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `g` is the order-`s` Riesz derivative of `f ∈ L²` when its Fourier transform equals
`(2π‖ξ‖)^s 𝓕 f` almost everywhere. This relation does not assume that the symbol is bounded. -/
def IsRieszDerivOf (f : Lp F 2 (volume : Measure E)) (s : ℝ)
    (g : Lp F 2 (volume : Measure E)) : Prop :=
  (𝓕 g : Lp F 2 (volume : Measure E)) =ᵐ[volume]
    fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • (𝓕 f : Lp F 2 (volume : Measure E)) ξ

/-- The Fourier characterization of the `L²` Riesz derivative. -/
theorem isRieszDerivOf_iff (f : Lp F 2 (volume : Measure E)) (s : ℝ)
    (g : Lp F 2 (volume : Measure E)) :
    IsRieszDerivOf f s g ↔ (𝓕 g : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • (𝓕 f : Lp F 2 (volume : Measure E)) ξ := Iff.rfl

/-- The Fourier transform weighted by the Riesz symbol is square integrable whenever
an `L²` Riesz derivative exists. -/
theorem IsRieszDerivOf.memLp {f g : Lp F 2 (volume : Measure E)} {s : ℝ}
    (h : IsRieszDerivOf f s g) :
    MemLp (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 :=
  (Lp.memLp (𝓕 g)).ae_eq h

/-- Riesz differentiation on `L²` has a unique value on its domain. -/
theorem IsRieszDerivOf.unique {f g h : Lp F 2 (volume : Measure E)} {s : ℝ}
    (hg : IsRieszDerivOf f s g) (hh : IsRieszDerivOf f s h) : g = h :=
  (fourierTransformₗᵢ E F).injective (Lp.ext (hg.trans hh.symm))

/-- An `L²` Riesz derivative exists exactly when the weighted Fourier transform is in `L²`. -/
theorem exists_isRieszDerivOf_iff (f : Lp F 2 (volume : Measure E)) (s : ℝ) :
    (∃ g, IsRieszDerivOf f s g) ↔
      MemLp (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 := by
  constructor
  · rintro ⟨g, hg⟩
    exact hg.memLp
  · intro h
    refine ⟨𝓕⁻ (h.toLp _), ?_⟩
    rw [isRieszDerivOf_iff, fourier_fourierInv_eq]
    exact h.coeFn_toLp

/-- The domain of the Riesz derivative is exactly the finite part of the homogeneous
Sobolev seminorm, at every real order. -/
theorem exists_isRieszDerivOf_iff_eHomogeneousSobolevNorm_ne_top
    (f : Lp F 2 (volume : Measure E)) (s : ℝ) :
    (∃ g, IsRieszDerivOf f s g) ↔ eHomogeneousSobolevNorm f s ≠ ∞ := by
  rw [exists_isRieszDerivOf_iff, eHomogeneousSobolevNorm_def]
  exact ⟨fun h ↦ h.eLpNorm_ne_top, fun h ↦ (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 h.lt_top⟩

/-- At nonnegative order the domain of the `L²` Riesz derivative is `H^{s,2}`. -/
theorem exists_isRieszDerivOf_iff_memSobolev (f : Lp F 2 (volume : Measure E))
    {s : ℝ} (hs : 0 ≤ s) :
    (∃ g, IsRieszDerivOf f s g) ↔
      TemperedDistribution.MemSobolev s 2 (f : 𝓢'(E, F)) := by
  rw [exists_isRieszDerivOf_iff_eHomogeneousSobolevNorm_ne_top,
    eHomogeneousSobolevNorm_ne_top_iff_memSobolev hs]

/-- Plancherel's identity for the Riesz derivative on its `L²` domain. -/
theorem IsRieszDerivOf.eNorm_eq {f g : Lp F 2 (volume : Measure E)} {s : ℝ}
    (h : IsRieszDerivOf f s g) : ‖g‖ₑ = eHomogeneousSobolevNorm f s := by
  rw [← ofReal_norm, ← norm_fourier_eq g, ofReal_norm, Lp.eNorm_def,
    eHomogeneousSobolevNorm_def]
  exact eLpNorm_congr_ae h

/-- **The Riesz derivative is bounded by the Bessel potential.** For `s ≥ 0`, if `g` is the
order-`s` Riesz derivative of `f ∈ L²` and the Bessel potential `J^s f` is the `L²` function `h`,
then `‖g‖_{L²} ≤ (2π) ^ s ‖h‖_{L²}`. Such a `g` exists exactly when `f ∈ H^{s,2}`
(`MeasureTheory.Lp.exists_isRieszDerivOf_iff_memSobolev`). -/
theorem IsRieszDerivOf.eNorm_le_of_besselPotential_eq {f g h : Lp F 2 (volume : Measure E)}
    {s : ℝ} (hs : 0 ≤ s) (hg : IsRieszDerivOf f s g)
    (hh : TemperedDistribution.besselPotential E F s (f : 𝓢'(E, F)) = (h : 𝓢'(E, F))) :
    ‖g‖ₑ ≤ ENNReal.ofReal ((2 * Real.pi) ^ s) * ‖h‖ₑ := by
  rw [hg.eNorm_eq]
  exact eHomogeneousSobolevNorm_le_of_besselPotential_eq hs hh

/-- At order zero the `L²` Riesz derivative is the input itself. -/
@[simp] theorem isRieszDerivOf_zero_iff (f g : Lp F 2 (volume : Measure E)) :
    IsRieszDerivOf f 0 g ↔ g = f := by
  simp only [isRieszDerivOf_iff, Real.rpow_zero, one_smul]
  exact ⟨fun h ↦ (fourierTransformₗᵢ E F).injective (Lp.ext h), fun h ↦ by rw [h]⟩

/-- The Riesz derivative of zero is zero at every order. -/
@[simp] theorem zero_isRieszDerivOf (s : ℝ) :
    IsRieszDerivOf (0 : Lp F 2 (volume : Measure E)) s 0 := by
  rw [isRieszDerivOf_iff, FourierTransform.fourier_zero]
  filter_upwards [Lp.coeFn_zero F 2 (volume : Measure E)] with ξ hξ
  rw [hξ, Pi.zero_apply, smul_zero]

/-- Riesz differentiation is additive on its `L²` domain. -/
theorem IsRieszDerivOf.add {f₁ f₂ g₁ g₂ : Lp F 2 (volume : Measure E)} {s : ℝ}
    (h₁ : IsRieszDerivOf f₁ s g₁) (h₂ : IsRieszDerivOf f₂ s g₂) :
    IsRieszDerivOf (f₁ + f₂) s (g₁ + g₂) := by
  rw [isRieszDerivOf_iff, FourierTransform.fourier_add, FourierTransform.fourier_add]
  filter_upwards [Lp.coeFn_add (𝓕 g₁) (𝓕 g₂), Lp.coeFn_add (𝓕 f₁) (𝓕 f₂), h₁, h₂]
    with ξ hg hf h₁ξ h₂ξ
  rw [hg, hf, Pi.add_apply, Pi.add_apply, h₁ξ, h₂ξ, smul_add]

/-- Riesz differentiation commutes with complex scalar multiplication on its `L²` domain. -/
theorem IsRieszDerivOf.smul {f g : Lp F 2 (volume : Measure E)} {s : ℝ}
    (h : IsRieszDerivOf f s g) (c : ℂ) : IsRieszDerivOf (c • f) s (c • g) := by
  rw [isRieszDerivOf_iff, fourier_smul, fourier_smul]
  filter_upwards [Lp.coeFn_smul c (𝓕 g), Lp.coeFn_smul c (𝓕 f), h] with ξ hg hf hξ
  simp [hg, hf, hξ, smul_comm c]

/-- On a positive-dimensional space, Riesz derivatives compose by adding their orders,
whenever the two successive derivatives exist in `L²`. -/
theorem IsRieszDerivOf.comp [Nontrivial E] {f g h : Lp F 2 (volume : Measure E)}
    {s t : ℝ} (hg : IsRieszDerivOf f t g) (hh : IsRieszDerivOf g s h) :
    IsRieszDerivOf f (s + t) h := by
  rw [isRieszDerivOf_iff]
  filter_upwards [hg, hh, (volume : Measure E).ae_ne 0] with ξ hgξ hhξ hξ
  rw [hhξ, hgξ, smul_smul, Real.rpow_add (by positivity)]

/-- **The Laplacian is minus the order-`2` Riesz derivative.** For `f, h ∈ L²`, the distributional
Laplacian of `f` is `h` exactly when `-h` is the order-`2` Riesz derivative of `f`. -/
theorem laplacian_toTemperedDistribution_eq_iff_isRieszDerivOf_neg
    (f h : Lp F 2 (volume : Measure E)) :
    Δ (f : 𝓢'(E, F)) = (h : 𝓢'(E, F)) ↔ IsRieszDerivOf f 2 (-h) := by
  rw [laplacian_toTemperedDistribution_eq_iff, isRieszDerivOf_iff, FourierTransform.fourier_neg]
  refine Filter.eventually_congr ?_
  filter_upwards [Lp.coeFn_neg (𝓕 h : Lp F 2 (volume : Measure E))] with ξ hξ
  have hs : (2 * Real.pi * ‖ξ‖) ^ (2 : ℝ) = -TauCeti.laplacianSymbol ξ := by
    rw [TauCeti.laplacianSymbol_apply, Real.rpow_two]
    ring
  rw [hξ, Pi.neg_apply, hs, neg_smul, neg_inj, Complex.coe_smul]

/-- **The `L²` norm of the Laplacian on the Fourier side**: `‖Δf‖₂ = 4π² ‖ ‖ξ‖² 𝓕 f ‖₂`. -/
theorem norm_laplacian_eq {f h : Lp F 2 (volume : Measure E)}
    (hfh : Δ (f : 𝓢'(E, F)) = (h : 𝓢'(E, F))) :
    ‖h‖ = 4 * Real.pi ^ 2 * (eLpNorm (fun ξ ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) •
      (𝓕 f : Lp F 2 (volume : Measure E)) ξ) 2 volume).toReal := by
  have hw : (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ (2 : ℝ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ) =
      (4 * Real.pi ^ 2) • fun ξ ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ := by
    ext ξ
    rw [Pi.smul_apply, Complex.coe_smul, smul_smul, Real.rpow_two]
    congr 1
    ring
  have hn := ((laplacian_toTemperedDistribution_eq_iff_isRieszDerivOf_neg f h).1 hfh).eNorm_eq
  rw [eHomogeneousSobolevNorm_def, hw, eLpNorm_const_smul] at hn
  simpa [abs_of_pos Real.pi_pos] using congrArg ENNReal.toReal hn

/-- For an integrable `L²` input the Riesz derivative can be characterized using the Fourier
integral of the input, rather than its `L²` Fourier transform. -/
theorem isRieszDerivOf_iff_fourierIntegral (f : Lp F 2 (volume : Measure E))
    (hf : Integrable (f : E → F)) (s : ℝ) (g : Lp F 2 (volume : Measure E)) :
    IsRieszDerivOf f s g ↔ (𝓕 g : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 (f : E → F) ξ := by
  have h := hf.coeFn_fourier_toLp (Lp.memLp f)
  rw [Lp.toLp_coeFn] at h
  have hw : (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • (𝓕 f : Lp F 2 (volume : Measure E)) ξ)
      =ᵐ[volume] (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 (f : E → F) ξ) :=
    h.mono fun ξ hξ ↦ congrArg ((2 * Real.pi * ‖ξ‖) ^ s • ·) hξ
  exact ⟨fun hg ↦ hg.trans hw, fun hg ↦ hg.trans hw.symm⟩

end MeasureTheory.Lp

namespace SchwartzMap

/-- The weighted Fourier transform defining the Riesz derivative is square integrable for
`s > -dim E / 2`, including negative orders in that range. -/
theorem memLp_rieszDeriv_symbol_smul_fourier (f : 𝓢(E, ℂ)) {s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) / 2 < s) :
    MemLp (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ) 2 := by
  have hm : AEStronglyMeasurable
      (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ) volume :=
    ((measurable_const.mul measurable_norm).pow_const s).aestronglyMeasurable.smul
      (𝓕 f).continuous.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  cases subsingleton_or_nontrivial E with
  | inl hE =>
    have hd : Module.finrank ℝ E = 0 := Module.finrank_eq_zero_of_subsingleton ℝ E
    have hs0 : s ≠ 0 := by simpa [hd] using (ne_of_gt hs)
    have hz (ξ : E) : ξ = 0 := Subsingleton.elim _ _
    simp [hz, Real.zero_rpow hs0]
  | inr hE =>
    let q := pairing (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕 f)
    have hi := (q.integrable_norm_rpow_mul_norm_of_neg_finrank_lt volume
      (show -(Module.finrank ℝ E : ℝ) < 2 * s by linarith)).const_mul ((2 * Real.pi) ^ (2 * s))
    convert hi using 1
    ext ξ
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s), mul_pow]
    simp only [q, pairing_apply_apply, ContinuousLinearMap.mul_apply', norm_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity)
      (norm_nonneg ξ)]
    ring_nf

/-- The Riesz derivative of a Schwartz function in the square-integrable range is represented
by the inverse `L²` Fourier transform of the weighted transform. -/
theorem coeFn_fourierInv_rieszDeriv_symbol_toLp (f : 𝓢(E, ℂ)) {s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) / 2 < s) :
    (𝓕⁻ ((f.memLp_rieszDeriv_symbol_smul_fourier hs).toLp _) :
      Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] f.rieszDeriv s := by
  have hdef := funext (f.rieszDeriv_apply s)
  rw [hdef]
  exact (f.integrable_rieszDeriv_symbol_smul_fourier (by
    have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    linarith)).coeFn_fourierInv_toLp (f.memLp_rieszDeriv_symbol_smul_fourier hs)

/-- The inverse Fourier integral defining the Riesz derivative is in `L²` when
`s > -dim E / 2`. -/
theorem memLp_rieszDeriv (f : 𝓢(E, ℂ)) {s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) / 2 < s) : MemLp (f.rieszDeriv s) 2 :=
  (Lp.memLp _).ae_eq (f.coeFn_fourierInv_rieszDeriv_symbol_toLp hs)

/-- The inverse Fourier integral is the `L²` Riesz derivative of the class of a Schwartz input. -/
theorem isRieszDerivOf_toLp (f : 𝓢(E, ℂ)) {s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) / 2 < s) :
    Lp.IsRieszDerivOf (f.toLp 2) s ((f.memLp_rieszDeriv hs).toLp _) := by
  have h : (f.memLp_rieszDeriv hs).toLp _ =
      𝓕⁻ ((f.memLp_rieszDeriv_symbol_smul_fourier hs).toLp _) :=
    Lp.ext ((f.memLp_rieszDeriv hs).coeFn_toLp.trans
      (f.coeFn_fourierInv_rieszDeriv_symbol_toLp hs).symm)
  rw [Lp.isRieszDerivOf_iff, h, fourier_fourierInv_eq, toLp_fourier_eq]
  filter_upwards [(f.memLp_rieszDeriv_symbol_smul_fourier hs).coeFn_toLp,
    (𝓕 f).coeFn_toLp (p := 2) two_ne_zero] with ξ h₁ h₂
  rw [h₁, h₂]

/-- **Plancherel's theorem for Riesz derivatives.** The `L²` norm of the inverse Fourier
integral equals the `L²` norm of its weighted Fourier transform. -/
theorem eLpNorm_rieszDeriv_two (f : 𝓢(E, ℂ)) {s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) / 2 < s) :
    eLpNorm (f.rieszDeriv s) 2 volume =
      eLpNorm (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ) 2 volume := by
  have h := (f.isRieszDerivOf_toLp hs).eNorm_eq
  rw [Lp.eNorm_toLp, Lp.eHomogeneousSobolevNorm_def, toLp_fourier_eq] at h
  refine h.trans (eLpNorm_congr_ae ?_)
  filter_upwards [(𝓕 f).coeFn_toLp (p := 2) two_ne_zero] with ξ hξ
  rw [hξ]

end SchwartzMap
