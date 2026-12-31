/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.DualForcing
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.LpValuedRepresentative
import TauCeti.MeasureTheory.Integral.Bochner.InnerCumulative

/-!
# The mass of solutions of the Schrödinger equation with forcing

For `Φ` in the dual Strichartz space `L^{p₁}(I; L^{r₁'})`, the curve
`u(t) = S(t) f - i ∫_{s < t} S(t - s) (1_I Φ)(s) ds` (`TauCeti.schrodingerRetardedL`) is, for
`I ⊆ [0, ∞)`, the solution of the linear equation `i∂ₜu + Δu = 1_I Φ`, `u(0) = f`. This file
computes how its mass `‖u(t)‖₂²` changes, and shows that the mass is conserved when `Φ` is real
against `u`. The proof is Ozawa's, from the integral equation alone, without regularizing the
equation or the data.

* If `Φ` has an `L²`-valued representative `F` integrable on `I`, then
  `S(-t) u(t) = f - i ∫_{s < t} S(-s) (1_I F)(s) ds`, and the squared norm of such a cumulative
  integral is computed by splitting a double integral along the diagonal
  (`MeasureTheory.IntegrableOn.norm_sub_I_smul_setIntegral_Iio_sq`). Since `S` is unitary,
  `‖u(t)‖₂² = ‖f‖₂² + 2 Im ∫_{s < t} ⟪u(s), (1_I F)(s)⟫ ds`
  (`TauCeti.norm_schrodingerPropagator_sub_smul_schrodingerRetardedL_sq_of_ae_eq`).
* For a general `Φ` with `Im ⟪u(s, x), Φ(s, x)⟫ = 0`, approximate `Φ` by such forcings `Ψ`, with
  solutions `w`. Pointwise, `|Im ⟪w, Ψ⟫| ≤ |w - u| |Ψ| + |u| |Ψ - Φ|`, so by Hölder's inequality and
  the Strichartz estimates the change of mass of `w` is at most a constant times `‖Ψ - Φ‖`. In the
  limit `‖u(t)‖₂ = ‖f‖₂`
  (`TauCeti.norm_schrodingerPropagator_sub_smul_schrodingerRetardedL_eq_of_im_inner_eq_zero`).

`TauCeti.Analysis.PDE.Schrodinger.Semilinear.Mass` applies the second result to the nonlinear
Schrödinger equation.

## References

* T. Ozawa, *Remarks on proofs of conservation laws for nonlinear Schrödinger equations*,
  Calc. Var. Partial Differential Equations 25 (2006), 403–408, Proposition 1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Filter Module
open scoped ENNReal NNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {p₁ q₁ r₁ r₁' : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ r₁')] [p₁.HolderConjugate q₁]
  [r₁'.HolderConjugate r₁] {I : Set ℝ}

/-- **The mass identity for an `L²`-valued forcing.** Let `p₁` and `r₁'` be the Hölder conjugates
of an admissible pair, and let `Φ ∈ L^{p₁}(I; L^{r₁'})` be represented on `I` by an `F : ℝ → L²`
integrable on `I`. Then `u(t) = S(t) f - i schrodingerRetardedL p₁ r₁' I Φ t`, the solution of
`i∂ₜu + Δu = 1_I F` with `u(0) = f` for `I ⊆ [0, ∞)`, satisfies for every time `t`

`‖u(t)‖₂² = ‖f‖₂² + 2 Im ∫_{s < t} ⟪u(s), 1_I(s) F(s)⟫ ds`. -/
theorem norm_schrodingerPropagator_sub_smul_schrodingerRetardedL_sq_of_ae_eq
    (hE : 0 < finrank ℝ E) (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + finrank ℝ E * (r₁⁻¹).toReal = finrank ℝ E / 2)
    (hI : MeasurableSet I) (f : Lp ℂ 2 (volume : Measure E))
    {Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I)}
    {F : ℝ → Lp ℂ 2 (volume : Measure E)} (hF : IntegrableOn F I)
    (hΦF : ∀ᵐ s ∂volume.restrict I, (Φ s : E → ℂ) =ᵐ[volume] F s) (t : ℝ) :
    ‖schrodingerPropagator ℂ t f - Complex.I • schrodingerRetardedL p₁ r₁' I Φ t‖ ^ 2 =
      ‖f‖ ^ 2 + 2 * (∫ s in Iio t, ⟪schrodingerPropagator ℂ s f -
        Complex.I • schrodingerRetardedL p₁ r₁' I Φ s, I.indicator F s⟫_ℂ).im := by
  -- Pull the forcing back to time zero: `a(s) = S(-s) (1_I F)(s)`.
  set a : ℝ → Lp ℂ 2 (volume : Measure E) :=
    fun s ↦ schrodingerPropagator ℂ (-s) (I.indicator F s) with ha_def
  have ha : Integrable a := integrable_phasePropagator_apply laplacianSymbol
    continuous_neg.aestronglyMeasurable (hF.integrable_indicator hI)
  -- Then `u(s) = S(s) (f - i ∫_{τ < s} a(τ) dτ)`.
  have hu (s : ℝ) : schrodingerPropagator ℂ s f - Complex.I • schrodingerRetardedL p₁ r₁' I Φ s =
      schrodingerPropagator ℂ s (f - Complex.I • ∫ τ in Iio s, a τ) := by
    rw [schrodingerRetardedL_apply_of_ae_eq hE hq₁ hn₁ hqr₁ hI hF hΦF, map_sub, map_smul,
      ← ContinuousLinearMap.integral_comp_comm _ ha.integrableOn]
    congr 2
    refine setIntegral_congr_fun measurableSet_Iio fun τ _ ↦ ?_
    rw [ha_def, sub_eq_add_neg, phasePropagator_add_apply]
  simp_rw [hu, norm_phasePropagator_apply]
  rw [ha.integrableOn.norm_sub_I_smul_setIntegral_Iio_sq f]
  congr 4
  ext s
  rw [← inner_phasePropagator_apply laplacianSymbol s, ha_def,
    phasePropagator_apply_phasePropagator_neg_apply]

/-- Pointwise in time, the gauge defect of an approximate forcing `Ψ`, represented by `F`, is
controlled by `‖R(Ψ - Φ)(s)‖_{r₁} ‖Ψ(s)‖_{r₁'} + ‖u(s)‖_{r₁} ‖(Ψ - Φ)(s)‖_{r₁'}`, where
`u = S(·) f - i R Φ` and `R = schrodingerRetardedL p₁ r₁' I`. -/
private theorem ae_enorm_im_inner_le (f : Lp ℂ 2 (volume : Measure E))
    {Φ Ψ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I)}
    (hΦ : ∀ᵐ s ∂volume.restrict I, ∀ᵐ x ∂volume,
      (⟪((schrodingerPropagator ℂ s f - Complex.I • schrodingerRetardedL p₁ r₁' I Φ s :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) x, Φ s x⟫_ℂ).im = 0)
    {F : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hΨF : ∀ᵐ s ∂volume.restrict I, (Ψ s : E → ℂ) =ᵐ[volume] F s) :
    ∀ᵐ s ∂volume.restrict I,
      ‖(⟪schrodingerPropagator ℂ s f - Complex.I • schrodingerRetardedL p₁ r₁' I Ψ s,
        F s⟫_ℂ).im‖ₑ ≤
      eLpNorm (schrodingerRetardedL p₁ r₁' I (Ψ - Φ) s) r₁ volume * ‖Ψ s‖ₑ +
        eLpNorm ((schrodingerPropagator ℂ s f - Complex.I • schrodingerRetardedL p₁ r₁' I Φ s :
          Lp ℂ 2 (volume : Measure E)) : E → ℂ) r₁ volume * ‖(Ψ - Φ) s‖ₑ := by
  set R := schrodingerRetardedL (E := E) p₁ r₁' I
  set u : ℝ → Lp ℂ 2 (volume : Measure E) :=
    fun s ↦ schrodingerPropagator ℂ s f - Complex.I • R Φ s
  set w : ℝ → Lp ℂ 2 (volume : Measure E) :=
    fun s ↦ schrodingerPropagator ℂ s f - Complex.I • R Ψ s
  filter_upwards [hΦ, hΨF, Lp.coeFn_sub Ψ Φ] with s hs hsF hsub
  have hdiff : eLpNorm (⇑(w s) - ⇑(u s)) r₁ volume = eLpNorm (R (Ψ - Φ) s) r₁ volume := by
    have hwu : w s - u s = (-Complex.I) • R (Ψ - Φ) s := by
      simp only [w, u, map_sub, FunLike.coe_sub, Pi.sub_apply]
      module
    have hI : ‖-Complex.I‖ₑ = 1 := by simp [eNorm_eq_nnNorm]
    rw [← eLpNorm_congr_ae (Lp.coeFn_sub _ _), hwu, eLpNorm_congr_ae (Lp.coeFn_smul _ _),
      eLpNorm_const_smul, hI, one_mul]
  have hΨs : eLpNorm (F s) r₁' volume = ‖Ψ s‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae hsF]
  have hΨΦ : eLpNorm (⇑(F s) - ⇑(Φ s)) r₁' volume = ‖(Ψ - Φ) s‖ₑ := by
    rw [hsub, Pi.sub_apply, Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
    exact eLpNorm_congr_ae (hsF.symm.sub .rfl)
  rw [← hdiff, ← hΨs, ← hΨΦ]
  -- The general bound is stated with `RCLike.im`; over `ℂ` it is `Complex.im`.
  simpa only [RCLike.im_to_complex] using L2.enorm_im_inner_le_of_ae_im_inner_eq_zero (𝕜 := ℂ)
    (w s) (F s) (Lp.aestronglyMeasurable (u s)) (Lp.aestronglyMeasurable (Φ s))
    (by simpa only [RCLike.im_to_complex] using hs)

/-- **The mass defect of an approximate forcing.** Let `u = S(·) f - i schrodingerRetardedL Φ`
have a forcing `Φ` with `⟪u(s, x), Φ(s, x)⟫` real, and let `Ψ` be a second forcing, represented by
an integrable `F : ℝ → L²`, with solution `w = S(·) f - i schrodingerRetardedL Ψ`. Then

`|‖w(t)‖₂² - ‖f‖₂²| ≤ 2 (‖R(Ψ - Φ)‖_{L^{q₁} L^{r₁}} ‖Ψ‖ + ‖u‖_{L^{q₁} L^{r₁}} ‖Ψ - Φ‖)`,

where `R = schrodingerRetardedL p₁ r₁' I`. -/
private theorem enorm_norm_sq_sub_norm_sq_le (hE : 0 < finrank ℝ E) (hq₁ : 2 ≤ q₁)
    (hn₁ : q₁ = 2 → 2 < finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + finrank ℝ E * (r₁⁻¹).toReal = finrank ℝ E / 2)
    (hI : MeasurableSet I) (f : Lp ℂ 2 (volume : Measure E))
    {Φ Ψ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I)}
    (hΦ : ∀ᵐ s ∂volume.restrict I, ∀ᵐ x ∂volume,
      (⟪((schrodingerPropagator ℂ s f - Complex.I • schrodingerRetardedL p₁ r₁' I Φ s :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) x, Φ s x⟫_ℂ).im = 0)
    {F : ℝ → Lp ℂ 2 (volume : Measure E)} (hF : IntegrableOn F I)
    (hΨF : ∀ᵐ s ∂volume.restrict I, (Ψ s : E → ℂ) =ᵐ[volume] F s) (t : ℝ) :
    ‖‖schrodingerPropagator ℂ t f - Complex.I • schrodingerRetardedL p₁ r₁' I Ψ t‖ ^ 2 -
        ‖f‖ ^ 2‖ₑ ≤
      2 * (eLpNorm (fun s ↦ eLpNorm (schrodingerRetardedL p₁ r₁' I (Ψ - Φ) s) r₁ volume) q₁
          volume * ‖Ψ‖ₑ +
        eLpNorm (fun s ↦ eLpNorm ((schrodingerPropagator ℂ s f -
          Complex.I • schrodingerRetardedL p₁ r₁' I Φ s : Lp ℂ 2 (volume : Measure E)) : E → ℂ)
            r₁ volume) q₁ volume * ‖Ψ - Φ‖ₑ) := by
  set R := schrodingerRetardedL (E := E) p₁ r₁' I
  set u : ℝ → Lp ℂ 2 (volume : Measure E) :=
    fun s ↦ schrodingerPropagator ℂ s f - Complex.I • R Φ s
  set w : ℝ → Lp ℂ 2 (volume : Measure E) :=
    fun s ↦ schrodingerPropagator ℂ s f - Complex.I • R Ψ s
  have hX : AEMeasurable (fun s ↦ eLpNorm (R (Ψ - Φ) s) r₁ volume) (volume.restrict I) :=
    (R (Ψ - Φ)).continuous.aestronglyMeasurable.aemeasurable_eLpNorm_Lp .rfl r₁
  have hY : AEMeasurable (fun s ↦ eLpNorm (u s) r₁ volume) (volume.restrict I) :=
    ((continuous_phasePropagator_apply laplacianSymbol f).sub
      ((R Φ).continuous.const_smul Complex.I)).aestronglyMeasurable.aemeasurable_eLpNorm_Lp .rfl r₁
  -- Hölder's inequality in time.
  have holder {X : ℝ → ℝ≥0∞} (hX : AEMeasurable X (volume.restrict I))
      (Z : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I)) :
      ∫⁻ s in I, X s * ‖Z s‖ₑ ≤ eLpNorm X q₁ volume * ‖Z‖ₑ := by
    have hZ := Lp.aestronglyMeasurable Z
    rw [Lp.eNorm_def, ← eLpNorm_eNorm _ hZ]
    refine lintegral_eNorm_le_eLpNorm_one.trans ((eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal
      (p := q₁) (q := p₁) hX.aestronglyMeasurable hZ.eNorm.aestronglyMeasurable).trans ?_)
    gcongr
    exact Measure.restrict_le_self
  -- Pointwise in time, the gauge defect is controlled by the two differences.
  have hpt := ae_enorm_im_inner_le (r₁ := r₁) f hΦ hΨF
  have hid := norm_schrodingerPropagator_sub_smul_schrodingerRetardedL_sq_of_ae_eq hE hq₁ hn₁
    hqr₁ hI f hF hΨF t
  have htwo : ‖(2 : ℝ)‖ₑ = 2 := by simp [eNorm_eq_nnNorm]
  rw [hid, add_sub_cancel_left, eNorm_mul, htwo]
  gcongr
  -- Only the times in `I` contribute.
  have hind (s : ℝ) : ‖(⟪w s, I.indicator F s⟫_ℂ).im‖ₑ =
      I.indicator (fun s ↦ ‖(⟪w s, F s⟫_ℂ).im‖ₑ) s := by
    by_cases hs : s ∈ I <;> simp [hs]
  have him (k : ℝ → ℂ) : ‖(∫ s in Iio t, k s).im‖ₑ ≤ ∫⁻ s in Iio t, ‖(k s).im‖ₑ := by
    by_cases hk : IntegrableOn k (Iio t)
    · rw [← RCLike.im_to_complex, ← integral_im hk]
      exact eNorm_integral_le_lintegral_eNorm _
    · simp [integral_undef hk]
  calc ‖(∫ s in Iio t, ⟪w s, I.indicator F s⟫_ℂ).im‖ₑ
      ≤ ∫⁻ s in Iio t, ‖(⟪w s, I.indicator F s⟫_ℂ).im‖ₑ := him _
    _ ≤ ∫⁻ s, ‖(⟪w s, I.indicator F s⟫_ℂ).im‖ₑ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ s in I, ‖(⟪w s, F s⟫_ℂ).im‖ₑ := by simp_rw [hind]; exact lintegral_indicator hI _
    _ ≤ ∫⁻ s in I, eLpNorm (R (Ψ - Φ) s) r₁ volume * ‖Ψ s‖ₑ +
          eLpNorm (u s) r₁ volume * ‖(Ψ - Φ) s‖ₑ := lintegral_mono_ae hpt
    _ = (∫⁻ s in I, eLpNorm (R (Ψ - Φ) s) r₁ volume * ‖Ψ s‖ₑ) +
          ∫⁻ s in I, eLpNorm (u s) r₁ volume * ‖(Ψ - Φ) s‖ₑ :=
        lintegral_add_left' (hX.mul (Lp.aestronglyMeasurable Ψ).eNorm) _
    _ ≤ _ := add_le_add (holder hX Ψ) (holder hY (Ψ - Φ))

/-- **Forcings that are real against the solution conserve its mass.** Let `p₁` and `r₁'` be the
Hölder conjugates of an admissible pair `(q₁, r₁)`, let `f ∈ L²` and let `Φ ∈ L^{p₁}(I; L^{r₁'})`.
If `u = S(·) f - i schrodingerRetardedL p₁ r₁' I Φ`, the solution of `i∂ₜu + Δu = Φ` with
`u(0) = f` for `I ⊆ [0, ∞)`, satisfies `Im ⟪u(s, x), Φ(s, x)⟫ = 0` for almost every `s ∈ I` and
`x`, then `‖u(t)‖₂ = ‖f‖₂` for every time `t`.

The pairing `⟪u(s), Φ(s)⟫` is that of `L^{r₁}` and `L^{r₁'}`: `Φ(s)` need not lie in `L²`, and for
forcings with an `L²`-valued representative integrable on `I`,
`TauCeti.norm_schrodingerPropagator_sub_smul_schrodingerRetardedL_sq_of_ae_eq` computes the change
of mass without the condition on `Φ`. -/
theorem norm_schrodingerPropagator_sub_smul_schrodingerRetardedL_eq_of_im_inner_eq_zero
    (hE : 0 < finrank ℝ E) (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + finrank ℝ E * (r₁⁻¹).toReal = finrank ℝ E / 2)
    (hI : MeasurableSet I) (f : Lp ℂ 2 (volume : Measure E))
    {Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I)}
    (hΦ : ∀ᵐ s ∂volume.restrict I, ∀ᵐ x ∂volume,
      (⟪((schrodingerPropagator ℂ s f - Complex.I • schrodingerRetardedL p₁ r₁' I Φ s :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) x, Φ s x⟫_ℂ).im = 0) (t : ℝ) :
    ‖schrodingerPropagator ℂ t f - Complex.I • schrodingerRetardedL p₁ r₁' I Φ t‖ = ‖f‖ := by
  set R := schrodingerRetardedL (E := E) p₁ r₁' I
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_schrodingerRetardedL_le (E := E) (p₁ := p₁)
    (r₁' := r₁') hE hq₁ hn₁ hqr₁ hq₁ hn₁ hqr₁
  obtain ⟨C', hC'⟩ := exists_eLpNorm_eLpNorm_schrodingerPropagator_sub_smul_schrodingerRetardedL_le
    (E := E) (p₁ := p₁) (r₁' := r₁') hE hq₁ hn₁ hqr₁ hq₁ hn₁ hqr₁
  -- Approximate `Φ` by forcings with an integrable `L²`-valued representative.
  have hp : p₁ ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one p₁ q₁).2 fun h ↦ by
    norm_num [h] at hq₁
  obtain ⟨Ψ, hΨmem, hΨ⟩ := mem_closure_iff_seq_limit.1
    (Lp.dense_integrableRepSubmodule (𝕜 := ℂ) (F := ℂ) (μ := (volume : Measure E))
      (ρ := volume.restrict I) (s := 2) hp (ne_top_of_admissible_of_finrank_pos hE hqr₁) Φ)
  -- The mass defect of the approximations is controlled by their distance to `Φ`.
  have hbound (n : ℕ) : ‖‖schrodingerPropagator ℂ t f - Complex.I • R (Ψ n) t‖ ^ 2 - ‖f‖ ^ 2‖ ≤
      2 * (C * ‖Ψ n - Φ‖ * ‖Ψ n‖ + C' * (‖f‖ + ‖Φ‖) * ‖Ψ n - Φ‖) := by
    obtain ⟨F, hF, hΨF⟩ := Lp.mem_integrableRepSubmodule_iff.1 (hΨmem n)
    have h := (enorm_norm_sq_sub_norm_sq_le hE hq₁ hn₁ hqr₁ hI f hΦ hF hΨF t).trans
      (show _ ≤ 2 * (C * ‖Ψ n - Φ‖ₑ * ‖Ψ n‖ₑ + C' * (‖f‖ₑ + ‖Φ‖ₑ) * ‖Ψ n - Φ‖ₑ) by
        gcongr; exacts [hC hI _, hC' f hI Φ])
    simp only [eNorm_eq_nnNorm] at h
    exact_mod_cast h
  -- Both sides converge, and the bound tends to `0`.
  have hd : Tendsto (fun n ↦ ‖Ψ n - Φ‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hΨ
  have hB : Tendsto (fun n ↦ 2 * (C * ‖Ψ n - Φ‖ * ‖Ψ n‖ + C' * (‖f‖ + ‖Φ‖) * ‖Ψ n - Φ‖))
      atTop (𝓝 0) := by
    simpa using ((((hd.const_mul (C : ℝ)).mul hΨ.norm).add
      (hd.const_mul ((C' : ℝ) * (‖f‖ + ‖Φ‖)))).const_mul 2)
  have hL : Tendsto (fun n ↦ ‖‖schrodingerPropagator ℂ t f - Complex.I • R (Ψ n) t‖ ^ 2 -
      ‖f‖ ^ 2‖) atTop
      (𝓝 ‖‖schrodingerPropagator ℂ t f - Complex.I • R Φ t‖ ^ 2 - ‖f‖ ^ 2‖) := by
    have hR : Tendsto (fun n ↦ R (Ψ n) t) atTop (𝓝 (R Φ t)) :=
      ((continuous_eval_const t).tendsto _).comp
        ((R.continuous.tendsto Φ).comp hΨ)
    exact ((((tendsto_const_nhds.sub (hR.const_smul Complex.I)).norm).pow 2).sub_const _).norm
  have h0 := le_antisymm (le_of_tendsto_of_tendsto' hL hB hbound) (norm_nonneg _)
  rw [norm_eq_zero, sub_eq_zero] at h0
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h0

end TauCeti
