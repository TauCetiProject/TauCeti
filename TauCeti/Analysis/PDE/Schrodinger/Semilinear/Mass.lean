/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Semilinear.Duhamel
import TauCeti.Analysis.PDE.Semilinear.PowerNonlinearity.Estimates
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.LpValuedRepresentative
import TauCeti.MeasureTheory.Integral.Bochner.InnerCumulative

/-!
# Conservation of mass for the nonlinear Schrödinger equation

Solutions of `i∂ₜu + Δu = μ|u|^α u` (`TauCeti.IsNLSSolution`) conserve their mass `‖u(t)‖₂²`.
For `α > 0` in dimension `d ≥ 1` with `dα ≤ 4`, this holds for every solution on `[0, T)`
(`TauCeti.IsNLSSolution.norm_eq_of_mul_le_four`). More generally it holds for every solution whose
nonlinearity `g(u) = μ|u|^α u` lies in the dual of some admissible pair on `(0, S]`, at every time
of `[0, S]` (`TauCeti.IsNLSSolution.norm_eq_of_ae_eq_powerNonlinearity`); this is the form the
`H¹` theory beyond the mass-critical power uses.

The proof is Ozawa's, from the integral equation alone, without regularizing the equation or the
data. It is a statement about the linear equation `i∂ₜu + Δu = Φ`, `u(0) = f`, whose solution is
`u(t) = S(t) f - i ∫_{s < t} S(t - s) Φ(s) ds` (`TauCeti.schrodingerRetardedL`) for `Φ` in the dual
Strichartz space `L^{p₁}(I; L^{r₁'})`.

* If `Φ` has an integrable `L²`-valued representative `F`, then
  `S(-t) u(t) = f - i ∫_{s < t} S(-s) F(s) ds`, and the squared norm of such a cumulative integral
  is computed by splitting a double integral along the diagonal
  (`MeasureTheory.IntegrableOn.norm_sub_I_smul_setIntegral_Iio_sq`). Since `S` is unitary,
  `‖u(t)‖₂² = ‖f‖₂² + 2 Im ∫_{s < t} ⟪u(s), F(s)⟫ ds`
  (`TauCeti.norm_schrodingerPropagator_sub_smul_schrodingerRetardedL_sq_of_ae_eq`).
* For a general `Φ` with `Im ⟪u(s, x), Φ(s, x)⟫ = 0`, approximate `Φ` by such forcings `Ψ`, with
  solutions `w`. Pointwise, `|Im ⟪w, Ψ⟫| ≤ |w - u| |Ψ| + |u| |Ψ - Φ|`, so by Hölder's inequality and
  the Strichartz estimates the change of mass of `w` is at most a constant times `‖Ψ - Φ‖`. In the
  limit `‖u(t)‖₂ = ‖f‖₂`
  (`TauCeti.norm_schrodingerPropagator_sub_smul_schrodingerRetardedL_eq_of_im_inner_eq_zero`).

For the nonlinear equation `Φ = g(u)` and `⟪u, g(u)⟫ = μ|u|^{α+2}` is real
(`TauCeti.Semilinear.im_powerNonlinearity_mul_conj`).

## References

* T. Ozawa, *Remarks on proofs of conservation laws for nonlinear Schrödinger equations*,
  Calc. Var. Partial Differential Equations 25 (2006), 403–408, Proposition 1.
* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics 10,
  AMS, 2003, Theorem 4.6.1 and Corollary 4.3.4 (the proof by regularization).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Filter Module NLS
open scoped ENNReal NNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section Linear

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

/-- **The gauge defect of an approximate forcing.** For `a, b, c ∈ L²` and a function `d` with
`⟪c(x), d(x)⟫` real almost everywhere,

`|Im ⟪a, b⟫| ≤ ‖a - c‖_r ‖b‖_{r'} + ‖c‖_r ‖b - d‖_{r'}`

for Hölder conjugate exponents `r` and `r'`. -/
private theorem enorm_im_inner_le {r r' : ℝ≥0∞} [r.HolderTriple r' 1]
    (a b c : Lp ℂ 2 (volume : Measure E)) {d : E → ℂ} (hd : AEStronglyMeasurable d)
    (hcd : ∀ᵐ x, (⟪(c : E → ℂ) x, d x⟫_ℂ).im = 0) :
    ‖(⟪a, b⟫_ℂ).im‖ₑ ≤ eLpNorm (⇑a - ⇑c) r volume * eLpNorm b r' volume +
      eLpNorm c r volume * eLpNorm (⇑b - d) r' volume := by
  have ha := Lp.aestronglyMeasurable a
  have hb := Lp.aestronglyMeasurable b
  have hc := Lp.aestronglyMeasurable c
  -- Pointwise, `⟪a, b⟫ = ⟪a - c, b⟫ + ⟪c, b - d⟫ + ⟪c, d⟫`, and the last term is real.
  have hpt {a b c d : ℂ} (hcd : (⟪c, d⟫_ℂ).im = 0) :
      ‖(⟪a, b⟫_ℂ).im‖ₑ ≤ ‖a - c‖ₑ * ‖b‖ₑ + ‖c‖ₑ * ‖b - d‖ₑ := by
    have hsplit : (⟪a, b⟫_ℂ).im = (⟪a - c, b⟫_ℂ + ⟪c, b - d⟫_ℂ).im := by
      rw [inner_sub_left, inner_sub_right, Complex.add_im, Complex.sub_im, Complex.sub_im, hcd]
      ring
    rw [hsplit, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal
      ((Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans ?_))
    exact add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
  rw [L2.inner_def, ← RCLike.im_to_complex, ← integral_im (L2.integrable_inner a b)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc ∫⁻ x, ‖RCLike.im ⟪(a : E → ℂ) x, (b : E → ℂ) x⟫_ℂ‖ₑ
      ≤ ∫⁻ x, ‖(⇑a - ⇑c) x‖ₑ * ‖(b : E → ℂ) x‖ₑ + ‖(c : E → ℂ) x‖ₑ * ‖(⇑b - d) x‖ₑ :=
        lintegral_mono_ae (hcd.mono fun x hx ↦ hpt hx)
    _ = (∫⁻ x, ‖(⇑a - ⇑c) x‖ₑ * ‖(b : E → ℂ) x‖ₑ) + ∫⁻ x, ‖(c : E → ℂ) x‖ₑ * ‖(⇑b - d) x‖ₑ :=
        lintegral_add_left' ((ha.sub hc).eNorm.mul hb.eNorm) _
    _ ≤ _ := add_le_add (lintegral_enorm_mul_enorm_le (ha.sub hc) hb)
        (lintegral_enorm_mul_enorm_le hc (hb.sub hd))

/-- **Hölder's inequality** for the lower integral of a product of two functions with values in
`[0, ∞]`. -/
private theorem lintegral_mul_le_eLpNorm_mul_eLpNorm {ρ : Measure ℝ} {p q : ℝ≥0∞}
    [p.HolderTriple q 1] {X Y : ℝ → ℝ≥0∞} (hX : AEMeasurable X ρ) (hY : AEMeasurable Y ρ) :
    ∫⁻ s, X s * Y s ∂ρ ≤ eLpNorm X p ρ * eLpNorm Y q ρ := by
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (p := p) (q := q) (r := 1) (μ := ρ)
    (fun x y : ℝ≥0∞ ↦ x * y) 1
    (fun hf hg ↦ (hf.aemeasurable.mul hg.aemeasurable).aestronglyMeasurable)
    hX.aestronglyMeasurable hY.aestronglyMeasurable (ae_of_all _ fun s ↦ by simp)
  rw [eLpNorm_one_eq_lintegral_eNorm (f := fun s ↦ X s * Y s)
    (hX.mul hY).aestronglyMeasurable, one_mul] at h
  simpa using h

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
  filter_upwards [hΦ, hΨF, Lp.coeFn_sub Ψ Φ] with s hs hsF hsub
  refine (enorm_im_inner_le (r := r₁) (r' := r₁') _ (F s) _
    (Lp.aestronglyMeasurable (Φ s)) hs).trans_eq ?_
  have hwu : (schrodingerPropagator ℂ s f - Complex.I • R Ψ s) -
      (schrodingerPropagator ℂ s f - Complex.I • R Φ s) = (-Complex.I) • R (Ψ - Φ) s := by
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
    module
  rw [← eLpNorm_congr_ae (Lp.coeFn_sub _ _), hwu, eLpNorm_congr_ae (Lp.coeFn_smul _ _),
    eLpNorm_const_smul, eNorm_neg, ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul,
    Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae hsF.symm, hsub, Pi.sub_apply,
    eLpNorm_congr_ae (Lp.coeFn_sub (Ψ s) (Φ s))]
  congr 2
  exact eLpNorm_congr_ae (hsF.mono fun x hx ↦ by simp [hx])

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
  -- Pointwise in time, the gauge defect is controlled by the two differences.
  have hpt := ae_enorm_im_inner_le (r₁ := r₁) f hΦ hΨF
  have hid := norm_schrodingerPropagator_sub_smul_schrodingerRetardedL_sq_of_ae_eq hE hq₁ hn₁
    hqr₁ hI f hF hΨF t
  rw [hid, add_sub_cancel_left, eNorm_mul, ← ofReal_norm (2 : ℝ), Real.norm_two,
    ENNReal.ofReal_ofNat]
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
    _ ≤ eLpNorm (fun s ↦ eLpNorm (R (Ψ - Φ) s) r₁ volume) q₁ (volume.restrict I) *
            eLpNorm (fun s ↦ ‖Ψ s‖ₑ) p₁ (volume.restrict I) +
          eLpNorm (fun s ↦ eLpNorm (u s) r₁ volume) q₁ (volume.restrict I) *
            eLpNorm (fun s ↦ ‖(Ψ - Φ) s‖ₑ) p₁ (volume.restrict I) :=
        add_le_add (lintegral_mul_le_eLpNorm_mul_eLpNorm hX
            (Lp.aestronglyMeasurable Ψ).eNorm)
          (lintegral_mul_le_eLpNorm_mul_eLpNorm hY
            (Lp.aestronglyMeasurable (Ψ - Φ)).eNorm)
    _ ≤ _ := by
        rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable Ψ),
          eLpNorm_eNorm _ (Lp.aestronglyMeasurable (Ψ - Φ)),
          ← Lp.eNorm_def, ← Lp.eNorm_def]
        gcongr <;> exact Measure.restrict_le_self

/-- **Forcings that are real against the solution conserve its mass.** Let `p₁` and `r₁'` be the
Hölder conjugates of an admissible pair `(q₁, r₁)`, let `f ∈ L²` and let `Φ ∈ L^{p₁}(I; L^{r₁'})`.
If `u = S(·) f - i schrodingerRetardedL p₁ r₁' I Φ`, the solution of `i∂ₜu + Δu = Φ` with
`u(0) = f` for `I ⊆ [0, ∞)`, satisfies `Im ⟪u(s, x), Φ(s, x)⟫ = 0` for almost every `s ∈ I` and
`x`, then `‖u(t)‖₂ = ‖f‖₂` for every time `t`.

The pairing `⟪u(s), Φ(s)⟫` is that of `L^{r₁}` and `L^{r₁'}`: `Φ(s)` need not lie in `L²`, and for
forcings that do, `TauCeti.norm_schrodingerPropagator_sub_smul_schrodingerRetardedL_sq_of_ae_eq`
computes the change of mass without the condition on `Φ`. -/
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

end Linear

/-! ### Solutions of the nonlinear Schrödinger equation -/

section Solution

variable {μ α T S : ℝ} {u : ℝ → Lp ℂ 2 (volume : Measure E)}

/-- **Conservation of mass for a solution given by Duhamel's formula.** Let `u` be a solution of
`i∂ₜu + Δu = μ|u|^α u` on `[0, T)` and let `S < T`. If its nonlinearity `g(u) = μ|u|^α u` is
represented on `(0, S]` by `Φ` in the dual of an admissible pair `(q, r)`, then
`‖u(t)‖₂ = ‖u(0)‖₂` for every `t ∈ [0, S]`. Beyond the mass-critical power this is the form that
applies to solutions whose nonlinearity is controlled by an `H¹` bound. -/
theorem IsNLSSolution.norm_eq_of_ae_eq_powerNonlinearity {p q r r' : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ r')] [p.HolderConjugate q] [r'.HolderConjugate r] (hu : IsNLSSolution μ α T u)
    (hE : 0 < finrank ℝ E) (hq : 2 ≤ q) (hn : q = 2 → 2 < finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + finrank ℝ E * (r⁻¹).toReal = finrank ℝ E / 2) (hS : S < T)
    {Φ : Lp (Lp ℂ r' (volume : Measure E)) p (volume.restrict (Ioc 0 S))}
    (hΦ : ∀ᵐ s ∂volume.restrict (Ioc 0 S), ∀ᵐ x ∂volume,
      Φ s x = Semilinear.powerNonlinearity μ (α + 1) (u s x)) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ‖u t‖ = ‖u 0‖ := by
  have heq := hu.eqOn_schrodingerPropagator_sub_smul_schrodingerRetardedL hE hq hn hqr hS hΦ
  rw [heq ht]
  refine norm_schrodingerPropagator_sub_smul_schrodingerRetardedL_eq_of_im_inner_eq_zero hE hq hn
    hqr measurableSet_Ioc (u 0) ?_ t
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hΦ] with s hs hsΦ
  have hus : schrodingerPropagator ℂ s (u 0) -
      Complex.I • schrodingerRetardedL p r' (Ioc 0 S) Φ s = u s :=
    (heq (Ioc_subset_Icc_self hs)).symm
  filter_upwards [hsΦ] with x hx
  rw [hus, hx, RCLike.inner_apply, ← Complex.star_def]
  exact Semilinear.im_powerNonlinearity_mul_conj μ (α + 1) _

/-- **Conservation of mass up to the mass-critical power.** For `α > 0` in dimension `d ≥ 1` with
`dα ≤ 4`, every solution of `i∂ₜu + Δu = μ|u|^α u` on `[0, T)` conserves its mass:
`‖u(t)‖₂ = ‖u(0)‖₂` for every `t ∈ [0, T)`. -/
theorem IsNLSSolution.norm_eq_of_mul_le_four (hu : IsNLSSolution μ α T u) (hα : 0 < α)
    (hE : 0 < finrank ℝ E) (hd : finrank ℝ E * α ≤ 4) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ‖u t‖ = ‖u 0‖ := by
  have hr := two_lt_ofReal_add_two hα
  have hq := hr.trans_le
    (ENNReal.ofReal_le_ofReal ((add_two_le_strichartzExponent_iff (E := E) hα hE).2 hd))
  have : (ENNReal.ofReal (strichartzExponent E α)).conjExponent.HolderConjugate
      (ENNReal.ofReal (strichartzExponent E α)) :=
    (ENNReal.HolderConjugate.conjExponent (one_le_two.trans hq.le)).symm
  have : (ENNReal.ofReal (α + 2)).conjExponent.HolderConjugate (ENNReal.ofReal (α + 2)) :=
    (ENNReal.HolderConjugate.conjExponent (one_le_two.trans hr.le)).symm
  obtain ⟨Φ, hΦ, -⟩ := (isNLSSolution_iff_exists_duhamel_of_mul_le_four hα hE hd).1 hu t ht.2
  exact hu.norm_eq_of_ae_eq_powerNonlinearity hE hq.le (fun h ↦ (hq.ne' h).elim)
    (two_mul_toReal_inv_ofReal_strichartzExponent_add hα.le) ht.2 hΦ ⟨ht.1, le_rfl⟩

end Solution

end TauCeti
