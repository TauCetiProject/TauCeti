/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Dispersive
public import TauCeti.Analysis.PDE.Schrodinger.MixedNorm

/-!
# Other normalizations of the Schrödinger equation

The Schrödinger propagator of Tau Ceti is `S(t) = exp(itΔ)` (`TauCeti.schrodingerPropagator`),
which solves `i ∂ₜu + Δu = 0`. Other texts normalize the equation differently: Tao's
*Nonlinear Dispersive Equations* uses `i ∂ₜu + Δu / 2 = 0`, solved by `exp(itΔ/2)`. For `c ≠ 0`,
the equation `i ∂ₜu + c Δu = 0` is solved by the propagator `exp(itcΔ)`, which is the phase
propagator `TauCeti.phasePropagator` with the rescaled phase `c • TauCeti.laplacianSymbol`, of
symbol `exp(-4π² i c t ‖ξ‖²)`. Rescaling the phase rescales time,

`exp(itcΔ) = S(ct)`

(`TauCeti.phasePropagator_smul`), and this file transfers the dispersive and Strichartz estimates
along this time rescaling.

* **The dispersive estimate.** `‖exp(itcΔ) f‖_∞ ≤ (4π|ct|)^{-n/2} ‖f‖₁` for `ct ≠ 0`
  (`TauCeti.eLpNorm_phasePropagator_smul_laplacianSymbol_le`). For Tao's `c = 1/2` the constant is
  `(2π|t|)^{-n/2}` (`TauCeti.eLpNorm_phasePropagator_half_laplacianSymbol_le`), and `exp(itΔ/2)` is
  convolution with Tao's kernel `(2πit)^{-n/2} exp(i‖x‖²/(2t))`
  (`TauCeti.phasePropagator_half_laplacianSymbol_ae_eq_integral`).
* **The homogeneous Strichartz estimate.** The mixed norms of `exp(itcΔ) f` are those of
  `S(t) f` divided by `|c|^{1/q}` (`TauCeti.eLpNorm_eLpNorm_phasePropagator_smul`), so for every
  admissible pair `(q, r)` there is `C` with `‖exp(itcΔ) f‖_{L^q_t L^r_x} ≤ C ‖f‖₂`
  (`TauCeti.exists_eLpNorm_eLpNorm_phasePropagator_smul_laplacianSymbol_le`).
* **Duhamel's formula.** For `c ≠ 0`, the solution
  `u(t) = exp(itcΔ) f - i ∫_0^t exp(i(t - s)cΔ) G(s) ds` of `i ∂ₜu + c Δu = G`, `u(0) = f`, is
  `v(ct)` for the solution `v = TauCeti.schrodingerDuhamel f G'` of `i ∂ₜv + Δv = G'`, `v(0) = f`,
  with the forcing `G'(σ) = c⁻¹ G(c⁻¹ σ)`
  (`TauCeti.phasePropagator_smul_laplacianSymbol_sub_integral_eq_schrodingerDuhamel`).
* **The inhomogeneous Strichartz estimate.** For `c > 0` and two admissible pairs `(q, r)` and
  `(q₁, r₁)` there is `C` such that on every interval of times `J ⊆ [0, ∞)` containing `0`,
  `‖u‖_{L^q(J; L^r)} ≤ C (‖f‖₂ + ‖G‖_{L^{p₁}(J; L^{r₁'})})`, with `C` independent of `J`
  (`TauCeti.exists_eLpNorm_eLpNorm_phasePropagator_smul_laplacianSymbol_sub_integral_le`). The
  time rescaling multiplies the norm of `u` by `c^{-1/q}` and the norm of the rescaled forcing
  by `c^{1/p₁ - 1}`, which converts the constant of the estimate for `i ∂ₜv + Δv = G'`,
  `TauCeti.exists_eLpNorm_eLpNorm_schrodingerDuhamel_le`.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.2 (the kernel of `exp(itΔ/2)`) and Theorem 2.3.
-/

public section

noncomputable section

open MeasureTheory Set Complex Real
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ### The dispersive estimate -/

/-- **The dispersive estimate for `exp(itcΔ)`.** For `ct ≠ 0` and integrable `f ∈ L²`,
`‖exp(itcΔ) f‖_∞ ≤ (4π|ct|)^{-n/2} ‖f‖₁`. -/
theorem eLpNorm_phasePropagator_smul_laplacianSymbol_le {c t : ℝ} (hct : c * t ≠ 0)
    (f : Lp F 2 (volume : Measure E)) (hf : Integrable f) :
    eLpNorm (phasePropagator F (c • laplacianSymbol) t f) ∞ volume ≤
      ENNReal.ofReal ((4 * π * |c * t|) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        eLpNorm f 1 volume := by
  rw [phasePropagator_smul]
  exact eLpNorm_schrodingerPropagator_le hct f hf

/-- **Tao's kernel of `exp(itΔ/2)`.** For `t ≠ 0` and integrable `f ∈ L²`, the propagator
`exp(itΔ/2)` of `i ∂ₜu + Δu / 2 = 0` is convolution with `(2πit)^{-n/2} exp(i‖x‖²/(2t))`:

`exp(itΔ/2) f (x) = ∫ (2πit)^{-n/2} exp(i‖x - y‖²/(2t)) f(y) dy`

for almost every `x`. This is `S(t/2)`, convolution with `TauCeti.schrodingerKernel (t / 2)`. -/
theorem phasePropagator_half_laplacianSymbol_ae_eq_integral {t : ℝ} (ht : t ≠ 0)
    (f : Lp F 2 (volume : Measure E)) (hf : Integrable f) :
    phasePropagator F ((2⁻¹ : ℝ) • laplacianSymbol) t f =ᵐ[volume] fun x ↦
      ∫ y, (((2 * π * t * I) ^ ((Module.finrank ℝ E : ℂ) / 2))⁻¹ *
        cexp (((‖x - y‖ ^ 2 / (2 * t) : ℝ) : ℂ) * I)) • f y := by
  rw [phasePropagator_smul]
  have h₁ : (4 * π * (2⁻¹ * t) * I : ℂ) = 2 * π * t * I := by ring
  have h₂ (y : ℝ) : y / (4 * (2⁻¹ * t)) = y / (2 * t) := by ring_nf
  filter_upwards [schrodingerPropagator_ae_eq_integral
    (mul_ne_zero (by norm_num : (2⁻¹ : ℝ) ≠ 0) ht) f hf] with x hx
  rw [hx]
  simp only [schrodingerKernel_apply, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat,
    h₁, h₂]

/-- **Tao's dispersive estimate for `exp(itΔ/2)`.** For `t ≠ 0` and integrable `f ∈ L²`,
`‖exp(itΔ/2) f‖_∞ ≤ (2π|t|)^{-n/2} ‖f‖₁`, the modulus of the kernel
`(2πit)^{-n/2} exp(i‖x‖²/(2t))`. -/
theorem eLpNorm_phasePropagator_half_laplacianSymbol_le {t : ℝ} (ht : t ≠ 0)
    (f : Lp F 2 (volume : Measure E)) (hf : Integrable f) :
    eLpNorm (phasePropagator F ((2⁻¹ : ℝ) • laplacianSymbol) t f) ∞ volume ≤
      ENNReal.ofReal ((2 * π * |t|) ^ (-(Module.finrank ℝ E : ℝ) / 2)) * eLpNorm f 1 volume := by
  have h : 4 * π * |2⁻¹ * t| = 2 * π * |t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    ring
  simpa only [h] using
    eLpNorm_phasePropagator_smul_laplacianSymbol_le (mul_ne_zero (by norm_num : (2⁻¹ : ℝ) ≠ 0) ht)
      f hf

/-! ### Strichartz estimates -/

variable {q q₁ p₁ r r₁ r₁' : ℝ≥0∞}

/-- **The Strichartz estimate for `exp(itcΔ)`** at every admissible pair, for `c ≠ 0`, in every
dimension `n ≥ 1`: `2 ≤ q ≤ ∞` and `2 / q + n / r = n / 2`, with `n ≥ 3` when `q = 2`. There is
`C` such that for every `f ∈ L²(E)`,

`‖exp(itcΔ) f‖_{L^q_t L^r_x} ≤ C ‖f‖₂`.

For `c = 1/2` this is the homogeneous estimate of Tao's Theorem 2.3. -/
theorem exists_eLpNorm_eLpNorm_phasePropagator_smul_laplacianSymbol_le {c : ℝ} (hc : c ≠ 0)
    (hE : 0 < Module.finrank ℝ E) (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (phasePropagator ℂ (c • laplacianSymbol) t f) r volume) q volume ≤
        C * ‖f‖ₑ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_schrodingerPropagator_le hE hq hn hqr
  refine ⟨(|c| ^ (1 / q.toReal))⁻¹.toNNReal * C, fun f ↦ ?_⟩
  refine (eLpNorm_eLpNorm_phasePropagator_smul hc f q r).trans_le ?_
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (hC f) _

/-- **Duhamel's formula for `i ∂ₜu + c Δu = G`.** For `c ≠ 0`, the solution

`u(t) = exp(itcΔ) f - i ∫_0^t exp(i(t - s)cΔ) G(s) ds`

of `i ∂ₜu + c Δu = G`, `u(0) = f`, is `v(ct)` for the solution `v = TauCeti.schrodingerDuhamel f G'`
of `i ∂ₜv + Δv = G'`, `v(0) = f`, with the rescaled forcing `G'(σ) = c⁻¹ G(c⁻¹ σ)`. -/
theorem phasePropagator_smul_laplacianSymbol_sub_integral_eq_schrodingerDuhamel {c : ℝ}
    (hc : c ≠ 0) (f : Lp F 2 (volume : Measure E)) (G : ℝ → Lp F 2 (volume : Measure E))
    (t : ℝ) :
    phasePropagator F (c • laplacianSymbol) t f -
        I • ∫ s in (0 : ℝ)..t, phasePropagator F (c • laplacianSymbol) (t - s) (G s) =
      schrodingerDuhamel f (fun σ ↦ c⁻¹ • G (c⁻¹ * σ)) (c * t) := by
  simp only [phasePropagator_smul, schrodingerDuhamel_def, ← schrodingerPropagator_def]
  congr 2
  -- Substitute `σ = c s` in the Duhamel integral.
  set g : ℝ → Lp F 2 (volume : Measure E) := fun σ ↦
    schrodingerPropagator F (c * t - σ) (c⁻¹ • G (c⁻¹ * σ))
  have hg : (fun s ↦ g (c * s)) = fun s ↦ c⁻¹ • schrodingerPropagator F (c * (t - s)) (G s) := by
    funext s
    simp only [g, inv_mul_cancel_left₀ hc, mul_sub, ContinuousLinearMap.map_smul_of_tower]
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := t) g hc
  rw [hg, intervalIntegral.integral_smul, mul_zero] at h
  exact smul_right_injective _ (inv_ne_zero hc) h

omit [CompleteSpace F] in
/-- The forcing `G'(σ) = c⁻¹ G(c⁻¹ σ)` of the rescaled Duhamel problem is integrable on the
rescaled set `(c⁻¹ * ·) ⁻¹' J = c J` when `G` is integrable on a measurable set `J`. -/
private theorem integrableOn_smul_comp_inv_mul {c : ℝ} (hc : c ≠ 0)
    {G : ℝ → Lp F 2 (volume : Measure E)} {J : Set ℝ} (hJ : MeasurableSet J)
    (hG : IntegrableOn G J) :
    IntegrableOn (fun σ ↦ c⁻¹ • G (c⁻¹ * σ)) ((c⁻¹ * ·) ⁻¹' J) := by
  rw [← integrable_indicator_iff (hJ.preimage (measurable_const_mul _))]
  refine ((((integrable_indicator_iff hJ).2 hG).comp_mul_left' (inv_ne_zero hc)).smul c⁻¹).congr
    (Filter.Eventually.of_forall fun σ ↦ ?_)
  by_cases hσ : c⁻¹ * σ ∈ J
  · simp [indicator_of_mem hσ, indicator_of_mem (show σ ∈ (c⁻¹ * ·) ⁻¹' J from hσ)]
  · simp [indicator_of_notMem hσ, indicator_of_notMem (show σ ∉ (c⁻¹ * ·) ⁻¹' J from hσ)]

omit [CompleteSpace F] in
/-- The mixed norm of the forcing `G'(σ) = c⁻¹ G(c⁻¹ σ)` of the rescaled Duhamel problem on the
rescaled set `c J` is `c⁻¹ c^{1/p}` times that of `G` on `J`, for `c > 0` and `p ≠ 0`. -/
private theorem eLpNorm_eLpNorm_smul_comp_inv_mul {c : ℝ} (hc : 0 < c) {p : ℝ≥0∞} (hp : p ≠ 0)
    (s : ℝ≥0∞) (G : ℝ → Lp F 2 (volume : Measure E)) (J : Set ℝ) :
    eLpNorm (fun σ ↦ eLpNorm (c⁻¹ • G (c⁻¹ * σ)) s volume) p (volume.restrict ((c⁻¹ * ·) ⁻¹' J)) =
      ENNReal.ofReal (c⁻¹ * (c⁻¹ ^ (1 / p.toReal))⁻¹) *
        eLpNorm (fun σ ↦ eLpNorm (G σ) s volume) p (volume.restrict J) := by
  have hsmul (σ : ℝ) : eLpNorm (c⁻¹ • G (c⁻¹ * σ)) s volume =
      ENNReal.ofReal c⁻¹ * eLpNorm (G (c⁻¹ * σ)) s volume := by
    rw [eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul,
      Real.eNorm_eq_ofReal (by positivity)]
  -- Rescaling time by `c⁻¹` on the line costs `c ^ (1/p)`.
  have hdil := Measure.eLpNorm_comp_smul_restrict_preimage (volume : Measure ℝ)
    (fun σ ↦ eLpNorm (G σ) s volume) (inv_ne_zero hc.ne') p J
  simp only [smul_eq_mul, Module.finrank_self, Nat.cast_one, abs_inv, abs_of_pos hc] at hdil
  simp_rw [hsmul]
  rw [eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hp), hdil, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]

/-- **The Strichartz estimate for `i ∂ₜu + c Δu = G`** for any two admissible pairs, for `c > 0`,
in every dimension `n ≥ 1`: `2 ≤ q, q₁ ≤ ∞` with `2 / q + n / r = n / 2` and
`2 / q₁ + n / r₁ = n / 2`, and `n ≥ 3` when `q = 2` or `q₁ = 2`, where `p₁` and `r₁'` are the
Hölder conjugates of `q₁` and `r₁`. There is `C` such that for every interval of times
`J ⊆ [0, ∞)` containing `0`, such as `[0, T]` or `[0, ∞)`, every initial value `f ∈ L²(E)` and
every forcing term `G : ℝ → L²(E)` integrable on `J`, the solution

`u(t) = exp(itcΔ) f - i ∫_0^t exp(i(t - s)cΔ) G(s) ds`

of `i ∂ₜu + c Δu = G`, `u(0) = f`, satisfies

`‖u‖_{L^q(J; L^r)} ≤ C (‖f‖₂ + ‖G‖_{L^{p₁}(J; L^{r₁'})})`.

The constant does not depend on `J`. For `c = 1/2` this is Tao's Theorem 2.3. -/
theorem exists_eLpNorm_eLpNorm_phasePropagator_smul_laplacianSymbol_sub_integral_le {c : ℝ}
    (hc : 0 < c) [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hE : 0 < Module.finrank ℝ E)
    (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2)
    (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure E)) (G : ℝ → Lp ℂ 2 (volume : Measure E))
      (J : Set ℝ) [J.OrdConnected], 0 ∈ J → J ⊆ Ici 0 → IntegrableOn G J →
      eLpNorm (fun t ↦ eLpNorm ((phasePropagator ℂ (c • laplacianSymbol) t f -
          I • ∫ s in (0 : ℝ)..t, phasePropagator ℂ (c • laplacianSymbol) (t - s) (G s) :
            Lp ℂ 2 (volume : Measure E)) : E → ℂ) r volume) q (volume.restrict J) ≤
        C * (‖f‖ₑ + eLpNorm (fun s ↦ eLpNorm (G s) r₁' volume) p₁ (volume.restrict J)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_schrodingerDuhamel_le (p₁ := p₁) (r₁' := r₁') hE hq
    hn hqr hq₁ hn₁ hqr₁
  -- The factors by which the time rescaling `t ↦ c t` changes the two mixed norms.
  set a : ℝ := (c ^ (1 / q.toReal))⁻¹
  set b : ℝ := c⁻¹ * (c⁻¹ ^ (1 / p₁.toReal))⁻¹
  refine ⟨a.toNNReal * C * (1 + b.toNNReal), fun f G J hJc hJ0 hJ hG ↦ ?_⟩
  -- The solution is `v(c t)` for the Duhamel solution `v` with data `f` and the rescaled forcing
  -- `G'(σ) = c⁻¹ G(c⁻¹ σ)`, on the rescaled interval `K = c J`.
  set K := (c⁻¹ * ·) ⁻¹' J
  have hKc : K.OrdConnected := hJc.preimage_mono (monotone_mul_left_of_nonneg (by positivity))
  have hK : K ⊆ Ici 0 := fun σ hσ ↦
    (mul_nonneg_iff_of_pos_left (inv_pos.2 hc)).1 (mem_Ici.1 (hJ hσ))
  have hJK : J = (c * ·) ⁻¹' K := by
    ext t
    simp [K, inv_mul_cancel_left₀ hc.ne']
  have hv := hC f (fun σ ↦ c⁻¹ • G (c⁻¹ * σ)) K (by simpa [K] using hJ0) hK
    (integrableOn_smul_comp_inv_mul hc.ne' hJc.measurableSet hG)
  rw [eLpNorm_eLpNorm_smul_comp_inv_mul hc (ENNReal.HolderConjugate.ne_zero p₁ q₁)] at hv
  -- Rescaling time by `c` on the line costs `c ^ (-1/q)`.
  have hdil := Measure.eLpNorm_comp_smul_restrict_preimage (volume : Measure ℝ)
    (fun τ ↦ eLpNorm (schrodingerDuhamel f (fun σ ↦ c⁻¹ • G (c⁻¹ * σ)) τ) r volume) hc.ne' q K
  simp only [smul_eq_mul, Module.finrank_self, Nat.cast_one, abs_of_pos hc, ← hJK] at hdil
  simp_rw [phasePropagator_smul_laplacianSymbol_sub_integral_eq_schrodingerDuhamel hc.ne', hdil]
  set X := eLpNorm (fun s ↦ eLpNorm (G s) r₁' volume) p₁ (volume.restrict J)
  have hX : ‖f‖ₑ + ENNReal.ofReal b * X ≤ (1 + ENNReal.ofReal b) * (‖f‖ₑ + X) := by
    rw [add_mul, one_mul, mul_add]
    gcongr
    exacts [le_self_add, le_add_self]
  calc ENNReal.ofReal a * eLpNorm (fun τ ↦ eLpNorm (schrodingerDuhamel f
          (fun σ ↦ c⁻¹ • G (c⁻¹ * σ)) τ) r volume) q (volume.restrict K)
      ≤ ENNReal.ofReal a * (C * ((1 + ENNReal.ofReal b) * (‖f‖ₑ + X))) := by
        gcongr
        exact hv.trans (by gcongr)
    _ = _ := by
        rw [ENNReal.ofReal, ENNReal.ofReal]
        push_cast
        ring

end TauCeti
