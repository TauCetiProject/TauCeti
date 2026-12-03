/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.MixedNorm
public import TauCeti.Analysis.PDE.Schrodinger.TemperedDistribution
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.PDE.Schrodinger.Uniqueness
import TauCeti.Analysis.PDE.Schrodinger.WeakSolution

/-!
# Strichartz estimates for Fourier derivatives of Schrödinger solutions

On a finite-dimensional real inner product space `E` of dimension `n ≥ 1`, let `S(t) = exp(itΔ)` be
the Schrödinger propagator, and let `g(D)` be the Fourier multiplier on tempered distributions
with a symbol `g` (`TemperedDistribution.fourierMultiplierCLM`; it is `0` unless `g` has temperate
growth). Such
multipliers include the directional derivatives `∂ₘ`, with symbol `2πi ⟪ξ, m⟫`, every constant
coefficient differential operator, and the Bessel potentials. Since `g(D)` commutes with `S(t)`
and with the Laplacian, the Strichartz estimates on `L²` transport to `g(D) u` on the **exact
domain** of `g(D)`: only `g(D) u(0)` and `g(D) G` are assumed square integrable, not the data and
the forcing themselves. For `g(D) = ∂ₘ` this puts the initial value in a homogeneous Sobolev class,
`∂ₘ f ∈ L²`, with `f` an arbitrary tempered distribution.

Write `(q, r)` and `(q₁, r₁)` for admissible pairs, `2 ≤ q ≤ ∞` and `2 / q + n / r = n / 2` with
`n ≥ 3` when `q = 2`, and `p₁`, `r₁'` for the Hölder conjugates of `q₁`, `r₁`.

* **The free evolution.** If `f ∈ 𝓢'(E)` and `g(D) f = h ∈ L²`, then
  `g(D) (S(t) f) = S(t) h` for every `t`
  (`TemperedDistribution.fourierMultiplierCLM_schrodingerPropagator_of_eq`), so
  `‖g(D) S(t) f‖_{L^q_t L^r_x} ≤ C ‖g(D) f‖₂` on the whole time line
  (`TauCeti.exists_eLpNorm_eLpNorm_le_of_fourierMultiplierCLM_schrodingerPropagator_eq`).
* **Distributional solutions.** Let `u, G : ℝ → 𝓢'(E)` satisfy `i ∂ₜu + Δu = G` on `[0, T]` in
  the sense of distributions in space: for every Schwartz function `φ` and `t ∈ [0, T]`,

  `u(t)(φ) = u(0)(φ) + i ∫_{(0,t]} (u(s)(Δφ) - G(s)(φ)) ds`.

  This weak formulation passes through `g(D)`
  (`TemperedDistribution.fourierMultiplierCLM_apply_eq_add_I_smul_setIntegral`). If `g(D) u = v`
  lies in `L¹((0, T); L²)` and `g(D) G = H` in `L¹((0, T); L²)`, then `v` is Duhamel's formula with
  data `v(0)` and forcing `H` (`TauCeti.eqOn_schrodingerDuhamel_of_fourierMultiplierCLM_eq`), by
  uniqueness of distributional solutions in `L¹_t L²_x`. Hence

  `‖g(D) u‖_{L^q([0, T]; L^r)} ≤ C (‖g(D) u(0)‖₂ + ‖g(D) G‖_{L^{p₁}((0, T); L^{r₁'})})`

  with `C` independent of `g`, `u`, `G` and `T`
  (`TauCeti.exists_eLpNorm_eLpNorm_le_of_fourierMultiplierCLM_eq`). For `g = 1` this says that
  every distributional solution in `L¹((0, T); L²)` with forcing in `L¹((0, T); L²)` is Duhamel's
  formula and obeys the Strichartz estimates.

Both estimates are stated for the directional derivatives `∂ₘ` as well
(`TauCeti.exists_eLpNorm_eLpNorm_le_of_lineDerivOp_schrodingerPropagator_eq`,
`TauCeti.exists_eLpNorm_eLpNorm_le_of_lineDerivOp_eq`). The Bessel potentials `J^s` are treated
on their exact domains `H^s` in `TauCeti.Analysis.PDE.Schrodinger.Sobolev`.

To compare the bilinear pairing `w(φ) = ∫ φ w` of an `L²` function with tempered distributions
against the inner product of `L²`, Duhamel's formula is also shown to satisfy the weak formulation
in this bilinear form (`TauCeti.toTemperedDistribution_schrodingerDuhamel_apply`); the two pairings
differ by the complex conjugation of the test function, which commutes with the Laplacian.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3.
-/

public section

noncomputable section

open MeasureTheory Set Complex Real
open scoped ENNReal NNReal InnerProductSpace Laplacian LineDeriv SchwartzMap FourierTransform
  ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TemperedDistribution

/-- **The weak formulation of the Schrödinger equation passes through Fourier multipliers.** If
`u, G : ℝ → 𝓢'(E, F)` satisfy `i ∂ₜu + Δu = G` on `[0, T]` in the sense of distributions in space,

`u(t)(φ) = u(0)(φ) + i ∫_{(0,t]} (u(s)(Δφ) - G(s)(φ)) ds`

for every Schwartz function `φ` and `t ∈ [0, T]`, then so do `g(D) u` and `g(D) G`, for every
symbol `g`. -/
theorem fourierMultiplierCLM_apply_eq_add_I_smul_setIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (g : E → ℂ) {u G : ℝ → 𝓢'(E, F)} {T : ℝ}
    (h : ∀ φ : 𝓢(E, ℂ), ∀ t ∈ Icc 0 T,
      u t φ = u 0 φ + I • ∫ s in Ioc 0 t, (u s (Δ φ) - G s φ))
    (φ : 𝓢(E, ℂ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    fourierMultiplierCLM F g (u t) φ = fourierMultiplierCLM F g (u 0) φ +
      I • ∫ s in Ioc 0 t,
        (fourierMultiplierCLM F g (u s) (Δ φ) - fourierMultiplierCLM F g (G s) φ) := by
  -- `g(D)` is the transpose of the multiplier with symbol `g(-·)` on Schwartz functions, which
  -- commutes with the Laplacian: test the weak formulation against the transformed `φ`.
  simp_rw [fourierMultiplierCLM_apply_apply_transpose, SchwartzMap.fourierMultiplierCLM_laplacian]
  exact h _ t ht

/-- **`S(t)` maps the exact domain of a Fourier multiplier into itself.** If `g(D) f` is the `L²`
function `h`, then `g(D) (S(t) f)` is the `L²` function `S(t) h`. -/
theorem fourierMultiplierCLM_schrodingerPropagator_of_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {g : E → ℂ} {f : 𝓢'(E, F)}
    {h : Lp F 2 (volume : Measure E)} (hfh : fourierMultiplierCLM F g f = h) (t : ℝ) :
    fourierMultiplierCLM F g (schrodingerPropagator E F t f) =
      (TauCeti.schrodingerPropagator F t h : 𝓢'(E, F)) := by
  by_cases hg : g.HasTemperateGrowth
  · rw [← schrodingerPropagator_fourierMultiplierCLM_comm hg, hfh,
      schrodingerPropagator_toTemperedDistribution]
  -- Without temperate growth `g(D)` is zero, so `h = 0`.
  rw [fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth hg] at hfh ⊢
  have h0 : h = 0 := Lp.toTemperedDistribution_injective (by simpa using hfh.symm)
  simp [h0]

end TemperedDistribution

namespace TauCeti

open TemperedDistribution

variable {q q₁ p₁ r r₁ r₁' : ℝ≥0∞}

/-! ### The bilinear and the sesquilinear pairing -/

/-- The pairing of an `L²` function with a Schwartz function `φ` is its inner product with the
conjugate of `φ`. -/
private theorem toTemperedDistribution_apply_eq_inner (w : Lp ℂ 2 (volume : Measure E))
    (φ : 𝓢(E, ℂ)) : (w : 𝓢'(E, ℂ)) φ = ⟪(SchwartzMap.conjCLM φ).toLp 2, w⟫_ℂ := by
  rw [Lp.toTemperedDistribution_apply_eq_integral_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(SchwartzMap.conjCLM φ).coeFn_toLp 2 volume] with x hx
  rw [hx]

/-- **Duhamel's formula solves the Schrödinger equation in the sense of distributions**, in the
bilinear pairing of tempered distributions: for `G` locally integrable on `[0, ∞)`, every Schwartz
function `φ` and every `t ≥ 0`, the solution `u = TauCeti.schrodingerDuhamel f G` satisfies

`u(t)(φ) = f(φ) + i ∫_{(0,t]} (u(s)(Δφ) - G(s)(φ)) ds`. -/
theorem toTemperedDistribution_schrodingerDuhamel_apply {f : Lp ℂ 2 (volume : Measure E)}
    {G : ℝ → Lp ℂ 2 (volume : Measure E)} (hG : LocallyIntegrableOn G (Ici 0)) (φ : 𝓢(E, ℂ))
    {t : ℝ} (ht : 0 ≤ t) :
    (schrodingerDuhamel f G t : 𝓢'(E, ℂ)) φ = (f : 𝓢'(E, ℂ)) φ +
      I • ∫ s in Ioc 0 t,
        ((schrodingerDuhamel f G s : 𝓢'(E, ℂ)) (Δ φ) - (G s : 𝓢'(E, ℂ)) φ) := by
  have hGt : IntegrableOn G (Ioc 0 t) :=
    (hG.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hu : IntegrableOn (schrodingerDuhamel f G) (Ioc 0 t) :=
    ((continuousOn_schrodingerDuhamel f hG).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  simp_rw [toTemperedDistribution_apply_eq_inner, ← SchwartzMap.laplacian_conjCLM]
  rw [inner_toLp_schrodingerDuhamel hG _ ht, integral_sub (hu.const_inner _) (hGt.const_inner _),
    smul_eq_mul]

/-! ### Distributional solutions with a Fourier derivative in `L¹_t L²_x` -/

/-- **Distributional solutions are given by Duhamel's formula after a Fourier multiplier.** Let
`u, G : ℝ → 𝓢'(E)` satisfy `i ∂ₜu + Δu = G` on `[0, T]` in the sense of distributions in space,

`u(t)(φ) = u(0)(φ) + i ∫_{(0,t]} (u(s)(Δφ) - G(s)(φ)) ds`,

and let `g : E → ℂ` be a symbol. If `g(D) u(t)` is an `L²` function `v(t)` for
`t ∈ [0, T]` and `g(D) G(s)` is an `L²` function `H(s)` for `s ∈ (0, T]`, with `v` and `H`
integrable on `(0, T]`, then `v` is Duhamel's formula with initial value `v(0)` and forcing `H`
on `[0, T]`. -/
theorem eqOn_schrodingerDuhamel_of_fourierMultiplierCLM_eq (g : E → ℂ) {u G : ℝ → 𝓢'(E, ℂ)}
    {v H : ℝ → Lp ℂ 2 (volume : Measure E)} {T : ℝ}
    (h : ∀ φ : 𝓢(E, ℂ), ∀ t ∈ Icc 0 T,
      u t φ = u 0 φ + I • ∫ s in Ioc 0 t, (u s (Δ φ) - G s φ))
    (hv : ∀ t ∈ Icc 0 T, fourierMultiplierCLM ℂ g (u t) = v t)
    (hH : ∀ s ∈ Ioc 0 T, fourierMultiplierCLM ℂ g (G s) = H s)
    (hvi : IntegrableOn v (Ioc 0 T)) (hHi : IntegrableOn H (Ioc 0 T)) :
    EqOn v (schrodingerDuhamel (v 0) H) (Icc 0 T) := by
  intro t₀ ht₀
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht₀.1.trans ht₀.2⟩
  -- Cut the forcing off to `(0, T]`; this does not change Duhamel's formula on `[0, T]`.
  set H' := (Ioc 0 T).indicator H
  have hH'i : Integrable H' := (integrable_indicator_iff measurableSet_Ioc).2 hHi
  have hH'loc : LocallyIntegrableOn H' (Ici 0) := hH'i.locallyIntegrable.locallyIntegrableOn _
  have hDuh : EqOn (schrodingerDuhamel (v 0) H') (schrodingerDuhamel (v 0) H) (Icc 0 T) :=
    fun t ht ↦ by
      have hI : ∫ s in Ioc 0 t, schrodingerPropagator ℂ (t - s) (H' s) =
          ∫ s in Ioc 0 t, schrodingerPropagator ℂ (t - s) (H s) :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          rw [show H' s = H s from indicator_of_mem (Ioc_subset_Ioc_right ht.2 hs) H]
      rw [schrodingerDuhamel_def, schrodingerDuhamel_def, intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_of_le ht.1, hI]
  set D := schrodingerDuhamel (v 0) H'
  have hDi : IntegrableOn D (Ioc 0 T) :=
    ((continuousOn_schrodingerDuhamel (v 0) hH'loc).mono Icc_subset_Ici_self).integrableOn_Icc
      |>.mono_set Ioc_subset_Icc_self
  -- The difference `v - D` solves the free equation with zero initial value in `L¹_t L²_x`.
  have hzero := eqOn_zero_of_forall_integral_smul_eq_I_smul_setIntegral_integral_laplacian_smul
    (r := 2) (T := T) (u := fun s ↦ v s - D s) (hvi.sub hDi).norm fun φ t ht ↦ ?_
  · rw [← hDuh ht₀]
    simpa [sub_eq_zero] using hzero ht₀
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  set ψ := (SchwartzMap.conjCLM φ).toLp 2 (volume : Measure E)
  set χ := (SchwartzMap.conjCLM (Δ φ)).toLp 2 (volume : Measure E)
  -- The weak formulation for `v`, through `g(D)`.
  have hvt : ⟪ψ, v t⟫_ℂ = ⟪ψ, v 0⟫_ℂ + I • ∫ s in Ioc 0 t, (⟪χ, v s⟫_ℂ - ⟪ψ, H s⟫_ℂ) := by
    have := fourierMultiplierCLM_apply_eq_add_I_smul_setIntegral g h φ ht
    rw [hv t ht, hv 0 h0, setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [hv s (Ioc_subset_Icc_self (hsub hs)), hH s (hsub hs)]] at this
    simpa only [toTemperedDistribution_apply_eq_inner] using this
  -- The weak formulation for Duhamel's formula.
  have hDt : ⟪ψ, D t⟫_ℂ = ⟪ψ, v 0⟫_ℂ + I • ∫ s in Ioc 0 t, (⟪χ, D s⟫_ℂ - ⟪ψ, H s⟫_ℂ) := by
    have := toTemperedDistribution_schrodingerDuhamel_apply (f := v 0) hH'loc φ ht.1
    rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [show H' s = H s from indicator_of_mem (hsub hs) H]] at this
    simpa only [toTemperedDistribution_apply_eq_inner] using this
  have hvχ : IntegrableOn (fun s ↦ ⟪χ, v s⟫_ℂ) (Ioc 0 t) := (hvi.mono_set hsub).const_inner χ
  have hDχ : IntegrableOn (fun s ↦ ⟪χ, D s⟫_ℂ) (Ioc 0 t) := (hDi.mono_set hsub).const_inner χ
  have hHψ : IntegrableOn (fun s ↦ ⟪ψ, H s⟫_ℂ) (Ioc 0 t) := (hHi.mono_set hsub).const_inner ψ
  simp only [← Lp.toTemperedDistribution_apply, toTemperedDistribution_apply_eq_inner,
    inner_sub_right]
  rw [hvt, hDt, integral_sub hvχ hDχ, integral_sub hvχ hHψ, integral_sub hDχ hHψ]
  simp only [smul_eq_mul]
  ring

/-! ### Strichartz estimates -/

/-- **The Strichartz estimate on the exact domain of a Fourier multiplier**, at every admissible
pair in dimension `n ≥ 1`: `2 ≤ q ≤ ∞` and `2 / q + n / r = n / 2`, with `n ≥ 3` when `q = 2`.
There is `C` such that for every symbol `g` and every tempered distribution `f` with
`g(D) f = h ∈ L²`, the `L²` functions `v(t) = g(D) (S(t) f)` satisfy

`‖v‖_{L^q_t L^r_x} ≤ C ‖h‖₂`.

The constant does not depend on `g`. -/
theorem exists_eLpNorm_eLpNorm_le_of_fourierMultiplierCLM_schrodingerPropagator_eq
    (hE : 0 < Module.finrank ℝ E) (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ (g : E → ℂ) (f : 𝓢'(E, ℂ))
      (h : Lp ℂ 2 (volume : Measure E)) (v : ℝ → Lp ℂ 2 (volume : Measure E)),
      fourierMultiplierCLM ℂ g f = h →
      (∀ t, fourierMultiplierCLM ℂ g (TemperedDistribution.schrodingerPropagator E ℂ t f) = v t) →
      eLpNorm (fun t ↦ eLpNorm (v t) r volume) q volume ≤ C * ‖h‖ₑ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_schrodingerPropagator_le hE hq hn hqr
  refine ⟨C, fun g f h v hfh hv ↦ ?_⟩
  have hvt (t : ℝ) : v t = schrodingerPropagator ℂ t h :=
    Lp.toTemperedDistribution_injective
      ((hv t).symm.trans (fourierMultiplierCLM_schrodingerPropagator_of_eq hfh t))
  simpa only [hvt] using hC h

/-- **The inhomogeneous Strichartz estimate on the exact domain of a Fourier multiplier**, for any
two admissible pairs in dimension `n ≥ 1`: `2 ≤ q, q₁ ≤ ∞` with `2 / q + n / r = n / 2` and
`2 / q₁ + n / r₁ = n / 2`, and `n ≥ 3` when `q = 2` or `q₁ = 2`, where `p₁` and `r₁'` are the
Hölder conjugates of `q₁` and `r₁`. There is `C` with the following property. Let `g : E → ℂ` be
a symbol and let `u, G : ℝ → 𝓢'(E)` satisfy `i ∂ₜu + Δu = G` on `[0, T]` in the sense
of distributions in space,

`u(t)(φ) = u(0)(φ) + i ∫_{(0,t]} (u(s)(Δφ) - G(s)(φ)) ds`.

If `g(D) u(t)` is an `L²` function `v(t)` for `t ∈ [0, T]` and `g(D) G(s)` is an `L²` function
`H(s)` for `s ∈ (0, T]`, with `v` and `H` integrable on `(0, T]`, then

`‖v‖_{L^q([0, T]; L^r)} ≤ C (‖v(0)‖₂ + ‖H‖_{L^{p₁}((0, T); L^{r₁'})})`.

The constant depends neither on `g` nor on `T`. -/
theorem exists_eLpNorm_eLpNorm_le_of_fourierMultiplierCLM_eq
    [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hE : 0 < Module.finrank ℝ E)
    (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2)
    (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ (g : E → ℂ) (u G : ℝ → 𝓢'(E, ℂ)) (v H : ℝ → Lp ℂ 2 (volume : Measure E)) (T : ℝ),
      (∀ φ : 𝓢(E, ℂ), ∀ t ∈ Icc 0 T,
        u t φ = u 0 φ + I • ∫ s in Ioc 0 t, (u s (Δ φ) - G s φ)) →
      (∀ t ∈ Icc 0 T, fourierMultiplierCLM ℂ g (u t) = v t) →
      (∀ s ∈ Ioc 0 T, fourierMultiplierCLM ℂ g (G s) = H s) →
      IntegrableOn v (Ioc 0 T) → IntegrableOn H (Ioc 0 T) →
      eLpNorm (fun t ↦ eLpNorm (v t) r volume) q (volume.restrict (Icc 0 T)) ≤
        C * (‖v 0‖ₑ +
          eLpNorm (fun s ↦ eLpNorm (H s) r₁' volume) p₁ (volume.restrict (Ioc 0 T))) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_schrodingerDuhamel_le (p₁ := p₁) (r₁' := r₁') hE hq hn
    hqr hq₁ hn₁ hqr₁
  refine ⟨C, fun g u G v H T h hv hH hvi hHi ↦ ?_⟩
  rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty_of_lt hT]
  have hDuh := eqOn_schrodingerDuhamel_of_fourierMultiplierCLM_eq g h hv hH hvi hHi
  rw [eLpNorm_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by rw [hDuh ht]),
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact hC (v 0) H (Icc 0 T) ⟨le_rfl, hT⟩ Icc_subset_Ici_self
    (hHi.congr_set_ae Ioc_ae_eq_Icc.symm)

/-! ### Directional derivatives -/

/-- **The Strichartz estimate for a directional derivative**, at every admissible pair in dimension
`n ≥ 1`. There is `C` such that for every direction `m` and every tempered distribution `f` with
`∂ₘ f = h ∈ L²`, the `L²` functions `v(t) = ∂ₘ (S(t) f)` satisfy `‖v‖_{L^q_t L^r_x} ≤ C ‖h‖₂`. -/
theorem exists_eLpNorm_eLpNorm_le_of_lineDerivOp_schrodingerPropagator_eq
    (hE : 0 < Module.finrank ℝ E) (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ (m : E) (f : 𝓢'(E, ℂ)) (h : Lp ℂ 2 (volume : Measure E))
      (v : ℝ → Lp ℂ 2 (volume : Measure E)), ∂_{m} f = h →
      (∀ t, ∂_{m} (TemperedDistribution.schrodingerPropagator E ℂ t f) = v t) →
      eLpNorm (fun t ↦ eLpNorm (v t) r volume) q volume ≤ C * ‖h‖ₑ := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_eLpNorm_le_of_fourierMultiplierCLM_schrodingerPropagator_eq hE hq hn hqr
  refine ⟨C, fun m f h v hfh hv ↦ hC ((2 * π * I) • fun ξ ↦ (inner ℝ ξ m : ℂ)) f h v ?_ fun t ↦ ?_⟩
  -- `∂ₘ` is the Fourier multiplier with symbol `2πi ⟪ξ, m⟫`.
  · rw [fourierMultiplierCLM_smul (by fun_prop), smul_apply, ← lineDeriv_eq_fourierMultiplierCLM,
      hfh]
  · rw [fourierMultiplierCLM_smul (by fun_prop), smul_apply, ← lineDeriv_eq_fourierMultiplierCLM,
      hv]

/-- **The inhomogeneous Strichartz estimate for a directional derivative**, for any two admissible
pairs in dimension `n ≥ 1`. There is `C` such that, whenever `u, G : ℝ → 𝓢'(E)` satisfy
`i ∂ₜu + Δu = G` on `[0, T]` in the sense of distributions in space and, for a direction `m`,
`∂ₘ u = v` on `[0, T]` and `∂ₘ G = H` on `(0, T]` with `v`, `H` integrable on `(0, T]` with values
in `L²`,

`‖v‖_{L^q([0, T]; L^r)} ≤ C (‖v(0)‖₂ + ‖H‖_{L^{p₁}((0, T); L^{r₁'})})`. -/
theorem exists_eLpNorm_eLpNorm_le_of_lineDerivOp_eq
    [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hE : 0 < Module.finrank ℝ E)
    (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2)
    (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ (m : E) (u G : ℝ → 𝓢'(E, ℂ)) (v H : ℝ → Lp ℂ 2 (volume : Measure E)) (T : ℝ),
      (∀ φ : 𝓢(E, ℂ), ∀ t ∈ Icc 0 T,
        u t φ = u 0 φ + I • ∫ s in Ioc 0 t, (u s (Δ φ) - G s φ)) →
      (∀ t ∈ Icc 0 T, ∂_{m} (u t) = v t) → (∀ s ∈ Ioc 0 T, ∂_{m} (G s) = H s) →
      IntegrableOn v (Ioc 0 T) → IntegrableOn H (Ioc 0 T) →
      eLpNorm (fun t ↦ eLpNorm (v t) r volume) q (volume.restrict (Icc 0 T)) ≤
        C * (‖v 0‖ₑ +
          eLpNorm (fun s ↦ eLpNorm (H s) r₁' volume) p₁ (volume.restrict (Ioc 0 T))) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_le_of_fourierMultiplierCLM_eq (p₁ := p₁) (r₁' := r₁')
    hE hq hn hqr hq₁ hn₁ hqr₁
  refine ⟨C, fun m u G v H T h hv hH ↦ hC ((2 * π * I) • fun ξ ↦ (inner ℝ ξ m : ℂ)) u G v H T h
    (fun t ht ↦ ?_) fun s hs ↦ ?_⟩
  -- `∂ₘ` is the Fourier multiplier with symbol `2πi ⟪ξ, m⟫`.
  · rw [fourierMultiplierCLM_smul (by fun_prop), smul_apply, ← lineDeriv_eq_fourierMultiplierCLM,
      hv t ht]
  · rw [fourierMultiplierCLM_smul (by fun_prop), smul_apply, ← lineDeriv_eq_fourierMultiplierCLM,
      hH s hs]

end TauCeti
