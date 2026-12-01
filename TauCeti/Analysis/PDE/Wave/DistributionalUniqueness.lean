/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Uniqueness of distributional solutions of the wave equation in `L¹_t L^r_x`

On a finite-dimensional real inner product space `E`, a function `u` of time with values in the
tempered distributions `𝓢'(E, F)` solves the free wave equation `∂ₜ²u = Δu` with zero Cauchy data
`u(0) = ∂ₜu(0) = 0` in the sense of distributions in space on `[0, T]` when, for every Schwartz
function `φ` and every `t ∈ [0, T]`,

`u(t)(φ) = ∫_{(0,t]} (t - s) u(s)(Δφ) ds`,

which is Taylor's formula of order one for `t ↦ u(t)(φ)`, whose second derivative is `u(t)(Δφ)`.
This file proves that such a solution vanishes on `[0, T]` as soon as it is integrable in time
against an `Lᵖ` norm of the test function: `‖u(s)(φ)‖ ≤ m(s) ‖φ‖_p` for almost every
`s ∈ (0, T]`, with `m` integrable. No continuity in time is assumed. If the identity is only known
for almost every `t`, separately for each `φ`, then `u(t)(φ) = 0` for almost every `t`, for each
`φ`. This is the form in which solutions obtained as limits in mixed norms satisfy the equation,
since such limits are only determined for almost every time.

For a function `u` of time with values in `L^r(E, F)`, `1 ≤ r ≤ ∞`, Hölder's inequality gives this
bound with `m(s) = ‖u(s)‖_r` and the conjugate exponent `p`, so a solution in `L¹((0, T); L^r)`
vanishes. On the bounded interval `(0, T)` this contains every Strichartz class
`L^q((0, T); L^r)`, `q ≥ 1`. Applied to the difference of two solutions of the forced equation with
the same Cauchy data and forcing, it gives uniqueness for the Cauchy problem in these classes, in
which the solutions need not take values in `L²`, unlike in
`TauCeti.eqOn_zero_of_forall_inner_toLp_eq_integral_smul_inner_toLp_laplacian`, where `u` is
continuous with values in `L²`.

For solutions obtained as limits in mixed norms, the natural form of the equation is the wave
equation tested against `θ(t) φ(x)` rather than Taylor's formula. Once the Cauchy data are taken
into account, this weak formulation with zero Cauchy data reads: for every smooth function `θ`
with `θ(T) = θ'(T) = 0`,

`∫_{[0,T]} θ''(t) u(t)(φ) dt = ∫_{[0,T]} θ(t) u(t)(Δφ) dt`,

where `θ` need not vanish near `0`, which imposes the Cauchy data. This weak formulation in time is
Taylor's formula for almost every `t`
(`TauCeti.ae_eq_setIntegral_sub_smul_of_forall_setIntegral_deriv_deriv_smul_eq`), so its
solutions vanish too
(`TauCeti.ae_apply_eq_zero_of_forall_setIntegral_deriv_deriv_smul_apply_eq`).

For two complex `L^r`-valued solutions `u, v` with `r ≠ 1`, tested against `θ(t) ψ(x)` through the
inner product of `ℂ`, this gives `u(t) = v(t)` in `L^r` for almost every `t ∈ [0, T]`
(`TauCeti.ae_eq_of_forall_setIntegral_deriv_deriv_smul_integral_inner_sub_eq`): the difference has
vanishing pairing with each Schwartz function for almost every `t`, and countably many Schwartz
functions determine an element of `L^r`
(`MeasureTheory.Lp.ae_eq_of_forall_ae_toTemperedDistribution_apply_eq`). This is the form in which
weak solutions of the Cauchy problem with data in homogeneous Besov spaces, which need not lie in
`L²`, are compared.

## Main declarations

All declarations are in the `TauCeti` namespace.

* `eqOn_zero_of_forall_apply_eq_setIntegral_sub_smul_apply_laplacian` and
  `ae_apply_eq_zero_of_ae_apply_eq_setIntegral_sub_smul_apply_laplacian`: uniqueness for
  tempered-distribution-valued solutions of Taylor's formula, at every time and almost everywhere.
* `eqOn_zero_of_forall_integral_smul_eq_setIntegral_sub_smul_integral_laplacian_smul` and
  `ae_integral_smul_eq_zero_of_ae_integral_smul_eq_setIntegral_sub_smul_integral_laplacian_smul`:
  the same for `L^r`-valued solutions in `L¹((0, T); L^r)`.
* `ae_apply_eq_zero_of_forall_setIntegral_deriv_deriv_smul_apply_eq` and
  `ae_integral_smul_eq_zero_of_forall_setIntegral_deriv_deriv_smul_integral_smul_eq`: uniqueness
  for the weak formulation of the Cauchy problem tested against `θ(t) φ(x)`.
* `ae_eq_of_forall_setIntegral_deriv_deriv_smul_integral_inner_sub_eq`: two solutions in
  `L¹((0, T); L^r)`, `r ≠ 1`, with the same weak formulation agree in `L^r` at almost every time.

## The argument

The argument follows the Schrödinger analogue
`TauCeti.eqOn_zero_of_forall_apply_eq_I_smul_setIntegral_apply_laplacian` in
`TauCeti.Analysis.PDE.Schrodinger.Uniqueness`, with its first-order kernel `i` replaced by the
Taylor kernel `t - s`.

The weak formulation can be iterated. Since `0 ≤ t - s ≤ T` for `0 < s ≤ t ≤ T`, by induction on
`k`,

`‖u(t)(φ)‖ ≤ ‖Δᵏ⁺¹ φ‖_p M Tᵏ⁺¹ tᵏ / k!`, `M = ∫_{(0,T]} |m|`,

for almost every `t`. If the Fourier transform of `φ` vanishes outside a ball of radius `R`,
Bernstein's inequality for the Laplacian
(`TauCeti.exists_norm_toLp_iterate_laplacian_le_of_isVanishingOn_fourier`) gives
`‖Δᵏ⁺¹ φ‖_p ≤ (C R²)ᵏ⁺¹ ‖φ‖_p`, and `(C R² T t)ᵏ / k! → 0`. So `u(t)(φ) = 0` for such `φ`. A
general Schwartz function `φ` is the limit in Schwartz space of the band-limited functions
`𝓕⁻ (χ(·/n) 𝓕 φ)`, for a bump function `χ` (`SchwartzMap.tendsto_smulLeftCLM_contDiffBump`), hence
also in `Lᵖ`, and the bound `‖u(t)(ψ)‖ ≤ m(t) ‖ψ‖_p` passes the vanishing to the limit.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TemperedDistribution
open scoped ContDiff FourierTransform Laplacian SchwartzMap ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The Taylor integral `∫_{(0,t]} (t - s) f(s) ds` is bounded by `T ∫_{(0,t]} B` for
`0 < t ≤ T` when `‖f‖ ≤ B` almost everywhere on `(0, t]`, since `0 ≤ t - s ≤ T` there. -/
private theorem norm_setIntegral_sub_smul_le {f : ℝ → F} {B : ℝ → ℝ} {T t : ℝ}
    (ht : t ∈ Ioc 0 T) (hB : IntegrableOn B (Ioc 0 t))
    (hfB : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖f s‖ ≤ B s) :
    ‖∫ s in Ioc 0 t, (t - s) • f s‖ ≤ T * ∫ s in Ioc 0 t, B s := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hB.const_mul T) ?_
  filter_upwards [hfB, ae_restrict_mem measurableSet_Ioc] with s hs hsI
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hsI.2)]
  exact mul_le_mul (by linarith [hsI.1, ht.2]) hs (norm_nonneg _) (ht.1.le.trans ht.2)

/-- **The iterated weak formulation.** A solution of `u(t)(φ) = ∫_{(0,t]} (t - s) u(s)(Δφ) ds`,
for almost every `t ∈ (0, T]` and every `φ`, with `‖u(s)(φ)‖ ≤ m(s) ‖φ‖_p` satisfies
`‖u(t)(φ)‖ ≤ ‖Δᵏ⁺¹ φ‖_p M Tᵏ⁺¹ tᵏ / k!` for almost every `t ∈ (0, T]`, where
`M = ∫_{(0,T]} |m|`. -/
private theorem ae_norm_apply_le_of_ae_apply_eq {u : ℝ → 𝓢'(E, F)} {T : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {m : ℝ → ℝ} (hm : IntegrableOn m (Ioc 0 T))
    (hbound : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ φ : 𝓢(E, ℂ), ‖u s φ‖ ≤ m s * ‖φ.toLp p‖)
    (h : ∀ φ : 𝓢(E, ℂ), ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      u t φ = ∫ s in Ioc 0 t, (t - s) • u s (Δ φ)) (k : ℕ) (φ : 𝓢(E, ℂ)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      ‖u t φ‖ ≤ ‖(Δ^[k + 1] φ : 𝓢(E, ℂ)).toLp p volume‖ * (∫ s in Ioc 0 T, |m s|) *
        T ^ (k + 1) * t ^ k / k.factorial := by
  induction k generalizing φ with
  | zero =>
    filter_upwards [h φ, ae_restrict_mem measurableSet_Ioc] with t ht htT
    have hb : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
        ‖u s (Δ φ)‖ ≤ |m s| * ‖(Δ φ : 𝓢(E, ℂ)).toLp p volume‖ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right htT.2) hbound]
        with s hs
      exact (hs (Δ φ)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    calc ‖u t φ‖ ≤ T * ∫ s in Ioc 0 t, |m s| * ‖(Δ φ : 𝓢(E, ℂ)).toLp p volume‖ := by
          rw [ht]
          exact norm_setIntegral_sub_smul_le htT (IntegrableOn.mono_set (hm.abs.mul_const _)
            (Ioc_subset_Ioc_right htT.2)) hb
      _ = T * ‖(Δ φ : 𝓢(E, ℂ)).toLp p volume‖ * ∫ s in Ioc 0 t, |m s| := by
        rw [integral_mul_const]
        ring
      _ ≤ T * ‖(Δ φ : 𝓢(E, ℂ)).toLp p volume‖ * ∫ s in Ioc 0 T, |m s| :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hm.abs
          (ae_of_all _ fun _ ↦ abs_nonneg _)
          (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_right htT.2 hx))
          (mul_nonneg (htT.1.le.trans htT.2) (norm_nonneg _))
      _ = _ := by
        simp only [zero_add, Function.iterate_one, pow_one, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one]
        ring
  | succ k ih =>
    filter_upwards [h φ, ae_restrict_mem measurableSet_Ioc] with t ht htT
    obtain ⟨c, hc⟩ : ∃ c : ℝ,
        c = ‖(Δ^[k + 1 + 1] φ : 𝓢(E, ℂ)).toLp p volume‖ * (∫ s in Ioc 0 T, |m s|) *
          T ^ (k + 1) / k.factorial :=
      ⟨_, rfl⟩
    -- The bound for `Δ φ` holds for almost every `s ∈ (0, t]`.
    have hih : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖u s (Δ φ)‖ ≤ c * s ^ k := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right htT.2) (ih (Δ φ))]
        with s hs
      rw [← Function.iterate_succ_apply] at hs
      exact hs.trans_eq (by rw [hc]; ring)
    calc ‖u t φ‖ ≤ T * ∫ s in Ioc 0 t, c * s ^ k := by
          rw [ht]
          exact norm_setIntegral_sub_smul_le htT (((continuous_const.mul
            (continuous_pow k)).integrableOn_Icc).mono_set Ioc_subset_Icc_self) hih
      _ = T * c * (t ^ (k + 1) / (k + 1)) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le htT.1.le, integral_pow]
        rw [zero_pow (Nat.succ_ne_zero k), sub_zero]
        ring
      _ = _ := by
        simp only [hc, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp
        ring

/-- **The band-limited case.** If `φ` has a compactly supported Fourier transform, the iterated
bounds and Bernstein's inequality force `u(t)(φ) = 0` for almost every `t ∈ (0, T]`. -/
private theorem ae_apply_eq_zero_of_hasCompactSupport_fourier {u : ℝ → 𝓢'(E, F)}
    {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℝ → ℝ} (hm : IntegrableOn m (Ioc 0 T))
    (hbound : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ φ : 𝓢(E, ℂ), ‖u s φ‖ ≤ m s * ‖φ.toLp p‖)
    (h : ∀ φ : 𝓢(E, ℂ), ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      u t φ = ∫ s in Ioc 0 t, (t - s) • u s (Δ φ))
    {φ : 𝓢(E, ℂ)} (hφ : HasCompactSupport ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), u t φ = 0 := by
  -- Iterate the weak formulation and apply Bernstein's inequality to `Δᵏ⁺¹ φ`.
  filter_upwards [ae_all_iff.2 fun k ↦ ae_norm_apply_le_of_ae_apply_eq hm hbound h k φ] with t ht
  exact eq_zero_of_forall_norm_le_norm_toLp_iterate_laplacian_mul_pow_div_factorial
    (A := (∫ s in Ioc 0 T, |m s|) * T) (B := T * t) hφ fun k ↦ (ht k).trans_eq (by ring)

/-- **Uniqueness for the wave equation in the sense of distributions, almost everywhere in time.**
Let `u : ℝ → 𝓢'(E, F)` solve the free wave equation `∂ₜ²u = Δu` with zero Cauchy data in the
sense of distributions in space on `(0, T]`: for every Schwartz function `φ` and almost every
`t ∈ (0, T]`,

`u(t)(φ) = ∫_{(0,t]} (t - s) u(s)(Δφ) ds`.

If for some `1 ≤ p ≤ ∞` and some `m` integrable on `(0, T]` the bound `‖u(s)(φ)‖ ≤ m(s) ‖φ‖_p`
holds for almost every `s ∈ (0, T]` and every Schwartz `φ`, then for every Schwartz `φ`,
`u(t)(φ) = 0` for almost every `t ∈ (0, T]`. -/
theorem ae_apply_eq_zero_of_ae_apply_eq_setIntegral_sub_smul_apply_laplacian
    {u : ℝ → 𝓢'(E, F)} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℝ → ℝ}
    (hm : IntegrableOn m (Ioc 0 T))
    (hbound : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ φ : 𝓢(E, ℂ), ‖u s φ‖ ≤ m s * ‖φ.toLp p‖)
    (h : ∀ φ : 𝓢(E, ℂ), ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      u t φ = ∫ s in Ioc 0 t, (t - s) • u s (Δ φ))
    (φ : 𝓢(E, ℂ)) : ∀ᵐ t ∂volume.restrict (Ioc 0 T), u t φ = 0 := by
  -- Band-limited approximations `ψₙ = 𝓕⁻ (χ(·/(n + 1)) 𝓕 φ)` of `φ`.
  obtain ⟨χ⟩ : Nonempty (ContDiffBump (0 : E)) := ⟨⟨1, 2, one_pos, one_lt_two⟩⟩
  have hχ : (⇑χ).HasTemperateGrowth := χ.hasCompactSupport.hasTemperateGrowth χ.contDiff
  set ψ : ℕ → 𝓢(E, ℂ) := fun n ↦ 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ
    (fun ξ ↦ (χ (((n : ℝ) + 1)⁻¹ • ξ) : ℂ)) (𝓕 φ)) with hψ
  have hψφ : Tendsto ψ atTop (𝓝 φ) := by
    have h := ((FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ)).continuous.tendsto _).comp
      (SchwartzMap.tendsto_smulLeftCLM_contDiffBump
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) χ (𝓕 φ))
    rwa [FourierTransform.fourierInvCLM_apply, FourierTransform.fourierInv_fourier_eq] at h
  have hψc (n : ℕ) : HasCompactSupport ((𝓕 (ψ n) : 𝓢(E, ℂ)) : E → ℂ) := by
    have hg : (fun ξ : E ↦ (χ (((n : ℝ) + 1)⁻¹ • ξ) : ℂ)).HasTemperateGrowth := by fun_prop
    rw [hψ, FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply hg]
    exact HasCompactSupport.smul_right
      ((χ.hasCompactSupport.comp_smul (by positivity)).comp_left Complex.ofReal_zero)
  -- The approximations converge in `Lᵖ`.
  have hLp : Tendsto (fun n ↦ ‖(φ - ψ n).toLp p volume‖) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ φ - ψ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := φ)).sub hψφ
    have h := ((SchwartzMap.toLpCLM ℂ ℂ p volume).continuous.tendsto 0).comp hsub
    rw [map_zero] at h
    exact (tendsto_norm_zero.comp h).congr fun n ↦ by simp
  have hψ0 : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ n, u t (ψ n) = 0 :=
    ae_all_iff.2 fun n ↦ ae_apply_eq_zero_of_hasCompactSupport_fourier hm hbound h (hψc n)
  filter_upwards [hψ0, hbound] with t ht htb
  -- `‖u(t)(φ)‖ = ‖u(t)(φ - ψₙ)‖ ≤ m(t) ‖φ - ψₙ‖_p → 0`.
  refine norm_le_zero_iff.1 (ge_of_tendsto' (by simpa using hLp.const_mul (m t)) fun n ↦ ?_)
  calc ‖u t φ‖ = ‖u t (φ - ψ n)‖ := by rw [map_sub, ht n, sub_zero]
    _ ≤ m t * ‖(φ - ψ n).toLp p volume‖ := htb _

/-- **Uniqueness for the wave equation in the sense of distributions.** Let `u : ℝ → 𝓢'(E, F)`
solve the free wave equation `∂ₜ²u = Δu` with zero Cauchy data in the sense of distributions in
space on `[0, T]`: for every Schwartz function `φ` and every `t ∈ [0, T]`,

`u(t)(φ) = ∫_{(0,t]} (t - s) u(s)(Δφ) ds`.

If for some `1 ≤ p ≤ ∞` and some `m` integrable on `(0, T]` the bound `‖u(s)(φ)‖ ≤ m(s) ‖φ‖_p`
holds for almost every `s ∈ (0, T]` and every Schwartz `φ`, then `u = 0` on `[0, T]`. -/
theorem eqOn_zero_of_forall_apply_eq_setIntegral_sub_smul_apply_laplacian
    {u : ℝ → 𝓢'(E, F)} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℝ → ℝ}
    (hm : IntegrableOn m (Ioc 0 T))
    (hbound : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ φ : 𝓢(E, ℂ), ‖u s φ‖ ≤ m s * ‖φ.toLp p‖)
    (h : ∀ φ : 𝓢(E, ℂ), ∀ t ∈ Icc 0 T, u t φ = ∫ s in Ioc 0 t, (t - s) • u s (Δ φ)) :
    EqOn u 0 (Icc 0 T) := by
  have h0 := ae_apply_eq_zero_of_ae_apply_eq_setIntegral_sub_smul_apply_laplacian hm hbound
    fun φ ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ h φ t (Ioc_subset_Icc_self ht)
  intro t ht
  ext φ
  -- The integrand `(t - s) u(s)(Δφ)` vanishes for almost every `s ∈ (0, t]`.
  rw [h φ t ht, Pi.zero_apply, zero_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) (h0 (Δ φ))]
    with s hs
  simp [hs]

/-- **Uniqueness for the wave equation in `L¹_t L^r_x`, almost everywhere in time.** Let
`1 ≤ r ≤ ∞` and let `u : ℝ → L^r(E, F)` have `s ↦ ‖u(s)‖_r` integrable on `(0, T]`. If `u` solves
the free wave equation `∂ₜ²u = Δu` with zero Cauchy data in the sense of distributions in space on
`(0, T]`: for every Schwartz function `φ` and almost every `t ∈ (0, T]`,

`∫ φ u(t) = ∫_{(0,t]} (t - s) ∫ (Δφ) u(s) ds`,

then for every Schwartz `φ`, `∫ φ u(t) = 0` for almost every `t ∈ (0, T]`. This covers every
Strichartz class `L^q((0, T); L^r)` with `q ≥ 1`; no continuity or measurability in time is
assumed beyond the integrability of `‖u(s)‖_r`. -/
theorem ae_integral_smul_eq_zero_of_ae_integral_smul_eq_setIntegral_sub_smul_integral_laplacian_smul
    [CompleteSpace F] {r : ℝ≥0∞} [Fact (1 ≤ r)] {T : ℝ} {u : ℝ → Lp F r (volume : Measure E)}
    (hu : IntegrableOn (fun s ↦ ‖u s‖) (Ioc 0 T))
    (h : ∀ φ : 𝓢(E, ℂ), ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∫ x, φ x • u t x =
      ∫ s in Ioc 0 t, (t - s) • ∫ x, (Δ φ) x • u s x)
    (φ : 𝓢(E, ℂ)) : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∫ x, φ x • u t x = 0 := by
  -- Pair with Schwartz functions in the conjugate exponent `r'`.
  set r' : ℝ≥0∞ := (1 - r⁻¹)⁻¹
  have hr' : r'.HolderConjugate r := (ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out).symm
  have : Fact (1 ≤ r') := ⟨hr'.one_le⟩
  have h0 := ae_apply_eq_zero_of_ae_apply_eq_setIntegral_sub_smul_apply_laplacian
    (u := fun t ↦ (u t : 𝓢'(E, F))) (p := r') hu
    (ae_of_all _ fun s φ ↦ Lp.norm_toTemperedDistribution_apply_le hr' (u s) φ) (fun φ ↦ ?_) φ
  · simpa only [Lp.toTemperedDistribution_apply] using h0
  · simpa only [Lp.toTemperedDistribution_apply] using h φ

/-- **Uniqueness for the wave equation in `L¹_t L^r_x`.** Let `1 ≤ r ≤ ∞` and let
`u : ℝ → L^r(E, F)` have `s ↦ ‖u(s)‖_r` integrable on `(0, T]`. If `u` solves the free wave
equation `∂ₜ²u = Δu` with zero Cauchy data in the sense of distributions in space on `[0, T]`: for
every Schwartz function `φ` and every `t ∈ [0, T]`,

`∫ φ u(t) = ∫_{(0,t]} (t - s) ∫ (Δφ) u(s) ds`,

then `u = 0` on `[0, T]`. This covers every Strichartz class `L^q((0, T); L^r)` with `q ≥ 1`; no
continuity in time is assumed. -/
theorem eqOn_zero_of_forall_integral_smul_eq_setIntegral_sub_smul_integral_laplacian_smul
    [CompleteSpace F] {r : ℝ≥0∞} [Fact (1 ≤ r)] {T : ℝ} {u : ℝ → Lp F r (volume : Measure E)}
    (hu : IntegrableOn (fun s ↦ ‖u s‖) (Ioc 0 T))
    (h : ∀ φ : 𝓢(E, ℂ), ∀ t ∈ Icc 0 T, ∫ x, φ x • u t x =
      ∫ s in Ioc 0 t, (t - s) • ∫ x, (Δ φ) x • u s x) :
    EqOn u 0 (Icc 0 T) := by
  -- Pair with Schwartz functions in the conjugate exponent `r'`.
  set r' : ℝ≥0∞ := (1 - r⁻¹)⁻¹
  have hr' : r'.HolderConjugate r := (ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out).symm
  have : Fact (1 ≤ r') := ⟨hr'.one_le⟩
  have h0 := eqOn_zero_of_forall_apply_eq_setIntegral_sub_smul_apply_laplacian
    (u := fun t ↦ (u t : 𝓢'(E, F))) (p := r') hu
    (ae_of_all _ fun s φ ↦ Lp.norm_toTemperedDistribution_apply_le hr' (u s) φ) fun φ t ht ↦ ?_
  · intro t ht
    exact Lp.toTemperedDistribution_injective (by simpa using h0 ht)
  · simpa only [Lp.toTemperedDistribution_apply] using h φ t ht

/-- **Uniqueness for the Cauchy problem of the wave equation in the sense of distributions.** Let
`u : ℝ → 𝓢'(E, F)` solve the free wave equation `∂ₜ²u = Δu` with zero Cauchy data
`u(0) = ∂ₜu(0) = 0` in the weak sense on `[0, T]`: for every Schwartz function `φ` and every
smooth function `θ` of time with `θ(T) = θ'(T) = 0`,

`∫_{[0,T]} θ''(t) u(t)(φ) dt = ∫_{[0,T]} θ(t) u(t)(Δφ) dt`.

The test functions `θ` need not vanish near `0`, which imposes the Cauchy data. Suppose that each
`t ↦ u(t)(φ)` is almost everywhere strongly measurable on `[0, T]` and that for some `1 ≤ p ≤ ∞`
and some `m` integrable on `[0, T]` the bound `‖u(s)(φ)‖ ≤ m(s) ‖φ‖_p` holds for almost
every `s ∈ [0, T]` and every Schwartz `φ`. Then for every Schwartz `φ`, `u(t)(φ) = 0` for almost
every `t ∈ [0, T]`. -/
theorem ae_apply_eq_zero_of_forall_setIntegral_deriv_deriv_smul_apply_eq [CompleteSpace F]
    {u : ℝ → 𝓢'(E, F)} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℝ → ℝ}
    (hm : IntegrableOn m (Icc 0 T))
    (hmeas : ∀ φ : 𝓢(E, ℂ), AEStronglyMeasurable (fun t ↦ u t φ) (volume.restrict (Icc 0 T)))
    (hbound : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ φ : 𝓢(E, ℂ), ‖u s φ‖ ≤ m s * ‖φ.toLp p‖)
    (h : ∀ (φ : 𝓢(E, ℂ)) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → θ T = 0 → deriv θ T = 0 →
      ∫ t in Icc 0 T, deriv (deriv θ) t • u t φ = ∫ t in Icc 0 T, θ t • u t (Δ φ))
    (φ : 𝓢(E, ℂ)) : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t φ = 0 := by
  have hint (ψ : 𝓢(E, ℂ)) : IntegrableOn (fun t ↦ u t ψ) (Icc 0 T) :=
    Integrable.mono' (hm.mul_const _) (hmeas ψ) (hbound.mono fun s hs ↦ hs ψ)
  -- The weak formulation in time is Taylor's formula for almost every time.
  have htaylor (ψ : 𝓢(E, ℂ)) : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      u t ψ = ∫ s in Ioc 0 t, (t - s) • u s (Δ ψ) :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
      (ae_eq_setIntegral_sub_smul_of_forall_setIntegral_deriv_deriv_smul_eq (hint ψ)
        (hint (Δ ψ)) (h ψ))
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact ae_apply_eq_zero_of_ae_apply_eq_setIntegral_sub_smul_apply_laplacian
    (hm.mono_set Ioc_subset_Icc_self)
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hbound) htaylor φ

/-- **Uniqueness for the Cauchy problem of the wave equation in `L¹_t L^r_x`.** Let `1 ≤ r ≤ ∞`
and let `u : ℝ → L^r(E, F)` have `s ↦ ‖u(s)‖_r` integrable on `[0, T]`. Suppose that `u` solves the
free wave equation `∂ₜ²u = Δu` with zero Cauchy data `u(0) = ∂ₜu(0) = 0` in the weak sense on
`[0, T]`: for every Schwartz function `φ` and every smooth function `θ` of time with
`θ(T) = θ'(T) = 0`,

`∫_{[0,T]} θ''(t) ∫ φ u(t) dt = ∫_{[0,T]} θ(t) ∫ (Δφ) u(t) dt`,

where each `t ↦ ∫ φ u(t)` is almost everywhere strongly measurable on `[0, T]`. Then for every
Schwartz `φ`, `∫ φ u(t) = 0` for almost every `t ∈ [0, T]`. Applied to the difference of two weak
solutions of the forced Cauchy problem with the same data and forcing, this is uniqueness in every
Strichartz class `L^q((0, T); L^r)` with `q ≥ 1`. -/
theorem ae_integral_smul_eq_zero_of_forall_setIntegral_deriv_deriv_smul_integral_smul_eq
    [CompleteSpace F] {r : ℝ≥0∞} [Fact (1 ≤ r)] {T : ℝ} {u : ℝ → Lp F r (volume : Measure E)}
    (hu : IntegrableOn (fun s ↦ ‖u s‖) (Icc 0 T))
    (hmeas : ∀ φ : 𝓢(E, ℂ),
      AEStronglyMeasurable (fun t ↦ ∫ x, φ x • u t x) (volume.restrict (Icc 0 T)))
    (h : ∀ (φ : 𝓢(E, ℂ)) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → θ T = 0 → deriv θ T = 0 →
      ∫ t in Icc 0 T, deriv (deriv θ) t • ∫ x, φ x • u t x =
        ∫ t in Icc 0 T, θ t • ∫ x, (Δ φ) x • u t x)
    (φ : 𝓢(E, ℂ)) : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∫ x, φ x • u t x = 0 := by
  -- Pair with Schwartz functions in the conjugate exponent `r'`.
  set r' : ℝ≥0∞ := (1 - r⁻¹)⁻¹
  have hr' : r'.HolderConjugate r := (ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out).symm
  have : Fact (1 ≤ r') := ⟨hr'.one_le⟩
  have h0 := ae_apply_eq_zero_of_forall_setIntegral_deriv_deriv_smul_apply_eq
    (u := fun t ↦ (u t : 𝓢'(E, F))) (p := r') hu (fun φ ↦ ?_)
    (ae_of_all _ fun s φ ↦ Lp.norm_toTemperedDistribution_apply_le hr' (u s) φ) (fun φ ↦ ?_) φ
  · simpa only [Lp.toTemperedDistribution_apply] using h0
  · simpa only [Lp.toTemperedDistribution_apply] using hmeas φ
  · simpa only [Lp.toTemperedDistribution_apply] using h φ

open scoped ComplexInnerProductSpace in
/-- An `Lᵖ` function paired with a Schwartz function `φ` is its pairing with the conjugate of `φ`
in the inner product of `ℂ`. -/
private theorem toTemperedDistribution_apply_eq_integral_inner {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (z : Lp ℂ r (volume : Measure E)) (φ : 𝓢(E, ℂ)) :
    (z : 𝓢'(E, ℂ)) φ = ∫ x, ⟪SchwartzMap.conjCLM φ x, z x⟫ := by
  rw [Lp.toTemperedDistribution_apply]
  congr 1 with x
  rw [SchwartzMap.conjCLM_apply, RCLike.inner_apply', RCLike.conj_conj, smul_eq_mul]

open scoped ComplexInnerProductSpace in
/-- **Weak solutions of the Cauchy problem for the wave equation in `L¹_t L^r_x` are unique.**
Let `1 < r ≤ ∞` and let `u, v : ℝ → L^r(E)` have `t ↦ ‖u(t)‖_r` and `t ↦ ‖v(t)‖_r` integrable on
`[0, T]`, with each pairing `t ↦ ∫ ⟪ψ(x), u(t)(x)⟫ dx` and `t ↦ ∫ ⟪ψ(x), v(t)(x)⟫ dx` with a
Schwartz function `ψ` almost everywhere strongly measurable there. Suppose that `u` and `v` give the
same left-hand side of the weak formulation of the Cauchy problem on `[0, T)`: for every Schwartz
function `ψ` and every smooth `θ : ℝ → ℝ` with `θ(T) = θ'(T) = 0`,

`∫₀ᵀ θ''(t) ∫ ⟪ψ(x), u(t)(x)⟫ dx dt - ∫₀ᵀ θ(t) ∫ ⟪Δψ(x), u(t)(x)⟫ dx dt`

equals the same expression for `v`. Then `u(t) = v(t)` for almost every `t ∈ [0, T]`.

Two weak solutions of `∂ₜ²u - Δu = F`, `u(0) = f`, `∂ₜu(0) = g` with the same data and forcing
satisfy this hypothesis, since the weak formulation equates the expression with terms depending
only on `θ`, `ψ`, the data and the forcing. Unlike
`TauCeti.ae_integral_smul_eq_zero_of_forall_setIntegral_deriv_deriv_smul_integral_smul_eq`, the
conclusion is an equality in `L^r` at almost every time, not of each pairing separately: countably
many Schwartz functions determine an element of `L^r` when `r ≠ 1`
(`MeasureTheory.Lp.ae_eq_of_forall_ae_toTemperedDistribution_apply_eq`). -/
theorem ae_eq_of_forall_setIntegral_deriv_deriv_smul_integral_inner_sub_eq {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hr : r ≠ 1) {T : ℝ} {u v : ℝ → Lp ℂ r (volume : Measure E)}
    (hu : IntegrableOn (fun t ↦ ‖u t‖) (Icc 0 T)) (hv : IntegrableOn (fun t ↦ ‖v t‖) (Icc 0 T))
    (hum : ∀ ψ : 𝓢(E, ℂ),
      AEStronglyMeasurable (fun t ↦ ∫ x, ⟪ψ x, u t x⟫) (volume.restrict (Icc 0 T)))
    (hvm : ∀ ψ : 𝓢(E, ℂ),
      AEStronglyMeasurable (fun t ↦ ∫ x, ⟪ψ x, v t x⟫) (volume.restrict (Icc 0 T)))
    (h : ∀ (ψ : 𝓢(E, ℂ)) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → θ T = 0 → deriv θ T = 0 →
      (∫ t in Icc 0 T, deriv (deriv θ) t • ∫ x, ⟪ψ x, u t x⟫) -
          ∫ t in Icc 0 T, θ t • ∫ x, ⟪(Δ ψ) x, u t x⟫ =
        (∫ t in Icc 0 T, deriv (deriv θ) t • ∫ x, ⟪ψ x, v t x⟫) -
          ∫ t in Icc 0 T, θ t • ∫ x, ⟪(Δ ψ) x, v t x⟫) :
    u =ᵐ[volume.restrict (Icc 0 T)] v := by
  -- Pair with Schwartz functions in the conjugate exponent `r'`.
  set r' : ℝ≥0∞ := (1 - r⁻¹)⁻¹
  have hr' : r'.HolderConjugate r := (ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out).symm
  have : Fact (1 ≤ r') := ⟨hr'.one_le⟩
  -- The pairings of `u` and `v` with a Schwartz function are integrable on `[0, T]`.
  have hint {z : ℝ → Lp ℂ r (volume : Measure E)} (hz : IntegrableOn (fun t ↦ ‖z t‖) (Icc 0 T))
      (hzm : ∀ ψ : 𝓢(E, ℂ),
        AEStronglyMeasurable (fun t ↦ ∫ x, ⟪ψ x, z t x⟫) (volume.restrict (Icc 0 T)))
      (φ : 𝓢(E, ℂ)) : IntegrableOn (fun t ↦ (z t : 𝓢'(E, ℂ)) φ) (Icc 0 T) := by
    refine Integrable.mono' (g := fun t ↦ ‖z t‖ * ‖φ.toLp r'‖) (hz.mul_const _) ?_ ?_
    · exact (hzm (SchwartzMap.conjCLM φ)).congr (ae_of_all _ fun t ↦
        (toTemperedDistribution_apply_eq_integral_inner (z t) φ).symm)
    · exact ae_of_all _ fun t ↦ Lp.norm_toTemperedDistribution_apply_le hr' (z t) φ
  -- Against `θ`, the pairing of `u - v` is the difference of the pairings.
  have hsub (φ : 𝓢(E, ℂ)) {ϑ : ℝ → ℝ} (hϑ : Continuous ϑ) :
      ∫ t in Icc 0 T, ϑ t • ((u t : 𝓢'(E, ℂ)) - (v t : 𝓢'(E, ℂ))) φ =
        (∫ t in Icc 0 T, ϑ t • ∫ x, ⟪SchwartzMap.conjCLM φ x, u t x⟫) -
          ∫ t in Icc 0 T, ϑ t • ∫ x, ⟪SchwartzMap.conjCLM φ x, v t x⟫ := by
    simp_rw [sub_apply, smul_sub, ← toTemperedDistribution_apply_eq_integral_inner]
    exact integral_sub ((hint hu hum φ).continuousOn_smul hϑ.continuousOn isCompact_Icc)
      ((hint hv hvm φ).continuousOn_smul hϑ.continuousOn isCompact_Icc)
  refine Lp.ae_eq_of_forall_ae_toTemperedDistribution_apply_eq hr fun φ ↦ ?_
  have h0 := ae_apply_eq_zero_of_forall_setIntegral_deriv_deriv_smul_apply_eq
    (u := fun t ↦ (u t : 𝓢'(E, ℂ)) - (v t : 𝓢'(E, ℂ))) (p := r') (hu.add hv)
    (fun φ ↦ (hint hu hum φ).aestronglyMeasurable.sub (hint hv hvm φ).aestronglyMeasurable)
    (ae_of_all _ fun t φ ↦ by
      rw [sub_apply, Pi.add_apply, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (Lp.norm_toTemperedDistribution_apply_le hr' _ φ)
        (Lp.norm_toTemperedDistribution_apply_le hr' _ φ)))
    (fun φ θ hθ hθT hθ'T ↦ ?_) φ
  · filter_upwards [h0] with t ht
    exact sub_eq_zero.1 ht
  -- The weak formulations of `u` and `v`, tested against `conj φ`, agree.
  have hθ'' : Continuous (deriv (deriv θ)) :=
    ((hθ.of_le (by simp) : ContDiff ℝ 2 θ).deriv' (n := 1)).continuous_deriv le_rfl
  rw [hsub φ hθ'', hsub (Δ φ) hθ.continuous, sub_eq_sub_iff_sub_eq_sub,
    ← SchwartzMap.laplacian_conjCLM]
  exact h (SchwartzMap.conjCLM φ) θ hθ hθT hθ'T

end TauCeti
