/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.FractionalIntegral
public import TauCeti.Analysis.SpecialFunctions.MittagLeffler.Basic
import TauCeti.Analysis.Convolution.PosConvolution
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds
import TauCeti.Analysis.SpecialFunctions.MittagLeffler.FractionalIntegral

/-!
# The Abel–Volterra integral equation of the second kind

For `α > 0`, `c ∈ ℂ` and `f` integrable on `(0, T]`, the equation `v = f + c I^α v`, with the
Riemann–Liouville integral `I^α` (`TauCeti.fractionalIntegral`), has exactly one solution up
to equality almost everywhere on `(0, T]`, given by the Hille–Tamarkin formula
`v(t) = f(t) + c ∫₀^t (t - τ)^(α - 1) E_{α,α}(c (t - τ)^α) f(τ) dτ`.

The kernel `r(s) = c s^(α - 1) E_{α,α}(c s^α)` is the resolvent of the kernel
`k(s) = c s^(α - 1) / Γ(α)` of `c I^α`: for the forward convolution, `r = k + r * k = k + k * r`.
This follows from the recurrence `E_{α,α}(z) = 1 / Γ(α) + z E_{α,2α}(z)` and the fractional integral
of `s^(α - 1) E_{α,α}(c s^α)`. The first form shows that the formula solves the equation, and the
second that every integrable solution is given by the formula. A solution is always integrable: if
the integral defining `I^α v(t)` converges, then `v` is integrable on `(0, x]` for `x < t`, and if
it diverges at a point where the equation holds, then `v(t) = f(t)` because the integral is `0`.

## Main results

* `TauCeti.abelVolterra_iff`: the solution formula is integrable on `(0, T]`, and a function
  solves the equation almost everywhere on `(0, T]` exactly when it agrees with the formula almost
  everywhere there.

## References

* R. Gorenflo, A. A. Kilbas, F. Mainardi, S. V. Rogosin, *Mittag-Leffler Functions, Related Topics
  and Applications*, Springer, Berlin, 2014, Theorem 4.2, p. 63.
-/

public section

open MeasureTheory Set
open ContinuousLinearMap (lsmul)

namespace TauCeti

/-- The kernel `k(s) = c s^(α - 1) / Γ(α)` of `c I^α`. -/
private noncomputable def kernel (α : ℝ) (c : ℂ) (s : ℝ) : ℂ :=
  c * (((Real.Gamma α)⁻¹ * s ^ (α - 1) : ℝ) : ℂ)

/-- The resolvent kernel `r(s) = c s^(α - 1) E_{α,α}(c s^α)`. -/
private noncomputable def resolvent (α : ℝ) (c : ℂ) (s : ℝ) : ℂ :=
  c * (((s ^ (α - 1) : ℝ) : ℂ) * mittagLeffler α α (c * ((s ^ α : ℝ) : ℂ)))

private theorem kernel_zero (c : ℂ) : kernel 0 c = 0 := by
  ext s
  simp [kernel]

private theorem resolvent_zero (c : ℂ) : resolvent 0 c = 0 := by
  ext s
  simp [resolvent, mittagLeffler_def]

/-- For `α ≥ 0` both kernels are integrable on `(0, T]`. -/
private theorem integrableOn_kernel_and_resolvent {α : ℝ} (hα : 0 ≤ α) (c : ℂ) (T : ℝ) :
    IntegrableOn (kernel α c) (Ioc 0 T) ∧ IntegrableOn (resolvent α c) (Ioc 0 T) := by
  rcases hα.eq_or_lt with rfl | hα
  · rw [kernel_zero, resolvent_zero]
    exact ⟨integrableOn_zero, integrableOn_zero⟩
  · have hpow := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T)
      (by linarith : -1 < α - 1)).1
    have hγ : -1 < ((α - 1 : ℝ) : ℂ).re := by simp only [Complex.ofReal_re]; linarith
    refine ⟨(hpow.const_mul _).ofReal.const_mul c,
      IntegrableOn.congr_fun ((integrableOn_cpow_mul_mittagLeffler hα hγ α c T).const_mul c)
        (fun s hs ↦ ?_) measurableSet_Ioc⟩
    simp only [resolvent, Complex.ofReal_cpow hs.1.le]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `c I^α v(t)` is the forward convolution of `v` with the kernel `k`. -/
private theorem smul_fractionalIntegral_eq (α : ℝ) (c : ℂ) (v : ℝ → E) {t : ℝ} (ht : 0 < t) :
    c • fractionalIntegral α v t = posConvolution v (kernel α c) (lsmul ℝ ℂ).flip volume t := by
  rw [posConvolution_of_pos _ _ _ _ ht, fractionalIntegral_def, ← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_smul]
  simp only [kernel, mul_smul, Complex.ofReal_mul, Complex.coe_smul,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]

/-- The Hille–Tamarkin integral is the forward convolution of `f` with the resolvent kernel. -/
private theorem smul_integral_eq (α : ℝ) (c : ℂ) (f : ℝ → E) {t : ℝ} (ht : 0 < t) :
    c • ∫ τ in (0 : ℝ)..t,
      (((t - τ) ^ (α - 1) : ℝ) * mittagLeffler α α (c * (((t - τ) ^ α : ℝ) : ℂ))) • f τ =
      posConvolution f (resolvent α c) (lsmul ℝ ℂ).flip volume t := by
  rw [posConvolution_of_pos _ _ _ _ ht, ← intervalIntegral.integral_smul]
  simp only [resolvent, mul_smul, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]

/-- The resolvent equation `r = k + r * k` on `(0, ∞)`. -/
private theorem resolvent_eq {α : ℝ} (hα : 0 ≤ α) (c : ℂ) {t : ℝ} (ht : 0 < t) :
    resolvent α c t =
      kernel α c t + posConvolution (resolvent α c) (kernel α c) (.mul ℝ ℂ) volume t := by
  rcases hα.eq_or_lt with rfl | hα
  · simp [kernel_zero, resolvent_zero, posConvolution_of_pos _ _ _ _ ht]
  have hpow {s : ℝ} (hs : 0 ≤ s) : ((s ^ (α - 1) : ℝ) : ℂ) = (s : ℂ) ^ ((α : ℂ) - 1) := by
    rw [Complex.ofReal_cpow hs, Complex.ofReal_sub, Complex.ofReal_one]
  have hI : fractionalIntegral α (resolvent α c) t =
      c * ((t : ℂ) ^ ((α : ℂ) + α - 1) * mittagLeffler α (α + α) (c * ((t ^ α : ℝ) : ℂ))) := by
    rw [← fractionalIntegral_rpow_mul_mittagLeffler hα hα (β := α) (by simpa using hα) c ht,
      ← smul_eq_mul, ← fractionalIntegral_smul]
    refine fractionalIntegral_congr ht.le fun s hs ↦ ?_
    simp only [resolvent, hpow hs.1.le, smul_eq_mul]
  have hconv : posConvolution (resolvent α c) (kernel α c) (.mul ℝ ℂ) volume t =
      c * fractionalIntegral α (resolvent α c) t := by
    rw [← smul_eq_mul, smul_fractionalIntegral_eq α c _ ht, posConvolution_of_pos _ _ _ _ ht,
      posConvolution_of_pos _ _ _ _ ht]
    simp [mul_comm]
  have hfactor : (t : ℂ) ^ ((α : ℂ) + α - 1) =
      ((t ^ α : ℝ) : ℂ) * (t : ℂ) ^ ((α : ℂ) - 1) := by
    rw [add_sub_assoc, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 ht.ne'),
      Complex.ofReal_cpow ht.le]
  rw [hconv, hI, hfactor, resolvent, kernel, mittagLeffler_eq_inv_Gamma_add_mul hα α]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, ← Complex.Gamma_ofReal, hpow ht.le]
  ring

/-- Almost everywhere on `(0, T]` for integrable `f`,
`f * r = f * k + (f * r) * k = f * k + (f * k) * r`. -/
private theorem posConvolution_resolvent_ae {α T : ℝ} (hα : 0 ≤ α) (c : ℂ) {f : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      posConvolution f (resolvent α c) (lsmul ℝ ℂ).flip volume t =
          posConvolution f (kernel α c) (lsmul ℝ ℂ).flip volume t +
            posConvolution (posConvolution f (resolvent α c) (lsmul ℝ ℂ).flip volume) (kernel α c)
              (lsmul ℝ ℂ).flip volume t ∧
        posConvolution f (resolvent α c) (lsmul ℝ ℂ).flip volume t =
          posConvolution f (kernel α c) (lsmul ℝ ℂ).flip volume t +
            posConvolution (posConvolution f (kernel α c) (lsmul ℝ ℂ).flip volume) (resolvent α c)
              (lsmul ℝ ℂ).flip volume t := by
  obtain ⟨hk, hr⟩ := integrableOn_kernel_and_resolvent hα c T
  have hrk : resolvent α c =ᵐ[volume.restrict (Ioc 0 T)] fun t ↦
      kernel α c t + posConvolution (resolvent α c) (kernel α c) (.mul ℝ ℂ) volume t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ resolvent_eq hα c ht.1
  have hcomm : posConvolution (kernel α c) (resolvent α c) (.mul ℝ ℂ) volume =
      posConvolution (resolvent α c) (kernel α c) (.mul ℝ ℂ) volume := by
    rw [← posConvolution_flip, ContinuousLinearMap.flip_mul]
  filter_upwards [posConvolution_add_right_ae (lsmul ℝ ℂ).flip hf hk
      (hr.posConvolution hk (.mul ℝ ℂ)), posConvolution_smul_assoc_ae hf hr hk,
    posConvolution_smul_assoc_ae hf hk hr, ae_restrict_mem measurableSet_Ioc] with t h₁ h₂ h₃ ht
  rw [h₂, h₃, hcomm, ← h₁, posConvolution_congr_ae _ .rfl hrk ht.2]
  exact ⟨rfl, rfl⟩

/-- There is at most one point `t` at which the integral defining `I^α v(t)` converges and to the
right of which there is no rational `q` with `v` integrable on `(0, q]`. -/
private theorem subsingleton_intervalIntegrable (α : ℝ) (v : ℝ → E) :
    {t : ℝ | (¬∃ q : ℚ, t < q ∧ IntegrableOn v (Ioc 0 (q : ℝ))) ∧
      IntervalIntegrable (fun s ↦ (t - s) ^ (α - 1) • v s) volume 0 t}.Subsingleton := by
  have hle {t₁ t₂ : ℝ} (h₁ : ¬∃ q : ℚ, t₁ < q ∧ IntegrableOn v (Ioc 0 (q : ℝ)))
      (h₂ : IntervalIntegrable (fun s ↦ (t₂ - s) ^ (α - 1) • v s) volume 0 t₂) : t₂ ≤ t₁ := by
    by_contra! hlt
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
    exact h₁ ⟨q, hq₁, integrableOn_of_intervalIntegrable_rpow_sub_smul h₂ hq₂⟩
  exact fun t₁ h₁ t₂ h₂ ↦ (hle h₂.1 h₁.2).antisymm (hle h₁.1 h₂.2)

/-- Every almost-everywhere solution on `(0, T]` is integrable and agrees almost everywhere
there with `f + f * r`. -/
private theorem integrableOn_and_ae_eq {α T : ℝ} (hα : 0 ≤ α) (c : ℂ) {f v : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 T))
    (h : v =ᵐ[volume.restrict (Ioc 0 T)] fun t ↦ f t + c • fractionalIntegral α v t) :
    IntegrableOn v (Ioc 0 T) ∧ v =ᵐ[volume.restrict (Ioc 0 T)] fun t ↦
      f t + posConvolution f (resolvent α c) (lsmul ℝ ℂ).flip volume t := by
  classical
  set u : ℝ → E := fun t ↦ f t + posConvolution f (resolvent α c) (lsmul ℝ ℂ).flip volume t
  -- on an interval `(0, x]` on which `v` is integrable, `v = u`
  have hloc {x : ℝ} (hx : x ≤ T) (hv : IntegrableOn v (Ioc 0 x)) :
      v =ᵐ[volume.restrict (Ioc 0 x)] u := by
    obtain ⟨hk, hr⟩ := integrableOn_kernel_and_resolvent hα c x
    have h' : v =ᵐ[volume.restrict (Ioc 0 x)] fun t ↦
        f t + posConvolution v (kernel α c) (lsmul ℝ ℂ).flip volume t := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hx) h,
        ae_restrict_mem measurableSet_Ioc] with t ht htx
      rw [ht, smul_fractionalIntegral_eq α c v htx.1]
    filter_upwards [h', posConvolution_resolvent_ae hα c hv, posConvolution_add_left_ae
      (lsmul ℝ ℂ).flip (hf.mono_set (Ioc_subset_Ioc_right hx))
      (hv.posConvolution hk (lsmul ℝ ℂ).flip) hr, ae_restrict_mem measurableSet_Ioc]
      with t hvt h₁ h₂ ht
    -- `v * r` is both `v * k + (v * k) * r` and `f * r + (v * k) * r`
    rw [← posConvolution_congr_ae _ h' .rfl ht.2, h₁.2] at h₂
    rw [hvt, add_right_cancel h₂]
  suffices hv : IntegrableOn v (Ioc 0 T) from ⟨hv, hloc le_rfl hv⟩
  -- `v = u` to the left of a point `q` with `v` integrable on `(0, q]`, and `v = f` elsewhere
  let W : Set ℝ := {t | ∃ q : ℚ, t < q ∧ IntegrableOn v (Ioc 0 (q : ℝ))}
  have hW : IsLowerSet W := fun _ _ hba ⟨q, haq, hv⟩ ↦ ⟨q, hba.trans_lt haq, hv⟩
  have hleft (q : ℚ) : ∀ᵐ t, IntegrableOn v (Ioc 0 (q : ℝ)) →
      t ∈ Ioc 0 (min (q : ℝ) T) → v t = u t := by
    by_cases hv : IntegrableOn v (Ioc 0 (q : ℝ))
    · filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 (hloc (min_le_right _ _)
        (hv.mono_set (Ioc_subset_Ioc_right (min_le_left _ _))))] with t ht _ using ht
    · exact ae_of_all _ fun _ hv' ↦ absurd hv' hv
  have hu : IntegrableOn u (Ioc 0 T) :=
    hf.add (hf.posConvolution (integrableOn_kernel_and_resolvent hα c T).2 _)
  refine (Integrable.piecewise hW.ordConnected.measurableSet.nullMeasurableSet hu.integrableOn
    hf.integrableOn).congr ?_
  filter_upwards [ae_restrict_of_ae (ae_all_iff.2 hleft), h, ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae ((subsingleton_intervalIntegrable α v).countable.ae_notMem volume)]
    with t h₁ h₂ htT htP
  by_cases ht : t ∈ W
  · rw [piecewise_eq_of_mem _ _ _ ht]
    obtain ⟨q, htq, hv⟩ := ht
    rw [h₁ q hv ⟨htT.1, le_min htq.le htT.2⟩]
  · rw [piecewise_eq_of_notMem _ _ _ ht, h₂, fractionalIntegral_def,
      intervalIntegral.integral_undef fun hi ↦ htP ⟨ht, hi⟩, smul_zero, smul_zero, add_zero]

/-- **The Hille–Tamarkin solution of the Abel–Volterra equation.** Let `α ≥ 0`, `c ∈ ℂ` and let `f`
be integrable on `(0, T]`. Then
`u(t) = f(t) + c ∫₀^t (t - τ)^(α - 1) E_{α,α}(c (t - τ)^α) f(τ) dτ` is integrable on `(0, T]`, and
`v = f + c I^α v` holds almost everywhere on `(0, T]` exactly when `v = u` almost everywhere there.
In particular every solution `v` is integrable on `(0, T]`; this is not assumed. For `α = 0` both
equations say `v = f`, through Mathlib's `Γ(0)⁻¹ = 0`. -/
theorem abelVolterra_iff {α T : ℝ} (hα : 0 ≤ α) (c : ℂ) {f : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 T)) :
    IntegrableOn (fun t : ℝ ↦ f t + c • ∫ τ in (0 : ℝ)..t,
        (((t - τ) ^ (α - 1) : ℝ) * mittagLeffler α α (c * (((t - τ) ^ α : ℝ) : ℂ))) • f τ)
      (Ioc 0 T) ∧
    ∀ v : ℝ → E,
      (v =ᵐ[volume.restrict (Ioc 0 T)] fun t ↦ f t + c • fractionalIntegral α v t) ↔
        v =ᵐ[volume.restrict (Ioc 0 T)] fun t ↦ f t + c • ∫ τ in (0 : ℝ)..t,
          (((t - τ) ^ (α - 1) : ℝ) * mittagLeffler α α (c * (((t - τ) ^ α : ℝ) : ℂ))) • f τ := by
  obtain ⟨hk, hr⟩ := integrableOn_kernel_and_resolvent hα c T
  have hmem := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := T))
  have hu := hmem.mono fun t ht ↦ smul_integral_eq α c f ht.1
  refine ⟨hf.add ((hf.posConvolution hr _).congr (hu.mono fun t ht ↦ ht.symm)),
    fun v ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · filter_upwards [(integrableOn_and_ae_eq hα c hf h).2, hu] with t h₁ h₂
    rw [h₁, h₂]
  · have h' : v =ᵐ[volume.restrict (Ioc 0 T)] fun t ↦
        f t + posConvolution f (resolvent α c) (lsmul ℝ ℂ).flip volume t := by
      filter_upwards [h, hu] with t h₁ h₂
      rw [h₁, h₂]
    filter_upwards [h', posConvolution_resolvent_ae hα c hf, posConvolution_add_left_ae
      (lsmul ℝ ℂ).flip hf (hf.posConvolution hr (lsmul ℝ ℂ).flip) hk, hmem] with t hvt h₁ h₂ ht
    -- for the forward convolution, `v * k = f * k + (f * r) * k = f * r`
    rw [smul_fractionalIntegral_eq α c v ht.1, posConvolution_congr_ae _ h' .rfl ht.2, h₂, ← h₁.1]
    exact hvt

end TauCeti
