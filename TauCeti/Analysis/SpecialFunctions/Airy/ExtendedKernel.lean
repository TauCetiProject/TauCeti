/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Kernel
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive

/-!
# The extended Airy kernel

The extended Airy kernel is the space-time kernel

* `K(s, x; t, y) = ∫₀^∞ e^{-u(s-t)} Ai(x + u) Ai(y + u) du` for `s ≥ t`, and
* `K(s, x; t, y) = -∫_{-∞}^0 e^{-u(s-t)} Ai(x + u) Ai(y + u) du` for `s < t`.

It is the correlation kernel of the Airy line ensemble at several times. At equal times it is the
Airy kernel `TauCeti.airyKernel`, and it depends on the times only through `s - t`. The first
integral converges by the decay of `Ai` at `+∞`; the second converges because `Ai` is bounded on
`ℝ`, and it is at most `C² / (t - s)` in absolute value when `|Ai| ≤ C`.

The kernel is not symmetric under exchange of space-time points: for `s > t` its value from
`(s, x)` to `(t, x)` is positive and its value from `(t, x)` to `(s, x)` is negative.

## Main definitions

* `TauCeti.extendedAiryKernel`: the extended Airy kernel.

## Main results

* `TauCeti.extendedAiryKernel_self_time`: at equal times it is the Airy kernel.
* `TauCeti.extendedAiryKernel_add_right`: invariance under a common shift of the times.
* `TauCeti.integrableOn_extendedAiryKernel_Ioi`, `TauCeti.integrableOn_extendedAiryKernel_Iio`:
  the defining integrals converge absolutely.
* `TauCeti.abs_extendedAiryKernel_le_of_lt`: the bound `C² / (t - s)` for `s < t`.
* `TauCeti.extendedAiryKernel_pos_of_le`, `TauCeti.extendedAiryKernel_neg_of_lt`: the signs at
  equal positions.
* `TauCeti.continuousOn_extendedAiryKernel_of_le`, `TauCeti.continuousOn_extendedAiryKernel_of_lt`,
  `TauCeti.measurable_extendedAiryKernel`: joint continuity on `{s ≥ t}` and on `{s < t}`, and
  joint measurability.

## References

* M. Prähofer and H. Spohn, *Scale invariance of the PNG droplet and the Airy process*, J. Stat.
  Phys. 108 (2002), 1071–1106, (4.8)–(4.10), where the transposed kernel is written.
* A. Aggarwal and J. Huang, *Edge statistics for lozenge tilings of polygons, II: Airy line
  ensemble*, Forum Math. Pi 13 (2025), Definition 2.6.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-- The extended Airy kernel `K(s, x; t, y)`: `∫₀^∞ e^{-u(s-t)} Ai(x + u) Ai(y + u) du` when
`s ≥ t`, and `-∫_{-∞}^0 e^{-u(s-t)} Ai(x + u) Ai(y + u) du` when `s < t`. -/
def extendedAiryKernel (s x t y : ℝ) : ℝ :=
  if t ≤ s then
    ∫ u in Ioi (0 : ℝ), Real.exp (-(u * (s - t))) * (Real.airyAi (x + u) * Real.airyAi (y + u))
  else
    -∫ u in Iio (0 : ℝ), Real.exp (-(u * (s - t))) * (Real.airyAi (x + u) * Real.airyAi (y + u))

variable {s t x y : ℝ}

/-- The extended Airy kernel for `s ≥ t`. -/
theorem extendedAiryKernel_of_le (h : t ≤ s) (x y : ℝ) :
    extendedAiryKernel s x t y = ∫ u in Ioi (0 : ℝ),
      Real.exp (-(u * (s - t))) * (Real.airyAi (x + u) * Real.airyAi (y + u)) :=
  ite_eq_left h

/-- The extended Airy kernel for `s < t`. -/
theorem extendedAiryKernel_of_lt (h : s < t) (x y : ℝ) :
    extendedAiryKernel s x t y = -∫ u in Iio (0 : ℝ),
      Real.exp (-(u * (s - t))) * (Real.airyAi (x + u) * Real.airyAi (y + u)) :=
  ite_eq_right h.not_ge

/-- At equal times the extended Airy kernel is the Airy kernel. -/
@[simp]
theorem extendedAiryKernel_self_time (t x y : ℝ) :
    extendedAiryKernel t x t y = airyKernel x y := by
  simp [extendedAiryKernel_of_le le_rfl, airyKernel_def]

/-- The extended Airy kernel is unchanged by a common shift of the two times. -/
@[simp]
theorem extendedAiryKernel_add_right (s x t y c : ℝ) :
    extendedAiryKernel (s + c) x (t + c) y = extendedAiryKernel s x t y := by
  simp [extendedAiryKernel]

/-- The extended Airy kernel is symmetric in the two positions, at fixed times. -/
theorem extendedAiryKernel_comm_space (s x t y : ℝ) :
    extendedAiryKernel s x t y = extendedAiryKernel s y t x := by
  simp only [extendedAiryKernel, mul_comm (Real.airyAi (x + _))]

/-- The integrand of the extended Airy kernel is jointly continuous. -/
private theorem continuous_integrand : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦
    Real.exp (-(q.2 * (q.1.1.1 - q.1.2.1))) *
      (Real.airyAi (q.1.1.2 + q.2) * Real.airyAi (q.1.2.2 + q.2)) := by
  have := Real.differentiable_airyAi.continuous
  fun_prop

/-- On `(0, ∞)`, for `t ≤ s` and `x, y ≥ m`, the integrand is dominated by a multiple of
`e^{-2u}` depending only on `m`. -/
private theorem exists_abs_integrand_le_of_le (m : ℝ) :
    ∃ D, ∀ s t x y u, t ≤ s → m ≤ x → m ≤ y → 0 < u →
      ‖Real.exp (-(u * (s - t))) * (Real.airyAi (x + u) * Real.airyAi (y + u))‖ ≤
        D * Real.exp (-2 * u) := by
  obtain ⟨C, hC⟩ := Real.exists_abs_airyAi_le_mul_exp_neg m
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC m le_rfl).1)
    (Real.exp_pos _)
  have hAi {x u : ℝ} (hx : m ≤ x) (hu : 0 < u) :
      |Real.airyAi (x + u)| ≤ C * Real.exp (-(m + u)) := by
    refine (hC (x + u) (by linarith)).1.trans ?_
    gcongr
  refine ⟨C ^ 2 * Real.exp (-2 * m), fun s t x y u hst hx hy hu ↦ ?_⟩
  have hexp : Real.exp (-(u * (s - t))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hu.le (sub_nonneg.2 hst)))
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  calc Real.exp (-(u * (s - t))) * (|Real.airyAi (x + u)| * |Real.airyAi (y + u)|)
      ≤ 1 * ((C * Real.exp (-(m + u))) * (C * Real.exp (-(m + u)))) := by
        gcongr
        exacts [hAi hx hu, hAi hy hu]
    _ = C ^ 2 * Real.exp (-2 * m) * Real.exp (-2 * u) := by
        rw [mul_assoc (C ^ 2), ← Real.exp_add, one_mul, mul_mul_mul_comm, ← Real.exp_add]
        ring_nf

/-- If `|Ai| ≤ C`, then on `(-∞, 0)` and for `δ ≤ t - s` the integrand is dominated by
`C² e^{δu}`. -/
private theorem norm_integrand_le_of_lt {C δ u : ℝ} (hC : ∀ x, |Real.airyAi x| ≤ C)
    (hδ : δ ≤ t - s) (hu : u < 0) :
    ‖Real.exp (-(u * (s - t))) * (Real.airyAi (x + u) * Real.airyAi (y + u))‖ ≤
      C ^ 2 * Real.exp (δ * u) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp,
    mul_comm, sq]
  have hexp : -(u * (s - t)) ≤ δ * u := by nlinarith
  gcongr
  exacts [hC _, hC _]

/-- The integral over `(0, ∞)` in the extended Airy kernel converges absolutely. This holds for all
times `s` and `t`, since `Ai` decays faster than every exponential. -/
theorem integrableOn_extendedAiryKernel_Ioi (s x t y : ℝ) :
    IntegrableOn (fun u ↦ Real.exp (-(u * (s - t))) *
      (Real.airyAi (x + u) * Real.airyAi (y + u))) (Ioi 0) := by
  obtain ⟨C, hC⟩ := Real.exists_forall_abs_airyAi_le
  set k := |s - t| + 1
  refine integrable_of_isBigO_exp_neg one_pos
    (continuous_integrand.comp (.prodMk_right ((s, x), (t, y)))).continuousOn
    (.of_bound (Real.airyAi 0 * Real.exp (-(k * x)) * C) ?_)
  filter_upwards [eventually_ge_atTop ((3 * k / 2) ^ 2 - x), eventually_ge_atTop 0] with u hu hu0
  have hv : (3 * k / 2) ^ 2 ≤ x + u := by linarith
  have hv0 : 0 ≤ x + u := (sq_nonneg _).trans hv
  -- `ζ(v) = (2/3) v √v` is at least `k v` once `√v ≥ 3k/2`.
  have hζ : k * (x + u) ≤ Real.airyZeta (x + u) := by
    rw [Real.airyZeta_def, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add' hv0 (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    nlinarith [mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hv) hv0]
  have hx : |Real.airyAi (x + u)| ≤ Real.airyAi 0 * Real.exp (-(k * (x + u))) := by
    rw [abs_of_pos (Real.airyAi_pos hv0)]
    refine (Real.airyAi_le_airyAi_zero_mul_exp_neg_airyZeta hv0).trans ?_
    have := (Real.airyAi_pos le_rfl).le
    gcongr
  have hexp : -(u * (s - t)) + -(k * (x + u)) ≤ -(k * x) + -1 * u := by
    nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le (s - t)) hu0]
  have hA := (Real.airyAi_pos le_rfl).le
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.abs_exp, Real.abs_exp]
  calc Real.exp (-(u * (s - t))) * (|Real.airyAi (x + u)| * |Real.airyAi (y + u)|)
      ≤ Real.exp (-(u * (s - t))) * (Real.airyAi 0 * Real.exp (-(k * (x + u))) * C) := by
        gcongr
        exact hC _
    _ = Real.airyAi 0 * C * Real.exp (-(u * (s - t)) + -(k * (x + u))) := by
        rw [Real.exp_add]
        ring
    _ ≤ Real.airyAi 0 * C * Real.exp (-(k * x) + -1 * u) := by
        have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
        gcongr
    _ = Real.airyAi 0 * Real.exp (-(k * x)) * C * Real.exp (-1 * u) := by
        rw [Real.exp_add]
        ring

/-- The integral defining the extended Airy kernel for `s < t` converges absolutely. -/
theorem integrableOn_extendedAiryKernel_Iio (h : s < t) (x y : ℝ) :
    IntegrableOn (fun u ↦ Real.exp (-(u * (s - t))) *
      (Real.airyAi (x + u) * Real.airyAi (y + u))) (Iio 0) := by
  obtain ⟨C, hC⟩ := Real.exists_forall_abs_airyAi_le
  exact (((integrableOn_exp_mul_Iic (sub_pos.2 h) 0).mono_set Iio_subset_Iic_self).const_mul
    (C ^ 2)).mono' (continuous_integrand.comp (.prodMk_right ((s, x), (t, y)))).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iio fun u hu ↦ norm_integrand_le_of_lt hC le_rfl hu)

/-- If `|Ai| ≤ C` on `ℝ`, then `|K(s, x; t, y)| ≤ C² / (t - s)` for `s < t`. Such a constant
exists by `Real.exists_forall_abs_airyAi_le`. -/
theorem abs_extendedAiryKernel_le_of_lt {C : ℝ} (hC : ∀ x, |Real.airyAi x| ≤ C) (h : s < t)
    (x y : ℝ) : |extendedAiryKernel s x t y| ≤ C ^ 2 / (t - s) := by
  have hle := norm_integral_le_of_norm_le
    (((integrableOn_exp_mul_Iic (sub_pos.2 h) 0).mono_set Iio_subset_Iic_self).const_mul (C ^ 2))
    (ae_restrict_of_forall_mem measurableSet_Iio fun u hu ↦
      norm_integrand_le_of_lt (x := x) (y := y) hC le_rfl hu)
  have hI : ∫ u in Iio (0 : ℝ), Real.exp ((t - s) * u) = 1 / (t - s) := by
    rw [← integral_Iic_eq_integral_Iio, integral_exp_mul_Iic (sub_pos.2 h), mul_zero,
      Real.exp_zero]
  rw [integral_const_mul, hI, mul_one_div] at hle
  rwa [extendedAiryKernel_of_lt h, abs_neg]

/-- At equal positions the integral of the integrand over an open set is positive as soon as
`Ai(x + ·)` is nonzero at one point of the set. -/
private theorem setIntegral_integrand_self_pos {U : Set ℝ} (hU : IsOpen U) {u₀ : ℝ} (hu₀ : u₀ ∈ U)
    (hne : Real.airyAi (x + u₀) ≠ 0)
    (hint : IntegrableOn (fun u ↦ Real.exp (-(u * (s - t))) *
      (Real.airyAi (x + u) * Real.airyAi (x + u))) U) :
    0 < ∫ u in U, Real.exp (-(u * (s - t))) * (Real.airyAi (x + u) * Real.airyAi (x + u)) := by
  have hcont : Continuous fun u ↦ Real.exp (-(u * (s - t))) *
      (Real.airyAi (x + u) * Real.airyAi (x + u)) :=
    continuous_integrand.comp (.prodMk_right ((s, x), (t, x)))
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun u ↦ mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)) hint]
  exact (hcont.isOpen_support.inter hU).measure_pos volume
    ⟨u₀, mul_ne_zero (Real.exp_pos _).ne' (mul_ne_zero hne hne), hu₀⟩

/-- For `s ≥ t` the extended Airy kernel is positive at equal positions. -/
theorem extendedAiryKernel_pos_of_le (h : t ≤ s) (x : ℝ) : 0 < extendedAiryKernel s x t x := by
  rw [extendedAiryKernel_of_le h]
  refine setIntegral_integrand_self_pos isOpen_Ioi (u₀ := |x| + 1) (mem_Ioi.2 (by positivity))
    (Real.airyAi_pos ?_).ne' (integrableOn_extendedAiryKernel_Ioi s x t x)
  linarith [neg_abs_le x]

/-- For `s < t` the extended Airy kernel is negative at equal positions. Together with
`TauCeti.extendedAiryKernel_pos_of_le` this shows that the kernel is not symmetric under exchange
of the space-time points `(s, x)` and `(t, x)` when `s ≠ t`. -/
theorem extendedAiryKernel_neg_of_lt (h : s < t) (x : ℝ) : extendedAiryKernel s x t x < 0 := by
  -- `Ai` does not vanish identically on `(-∞, x)`, by its Wronskian with `Bi`.
  obtain ⟨u₀, hu₀, hne⟩ : ∃ u₀ ∈ Iio (0 : ℝ), Real.airyAi (x + u₀) ≠ 0 := by
    by_contra! hzero
    have hev : Real.airyAi =ᶠ[𝓝 (x - 1)] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds (sub_one_lt x)] with v hv
      simpa using hzero (v - x) (sub_neg.2 hv)
    have hW := Real.wronskian_airyAi_airyBi (x - 1)
    rw [hev.deriv_eq, hev.eq_of_nhds, deriv_const, zero_mul, zero_mul, sub_zero] at hW
    exact (inv_pos.2 Real.pi_pos).ne hW
  rw [extendedAiryKernel_of_lt h]
  exact neg_neg_of_pos (setIntegral_integrand_self_pos isOpen_Iio hu₀ hne
    (integrableOn_extendedAiryKernel_Iio h x x))

/-- The extended Airy kernel is jointly continuous on `{s ≥ t}`. -/
theorem continuousOn_extendedAiryKernel_of_le :
    ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ extendedAiryKernel p.1.1 p.1.2 p.2.1 p.2.2)
      {p | p.2.1 ≤ p.1.1} := by
  refine ContinuousOn.congr (f := fun p ↦ ∫ u in Ioi (0 : ℝ),
    Real.exp (-(u * (p.1.1 - p.2.1))) * (Real.airyAi (p.1.2 + u) * Real.airyAi (p.2.2 + u)))
    (fun p₀ _ ↦ ?_) fun p hp ↦ extendedAiryKernel_of_le hp _ _
  set m := min p₀.1.2 p₀.2.2 - 1
  obtain ⟨D, hD⟩ := exists_abs_integrand_le_of_le m
  have hx : ∀ᶠ p : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 p₀, m ≤ p.1.2 :=
    (by fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.2).continuousAt.eventually
      (eventually_ge_nhds (by linarith [min_le_left p₀.1.2 p₀.2.2]))
  have hy : ∀ᶠ p : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 p₀, m ≤ p.2.2 :=
    (by fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.2).continuousAt.eventually
      (eventually_ge_nhds (by linarith [min_le_right p₀.1.2 p₀.2.2]))
  refine continuousWithinAt_of_dominated (bound := fun u ↦ D * Real.exp (-2 * u))
    (.of_forall fun p ↦ (continuous_integrand.comp (.prodMk_right p)).aestronglyMeasurable) ?_
    ((integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul D)
    (ae_of_all _ fun u ↦ (continuous_integrand.comp (.prodMk_left u)).continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hx,
    mem_nhdsWithin_of_mem_nhds hy] with p hp hpx hpy
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ hD _ _ _ _ u hp hpx hpy hu

/-- The extended Airy kernel is jointly continuous on `{s < t}`. -/
theorem continuousOn_extendedAiryKernel_of_lt :
    ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ extendedAiryKernel p.1.1 p.1.2 p.2.1 p.2.2)
      {p | p.1.1 < p.2.1} := by
  obtain ⟨C, hC⟩ := Real.exists_forall_abs_airyAi_le
  refine ContinuousOn.congr (f := fun p ↦ -∫ u in Iio (0 : ℝ),
    Real.exp (-(u * (p.1.1 - p.2.1))) * (Real.airyAi (p.1.2 + u) * Real.airyAi (p.2.2 + u)))
    (fun p₀ hp₀ ↦ (ContinuousAt.neg ?_).continuousWithinAt)
    fun p hp ↦ extendedAiryKernel_of_lt hp _ _
  -- Near `p₀` the time difference is at least half of its value at `p₀`.
  have hδ : 0 < (p₀.2.1 - p₀.1.1) / 2 := half_pos (sub_pos.2 hp₀)
  have hnear : ∀ᶠ p : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 p₀,
      (p₀.2.1 - p₀.1.1) / 2 ≤ p.2.1 - p.1.1 :=
    (by fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.1 - p.1.1).continuousAt.eventually
      (eventually_ge_nhds (half_lt_self (sub_pos.2 hp₀)))
  exact continuousAt_of_dominated
    (.of_forall fun p ↦ (continuous_integrand.comp (.prodMk_right p)).aestronglyMeasurable)
    (hnear.mono fun p hp ↦ ae_restrict_of_forall_mem measurableSet_Iio fun u hu ↦
      norm_integrand_le_of_lt hC hp hu)
    (((integrableOn_exp_mul_Iic hδ 0).mono_set Iio_subset_Iic_self).const_mul (C ^ 2))
    (ae_of_all _ fun u ↦ (continuous_integrand.comp (.prodMk_left u)).continuousAt)

/-- The extended Airy kernel is jointly measurable. -/
theorem measurable_extendedAiryKernel :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ extendedAiryKernel p.1.1 p.1.2 p.2.1 p.2.2 := by
  classical
  have hs : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.2.1 ≤ p.1.1} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hc : {p : (ℝ × ℝ) × (ℝ × ℝ) | p.2.1 ≤ p.1.1}ᶜ = {p | p.1.1 < p.2.1} := by
    ext p
    simp
  rw [← piecewise_same {p : (ℝ × ℝ) × (ℝ × ℝ) | p.2.1 ≤ p.1.1}
    fun p ↦ extendedAiryKernel p.1.1 p.1.2 p.2.1 p.2.2]
  exact continuousOn_extendedAiryKernel_of_le.measurable_piecewise
    (hc ▸ continuousOn_extendedAiryKernel_of_lt) hs

end TauCeti
