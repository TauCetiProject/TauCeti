/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Improper.Abscissa
import TauCeti.Analysis.Calculus.HalfLinePrimitive
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.LaplaceTransform.Improper.Holomorphy
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Exp.Unimodality
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# The Post–Widder inversion formula for improper Laplace transforms

Let `f : ℝ → E` take values in a complex Banach space and let its improper Laplace integral converge
at some point, so that the transform `F(x) = ∫₀^∞ e^{-xu} f(u) du` is defined and smooth on a real
half-line. The Post–Widder formula recovers `f` from the derivatives of `F` at real points:

`f(t) = lim_{k → ∞} (-1)ᵏ/k! (k/t)^{k+1} F⁽ᵏ⁾(k/t)`

at every Lebesgue point `t > 0` of `f`, hence at every point of continuity and at almost every
`t > 0`. Only the values of the transform far out on the real axis are used, and no absolute
convergence is assumed. The error bound for Lipschitz functions with an absolutely convergent
transform is `TauCeti.norm_smul_iteratedDeriv_sub_le_of_hasLaplace`.

The approximant of degree `k` is the improper integral of `f` against the density of the Gamma law
of shape `k + 1` and rate `k/t`, which concentrates at `t`. Since `f` need not be absolutely
integrable against this density, one integrates by parts: the approximant is an absolutely
convergent integral of the primitive `Φ(u) = ∫₀^u f` against the derivative of the density, and it
tends to `y` as soon as `Φ` has derivative `y` at `t`. This is the form
`TauCeti.ImproperLaplaceConvergent.tendsto_postWidder_of_hasDerivAt`, from which the others follow.

## Main results

* `TauCeti.ImproperLaplaceConvergent.tendsto_postWidder_of_hasDerivAt`: the approximants at `t`
  tend to the derivative at `t` of the primitive of `f`, when it exists.
* `TauCeti.ImproperLaplaceConvergent.tendsto_postWidder`: the formula at Lebesgue points.
* `TauCeti.ImproperLaplaceConvergent.tendsto_postWidder_of_continuousAt`: the formula at points of
  continuity.
* `TauCeti.ImproperLaplaceConvergent.ae_tendsto_postWidder`: the formula almost everywhere.
* `TauCeti.ImproperLaplaceConvergent.ae_eq_of_eventually_improperLaplace_eq`: two functions whose
  improper Laplace integrals converge at some point and whose transforms agree at all sufficiently
  large real points are equal almost everywhere on `(0, ∞)`.

## References

* W. Arendt, C. J. K. Batty, M. Hieber, F. Neubrander, *Vector-valued Laplace Transforms and Cauchy
  Problems*, 2nd ed., Birkhäuser (2011), Theorem 1.7.7, p. 42.
* D. V. Widder, *The Laplace Transform*, Princeton University Press (1941), Chapter VII.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Nat Topology

namespace TauCeti

/-! ### The differentiated Gamma kernel -/

section Kernel

variable {t : ℝ} {n : ℕ}

/-- Minus the derivative of the density of the Gamma law of shape `n + 2` and rate `(n + 1) / t`,
whose mode is `t`. For `u > 0` it has the sign of `u - t`; it has integral `0`, and
`u ↦ pwKernel t n u * (u - t)` has integral `1`. -/
private noncomputable def pwKernel (t : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ((n + 1) / t) ^ (n + 3) / (n + 1)! * (u ^ n * (u - t) * Real.exp (-((n + 1) / t * u)))

private theorem deriv_gammaDensity (ht : 0 < t) (u : ℝ) :
    deriv (fun u ↦ ((n + 1) / t) ^ (n + 2) / (n + 1)! *
      (u ^ (n + 1) * Real.exp (-((n + 1) / t * u)))) u = -pwKernel t n u := by
  have h := (((hasDerivAt_pow (n + 1) u).mul
    (((hasDerivAt_id u).const_mul ((n + 1) / t)).neg.exp)).const_mul
      (((n + 1) / t) ^ (n + 2) / (n + 1)!)).deriv
  have hxt : (n + 1) / t * t = n + 1 := by field_simp
  refine h.trans ?_
  simp only [pwKernel, id, Pi.neg_apply, Nat.add_sub_cancel]
  push_cast
  generalize (n + 1) / t = x at hxt ⊢
  rw [← hxt]
  ring

private theorem integrableOn_pow_mul_pwKernel (ht : 0 < t) (j : ℕ) :
    IntegrableOn (fun u ↦ u ^ j * pwKernel t n u) (Ioi 0) := by
  have hx : 0 < (n + 1) / t := by positivity
  refine IntegrableOn.congr_fun
    (((integrableOn_pow_mul_exp_neg_mul_Ioi (j + n + 1) hx).sub
      ((integrableOn_pow_mul_exp_neg_mul_Ioi (j + n) hx).const_mul t)).const_mul
        (((n + 1) / t) ^ (n + 3) / (n + 1)!)) (fun u _ ↦ ?_) measurableSet_Ioi
  simp only [pwKernel, Pi.sub_apply]
  ring

private theorem integral_pow_mul_pwKernel (ht : 0 < t) (j : ℕ) :
    ∫ u in Ioi 0, u ^ j * pwKernel t n u =
      ((n + 1) / t) ^ (n + 3) / (n + 1)! *
        ((j + n + 1)! / ((n + 1) / t) ^ (j + n + 2) - t * ((j + n)! / ((n + 1) / t) ^ (j + n + 1)))
    := by
  have hx : 0 < (n + 1) / t := by positivity
  rw [← integral_pow_mul_exp_neg_mul_Ioi (j + n + 1) hx, ← integral_pow_mul_exp_neg_mul_Ioi _ hx,
    ← integral_const_mul, ← integral_sub (integrableOn_pow_mul_exp_neg_mul_Ioi _ hx)
      ((integrableOn_pow_mul_exp_neg_mul_Ioi _ hx).const_mul t), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp only [pwKernel]
  ring

private theorem integrableOn_pwKernel (ht : 0 < t) : IntegrableOn (pwKernel t n) (Ioi 0) := by
  simpa using integrableOn_pow_mul_pwKernel (n := n) ht 0

private theorem integrableOn_pwKernel_mul_sub (ht : 0 < t) :
    IntegrableOn (fun u ↦ pwKernel t n u * (u - t)) (Ioi 0) := by
  refine ((integrableOn_pow_mul_pwKernel (n := n) ht 1).sub
    ((integrableOn_pwKernel (n := n) ht).const_mul t)).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.sub_apply]
  ring

private theorem integral_pwKernel (ht : 0 < t) : ∫ u in Ioi 0, pwKernel t n u = 0 := by
  have h := integral_pow_mul_pwKernel (n := n) ht 0
  simp only [pow_zero, one_mul, zero_add] at h
  have hx : 0 < (n + 1) / t := by positivity
  have hxt : t = (n + 1) / ((n + 1) / t) := by field_simp
  rw [h, Nat.factorial_succ]
  generalize (n + 1) / t = x at hx hxt ⊢
  subst hxt
  push_cast
  field_simp
  ring

private theorem integral_pwKernel_mul_sub (ht : 0 < t) :
    ∫ u in Ioi 0, pwKernel t n u * (u - t) = 1 := by
  have h : ∫ u in Ioi 0, pwKernel t n u * (u - t) =
      (∫ u in Ioi 0, u ^ 1 * pwKernel t n u) - t * ∫ u in Ioi 0, pwKernel t n u := by
    rw [← integral_const_mul, ← integral_sub (integrableOn_pow_mul_pwKernel ht 1)
      ((integrableOn_pwKernel ht).const_mul t)]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
  rw [h, integral_pwKernel ht, integral_pow_mul_pwKernel ht, Nat.add_comm 1 n,
    Nat.factorial_succ (n + 1), Nat.factorial_succ n]
  have hx : 0 < (n + 1) / t := by positivity
  have hxt : t = (n + 1) / ((n + 1) / t) := by field_simp
  generalize (n + 1) / t = x at hx hxt ⊢
  subst hxt
  push_cast
  field_simp
  ring

private theorem pwKernel_mul_sub_nonneg (ht : 0 < t) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ pwKernel t n u * (u - t) := by
  have : pwKernel t n u * (u - t) = ((n + 1) / t) ^ (n + 3) / (n + 1)! *
      (u ^ n * (u - t) ^ 2 * Real.exp (-((n + 1) / t * u))) := by
    simp only [pwKernel]; ring
  rw [this]
  positivity

/-- Pointwise bound for the kernel through the profile `v e^{1 - v}` at `v = u / t`. -/
private theorem abs_pwKernel_le (ht : 0 < t) {u : ℝ} (hu : 0 < u) :
    |pwKernel t n u| ≤
      ((n + 1) / t) ^ 2 * (|u - t| / u) * (u / t * Real.exp (1 - u / t)) ^ (n + 1) := by
  have hx : 0 < (n + 1) / t := by positivity
  have hprof := pow_mul_exp_neg_mul_div_factorial_le_profile hx hu.le (n + 1)
  have hv : (n + 1) / t * u / ((n + 1 : ℕ) : ℝ) = u / t := by push_cast; field_simp
  rw [hv] at hprof
  have habs : |pwKernel t n u| = ((n + 1) / t) ^ (n + 3) * (|u - t| / u) *
      (u ^ (n + 1) * Real.exp (-((n + 1) / t * u)) / (n + 1)!) := by
    rw [pwKernel, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (pow_nonneg hu.le n), Real.abs_exp, pow_succ u n]
    field_simp
  calc |pwKernel t n u| ≤ ((n + 1) / t) ^ (n + 3) * (|u - t| / u) *
        ((((n + 1) / t) ^ (n + 1))⁻¹ * (u / t * Real.exp (1 - u / t)) ^ (n + 1)) := by
        rw [habs]; gcongr
    _ = _ := by
        have := (pow_pos hx (n + 1)).ne'
        rw [show n + 3 = 2 + (n + 1) by ring, pow_add]
        field_simp

/-- Away from `v = 1` the profile `v e^{1 - v}` is bounded by some `q < 1`. -/
private theorem exists_profile_le {δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hδt : δ < t) :
    ∃ q, 0 < q ∧ q < 1 ∧ ∀ u, δ ≤ |u - t| → u / t * Real.exp (1 - u / t) ≤ q := by
  have h₁ : (t - δ) / t < 1 := (div_lt_one ht).2 (by linarith)
  have h₂ : 1 < (t + δ) / t := (one_lt_div ht).2 (by linarith)
  have h₀ : 0 < (t - δ) / t := div_pos (by linarith) ht
  refine ⟨max ((t - δ) / t * Real.exp (1 - (t - δ) / t))
    ((t + δ) / t * Real.exp (1 - (t + δ) / t)), lt_max_of_lt_left (mul_pos h₀ (Real.exp_pos _)),
    max_lt (mul_exp_one_sub_lt_one h₁.ne) (mul_exp_one_sub_lt_one h₂.ne'), fun u hu ↦
      mul_exp_one_sub_le_max h₁.le h₂.le ?_⟩
  rcases le_abs.1 hu with h | h
  · right; gcongr; linarith
  · left; gcongr; linarith

/-- Where the profile is at most `q`, the kernel of degree `n ≥ m` is `O(n² qⁿ)` times a fixed
function of `u`, even after multiplication by an exponential. -/
private theorem abs_pwKernel_mul_exp_le (ht : 0 < t) {m : ℕ} (hmn : m ≤ n) {q u : ℝ} (hu : 0 < u)
    (hq : u / t * Real.exp (1 - u / t) ≤ q) (ω : ℝ) :
    |pwKernel t n u| * Real.exp (ω * u) ≤ ((n + 1) / t) ^ 2 * q ^ (n - m) *
      ((Real.exp 1 / t) ^ (m + 1) *
        (u ^ m * |u - t| * Real.exp (-(((m + 1) / t - ω) * u)))) := by
  set p := u / t * Real.exp (1 - u / t) with hp
  have _ : 0 ≤ p := by positivity
  have hpm : p ^ (m + 1) = (Real.exp 1 / t) ^ (m + 1) * u ^ (m + 1) *
      Real.exp (-((m + 1) / t * u)) := by
    have hexp : Real.exp (-((m + 1) / t * u)) = Real.exp (-(u / t)) ^ (m + 1) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [hp, hexp, sub_eq_add_neg, Real.exp_add, ← mul_pow, ← mul_pow]
    ring
  calc |pwKernel t n u| * Real.exp (ω * u)
      ≤ ((n + 1) / t) ^ 2 * (|u - t| / u) * (q ^ (n - m) * p ^ (m + 1)) * Real.exp (ω * u) := by
        gcongr
        refine (abs_pwKernel_le ht hu).trans ?_
        rw [show n + 1 = n - m + (m + 1) by omega, pow_add]
        gcongr
    _ = _ := by
        have hexp : Real.exp (-(((m + 1) / t - ω) * u)) =
            Real.exp (-((m + 1) / t * u)) * Real.exp (ω * u) := by
          rw [← Real.exp_add]; ring_nf
        rw [hpm, hexp, pow_succ u m]
        field_simp

/-- Away from `t`, the kernel times an exponential is dominated by `c n * G u` with `G` integrable
and `c n → 0`. -/
private theorem exists_abs_pwKernel_mul_exp_le (ht : 0 < t) (ω : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδt : δ < t) :
    ∃ (G : ℝ → ℝ) (c : ℕ → ℝ), IntegrableOn G (Ioi 0) ∧ Tendsto c atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ u, 0 < u → 0 ≤ c n * G u ∧
        (δ ≤ |u - t| → |pwKernel t n u| * Real.exp (ω * u) ≤ c n * G u) := by
  -- Fix a degree `m` whose rate `(m + 1) / t` exceeds the exponential type `ω`.
  obtain ⟨m, hm⟩ := exists_nat_gt (ω * t)
  have hmω : 0 < (m + 1) / t - ω := by rw [sub_pos, lt_div_iff₀ ht]; linarith
  obtain ⟨q, hq0, hq1, hq⟩ := exists_profile_le ht hδ hδt
  refine ⟨fun u ↦ (Real.exp 1 / t) ^ (m + 1) *
      (u ^ m * |u - t| * Real.exp (-(((m + 1) / t - ω) * u))),
    fun n ↦ ((n + 1) / t) ^ 2 * q ^ (n - m), ?_, ?_, ?_⟩
  · have h := ((integrableOn_pow_mul_exp_neg_mul_Ioi (m + 1) hmω).sub
      ((integrableOn_pow_mul_exp_neg_mul_Ioi m hmω).const_mul t)).norm
    refine IntegrableOn.congr_fun (h.const_mul ((Real.exp 1 / t) ^ (m + 1)))
      (fun u hu ↦ ?_) measurableSet_Ioi
    have hfac : u ^ (m + 1) * Real.exp (-(((m + 1) / t - ω) * u)) -
        t * (u ^ m * Real.exp (-(((m + 1) / t - ω) * u))) =
        u ^ m * (u - t) * Real.exp (-(((m + 1) / t - ω) * u)) := by ring
    simp only [Pi.sub_apply]
    rw [hfac, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.abs_exp, abs_of_nonneg (pow_nonneg (mem_Ioi.1 hu).le m)]
  · have hbase : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * q ^ (n + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_add_atTop_iff_nat 1).2
        (tendsto_pow_const_mul_const_pow_of_lt_one 2 hq0.le hq1)
    have h := hbase.const_mul (t ^ 2 * q ^ (m + 1))⁻¹
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    have hqn : q ^ (n + 1) = q ^ (n - m) * q ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    simp only [hqn]
    field_simp
  · filter_upwards [eventually_ge_atTop m] with n hn u hu
    exact ⟨by positivity, fun h ↦ abs_pwKernel_mul_exp_le ht hn hu (hq u h) ω⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function of exponential type that is `o(u - t)` at `t` has kernel integrals tending to `0`,
and these integrals eventually converge absolutely. -/
private theorem tendsto_integral_pwKernel_smul_zero {R : ℝ → E} {D ω : ℝ} (ht : 0 < t)
    (hmeas : AEStronglyMeasurable R (volume.restrict (Ioi 0)))
    (hD : ∀ u, 0 < u → ‖R u‖ ≤ D * Real.exp (ω * u)) (hR : R =o[𝓝 t] fun u ↦ u - t) :
    (∀ᶠ n in atTop, IntegrableOn (fun u ↦ pwKernel t n u • R u) (Ioi 0)) ∧
      Tendsto (fun n : ℕ ↦ ∫ u in Ioi 0, pwKernel t n u • R u) atTop (𝓝 0) := by
  have hD0 : 0 ≤ D := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hD t ht)) (Real.exp_pos _)
  -- Near `t` use `R = o(u - t)`; away from `t` use the geometric decay of the kernel.
  have key (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      IntegrableOn (fun u ↦ pwKernel t n u • R u) (Ioi 0) ∧
        ‖∫ u in Ioi 0, pwKernel t n u • R u‖ < ε := by
    obtain ⟨δ₀, hδ₀, hnear⟩ := Metric.eventually_nhds_iff.1 (hR.def (half_pos hε))
    have hδt : min δ₀ (t / 2) < t := (min_le_right _ _).trans_lt (half_lt_self ht)
    obtain ⟨G, c, hG, hc, hfar⟩ :=
      exists_abs_pwKernel_mul_exp_le ht ω (lt_min hδ₀ (half_pos ht)) hδt
    have hc' := hc.mul_const (D * ∫ u in Ioi 0, G u)
    rw [zero_mul] at hc'
    filter_upwards [hfar, hc'.eventually_lt_const (half_pos hε)] with n hfar hn
    have hpt : ∀ u ∈ Ioi (0 : ℝ), ‖pwKernel t n u • R u‖ ≤
        ε / 2 * (pwKernel t n u * (u - t)) + D * c n * G u := by
      intro u hu
      have hnn := pwKernel_mul_sub_nonneg (n := n) ht (mem_Ioi.1 hu).le
      obtain ⟨hG0, hfar⟩ := hfar u hu
      rw [norm_smul, Real.norm_eq_abs, mul_assoc D]
      rcases lt_or_ge |u - t| (min δ₀ (t / 2)) with h | h
      · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hD0 hG0)
        have := hnear (y := u) (by rw [Real.dist_eq]; exact h.trans_le (min_le_left _ _))
        calc |pwKernel t n u| * ‖R u‖ ≤ |pwKernel t n u| * (ε / 2 * ‖u - t‖) := by gcongr
          _ = ε / 2 * |pwKernel t n u * (u - t)| := by rw [abs_mul, Real.norm_eq_abs]; ring
          _ = _ := by rw [abs_of_nonneg hnn]
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        calc |pwKernel t n u| * ‖R u‖ ≤ |pwKernel t n u| * (D * Real.exp (ω * u)) := by
              gcongr; exact hD u hu
          _ = D * (|pwKernel t n u| * Real.exp (ω * u)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hfar h) hD0
    have hK := (integrableOn_pwKernel_mul_sub (n := n) ht).const_mul (ε / 2)
    have hbound := hK.add (hG.const_mul (D * c n))
    have hae := ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioi hpt
    refine ⟨hbound.mono' ((integrableOn_pwKernel ht).aestronglyMeasurable.smul hmeas) hae,
      (norm_integral_le_of_norm_le hbound hae).trans_lt ?_⟩
    rw [integral_add' hK (hG.const_mul _), integral_const_mul, integral_const_mul,
      integral_pwKernel_mul_sub ht]
    linarith
  refine ⟨(key 1 one_pos).mono fun _ h ↦ h.1, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  simpa only [dist_zero_right] using (key ε hε).mono fun _ h ↦ h.2

/-- If `Φ` has exponential type on `(0, ∞)` and derivative `y` at `t`, its kernel integrals tend
to `y`, and these integrals eventually converge absolutely. -/
private theorem tendsto_integral_pwKernel_smul [CompleteSpace E] {Φ : ℝ → E} {y : E} {C ω : ℝ}
    (ht : 0 < t) (hω : 0 < ω) (hmeas : AEStronglyMeasurable Φ (volume.restrict (Ioi 0)))
    (hC : ∀ u, 0 < u → ‖Φ u‖ ≤ C * Real.exp (ω * u)) (hΦ : HasDerivAt Φ y t) :
    (∀ᶠ n in atTop, IntegrableOn (fun u ↦ pwKernel t n u • Φ u) (Ioi 0)) ∧
      Tendsto (fun n : ℕ ↦ ∫ u in Ioi 0, pwKernel t n u • Φ u) atTop (𝓝 y) := by
  -- The remainder of the first-order expansion of `Φ` at `t` has exponential type `ω` as well.
  have hD (u : ℝ) (hu : 0 < u) : ‖Φ u - Φ t - (u - t) • y‖ ≤
      (C + ‖Φ t‖ + (ω⁻¹ + t) * ‖y‖) * Real.exp (ω * u) := by
    have h1 : 1 ≤ Real.exp (ω * u) := Real.one_le_exp (by positivity)
    have hu' : u ≤ ω⁻¹ * Real.exp (ω * u) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hω]
      linarith [Real.add_one_le_exp (ω * u)]
    have ht' : t ≤ t * Real.exp (ω * u) := le_mul_of_one_le_right ht.le h1
    have hut : ‖u - t‖ ≤ (ω⁻¹ + t) * Real.exp (ω * u) := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    calc ‖Φ u - Φ t - (u - t) • y‖ ≤ ‖Φ u‖ + ‖Φ t‖ + ‖u - t‖ * ‖y‖ := by
          rw [← norm_smul]
          exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ C * Real.exp (ω * u) + ‖Φ t‖ * Real.exp (ω * u) +
            (ω⁻¹ + t) * Real.exp (ω * u) * ‖y‖ := by
          gcongr
          exacts [hC u hu, le_mul_of_one_le_right (norm_nonneg _) h1]
      _ = _ := by ring
  obtain ⟨hint, hlim⟩ := tendsto_integral_pwKernel_smul_zero
    (R := fun u ↦ Φ u - Φ t - (u - t) • y) ht
    ((hmeas.sub aestronglyMeasurable_const).sub
      (by fun_prop : Continuous fun u : ℝ ↦ (u - t) • y).aestronglyMeasurable) hD
    (hasDerivAt_iff_isLittleO.1 hΦ)
  have h₀ (n : ℕ) := (integrableOn_pwKernel (n := n) ht).smul_const (Φ t)
  have h₁ (n : ℕ) := (integrableOn_pwKernel_mul_sub (n := n) ht).smul_const y
  have h₂ (n : ℕ) : IntegrableOn
      (fun u ↦ pwKernel t n u • Φ t + (pwKernel t n u * (u - t)) • y) (Ioi 0) := (h₀ n).add (h₁ n)
  have hsum (n : ℕ) (u : ℝ) : pwKernel t n u • Φ t + (pwKernel t n u * (u - t)) • y +
      pwKernel t n u • (Φ u - Φ t - (u - t) • y) = pwKernel t n u • Φ u := by module
  refine ⟨hint.mono fun n hint ↦ ((h₂ n).add hint).congr (ae_of_all _ (hsum n)), ?_⟩
  rw [← add_zero y]
  refine (hlim.const_add y).congr' (hint.mono fun n hint ↦ ?_)
  simp_rw [← hsum n]
  rw [integral_add (h₂ n) hint, integral_add (h₀ n) (h₁ n), integral_smul_const,
    integral_smul_const, integral_pwKernel ht, integral_pwKernel_mul_sub ht, zero_smul, one_smul,
    zero_add]

end Kernel

/-! ### The Post–Widder inversion formula -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E}
  {s₀ : ℂ}

/-- Integration by parts in the Post–Widder approximant of degree `n + 1`: it is the kernel integral
of the primitive of `f`. -/
private theorem smul_iteratedDeriv_eq_integral_pwKernel_smul {t C ω : ℝ} {n : ℕ} (ht : 0 < t)
    (hs : laplaceAbscissaOfConv f < (((n + 1) / t : ℝ) : EReal)) (hω : ω < (n + 1) / t)
    (hC : ∀ u, 0 ≤ u → ‖∫ v in (0 : ℝ)..u, f v‖ ≤ C * Real.exp (ω * u))
    (hint : IntegrableOn (fun u ↦ pwKernel t n u • ∫ v in (0 : ℝ)..u, f v) (Ioi 0)) :
    ((-1) ^ (n + 1) / ((n + 1)! : ℝ) * ((n + 1 : ℕ) / t) ^ (n + 1 + 1)) •
        iteratedDeriv (n + 1) (fun x : ℝ ↦ improperLaplace f (x : ℂ)) ((n + 1 : ℕ) / t) =
      ∫ u in Ioi 0, pwKernel t n u • ∫ v in (0 : ℝ)..u, f v := by
  push_cast
  set x : ℝ := (n + 1) / t
  set a : ℝ := x ^ (n + 2) / (n + 1)! with ha
  set ρ : ℝ → ℝ := fun u ↦ a * (u ^ (n + 1) * Real.exp (-(x * u))) with hρ
  have hρ' (u : ℝ) : deriv ρ u = -pwKernel t n u := deriv_gammaDensity ht u
  have hD := hasImproperLaplace_neg_pow_smul_iteratedDeriv (s := (x : ℂ)) (by simpa using hs)
    (n + 1)
  obtain ⟨_, hF⟩ := improperLaplaceConvergent_iff.mp
    (improperLaplaceConvergent_of_laplaceAbscissaOfConv_lt (s := (x : ℂ)) (by simpa using hs))
  rw [(differentiableOn_improperLaplace f).iteratedDeriv_comp_ofReal
    (isOpen_setOf_laplaceAbscissaOfConv_lt f) (n + 1) (by simpa using hs)]
  -- The boundary term of the integration by parts vanishes at infinity.
  have hbdry : Tendsto (fun T ↦ ρ T • ∫ v in (0 : ℝ)..T, f v) atTop (𝓝 0) := by
    have hO : (fun T ↦ ∫ v in (0 : ℝ)..T, f v) =O[atTop] fun T ↦ Real.exp (ω * T) :=
      .of_bound C ((eventually_ge_atTop 0).mono fun T hT ↦ by simpa using hC T hT)
    simpa only [hρ, smul_smul, smul_zero] using
      (Real.tendsto_pow_mul_exp_neg_mul_smul_atTop hω hO (n + 1)).const_smul a
  have hlim := hbdry.add (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)
  rw [zero_add] at hlim
  refine tendsto_nhds_unique ((hD.tendsto.const_smul _).congr' ?_) hlim
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hparts := intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le hT
    (by fun_prop : ContDiff ℝ 1 ρ)
    (hF.locallyIntegrableOn.integrableOn_uIcc_of_Ici hT).intervalIntegrable
  simp only [hρ', neg_smul, intervalIntegral.integral_neg] at hparts
  have hparts' : ρ T • (∫ v in (0 : ℝ)..T, f v) +
      ∫ u in (0 : ℝ)..T, pwKernel t n u • ∫ v in (0 : ℝ)..u, f v =
        ∫ u in (0 : ℝ)..T, ρ u • f u := by
    rw [← sub_neg_eq_add, hparts, sub_sub_cancel]
  rw [id, hparts', ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hsign : ((-1 : ℂ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
  simp only [← Complex.coe_smul, smul_smul, hρ, ha]
  congr 1
  push_cast
  rw [neg_pow (u : ℂ), neg_mul (x : ℂ)]
  linear_combination ((x : ℂ) ^ (n + 2) / ((n + 1)! : ℂ) * (u : ℂ) ^ (n + 1) *
    Complex.exp (-((x : ℂ) * u))) * hsign

/-- **The Post–Widder inversion formula, at points of differentiability of the primitive.** If the
improper Laplace integral of `f` converges at some `s₀` and the primitive `x ↦ ∫₀^x f(u) du` has
derivative `y` at `t > 0`, then `(-1)ᵏ/k! (k/t)^{k+1} F⁽ᵏ⁾(k/t) → y` as `k → ∞`, where `F` is the
restriction of the improper Laplace transform of `f` to real arguments. -/
theorem ImproperLaplaceConvergent.tendsto_postWidder_of_hasDerivAt
    (hf : ImproperLaplaceConvergent f s₀) {t : ℝ} (ht : 0 < t) {y : E}
    (hy : HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..x, f u) y t) :
    Tendsto (fun k : ℕ ↦ ((-1) ^ k / (k ! : ℝ) * (k / t) ^ (k + 1)) •
        iteratedDeriv k (fun x : ℝ ↦ improperLaplace f (x : ℂ)) (k / t)) atTop (𝓝 y) := by
  -- Move to a real point `ω > 0` of convergence to the right of the abscissa of convergence.
  set ω : ℝ := max s₀.re 0 + 1
  have hs₀ω : s₀.re < ω := by linarith [le_max_left s₀.re 0]
  have hω : 0 < ω := by positivity
  obtain ⟨F, hF⟩ := improperLaplaceConvergent_iff.mp (hf.of_re_lt (s := (ω : ℂ)) (by simpa))
  obtain ⟨C, hC⟩ := hF.exists_norm_intervalIntegral_le_mul_exp (by simpa)
  rw [Complex.ofReal_re] at hC
  have hmeas : AEStronglyMeasurable (fun x ↦ ∫ u in (0 : ℝ)..x, f u) (volume.restrict (Ioi 0)) :=
    ((hF.locallyIntegrableOn.continuousOn_primitive_of_ordConnected ordConnected_Ici 0).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  obtain ⟨hint, hlim⟩ :=
    tendsto_integral_pwKernel_smul ht hω hmeas (fun u hu ↦ hC u (le_of_lt hu)) hy
  have hrate : ∀ᶠ n : ℕ in atTop, ω < (n + 1) / t := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (ω * t)] with n hn
    rw [lt_div_iff₀ ht]
    linarith
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hlim.congr' ?_
  filter_upwards [hint, hrate] with n hint hn
  exact (smul_iteratedDeriv_eq_integral_pwKernel_smul ht
    (hf.laplaceAbscissaOfConv_le.trans_lt (EReal.coe_lt_coe_iff.2 (hs₀ω.trans hn))) hn hC hint).symm

/-- **The Post–Widder inversion formula, at Lebesgue points.** If the improper Laplace integral of
`f` converges at some `s₀`, then at every Lebesgue point `t > 0` of `f`,
`f(t) = lim_k (-1)ᵏ/k! (k/t)^{k+1} F⁽ᵏ⁾(k/t)`, where `F` is the restriction of the improper Laplace
transform of `f` to real arguments. -/
theorem ImproperLaplaceConvergent.tendsto_postWidder (hf : ImproperLaplaceConvergent f s₀) {t : ℝ}
    (ht : 0 < t)
    (hleb : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ u in t..t + h, ‖f u - f t‖) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ((-1) ^ k / (k ! : ℝ) * (k / t) ^ (k + 1)) •
        iteratedDeriv k (fun x : ℝ ↦ improperLaplace f (x : ℂ)) (k / t)) atTop (𝓝 (f t)) := by
  obtain ⟨F, hF⟩ := improperLaplaceConvergent_iff.mp hf
  refine hf.tendsto_postWidder_of_hasDerivAt ht
    (hasDerivAt_integral_of_tendsto_inv_mul_integral_norm_sub ?_ hleb)
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact (hF.locallyIntegrableOn.integrableOn_uIcc_of_Ici (le_of_lt hu)).intervalIntegrable

/-- **The Post–Widder inversion formula, at points of continuity.** If the improper Laplace integral
of `f` converges at some `s₀`, then `f(t) = lim_k (-1)ᵏ/k! (k/t)^{k+1} F⁽ᵏ⁾(k/t)` at every `t > 0`
at which `f` is continuous, where `F` is the restriction of the improper Laplace transform of `f`
to real arguments. -/
theorem ImproperLaplaceConvergent.tendsto_postWidder_of_continuousAt
    (hf : ImproperLaplaceConvergent f s₀) {t : ℝ} (ht : 0 < t) (hft : ContinuousAt f t) :
    Tendsto (fun k : ℕ ↦ ((-1) ^ k / (k ! : ℝ) * (k / t) ^ (k + 1)) •
        iteratedDeriv k (fun x : ℝ ↦ improperLaplace f (x : ℂ)) (k / t)) atTop (𝓝 (f t)) := by
  obtain ⟨F, hF⟩ := improperLaplaceConvergent_iff.mp hf
  refine hf.tendsto_postWidder_of_hasDerivAt ht
    ((hasDerivAt_halfLinePrimitive hF.locallyIntegrableOn hft.continuousWithinAt
      ht.le).congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact (halfLinePrimitive_eq_integral_of_nonneg (le_of_lt hu)).symm

/-- **The Post–Widder inversion formula, almost everywhere.** If the improper Laplace integral of
`f` converges at some `s₀`, then `f(t) = lim_k (-1)ᵏ/k! (k/t)^{k+1} F⁽ᵏ⁾(k/t)` for almost every
`t > 0`, where `F` is the restriction of the improper Laplace transform of `f` to real
arguments. -/
theorem ImproperLaplaceConvergent.ae_tendsto_postWidder (hf : ImproperLaplaceConvergent f s₀) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun k : ℕ ↦ ((-1) ^ k / (k ! : ℝ) * (k / t) ^ (k + 1)) •
        iteratedDeriv k (fun x : ℝ ↦ improperLaplace f (x : ℂ)) (k / t)) atTop (𝓝 (f t)) := by
  obtain ⟨F, hF⟩ := improperLaplaceConvergent_iff.mp hf
  filter_upwards [ae_hasDerivAt_integral_Ioi fun T hT ↦
    (hF.locallyIntegrableOn.integrableOn_uIcc_of_Ici hT).intervalIntegrable,
    ae_restrict_mem measurableSet_Ioi] with t ht ht0
  exact hf.tendsto_postWidder_of_hasDerivAt ht0 ht

/-! ### Uniqueness -/

/-- **Uniqueness of the original.** If the improper Laplace integrals of `f` and `g` each converge
at some point and their transforms agree at all sufficiently large real points, then `f = g` almost
everywhere on `(0, ∞)`. -/
theorem ImproperLaplaceConvergent.ae_eq_of_eventually_improperLaplace_eq {g : ℝ → E} {s₁ : ℂ}
    (hf : ImproperLaplaceConvergent f s₀) (hg : ImproperLaplaceConvergent g s₁)
    (h : ∀ᶠ x : ℝ in atTop, improperLaplace f (x : ℂ) = improperLaplace g (x : ℂ)) :
    f =ᵐ[volume.restrict (Ioi 0)] g := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp h
  filter_upwards [hf.ae_tendsto_postWidder, hg.ae_tendsto_postWidder,
    ae_restrict_mem measurableSet_Ioi] with t hft hgt ht
  refine tendsto_nhds_unique hft (hgt.congr' ?_)
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_div_const (mem_Ioi.mp ht)).eventually_gt_atTop
    a] with k hk
  have heq : (fun x : ℝ ↦ improperLaplace g (x : ℂ)) =ᶠ[𝓝 (k / t)]
      fun x : ℝ ↦ improperLaplace f (x : ℂ) := by
    filter_upwards [Ioi_mem_nhds hk] with x hx using (ha x (le_of_lt hx)).symm
  rw [heq.iteratedDeriv_eq k]

end TauCeti
