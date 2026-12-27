/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Distribution.DixmierMalliavin.ExponentialKernel
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Swap
import TauCeti.Topology.Algebra.Support

/-!
# A one-variable parametrix with prescribed small parameters

Given `ε > 0` and positive bounds `τ n`, this file constructs parameters `0 < b n ≤ τ n` and smooth
functions `g`, `h` supported in `[0, ε]` such that `g` inverts the infinite-order operator
`∏ (1 - b n D) D²` at the origin, up to the smooth error `h`: if the partial products applied to a
smooth function `F` with values in a Banach space converge to `Φ` boundedly on `[0, ε]`, then
`∫ g • Φ = F 0 + ∫ h • F`.

Applied to the orbit of a smooth vector under a one-parameter group, this writes the vector as a sum
of two integrals of orbits against `g` and `-h`. This is the analytic core of the Dixmier–Malliavin
theorem.

The kernel `g` is the limit of the convolutions of the cut-off fundamental solution of `D²` with the
kernels `kernel (ε / 2 ^ (n + 2)) (b n)`. Each convolution gains one derivative, and the parameters
are chosen successively so small that the derivatives of every order converge geometrically.
Dixmier and Malliavin use instead the operators `1 - b n D²`, whose Fourier multipliers
`1 + b n ξ²` are positive, and the Fourier transform of the reciprocal product; first-order factors
allow the kernels to be written down explicitly.

## Main definitions and results

* `prodOneSubSmulDeriv`: the products `∏_{j < n} (1 - b j D)` applied to a function.
* `exists_parametrix`: the parametrix.

## References

* J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), 307–330, §2 and Theorem 3.1.
* [English translation, *Factorizations of infinitely differentiable functions and smooth
  vectors*](https://faculty.gvsu.edu/alayontf/notes/dixmier_malliavin.pdf).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace TauCeti.DixmierMalliavin

variable {δ L : ℝ}

/-- For small `b`, convolution with `kernel δ b` moves the `m`-th derivative of a compactly
supported `C^(m+1)` function little. -/
private theorem eventually_norm_iteratedDeriv_shortConv_kernel_sub_le (hδ : 0 < δ)
    {G : ℝ → ℝ} {m : ℕ}
    (hG : ContDiff ℝ (m + 1 : ℕ) G) (hG0 : ∀ x ∉ Icc 0 L, G x = 0) {e : ℝ} (he : 0 < e) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ x,
      ‖iteratedDeriv m (shortConv δ (kernel δ b) G) x - iteratedDeriv m G x‖ ≤ e := by
  have hGm : ContDiff ℝ m G := hG.of_le (by exact_mod_cast Nat.le_succ m)
  obtain ⟨B, hB, hGB⟩ :=
    (HasCompactSupport.intro isCompact_Icc hG0).exists_bound_iteratedFDeriv_of_contDiff hG
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hGB
  have hφ : ContDiff ℝ 1 (iteratedDeriv m G) :=
    contDiff_one_iff_deriv.2
      ⟨hG.differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_succ_self m),
      by rw [← iteratedDeriv_succ]; exact hG.continuous_iteratedDeriv (m + 1) le_rfl⟩
  have hb₁ : 0 < e / 2 / (B + 1) := by positivity
  filter_upwards [eventually_norm_shortConv_remainder_le hδ (hGB m m.le_succ) (half_pos he),
    self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hb₁)] with b hr hb hb' x
  have hb : 0 < b := hb
  have h := shortConv_kernel_add_smul_shortConv_kernel_deriv hδ hb.ne' hφ x
  rw [smul_eq_mul] at h
  have e2 : ‖shortConv δ (kernel δ b) (deriv (iteratedDeriv m G)) x‖ ≤ B :=
    norm_shortConv_kernel_le hδ.le hb (fun y ↦ by rw [← iteratedDeriv_succ]; exact hGB _ le_rfl y) x
  rw [iteratedDeriv_shortConv (contDiff_kernel (n := 0) b).continuous hGm,
    show shortConv δ (kernel δ b) (iteratedDeriv m G) x - iteratedDeriv m G x =
      shortConv δ (remainder δ b) (iteratedDeriv m G) x -
        b * shortConv δ (kernel δ b) (deriv (iteratedDeriv m G)) x by linarith]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Real.norm_of_nonneg hb.le]
  have e4 : b * B ≤ e / 2 := by
    calc b * B ≤ e / 2 / (B + 1) * (B + 1) :=
          mul_le_mul (le_of_lt hb') (by linarith) hB hb₁.le
      _ = e / 2 := by field_simp
  linarith [hr x, mul_le_mul_of_nonneg_left e2 hb.le]

/-- For small `b`, one step changes the `m`-th derivative of the error term little. -/
private theorem eventually_norm_iteratedDeriv_remainder_add_le (hδ : 0 < δ) {H : ℝ → ℝ} {m : ℕ}
    (hH : ContDiff ℝ m H) (hH0 : ∀ x ∉ Icc 0 L, H x = 0) {e : ℝ} (he : 0 < e) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ x,
      ‖iteratedDeriv m (remainder δ b + shortConv δ (remainder δ b) H) x‖ ≤ e := by
  obtain ⟨B, -, hHB⟩ :=
    (HasCompactSupport.intro isCompact_Icc hH0).exists_bound_iteratedFDeriv_of_contDiff hH
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hHB
  filter_upwards [eventually_norm_shortConv_remainder_le hδ (hHB m le_rfl) (half_pos he),
    eventually_norm_iteratedDeriv_remainder_le hδ m (half_pos he)] with b hr hr' x
  have hrc : Continuous (remainder δ b) := (contDiff_remainder (n := 0) b).continuous
  have hrm : ContDiff ℝ m (remainder δ b) := by exact_mod_cast contDiff_remainder (n := m) b
  have hcm : ContDiff ℝ m (shortConv δ (remainder δ b) H) := by
    exact_mod_cast contDiff_shortConv (n := m) hrc (by exact_mod_cast hH)
  rw [iteratedDeriv_add hrm.contDiffAt hcm.contDiffAt, iteratedDeriv_shortConv hrc hH]
  exact (norm_add_le _ _).trans (by linarith [hr x, hr' x])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The products `∏_{j < n} (1 - b j D)` applied to a function `f`, where `D` is the derivative. In
order of `n` these are `f`, `(1 - b₀ D) f`, `(1 - b₁ D) (1 - b₀ D) f`, …. -/
noncomputable def prodOneSubSmulDeriv (b : ℕ → ℝ) (f : ℝ → E) : ℕ → ℝ → E
  | 0 => f
  | n + 1 => fun t ↦ prodOneSubSmulDeriv b f n t - b n • deriv (prodOneSubSmulDeriv b f n) t

/-- The empty product is the identity. -/
@[simp]
theorem prodOneSubSmulDeriv_zero (b : ℕ → ℝ) (f : ℝ → E) : prodOneSubSmulDeriv b f 0 = f := (rfl)

/-- The product of `n + 1` factors is obtained from the product of `n` factors by applying
`1 - b n D`. -/
theorem prodOneSubSmulDeriv_succ (b : ℕ → ℝ) (f : ℝ → E) (n : ℕ) :
    prodOneSubSmulDeriv b f (n + 1) =
      fun t ↦ prodOneSubSmulDeriv b f n t - b n • deriv (prodOneSubSmulDeriv b f n) t := (rfl)

/-- The products `∏_{j < n} (1 - b j D)` preserve smoothness. -/
theorem contDiff_prodOneSubSmulDeriv (b : ℕ → ℝ) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (prodOneSubSmulDeriv b f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.sub (contDiff_const.smul (contDiff_infty_iff_deriv.1 ih).2)

/-- The products `∏_{j < n} (1 - b j D)` commute with translations. -/
theorem prodOneSubSmulDeriv_comp_add_const (b : ℕ → ℝ) (f : ℝ → E) (s : ℝ) (n : ℕ) :
    prodOneSubSmulDeriv b (fun t ↦ f (t + s)) n = fun t ↦ prodOneSubSmulDeriv b f n (t + s) := by
  induction n with
  | zero => simp only [prodOneSubSmulDeriv_zero]
  | succ n ih => simp only [prodOneSubSmulDeriv_succ, ih, deriv_comp_add_const]

private theorem deriv_deriv_comp_add_const (F : ℝ → E) (s : ℝ) :
    deriv (deriv fun t ↦ F (t + s)) = fun t ↦ deriv (deriv F) (t + s) := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using iteratedDeriv_comp_add_const 2 F s

/-- One step of the parametrix: if `G` inverts `F ↦ Ψ` up to the error `H`, then `K ⋆ G` inverts `F
↦ (1 - b D) Ψ` up to the error `H + (h + h ⋆ H)`, with `K = kernel δ b` and `h = remainder δ b`. -/
private theorem integral_step [CompleteSpace E] (hδ : 0 < δ) {b : ℝ} (hb : b ≠ 0) {G H : ℝ → ℝ}
    (hG : Continuous G) (hG0 : ∀ x ∉ Icc 0 L, G x = 0) (hH : Continuous H)
    (hH0 : ∀ x ∉ Icc 0 L, H x = 0) {F Ψ : ℝ → E} (hF : Continuous F) (hΨ : ContDiff ℝ 1 Ψ)
    (h : ∀ s, ∫ x, G x • Ψ (x + s) = F s + ∫ x, H x • F (x + s)) :
    ∫ x, shortConv δ (kernel δ b) G x • (Ψ x - b • deriv Ψ x) =
      F 0 + ∫ x, (H x + (remainder δ b x + shortConv δ (remainder δ b) H x)) • F x := by
  have hκ : Continuous (kernel δ b) := (contDiff_kernel (n := 0) b).continuous
  have hr : Continuous (remainder δ b) := (contDiff_remainder (n := 0) b).continuous
  have hΨc := hΨ.continuous
  have : Continuous (deriv Ψ) := hΨ.continuous_deriv le_rfl
  have hint {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f) (hf0 : ∀ x ∉ Icc 0 L, f x = 0) {Θ : ℝ → E}
      (hΘ : Continuous Θ) : Integrable fun x ↦ f x • Θ x :=
    (hf.smul hΘ).integrable_of_hasCompactSupport (HasCompactSupport.intro (K := Icc 0 L)
      isCompact_Icc fun x hx ↦ by simp [hf0 x hx])
  have hr0 : ∀ x ∉ Icc 0 δ, remainder δ b x = 0 := fun x hx ↦
    remainder_eq_zero_of_notMem_Ioo hδ b fun h ↦ hx ⟨((half_pos hδ).trans h.1).le, h.2.le⟩
  have hcH : Continuous (shortConv δ (remainder δ b) H) :=
    (contDiff_shortConv (n := 0) hr (contDiff_zero.2 hH)).continuous
  calc ∫ x, shortConv δ (kernel δ b) G x • (Ψ x - b • deriv Ψ x)
      = ∫ y, G y • ∫ t in (0 : ℝ)..δ, kernel δ b t • (Ψ (y + t) - b • deriv Ψ (y + t)) := by
        rw [integral_shortConv_smul hδ.le hκ hG hG0 (by fun_prop),
          integral_smul_intervalIntegral_swap hκ hG isCompact_Icc hG0
            (by unfold Function.uncurry; fun_prop)]
    _ = ∫ y, (G y • Ψ y + G y • ∫ t in (0 : ℝ)..δ, remainder δ b t • Ψ (y + t)) := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        have hk := integral_kernel_smul_sub hδ b (F := fun t ↦ Ψ (y + t))
          (hΨ.comp (contDiff_const.add contDiff_id)) hb
        simp only [deriv_comp_const_add, add_zero] at hk
        simp only [hk, smul_add]
    _ = (∫ y, G y • Ψ y) + ∫ t in (0 : ℝ)..δ, remainder δ b t • ∫ y, G y • Ψ (y + t) := by
        rw [integral_add (hint hG hG0 hΨc) (hint hG hG0 ?_),
          integral_smul_intervalIntegral_swap hr hG isCompact_Icc hG0
            (by unfold Function.uncurry; fun_prop)]
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (by fun_prop) _ _
    _ = (F 0 + ∫ x, H x • F x) + ((∫ x, remainder δ b x • F x) +
          ∫ x, shortConv δ (remainder δ b) H x • F x) := by
        congr 1
        · simpa using h 0
        · rw [← intervalIntegral.integral_eq_integral_of_support_subset_Icc
              (f := fun x ↦ remainder δ b x • F x)
              (Function.support_subset_iff'.2 fun x hx ↦ by rw [hr0 x hx, zero_smul]),
            integral_shortConv_smul hδ.le hr hH hH0 hF, ← intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) _ _) ?_]
          · refine intervalIntegral.integral_congr fun t _ ↦ ?_
            simp only [h t, smul_add]
          · refine (hr.smul (continuousOn_univ.1 ?_)).intervalIntegrable _ _
            exact continuousOn_integral_of_compact_support isCompact_Icc
              (Continuous.continuousOn (by unfold Function.uncurry; fun_prop))
              fun t y _ hy ↦ by rw [hH0 y hy, zero_smul]
    _ = _ := by
        have h1 := hint hr hr0 hF
        have h2 := hint hcH (fun x hx ↦ shortConv_eq_zero_of_notMem_Icc hδ.le hH0 hx) hF
        simp only [add_smul]
        rw [add_assoc, ← integral_add h1 h2]
        exact congrArg _ (integral_add (hint hH hH0 hF) (h1.add h2)).symm

/-- The cut-off fundamental solution `t₊ χ(t)` of the second derivative, with
`χ = smoothTaper δ (δ / 2)`. -/
private noncomputable def baseKernel (δ t : ℝ) : ℝ := max t 0 * smoothTaper δ (δ / 2) t

/-- The error `2 χ' + t χ''` made by cutting off the fundamental solution of the second derivative.
-/
private noncomputable def baseRemainder (δ t : ℝ) : ℝ :=
  2 * deriv (smoothTaper δ (δ / 2)) t + t * deriv (deriv (smoothTaper δ (δ / 2))) t

private theorem baseKernel_eq_zero_of_notMem_Icc (hδ : 0 < δ) {x : ℝ} (hx : x ∉ Icc 0 δ) :
    baseKernel δ x = 0 := by
  rcases lt_or_ge x 0 with h | h
  · simp [baseKernel, max_eq_right h.le]
  · rw [baseKernel, smoothTaper_eq_zero_of_le (half_pos hδ).le
      (le_of_not_ge fun h' ↦ hx ⟨h, h'⟩), mul_zero]

private theorem baseRemainder_eq_zero_of_notMem_Icc (hδ : 0 < δ) {x : ℝ} (hx : x ∉ Icc 0 δ) :
    baseRemainder δ x = 0 := by
  have h : x ∉ Ioo (δ - δ / 2) δ := fun h ↦
    hx ⟨((half_pos hδ).trans (by simpa only [sub_half] using h.1)).le, h.2.le⟩
  have h' : deriv (deriv (smoothTaper δ (δ / 2))) x = 0 := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      iteratedDeriv_smoothTaper_eq_zero_of_notMem_Ioo (half_pos hδ).le two_ne_zero h
  rw [baseRemainder, deriv_smoothTaper_eq_zero_of_notMem_Ioo (half_pos hδ).le h, h']
  ring

/-- The primitive for integrating `baseKernel` against `F''` by parts, on the half line `0 ≤ t`
where `baseKernel δ t = t χ(t)`. -/
private theorem hasDerivAt_mul_smoothTaper_smul_sub (δ : ℝ) {F : ℝ → E} (hF : ContDiff ℝ 2 F)
    (t : ℝ) :
    HasDerivAt (fun t ↦ (t * smoothTaper δ (δ / 2) t) • deriv F t -
      (smoothTaper δ (δ / 2) t + t * deriv (smoothTaper δ (δ / 2)) t) • F t)
      ((t * smoothTaper δ (δ / 2) t) • deriv (deriv F) t - baseRemainder δ t • F t) t := by
  have hF1 : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv (n := 1)).1 (by exact_mod_cast hF)
    |>.2.2
  have e0 := ((contDiff_smoothTaper (n := 1) δ (δ / 2)).differentiable one_ne_zero t).hasDerivAt
  have e1 :=
    ((contDiff_deriv_smoothTaper (n := 1) δ (δ / 2)).differentiable one_ne_zero t).hasDerivAt
  have f0 := (hF.differentiable two_ne_zero t).hasDerivAt
  have f1 := (hF1.differentiable one_ne_zero t).hasDerivAt
  have h := (((hasDerivAt_id t).mul e0).smul f1).sub
    ((e0.add ((hasDerivAt_id t).mul e1)).smul f0)
  refine h.congr_deriv ?_
  simp only [baseRemainder, id_eq, one_mul, Pi.mul_apply, Pi.add_apply]
  module

/-- The cut-off fundamental solution inverts the second derivative up to its error term. -/
private theorem integral_baseKernel_smul [CompleteSpace E] (hδ : 0 < δ) {F : ℝ → E}
    (hF : ContDiff ℝ 2 F) :
    ∫ x, baseKernel δ x • deriv (deriv F) x = F 0 + ∫ x, baseRemainder δ x • F x := by
  have hF1 : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv (n := 1)).1 (by exact_mod_cast hF)
    |>.2.2
  have hχ1 : ContDiff ℝ 1 (deriv (smoothTaper δ (δ / 2))) := by
    exact_mod_cast contDiff_deriv_smoothTaper (n := 1) δ (δ / 2)
  have hδ2 := half_pos hδ
  have c0 := hF.continuous
  have : Continuous (deriv F) := hF1.continuous
  have : Continuous (deriv (deriv F)) := hF1.continuous_deriv le_rfl
  have d0 := (contDiff_smoothTaper (n := 0) δ (δ / 2)).continuous
  have d1 := hχ1.continuous
  have : Continuous (deriv (deriv (smoothTaper δ (δ / 2)))) := hχ1.continuous_deriv le_rfl
  rw [← intervalIntegral.integral_eq_integral_of_support_subset_Icc
      (f := fun x ↦ baseKernel δ x • deriv (deriv F) x)
      (Function.support_subset_iff'.2 fun x hx ↦ by
        rw [baseKernel_eq_zero_of_notMem_Icc hδ hx, zero_smul]),
    ← intervalIntegral.integral_eq_integral_of_support_subset_Icc
      (f := fun x ↦ baseRemainder δ x • F x)
      (Function.support_subset_iff'.2 fun x hx ↦ by
        rw [baseRemainder_eq_zero_of_notMem_Icc hδ hx, zero_smul])]
  have hi1 : IntervalIntegrable (fun t ↦ (t * smoothTaper δ (δ / 2) t) • deriv (deriv F) t)
      volume 0 δ :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable (fun t ↦ baseRemainder δ t • F t) volume 0 δ :=
    Continuous.intervalIntegrable (by unfold baseRemainder; fun_prop) _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_mul_smoothTaper_smul_sub δ hF t) (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, smoothTaper_eq_zero_of_le hδ2.le le_rfl,
    smoothTaper_eq_one_of_le_sub hδ2 (by linarith),
    deriv_smoothTaper_eq_zero_of_notMem_Ioo hδ2.le (t := 0) fun h ↦ by linarith [h.1],
    deriv_smoothTaper_eq_zero_of_notMem_Ioo hδ2.le right_notMem_Ioo] at h
  simp only [mul_zero, zero_mul, zero_smul, add_zero, one_smul, sub_zero, zero_sub,
    sub_neg_eq_add, zero_add] at h
  rw [← sub_eq_iff_eq_add, ← h]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hδ.le] at ht
  simp only [baseKernel, max_eq_left ht.1]

/-- If the values of `f (n + 1)` and `f n` differ by at most `2 ^ (-n)` for `n ≥ 1`, then every
later function is within `1` of `f 1`. -/
private theorem norm_sub_first_le_one {f : ℕ → ℝ → ℝ}
    (hd : ∀ n, 0 < n → ∀ x, ‖f (n + 1) x - f n x‖ ≤ (1 / 2) ^ n) (n : ℕ) (x : ℝ) :
    ‖f (n + 1) x - f 1 x‖ ≤ 1 := by
  have h : ‖f (n + 1) x - f 1 x‖ ≤ 1 - (1 / 2) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hd (n + 1) n.succ_pos x
      have h2 := norm_add_le (f (n + 1 + 1) x - f (n + 1) x) (f (n + 1) x - f 1 x)
      rw [sub_add_sub_cancel] at h2
      have h3 : (1 / 2 : ℝ) ^ n = 2 * (1 / 2) ^ (n + 1) := by rw [pow_succ]; ring
      linarith
  exact h.trans (sub_le_self _ (by positivity))

/-- Passage to the limit in integrals over `[0, ε]` of products of boundedly convergent
functions. -/
private theorem tendsto_integral_smul {ε : ℝ} {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (hf : ∀ n, Continuous (f n)) (hf0 : ∀ n, ∀ x ∉ Icc 0 ε, f n x = 0)
    (hl : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x))) (hfb : ∀ n x, ‖f (n + 1) x - f 1 x‖ ≤ 1)
    {Θ : ℕ → ℝ → E} {Θ₀ : ℝ → E} (hΘ : ∀ n, Continuous (Θ n)) {M : ℝ}
    (hM : ∀ n, ∀ t ∈ Icc 0 ε, ‖Θ n t‖ ≤ M)
    (hΘl : ∀ t ∈ Icc 0 ε, Tendsto (fun n ↦ Θ n t) atTop (𝓝 (Θ₀ t))) :
    Tendsto (fun n ↦ ∫ x, f n x • Θ n x) atTop (𝓝 (∫ x, f₀ x • Θ₀ x)) := by
  have hred {f : ℝ → ℝ} {Θ : ℝ → E} (hf0 : ∀ x ∉ Icc 0 ε, f x = 0) :
      ∫ x, f x • Θ x = ∫ x in Icc 0 ε, f x • Θ x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hf0 x hx]).symm
  have hf₀ : ∀ x ∉ Icc 0 ε, f₀ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_subset_of_tendsto isClosed_Icc hf0 hl h)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ε)).exists_bound_of_continuousOn
    (hf 1).continuousOn
  rw [hred hf₀]
  simp_rw [fun n ↦ hred (Θ := Θ n) (hf0 n)]
  refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_integral_of_dominated_convergence
    (fun _ ↦ (1 + B) * M) (fun n ↦ ((hf _).smul (hΘ _)).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ (ae_restrict_iff' measurableSet_Icc).2 (.of_forall
      fun x hx ↦ ?_)) ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun x hx ↦
        ((tendsto_add_atTop_iff_nat 1).2 (hl x)).smul
          ((tendsto_add_atTop_iff_nat 1).2 (hΘl x hx)))))
  rw [norm_smul]
  have h1 : ‖f (n + 1) x‖ ≤ 1 + B := by
    have := norm_add_le (f (n + 1) x - f 1 x) (f 1 x)
    rw [sub_add_cancel] at this
    linarith [hfb n x, hB x hx]
  exact mul_le_mul h1 (hM _ x hx) (norm_nonneg _) ((norm_nonneg _).trans h1)

/-- The pair `p` of a kernel and an error term has the regularity and support of the `n`-th pair in
the construction of the parametrix: the kernel is `C^n`, the error term is smooth, and both are
supported in `[0, ε - ε / 2 ^ (n + 1)]`. -/
private structure IsApproxKernelPair (ε : ℝ) (n : ℕ) (p : (ℝ → ℝ) × (ℝ → ℝ)) : Prop where
  contDiff_fst : ContDiff ℝ n p.1
  contDiff_snd : ContDiff ℝ ∞ p.2
  fst_eq_zero : ∀ x ∉ Icc 0 (ε - ε / 2 ^ (n + 1)), p.1 x = 0
  snd_eq_zero : ∀ x ∉ Icc 0 (ε - ε / 2 ^ (n + 1)), p.2 x = 0

/-- The kernel and the error term of every approximate pair vanish off `[0, ε]`. -/
private theorem IsApproxKernelPair.eq_zero_of_notMem_Icc {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    {p : (ℝ → ℝ) × (ℝ → ℝ)} (hp : IsApproxKernelPair ε n p) {x : ℝ} (hx : x ∉ Icc 0 ε) :
    p.1 x = 0 ∧ p.2 x = 0 := by
  have h : x ∉ Icc 0 (ε - ε / 2 ^ (n + 1)) := fun h ↦
    hx ⟨h.1, h.2.trans (sub_le_self _ (by positivity))⟩
  exact ⟨hp.fst_eq_zero x h, hp.snd_eq_zero x h⟩

/-- One step of the construction, with the parameter `b` chosen below `τ` and so small that the
derivatives of order less than `n` of the kernel and the error term move by at most `2 ^ (-n)`. -/
private theorem IsApproxKernelPair.exists_succ {ε : ℝ} (hε : 0 < ε) {n : ℕ} {p : (ℝ → ℝ) × (ℝ → ℝ)}
    (hp : IsApproxKernelPair ε n p) {τ : ℝ} (hτ : 0 < τ) :
    ∃ q : (ℝ → ℝ) × (ℝ → ℝ), IsApproxKernelPair ε (n + 1) q ∧ ∃ b, 0 < b ∧ b ≤ τ ∧
      q.1 = shortConv (ε / 2 ^ (n + 2)) (kernel (ε / 2 ^ (n + 2)) b) p.1 ∧
      q.2 = p.2 + (remainder (ε / 2 ^ (n + 2)) b +
        shortConv (ε / 2 ^ (n + 2)) (remainder (ε / 2 ^ (n + 2)) b) p.2) ∧
      ∀ m < n, ∀ x, ‖iteratedDeriv m q.1 x - iteratedDeriv m p.1 x‖ ≤ (1 / 2) ^ n ∧
        ‖iteratedDeriv m q.2 x - iteratedDeriv m p.2 x‖ ≤ (1 / 2) ^ n := by
  set δ := ε / 2 ^ (n + 2) with hδdef
  have hδ : 0 < δ := by positivity
  have he : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have hL : ε - ε / 2 ^ (n + 1) + δ = ε - ε / 2 ^ (n + 1 + 1) := by
    rw [hδdef, pow_succ _ (n + 1)]
    ring
  have hL' : δ ≤ ε - ε / 2 ^ (n + 1 + 1) := by
    have h1 : ε / 2 ^ (n + 1) ≤ ε := div_le_self hε.le (one_le_pow₀ one_le_two)
    linarith
  have hev : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ m ∈ Iio n, ∀ x,
      ‖iteratedDeriv m (shortConv δ (kernel δ b) p.1) x - iteratedDeriv m p.1 x‖ ≤ (1 / 2) ^ n ∧
      ‖iteratedDeriv m (remainder δ b + shortConv δ (remainder δ b) p.2) x‖ ≤ (1 / 2) ^ n :=
    (finite_Iio n).eventually_all.2 fun m hm ↦ by
      filter_upwards [eventually_norm_iteratedDeriv_shortConv_kernel_sub_le hδ
          (hp.contDiff_fst.of_le (by exact_mod_cast Nat.succ_le_of_lt hm)) hp.fst_eq_zero he,
        eventually_norm_iteratedDeriv_remainder_add_le hδ
          (hp.contDiff_snd.of_le (by exact_mod_cast le_top)) hp.snd_eq_zero he] with b h1 h2 x
      exact ⟨h1 x, h2 x⟩
  obtain ⟨b, hb, hb0, hbτ⟩ := (hev.and ((eventually_mem_of_tendsto_nhdsWithin tendsto_id).and
    (nhdsWithin_le_nhds (Iio_mem_nhds hτ)))).exists
  have hb0 : 0 < b := hb0
  have hR : ContDiff ℝ ∞ (remainder δ b + shortConv δ (remainder δ b) p.2) :=
    (contDiff_remainder (n := ⊤) b).add
      (contDiff_shortConv (n := ⊤) (contDiff_remainder (n := 0) b).continuous hp.contDiff_snd)
  refine ⟨(shortConv δ (kernel δ b) p.1, p.2 + (remainder δ b + shortConv δ (remainder δ b) p.2)),
    ⟨contDiff_shortConv_kernel hδ hb0.ne' hp.contDiff_fst, hp.contDiff_snd.add hR,
      fun x hx ↦ shortConv_eq_zero_of_notMem_Icc hδ.le hp.fst_eq_zero (hL ▸ hx), fun x hx ↦ ?_⟩,
    b, hb0, le_of_lt hbτ, rfl, rfl, fun m hm x ↦ ⟨(hb m hm x).1, ?_⟩⟩
  · have h1 : p.2 x = 0 := hp.snd_eq_zero x fun h ↦ hx ⟨h.1, by linarith [h.2]⟩
    have h2 : remainder δ b x = 0 :=
      remainder_eq_zero_of_notMem_Ioo hδ b fun h ↦
        hx ⟨((half_pos hδ).trans h.1).le, h.2.le.trans hL'⟩
    have h3 : shortConv δ (remainder δ b) p.2 x = 0 :=
      shortConv_eq_zero_of_notMem_Icc hδ.le hp.snd_eq_zero (hL ▸ hx)
    simp [h1, h2, h3]
  · have hs : ContDiffAt ℝ m p.2 x := (hp.contDiff_snd.of_le (by exact_mod_cast le_top)).contDiffAt
    have hs' : ContDiffAt ℝ m (remainder δ b + shortConv δ (remainder δ b) p.2) x :=
      (hR.of_le (by exact_mod_cast le_top)).contDiffAt
    rw [iteratedDeriv_add hs hs', add_sub_cancel_left]
    exact (hb m hm x).2

/-- The construction starts from the cut-off fundamental solution of the second derivative. -/
private theorem isApproxKernelPair_zero {ε : ℝ} (hε : 0 < ε) :
    IsApproxKernelPair ε 0 (baseKernel (ε / 2), baseRemainder (ε / 2)) := by
  have hδ := half_pos hε
  have hL : ε - ε / 2 ^ (0 + 1) = ε / 2 := by ring
  refine ⟨contDiff_zero.2 ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have := (contDiff_smoothTaper (n := 0) (ε / 2) (ε / 2 / 2)).continuous
    unfold baseKernel
    fun_prop
  · have h1 : ContDiff ℝ ∞ (deriv (smoothTaper (ε / 2) (ε / 2 / 2))) :=
      contDiff_deriv_smoothTaper (n := ⊤) _ _
    exact (contDiff_const.mul h1).add (contDiff_id.mul (contDiff_infty_iff_deriv.1 h1).2)
  · rw [hL] at hx
    exact baseKernel_eq_zero_of_notMem_Icc hδ hx
  · rw [hL] at hx
    exact baseRemainder_eq_zero_of_notMem_Icc hδ hx

universe u

/-- **One-variable parametrix for the Dixmier–Malliavin factorization.** For every `ε > 0` and every
sequence of positive bounds `τ` there are parameters `0 < b n ≤ τ n` and smooth functions `g` and
`h` supported in `[0, ε]` such that `∫ g • Φ = F 0 + ∫ h • F` whenever `F` is a smooth function with
values in a real Banach space for which the functions `∏_{j < n} (1 - b j D) F''` are uniformly
bounded on `[0, ε]` and converge there pointwise to `Φ`. The parameters and the two functions depend
only on `ε` and `τ`. -/
theorem exists_parametrix {ε : ℝ} (hε : 0 < ε) {τ : ℕ → ℝ} (hτ : ∀ n, 0 < τ n) :
    ∃ (b : ℕ → ℝ) (g h : ℝ → ℝ), (∀ n, 0 < b n ∧ b n ≤ τ n) ∧ ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧
      tsupport g ⊆ Icc 0 ε ∧ tsupport h ⊆ Icc 0 ε ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (F Φ : ℝ → E)
        (M : ℝ), ContDiff ℝ ∞ F →
        (∀ n, ∀ t ∈ Icc 0 ε, ‖prodOneSubSmulDeriv b (deriv (deriv F)) n t‖ ≤ M) →
        (∀ t ∈ Icc 0 ε, Tendsto (prodOneSubSmulDeriv b (deriv (deriv F)) · t) atTop (𝓝 (Φ t))) →
        ∫ t, g t • Φ t = F 0 + ∫ t, h t • F t := by
  choose next hnext b hb0 hbτ hG hH hd using
    fun (n : ℕ) (p : {p // IsApproxKernelPair ε n p}) ↦ p.property.exists_succ hε (hτ n)
  let s : ∀ n, {p // IsApproxKernelPair ε n p} := fun n ↦ Nat.rec ⟨_, isApproxKernelPair_zero hε⟩
    (fun n p ↦ ⟨next n p, hnext n p⟩) n
  let β n := b n (s n)
  have hs (n : ℕ) : (s (n + 1)).val = next n (s n) := rfl
  obtain ⟨g, hg, hglim⟩ := exists_contDiff_tendsto_of_norm_iteratedDeriv_sub_le
    summable_geometric_two (f := fun n ↦ (s n).val.1) (fun n ↦ (s n).property.contDiff_fst)
    fun n m hm x ↦ (hd n (s n) m hm x).1
  have hgb := norm_sub_first_le_one (f := fun n ↦ (s n).val.1) fun n hn x ↦ by
    simpa only [iteratedDeriv_zero] using (hd n (s n) 0 hn x).1
  obtain ⟨h, hh, hhlim⟩ := exists_contDiff_tendsto_of_norm_iteratedDeriv_sub_le
    summable_geometric_two (f := fun n ↦ (s n).val.2)
    (fun n ↦ (s n).property.contDiff_snd.of_le (by exact_mod_cast le_top))
    fun n m hm x ↦ (hd n (s n) m hm x).2
  have hhb := norm_sub_first_le_one (f := fun n ↦ (s n).val.2) fun n hn x ↦ by
    simpa only [iteratedDeriv_zero] using (hd n (s n) 0 hn x).2
  have hG0 (n : ℕ) : ∀ x ∉ Icc 0 ε, (s n).val.1 x = 0 :=
    fun _ hx ↦ ((s n).property.eq_zero_of_notMem_Icc hε hx).1
  have hH0 (n : ℕ) : ∀ x ∉ Icc 0 ε, (s n).val.2 x = 0 :=
    fun _ hx ↦ ((s n).property.eq_zero_of_notMem_Icc hε hx).2
  refine ⟨β, g, h, fun n ↦ ⟨hb0 n (s n), hbτ n (s n)⟩, hg, hh,
    tsupport_subset_of_tendsto isClosed_Icc hG0 hglim,
    tsupport_subset_of_tendsto isClosed_Icc hH0 hhlim,
    fun {E} _ _ _ F Φ M hF hM hΦ ↦ ?_⟩
  -- The identity for every finite product, for all translates.
  have key (n : ℕ) : ∀ {F : ℝ → E}, ContDiff ℝ ∞ F → ∫ x, (s n).val.1 x •
      prodOneSubSmulDeriv β (deriv (deriv F)) n x = F 0 + ∫ x, (s n).val.2 x • F x := by
    induction n with
    | zero => exact fun hF ↦ integral_baseKernel_smul (half_pos hε) (contDiff_infty.1 hF 2)
    | succ n ih =>
      intro F hF
      have hstep := integral_step (δ := ε / 2 ^ (n + 2)) (b := β n) (by positivity)
        (hb0 n (s n)).ne' (s n).property.contDiff_fst.continuous (s n).property.fst_eq_zero
        (s n).property.contDiff_snd.continuous (s n).property.snd_eq_zero hF.continuous
        (contDiff_infty.1 (contDiff_prodOneSubSmulDeriv β (f := deriv (deriv F))
          (hF.iterate_deriv 2) n) 1) fun t ↦ by
          simpa only [deriv_deriv_comp_add_const, prodOneSubSmulDeriv_comp_add_const, zero_add]
            using ih (F := fun x ↦ F (x + t)) (hF.comp (contDiff_id.add contDiff_const))
      rw [hs, hG n (s n), hH n (s n)]
      exact hstep
  -- Pass to the limit under both integrals.
  obtain ⟨M', hM'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ε)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  refine tendsto_nhds_unique
    (tendsto_integral_smul (fun n ↦ (s n).property.contDiff_fst.continuous) hG0 hglim hgb
    (fun n ↦ (contDiff_prodOneSubSmulDeriv β (f := deriv (deriv F))
      (hF.iterate_deriv 2) n).continuous) hM hΦ) ?_
  simp_rw [fun n ↦ key n hF]
  exact (tendsto_integral_smul (Θ := fun _ ↦ F) (fun n ↦ (s n).property.contDiff_snd.continuous)
    hH0 hhlim hhb (fun _ ↦ hF.continuous) (fun _ ↦ hM') fun t _ ↦ tendsto_const_nhds).const_add _

end TauCeti.DixmierMalliavin
