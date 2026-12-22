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
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.DixmierMalliavin.ExponentialKernel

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
Dixmier and Malliavin use instead the operators `1 + b n D²` and the Fourier transform of the
reciprocal product; first-order factors allow the kernels to be written down explicitly.

## Main results

* `stage`: the partial products applied to a function.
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

private theorem iteratedDeriv_eq_zero_of_notMem {f : ℝ → ℝ} {a b : ℝ} (hf : ∀ x ∉ Icc a b, f x = 0)
    (m : ℕ) {x : ℝ} (hx : x ∉ Icc a b) : iteratedDeriv m f x = 0 := by
  have h : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hx) fun s hs ↦ hf s hs
  rw [h.iteratedDeriv_eq m]
  simp

private theorem exists_norm_iteratedDeriv_le {f : ℝ → ℝ} {a b : ℝ}
    (hf0 : ∀ x ∉ Icc a b, f x = 0) {m : ℕ}
    (hf : ContDiff ℝ m f) : ∃ B, 0 ≤ B ∧ ∀ x, ‖iteratedDeriv m f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hf.continuous_iteratedDeriv m le_rfl).continuousOn
  refine ⟨|B|, abs_nonneg _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc a b
  · exact (hB x hx).trans (le_abs_self B)
  · rw [iteratedDeriv_eq_zero_of_notMem hf0 m hx, norm_zero]
    exact abs_nonneg _

/-- For small `b`, convolution with `kernel δ b` moves the first `m` derivatives of a compactly
supported `C^(m+1)` function little. -/
private theorem eventually_norm_iteratedDeriv_shortConv_kernel_sub_le (hδ : 0 < δ)
    {G : ℝ → ℝ} {m : ℕ}
    (hG : ContDiff ℝ (m + 1 : ℕ) G) (hG0 : ∀ x ∉ Icc 0 L, G x = 0) {e : ℝ} (he : 0 < e) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ x,
      ‖iteratedDeriv m (shortConv δ (kernel δ b) G) x - iteratedDeriv m G x‖ ≤ e := by
  have hGm : ContDiff ℝ m G := hG.of_le (by exact_mod_cast Nat.le_succ m)
  obtain ⟨B₀, hB₀, h₀⟩ := exists_norm_iteratedDeriv_le hG0 hGm
  obtain ⟨B₁, hB₁, h₁⟩ := exists_norm_iteratedDeriv_le hG0 hG
  have hφ : ContDiff ℝ 1 (iteratedDeriv m G) :=
    contDiff_one_iff_deriv.2
      ⟨hG.differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_succ_self m),
      by rw [← iteratedDeriv_succ]; exact hG.continuous_iteratedDeriv (m + 1) le_rfl⟩
  have hA : 0 < e / 2 / (B₀ * δ + 1) := by positivity
  have hb₁ : 0 < e / 2 / (B₁ + 1) := by positivity
  filter_upwards [eventually_norm_iteratedDeriv_remainder_le hδ 0 hA, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hb₁)] with b hr hb hb' x
  have hb : 0 < b := hb
  have h := shortConv_kernel_sub hδ hb.ne' hφ x
  have e1 := norm_shortConv_le hδ.le (k := remainder δ b) (fun t ↦ by simpa using hr t) h₀ x
  have e2 : ‖shortConv δ (kernel δ b) (deriv (iteratedDeriv m G)) x‖ ≤ B₁ :=
    norm_shortConv_kernel_le hδ.le hb (fun y ↦ by rw [← iteratedDeriv_succ]; exact h₁ y) x
  rw [iteratedDeriv_shortConv (contDiff_kernel (n := 0) b).continuous hGm,
    show shortConv δ (kernel δ b) (iteratedDeriv m G) x - iteratedDeriv m G x =
      shortConv δ (remainder δ b) (iteratedDeriv m G) x -
        b * shortConv δ (kernel δ b) (deriv (iteratedDeriv m G)) x by linarith]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Real.norm_of_nonneg hb.le]
  have e3 : e / 2 / (B₀ * δ + 1) * B₀ * δ ≤ e / 2 := by
    rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e4 : b * B₁ ≤ e / 2 := by
    calc b * B₁ ≤ e / 2 / (B₁ + 1) * (B₁ + 1) :=
          mul_le_mul (le_of_lt hb') (by linarith) hB₁ hb₁.le
      _ = e / 2 := by field_simp
  linarith [mul_le_mul_of_nonneg_left e2 hb.le]

/-- For small `b`, one step changes the first `m` derivatives of the error term little. -/
private theorem eventually_norm_iteratedDeriv_remainder_add_le (hδ : 0 < δ) {H : ℝ → ℝ} {m : ℕ}
    (hH : ContDiff ℝ m H) (hH0 : ∀ x ∉ Icc 0 L, H x = 0) {e : ℝ} (he : 0 < e) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ x,
      ‖iteratedDeriv m (remainder δ b + shortConv δ (remainder δ b) H) x‖ ≤ e := by
  obtain ⟨B₀, hB₀, h₀⟩ := exists_norm_iteratedDeriv_le hH0 hH
  have hA : 0 < e / 2 / (B₀ * δ + 1) := by positivity
  filter_upwards [eventually_norm_iteratedDeriv_remainder_le hδ 0 hA,
    eventually_norm_iteratedDeriv_remainder_le hδ m (half_pos he)] with b hr hr' x
  have hrc : Continuous (remainder δ b) := (contDiff_remainder (n := 0) b).continuous
  have hrm : ContDiff ℝ m (remainder δ b) := by exact_mod_cast contDiff_remainder (n := m) b
  have hcm : ContDiff ℝ m (shortConv δ (remainder δ b) H) := by
    exact_mod_cast contDiff_shortConv (n := m) (contDiff_remainder b) (by exact_mod_cast hH)
  rw [iteratedDeriv_add hrm.contDiffAt hcm.contDiffAt, iteratedDeriv_shortConv hrc hH]
  have e1 := norm_shortConv_le hδ.le (k := remainder δ b) (fun t ↦ by simpa using hr t) h₀ x
  have e3 : e / 2 / (B₀ * δ + 1) * B₀ * δ ≤ e / 2 := by
    rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact (norm_add_le _ _).trans (by linarith [hr' x])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integral against a function supported in `[0, c]` is an interval integral. -/
private theorem integral_smul_eq_intervalIntegral {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf0 : ∀ x ∉ Icc 0 c, f x = 0) (Θ : ℝ → E) :
    ∫ x, f x • Θ x = ∫ t in (0 : ℝ)..c, f t • Θ t := by
  rw [intervalIntegral.integral_of_le hc, ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hf0 x hx]).symm

/-- The pairing of a continuous function supported in `[0, L]` with the translates of a continuous
function is continuous. -/
private theorem continuous_integral_smul_comp_add {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ x ∉ Icc 0 L, f x = 0) {Θ : ℝ → E} (hΘ : Continuous Θ) :
    Continuous fun t ↦ ∫ y, f y • Θ (y + t) := by
  have h0 : ∀ x ∉ Icc 0 |L|, f x = 0 := fun x hx ↦
    hf0 x fun h ↦ hx ⟨h.1, h.2.trans (le_abs_self L)⟩
  simp_rw [fun t ↦ integral_smul_eq_intervalIntegral (abs_nonneg L) h0 fun y ↦ Θ (y + t)]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _

/-- The successive functions `F''`, `(1 - b₀ D) F''`, `(1 - b₁ D) (1 - b₀ D) F''`, … obtained from
`F` by applying the first-order operators `1 - b n D`, where `D` is the derivative. -/
noncomputable def stage (b : ℕ → ℝ) (F : ℝ → E) : ℕ → ℝ → E
  | 0 => deriv (deriv F)
  | n + 1 => fun t ↦ stage b F n t - b n • deriv (stage b F n) t

/-- The first stage is the second derivative. -/
@[simp]
theorem stage_zero (b : ℕ → ℝ) (F : ℝ → E) : stage b F 0 = deriv (deriv F) := (rfl)

/-- Each stage is obtained from the previous one by applying `1 - b n D`. -/
theorem stage_succ (b : ℕ → ℝ) (F : ℝ → E) (n : ℕ) :
    stage b F (n + 1) = fun t ↦ stage b F n t - b n • deriv (stage b F n) t := (rfl)

/-- All stages of a smooth function are smooth. -/
theorem contDiff_stage (b : ℕ → ℝ) {F : ℝ → E} (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ ∞ (stage b F n) := by
  induction n with
  | zero => exact (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hF).2).2
  | succ n ih => exact ih.sub (contDiff_const.smul (contDiff_infty_iff_deriv.1 ih).2)

private theorem stage_comp_add (b : ℕ → ℝ) (F : ℝ → E) (s : ℝ) (n : ℕ) :
    stage b (fun t ↦ F (t + s)) n = fun t ↦ stage b F n (t + s) := by
  have hd (f : ℝ → E) : deriv (fun t ↦ f (t + s)) = fun t ↦ deriv f (t + s) :=
    funext fun t ↦ deriv_comp_add_const f s t
  induction n with
  | zero => simp only [stage, hd]
  | succ n ih => simp only [stage, ih, hd]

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
    remainder_eq_zero hδ b fun h ↦ hx ⟨(half_pos hδ).le.trans h.1, h.2⟩
  have hcH : Continuous (shortConv δ (remainder δ b) H) :=
    (contDiff_shortConv (n := 0) (contDiff_remainder b) (contDiff_zero.2 hH)).continuous
  calc ∫ x, shortConv δ (kernel δ b) G x • (Ψ x - b • deriv Ψ x)
      = ∫ y, G y • ∫ t in (0 : ℝ)..δ, kernel δ b t • (Ψ (y + t) - b • deriv Ψ (y + t)) := by
        rw [integral_shortConv_smul hδ.le hκ hG hG0 (by fun_prop),
          integral_smul_integral_comp_add (Θ := fun x ↦ Ψ x - b • deriv Ψ x) hδ.le hκ hG hG0
            (by fun_prop)]
    _ = ∫ y, (G y • Ψ y + G y • ∫ t in (0 : ℝ)..δ, remainder δ b t • Ψ (y + t)) := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        have hk := integral_kernel_smul_sub hδ b (F := fun t ↦ Ψ (y + t))
          (hΨ.comp (contDiff_const.add contDiff_id)) hb
        simp only [deriv_comp_const_add, add_zero] at hk
        simp only [hk, smul_add]
    _ = (∫ y, G y • Ψ y) + ∫ t in (0 : ℝ)..δ, remainder δ b t • ∫ y, G y • Ψ (y + t) := by
        rw [integral_add (hint hG hG0 hΨc) (hint hG hG0 ?_),
          integral_smul_integral_comp_add hδ.le hr hG hG0 hΨc]
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (by fun_prop) _ _
    _ = (F 0 + ∫ x, H x • F x) + ((∫ x, remainder δ b x • F x) +
          ∫ x, shortConv δ (remainder δ b) H x • F x) := by
        congr 1
        · simpa using h 0
        · rw [integral_smul_eq_intervalIntegral hδ.le hr0,
            integral_shortConv_smul hδ.le hr hH hH0 hF, ← intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) _ _) ?_]
          · refine intervalIntegral.integral_congr fun t _ ↦ ?_
            simp only [h t, smul_add]
          · exact (hr.smul
              (continuous_integral_smul_comp_add hH hH0 hF)).intervalIntegrable _ _
    _ = _ := by
        have h1 := hint hr hr0 hF
        have h2 := hint hcH (fun x hx ↦ shortConv_eq_zero hδ.le hH0 hx) hF
        simp only [add_smul]
        rw [add_assoc, ← integral_add h1 h2]
        exact congrArg _ (integral_add (hint hH hH0 hF) (h1.add h2)).symm

/-- The cut-off fundamental solution `t₊ χ(t)` of the second derivative. -/
private noncomputable def baseKernel (δ t : ℝ) : ℝ := max t 0 * cutoff δ t

/-- The error `2 χ' + t χ''` made by cutting off the fundamental solution of the second derivative.
-/
private noncomputable def baseRemainder (δ t : ℝ) : ℝ :=
  2 * deriv (cutoff δ) t + t * deriv (deriv (cutoff δ)) t

private theorem deriv_deriv_cutoff_eq_zero (hδ : 0 < δ) {x : ℝ} (hx : x ∉ Icc (δ / 2) δ) :
    deriv (deriv (cutoff δ)) x = 0 := by
  rw [EventuallyEq.deriv_eq (f := fun _ ↦ (0 : ℝ)) (eventually_of_mem
    (isClosed_Icc.isOpen_compl.mem_nhds hx) fun s hs ↦ deriv_cutoff_eq_zero hδ hs), deriv_const]

private theorem baseKernel_eq_zero (hδ : 0 < δ) {x : ℝ} (hx : x ∉ Icc 0 δ) :
    baseKernel δ x = 0 := by
  rcases lt_or_ge x 0 with h | h
  · simp [baseKernel, max_eq_right h.le]
  · rw [baseKernel, cutoff_of_ge hδ (le_of_not_ge fun h' ↦ hx ⟨h, h'⟩), mul_zero]

private theorem baseRemainder_eq_zero (hδ : 0 < δ) {x : ℝ} (hx : x ∉ Icc 0 δ) :
    baseRemainder δ x = 0 := by
  have h : x ∉ Icc (δ / 2) δ := fun h ↦ hx ⟨(half_pos hδ).le.trans h.1, h.2⟩
  rw [baseRemainder, deriv_cutoff_eq_zero hδ h, deriv_deriv_cutoff_eq_zero hδ h]
  ring

/-- The cut-off fundamental solution inverts the second derivative up to its error term. -/
private theorem integral_baseKernel_smul [CompleteSpace E] (hδ : 0 < δ) {F : ℝ → E}
    (hF : ContDiff ℝ 2 F) :
    ∫ x, baseKernel δ x • deriv (deriv F) x = F 0 + ∫ x, baseRemainder δ x • F x := by
  have hF1 : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv (n := 1)).1 (by exact_mod_cast hF)
    |>.2.2
  have hχ : ContDiff ℝ 2 (cutoff δ) := by exact_mod_cast contDiff_cutoff (n := 2)
  have hχ1 : ContDiff ℝ 1 (deriv (cutoff δ)) := by exact_mod_cast contDiff_deriv_cutoff (n := 1)
  have c0 := hF.continuous
  have : Continuous (deriv F) := hF1.continuous
  have : Continuous (deriv (deriv F)) := hF1.continuous_deriv le_rfl
  have d0 := hχ.continuous
  have d1 := hχ1.continuous
  have : Continuous (deriv (deriv (cutoff δ))) := hχ1.continuous_deriv le_rfl
  rw [integral_smul_eq_intervalIntegral hδ.le (fun _ ↦ baseKernel_eq_zero hδ),
    integral_smul_eq_intervalIntegral hδ.le (fun _ ↦ baseRemainder_eq_zero hδ)]
  have hd (t : ℝ) : HasDerivAt (fun t ↦ (t * cutoff δ t) • deriv F t -
      (cutoff δ t + t * deriv (cutoff δ) t) • F t)
      ((t * cutoff δ t) • deriv (deriv F) t - baseRemainder δ t • F t) t := by
    have e0 := (hχ.differentiable two_ne_zero t).hasDerivAt
    have e1 := (hχ1.differentiable one_ne_zero t).hasDerivAt
    have f0 := (hF.differentiable two_ne_zero t).hasDerivAt
    have f1 := (hF1.differentiable one_ne_zero t).hasDerivAt
    have h := (((hasDerivAt_id t).mul e0).smul f1).sub
      ((e0.add ((hasDerivAt_id t).mul e1)).smul f0)
    refine h.congr_deriv ?_
    simp only [baseRemainder, id_eq, one_mul, Pi.mul_apply, Pi.add_apply]
    module
  have hi1 : IntervalIntegrable (fun t ↦ (t * cutoff δ t) • deriv (deriv F) t) volume 0 δ :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable (fun t ↦ baseRemainder δ t • F t) volume 0 δ :=
    Continuous.intervalIntegrable (by unfold baseRemainder; fun_prop) _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, cutoff_of_ge hδ le_rfl,
    cutoff_of_le hδ (half_pos hδ).le, deriv_cutoff_eq_zero hδ (t := 0) (by simp [hδ])] at h
  have hδ' : deriv (cutoff δ) δ = 0 := by
    have hz : EqOn (deriv (cutoff δ)) 0 (closure (Ioi δ)) :=
      Set.EqOn.closure (fun x hx ↦ deriv_cutoff_eq_zero hδ fun h ↦ absurd h.2 (not_le.2 hx))
        d1 continuous_const
    exact hz (by rw [closure_Ioi]; exact self_mem_Ici)
  rw [hδ'] at h
  simp only [mul_zero, zero_mul, zero_smul, add_zero, one_smul, sub_zero, zero_sub,
    sub_neg_eq_add, zero_add] at h
  rw [← sub_eq_iff_eq_add, ← h]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hδ.le] at ht
  simp only [baseKernel, max_eq_left ht.1]

/-- A sequence of functions of growing regularity whose derivatives converge geometrically has a
smooth limit. -/
private theorem exists_contDiff_tendsto {f : ℕ → ℝ → ℝ} (hf : ∀ n : ℕ, ContDiff ℝ n (f n))
    (hd : ∀ n, ∀ m < n, ∀ x,
      ‖iteratedDeriv m (f (n + 1)) x - iteratedDeriv m (f n) x‖ ≤ (1 / 2) ^ n) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) ∧
      ∀ n x, ‖f (n + 1) x - f 1 x‖ ≤ 1 := by
  let S (N : ℕ) (x : ℝ) : ℝ := ∑' i, (f (N + i + 1) x - f (N + i) x)
  have hsum : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n := summable_geometric_two
  have hsum' (N : ℕ) : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (N + n) :=
    hsum.comp_injective (add_right_injective N)
  have hlim (N : ℕ) (hN : 0 < N) (x : ℝ) :
      Tendsto (fun n ↦ f n x) atTop (𝓝 (f N x + S N x)) := by
    have hs : Summable fun i ↦ f (N + i + 1) x - f (N + i) x :=
      (hsum' N).of_norm_bounded fun i ↦ by simpa using hd (N + i) 0 (by omega) x
    have h := (hs.hasSum.tendsto_sum_nat).const_add (f N x)
    refine (tendsto_add_atTop_iff_nat N).1 (h.congr fun n ↦ ?_)
    have hN := Finset.sum_range_sub (fun i ↦ f (N + i) x) n
    simp only [← add_assoc] at hN
    rw [hN, add_zero, add_sub_cancel, add_comm N n]
  refine ⟨fun x ↦ f 1 x + S 1 x, contDiff_infty.2 fun M ↦ ?_, hlim 1 one_pos, fun n x ↦ ?_⟩
  · have he : (fun x ↦ f 1 x + S 1 x) = fun x ↦ f (M + 1) x + S (M + 1) x :=
      funext fun x ↦ tendsto_nhds_unique (hlim 1 one_pos x) (hlim (M + 1) M.succ_pos x)
    rw [he]
    have hle {i : ℕ} (h : M ≤ i) : ContDiff ℝ M (f i) := (hf i).of_le (by exact_mod_cast h)
    refine (hle (Nat.le_succ M)).add ?_
    refine contDiff_tsum (N := (M : ℕ∞)) (v := fun _ i ↦ (1 / 2 : ℝ) ^ (M + 1 + i))
      (fun i ↦ (hle (by omega)).sub (hle (by omega))) (fun _ _ ↦ hsum' (M + 1)) fun k i x hk ↦ ?_
    have hk : k ≤ M := by exact_mod_cast hk
    have hle' {i : ℕ} (h : M ≤ i) : ContDiffAt ℝ k (f i) x :=
      ((hle h).of_le (by exact_mod_cast hk)).contDiffAt
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine le_of_eq_of_le (congrArg norm ?_) (hd (M + 1 + i) k (by omega) x)
    exact iteratedDeriv_sub (hle' (by omega)) (hle' (by omega))
  · have h : ‖f (n + 1) x - f 1 x‖ ≤ 1 - (1 / 2) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hd (n + 1) 0 n.succ_pos x
        simp only [iteratedDeriv_zero] at h1
        have h2 := norm_add_le (f (n + 1 + 1) x - f (n + 1) x) (f (n + 1) x - f 1 x)
        rw [sub_add_sub_cancel] at h2
        have h3 : (1 / 2 : ℝ) ^ n = 2 * (1 / 2) ^ (n + 1) := by rw [pow_succ]; ring
        linarith
    exact h.trans (sub_le_self _ (by positivity))

/-- A pointwise limit of functions vanishing off `[0, ε]` has support in `[0, ε]`. -/
private theorem tsupport_subset_of_tendsto {ε : ℝ} {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (hf0 : ∀ n, ∀ x ∉ Icc 0 ε, f n x = 0) (hl : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x))) :
    tsupport f₀ ⊆ Icc 0 ε :=
  closure_minimal (fun x hx ↦ by_contra fun hx' ↦ hx (tendsto_nhds_unique (hl x)
    (tendsto_const_nhds.congr fun n ↦ (hf0 n x hx').symm))) isClosed_Icc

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
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_subset_of_tendsto hf0 hl h)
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

/-- The properties of a kernel and error term preserved by the construction: the `n`-th kernel is
`C^n`, the error term is smooth, and both are supported in `[0, ε - ε / 2 ^ (n + 1)]`. -/
private structure IsStage (ε : ℝ) (n : ℕ) (p : (ℝ → ℝ) × (ℝ → ℝ)) : Prop where
  contDiff_fst : ContDiff ℝ n p.1
  contDiff_snd : ContDiff ℝ ∞ p.2
  fst_eq_zero : ∀ x ∉ Icc 0 (ε - ε / 2 ^ (n + 1)), p.1 x = 0
  snd_eq_zero : ∀ x ∉ Icc 0 (ε - ε / 2 ^ (n + 1)), p.2 x = 0

/-- One step of the construction, with the parameter `b` chosen below `τ` and so small that the
derivatives of order less than `n` of the kernel and the error term move by at most `2 ^ (-n)`. -/
private theorem IsStage.exists_succ {ε : ℝ} (hε : 0 < ε) {n : ℕ} {p : (ℝ → ℝ) × (ℝ → ℝ)}
    (hp : IsStage ε n p) {τ : ℝ} (hτ : 0 < τ) :
    ∃ q : (ℝ → ℝ) × (ℝ → ℝ), IsStage ε (n + 1) q ∧ ∃ b, 0 < b ∧ b ≤ τ ∧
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
      (contDiff_shortConv (n := ⊤) (contDiff_remainder b) hp.contDiff_snd)
  refine ⟨(shortConv δ (kernel δ b) p.1, p.2 + (remainder δ b + shortConv δ (remainder δ b) p.2)),
    ⟨contDiff_shortConv_kernel hδ hb0.ne' hp.contDiff_fst, hp.contDiff_snd.add hR,
      fun x hx ↦ shortConv_eq_zero hδ.le hp.fst_eq_zero (hL ▸ hx), fun x hx ↦ ?_⟩,
    b, hb0, le_of_lt hbτ, rfl, rfl, fun m hm x ↦ ⟨(hb m hm x).1, ?_⟩⟩
  · have h1 : p.2 x = 0 := hp.snd_eq_zero x fun h ↦ hx ⟨h.1, by linarith [h.2]⟩
    have h2 : remainder δ b x = 0 :=
      remainder_eq_zero hδ b fun h ↦ hx ⟨(half_pos hδ).le.trans h.1, h.2.trans hL'⟩
    have h3 : shortConv δ (remainder δ b) p.2 x = 0 :=
      shortConv_eq_zero hδ.le hp.snd_eq_zero (hL ▸ hx)
    simp [h1, h2, h3]
  · have hs : ContDiffAt ℝ m p.2 x := (hp.contDiff_snd.of_le (by exact_mod_cast le_top)).contDiffAt
    have hs' : ContDiffAt ℝ m (remainder δ b + shortConv δ (remainder δ b) p.2) x :=
      (hR.of_le (by exact_mod_cast le_top)).contDiffAt
    rw [iteratedDeriv_add hs hs', add_sub_cancel_left]
    exact (hb m hm x).2

/-- The construction starts from the cut-off fundamental solution of the second derivative. -/
private theorem isStage_zero {ε : ℝ} (hε : 0 < ε) :
    IsStage ε 0 (baseKernel (ε / 2), baseRemainder (ε / 2)) := by
  have hδ := half_pos hε
  have hL : ε - ε / 2 ^ (0 + 1) = ε / 2 := by ring
  refine ⟨contDiff_zero.2 ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have := (contDiff_cutoff (δ := ε / 2) (n := 0)).continuous
    unfold baseKernel
    fun_prop
  · have h1 : ContDiff ℝ ∞ (deriv (cutoff (ε / 2))) := contDiff_deriv_cutoff (n := ⊤)
    exact (contDiff_const.mul h1).add (contDiff_id.mul (contDiff_infty_iff_deriv.1 h1).2)
  · rw [hL] at hx
    exact baseKernel_eq_zero hδ hx
  · rw [hL] at hx
    exact baseRemainder_eq_zero hδ hx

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
        (M : ℝ), ContDiff ℝ ∞ F → (∀ n, ∀ t ∈ Icc 0 ε, ‖stage b F n t‖ ≤ M) →
        (∀ t ∈ Icc 0 ε, Tendsto (fun n ↦ stage b F n t) atTop (𝓝 (Φ t))) →
        ∫ t, g t • Φ t = F 0 + ∫ t, h t • F t := by
  choose next hnext b hb0 hbτ hG hH hd using
    fun (n : ℕ) (p : {p // IsStage ε n p}) ↦ p.property.exists_succ hε (hτ n)
  let s : ∀ n, {p // IsStage ε n p} := fun n ↦ Nat.rec ⟨_, isStage_zero hε⟩
    (fun n p ↦ ⟨next n p, hnext n p⟩) n
  let β n := b n (s n)
  have hs (n : ℕ) : (s (n + 1)).val = next n (s n) := rfl
  obtain ⟨g, hg, hglim, hgb⟩ := exists_contDiff_tendsto (f := fun n ↦ (s n).val.1)
    (fun n ↦ (s n).property.contDiff_fst) fun n m hm x ↦ (hd n (s n) m hm x).1
  obtain ⟨h, hh, hhlim, hhb⟩ := exists_contDiff_tendsto (f := fun n ↦ (s n).val.2)
    (fun n ↦ (s n).property.contDiff_snd.of_le (by exact_mod_cast le_top))
    fun n m hm x ↦ (hd n (s n) m hm x).2
  have hsub (n : ℕ) {x : ℝ} (hx : x ∉ Icc 0 ε) : x ∉ Icc 0 (ε - ε / 2 ^ (n + 1)) := fun h ↦
    hx ⟨h.1, h.2.trans (sub_le_self _ (by positivity))⟩
  have hG0 (n : ℕ) : ∀ x ∉ Icc 0 ε, (s n).val.1 x = 0 :=
    fun x hx ↦ (s n).property.fst_eq_zero x (hsub n hx)
  have hH0 (n : ℕ) : ∀ x ∉ Icc 0 ε, (s n).val.2 x = 0 :=
    fun x hx ↦ (s n).property.snd_eq_zero x (hsub n hx)
  refine ⟨β, g, h, fun n ↦ ⟨hb0 n (s n), hbτ n (s n)⟩, hg, hh,
    tsupport_subset_of_tendsto hG0 hglim, tsupport_subset_of_tendsto hH0 hhlim,
    fun {E} _ _ _ F Φ M hF hM hΦ ↦ ?_⟩
  -- The identity at every finite stage, for all translates.
  have key (n : ℕ) : ∀ {F : ℝ → E}, ContDiff ℝ ∞ F → ∫ x, (s n).val.1 x • stage β F n x =
      F 0 + ∫ x, (s n).val.2 x • F x := by
    induction n with
    | zero => exact fun hF ↦ integral_baseKernel_smul (half_pos hε) (contDiff_infty.1 hF 2)
    | succ n ih =>
      intro F hF
      have hstep := integral_step (δ := ε / 2 ^ (n + 2)) (b := β n) (by positivity)
        (hb0 n (s n)).ne' (s n).property.contDiff_fst.continuous (s n).property.fst_eq_zero
        (s n).property.contDiff_snd.continuous (s n).property.snd_eq_zero hF.continuous
        ((contDiff_stage β hF n).of_le (by exact_mod_cast le_top)) fun t ↦ by
          have := ih (F := fun x ↦ F (x + t)) (hF.comp (contDiff_id.add contDiff_const))
          simpa only [stage_comp_add, zero_add] using this
      rw [hs, hG n (s n), hH n (s n)]
      exact hstep
  -- Pass to the limit under both integrals.
  obtain ⟨M', hM'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ε)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  refine tendsto_nhds_unique
    (tendsto_integral_smul (fun n ↦ (s n).property.contDiff_fst.continuous) hG0 hglim hgb
    (fun n ↦ (contDiff_stage β hF n).continuous) hM hΦ) ?_
  simp_rw [fun n ↦ key n hF]
  exact (tendsto_integral_smul (Θ := fun _ ↦ F) (fun n ↦ (s n).property.contDiff_snd.continuous)
    hH0 hhlim hhb
    (fun _ ↦ hF.continuous) (fun _ ↦ hM') fun t _ ↦ tendsto_const_nhds).const_add _

end TauCeti.DixmierMalliavin
