/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex, Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.Instances.Real.TSupport

/-!
# Basic identities for Mellin transforms

For `0 ≤ a`, the Mellin transform of `(Ioi a).indicator f` is the upper Mellin integral
`∫ u in Ioi a, u ^ (s - 1) • f u`, and it converges exactly when that integrand is integrable
on `Ioi a`. These identities let a Mellin transform be split into tails over `(0, a]` and
`(a, ∞)`.

The substitution `t = e^{-u}` turns the Mellin integrand of `f` at `s` into
`e^{-su} f(e^{-u})` on the whole real line, and the substitution `t ↦ 1/t` relates the Mellin
transform of `t⁻¹ f(t⁻¹)` at `s` to that of `f` at `1 - s`, and exchanges the Mellin integrals
over `(0, 1]` and `(1, ∞)`; the substitution `u = x t` moves their common endpoint `1` to `x`.
Power bounds at `0+` and `+∞` give absolute convergence and holomorphy of these two partial
Mellin integrals.

The Mellin transform reads a function only on `(0, ∞)`, so functions agreeing almost everywhere
there have the same transform, with the same convergence. Kernels extended by zero off `(0, ∞)`
are compared with their unextended forms this way. A finite sum of kernels with absolutely
convergent Mellin transforms at a common parameter can be transformed term by term. A real-power
substitution rescales the parameter, and multiplying the kernel by a complex power shifts it.

## Main results

* `Complex.mellin_zero`: the Mellin transform of the zero function vanishes at every exponent.
* `HasMellin.finsetSum`: finite sums preserve absolute convergence and transform term by term.
* `HasMellin.comp_rpow`, `HasMellin.cpow_smul`: power substitutions and power weights transport
  both convergence and the value of the transform; `HasMellin.comp_sq` is the substitution
  `t ↦ t ^ 2`.
* `MellinConvergent.integrable_smul_cpow_smul`: joint integrability of `g(x) t^{w(x) - 1} φ(t)`
  for integrable `g` and `w` with values on a vertical line of absolute convergence, the
  hypothesis of Fubini's theorem for a vertical integral of a Mellin transform.
* `TauCeti.hasMellin_congr_ae`, `TauCeti.hasMellin_congr`: functions agreeing almost everywhere
  or pointwise on `(0, ∞)` have the same Mellin transform and convergence;
  `TauCeti.mellinConvergent_congr_ae` is the statement for the convergence alone.
* `TauCeti.mellinConvergent_indicator_Ioi_iff`: convergence of the Mellin transform of an
  upper-tail indicator is integrability of the upper Mellin integrand.
* `TauCeti.mellin_indicator_Ioi`, `TauCeti.mellin_indicator_Ici`: the Mellin transform of an
  open or closed upper-tail indicator is the upper Mellin integral.
* `TauCeti.hasMellin_one_Ici`, `TauCeti.mellinConvergent_one_Ici_iff`,
  `TauCeti.mellinConvergent_iff_integrable_exp_smul_comp_exp`,
  `TauCeti.mellin_eq_integral_exp_smul_comp_exp`:
  the Mellin transform of the indicator of `[1, ∞)`, and general functions under `t = e^v`.
* `Complex.hasMellin_cpow_Ioi`: the Mellin transform of `t ^ a` restricted to `(1, ∞)` is
  `-1 / (s + a)` for `Re s + Re a < 0`.
* `TauCeti.norm_mellin_indicator_Ioi_le_integral_rpow_mul_norm`: the norm of the upper Mellin
  integral is bounded by the absolute moment at `Re s`.
* `TauCeti.mellinConvergent_indicator_iff_of_subset_Ioi`,
  `TauCeti.mellin_indicator_of_subset_Ioi`: the same for the indicator of any measurable subset of
  `(0, ∞)`.
* `TauCeti.mellinConvergent_comp_inv_iff`: the Mellin transform of `t ↦ f t⁻¹` converges at `s`
  exactly when that of `f` converges at `-s`.
* `TauCeti.integral_Ioc_cpow_smul_eq_integral_Ioi_comp_inv`,
  `TauCeti.integrableOn_Ioc_cpow_smul_iff_integrableOn_Ioi_comp_inv`: the substitution `t ↦ t⁻¹`
  exchanges the Mellin integrals over `(0, 1]` and `(1, ∞)`, with their absolute convergence.
* `TauCeti.integrableOn_Ioc_cpow_smul_cpow_smul`, `TauCeti.integral_Ioc_cpow_smul_cpow_smul`: for
  `0 < Re (z + w)`, `∫₀¹ t^{z-1} t^w c dt = c / (z + w)`, with absolute convergence.
* `TauCeti.integrableOn_Ioi_cpow_smul_cpow_smul`, `TauCeti.integral_Ioi_cpow_smul_cpow_smul`: for
  `Re (z + w) < 0`, `∫₁^∞ t^{z-1} t^w c dt = -c / (z + w)`, with absolute convergence.
* `MeasureTheory.IntegrableOn.pow_smul_Ioc`, `TauCeti.integrableOn_Ioc_pow_smul_cpow_smul`: on
  `(0, 1]`, `t ^ m f(t)` is integrable for `f` integrable on `(0, 1]`, and so is
  `t ^ m t ^ (-k-α) c` for `k + α < m + 1`.
* `MeasureTheory.IntegrableOn.pow_smul_sub_sum_Ioc`, `TauCeti.integral_Ioc_pow_smul_sub_sum`: on
  `(0, 1]`, `t ^ m` times the remainder after `j` terms of a power sum `∑ a_k t^{-k-α}`,
  `j + α < m + 2`, is integrable when `t ^ m f(t)` is, and its integral subtracts the principal
  parts `a_k / (m + 1 - k - α)`.
* `TauCeti.continuousOn_sum_cpow_smul`, `TauCeti.locallyIntegrableOn_sum_cpow_smul`,
  `TauCeti.locallyIntegrableOn_cpow_smul`: finite power sums `∑_{k<n} t^{w_k} c_k` are continuous
  on `(0, ∞)`, and multiplying by `t^z` keeps local integrability there.
* `TauCeti.intervalIntegral_cpow_smul_cpow_smul`, `TauCeti.intervalIntegral_cpow_smul_sum`: for
  `z + w ≠ 0`, `∫_1^R t^{z-1} t^w c dt = (R^{z+w} - 1)/(z + w) c`, and the same termwise for a
  finite power sum.
* `TauCeti.integral_Ioc_add_integral_Ioi_eq`: moving the common endpoint of
  `∫_{(0,1]} F + ∫_{(1,∞)} G` from `1` to `R > 0` adds `∫_1^R (F - G)`.
* `TauCeti.sum_cpow_smul_cpow_smul_eq_sum_mul_cpow_smul`: rescaling the variable of a finite power
  sum, `∑ t^{w_k} x^{w_k} c_k = ∑ (x t)^{w_k} c_k` for `0 ≤ x`.
* `TauCeti.integrableOn_and_integral_kernel_mul_sum_cpow`: finite power sums against a
  dilated kernel are integrable and evaluate termwise at its convergent Mellin moments.
* `TauCeti.integral_Ioc_cpow_smul_comp_mul_left`, `TauCeti.integral_Ioi_cpow_smul_comp_mul_left`:
  the substitution `u = x t` turns the Mellin integrals of `t ↦ g (x t)` over `(0, 1]` and
  `(1, ∞)` into `x^{-z}` times those of `g` over `(0, x]` and `(x, ∞)`.
* `TauCeti.integrableOn_Ioc_cpow_smul_of_isBigO`, `TauCeti.integrableOn_Ioi_cpow_smul_of_isBigO`,
  `TauCeti.differentiableAt_integral_Ioc_cpow_smul_of_isBigO`,
  `TauCeti.differentiableAt_integral_Ioi_cpow_smul_of_isBigO`: absolute convergence and
  holomorphy of the Mellin integrals over `(0, 1]` and `(1, ∞)` from power bounds.
* `TauCeti.mellinConvergent_indicator_Ioc_of_isBigO`,
  `TauCeti.mellinConvergent_indicator_Ioi_of_isBigO`: the half-planes of convergence of the
  Mellin transforms of the truncations `(Ioc 0 1).indicator f` and `(Ioi 1).indicator f` (DLMF
  Table 2.5.1).
* `TauCeti.integrableOn_Ioc_cpow_smul_of_le`, `TauCeti.continuousOn_integral_Ioc_cpow_smul`:
  absolute convergence and continuity of the Mellin integral over `(0, 1]` on a closed half-plane
  `σ ≤ Re z` where `t ^ (σ - 1) g(t)` is integrable.
* `TauCeti.mellin_ofReal_zero`, `TauCeti.mellinConvergent_ofReal_zero_iff`: at `s = 0` the
  Mellin transform of a real function is the real integral `∫_{(0,∞)} f(x) dx/x`.
* `MellinConvergent.of_support_inter_Ioi_subset_Icc`: for a function vanishing on `(0, ∞)` off a
  compact interval `[a, b]` with `0 < a`, convergence at one exponent gives convergence at every
  exponent.
* `MellinConvergent.locallyIntegrableOn`: a function whose Mellin transform converges at some
  exponent is locally integrable on `(0, ∞)`.
* `MeasureTheory.LocallyIntegrableOn.mellinConvergent_of_isCompact_tsupport_inter_Ioi`,
  `IsCompact.differentiable_mellin_of_tsupport_inter_Ioi`: a function locally integrable on
  `(0, ∞)` with compact positive closed support `tsupport f ∩ Ioi 0` is Mellin convergent at every
  exponent, and the Mellin transform of any function with compact positive closed support is
  entire.
* `IsCompact.exists_norm_mellin_le_mul_exp_of_tsupport_inter_Ioi`: compactness of
  `tsupport f ∩ Ioi 0` gives a bound `C * exp (A * |Re s|)` for the Mellin transform at every `s`.
* `ContinuousLinearMap.map_mellin`: continuous linear maps commute with convergent Mellin
  transforms.
* `TauCeti.mellinConvergent_ofReal_of_support_inter_Ioi_subset_Icc`: a real function vanishing on
  `(0, ∞)` off a compact interval `[a, b]` with `0 < a`, with `x ↦ f x / x` integrable on
  `(0, ∞)`, converges at every exponent.
* `TauCeti.mellinConvergent_iff_integrable_exp_smul`, `TauCeti.mellin_eq_integral_exp_smul`:
  absolute convergence and value of the Mellin transform in logarithmic coordinates.
* `TauCeti.mellinConvergent_inv_smul_comp_inv`, `TauCeti.mellin_inv_smul_comp_inv`: the Mellin
  transform of `t⁻¹ f(t⁻¹)` at `s` is that of `f` at `1 - s`.
* `TauCeti.mellin_sub_eq_of_one_div`: if `f (1 / t) = (ε t^k) • g(t)` on `(0, ∞)`, then
  `mellin f (k - z) = ε • mellin g z`.
* `TauCeti.mellinConvergent_conj_iff`, `TauCeti.mellin_conj`: the Mellin transform of
  `t ↦ conj (f t)` at `s` is the conjugate of that of `f` at `conj s`, with the same convergence.
* `TauCeti.intervalIntegral_mul_exp_comp_exp`: logarithmic coordinates turn a finite real Mellin
  integral into an exponentially weighted integral.
* `MeasureTheory.AEStronglyMeasurable.cpow_smul`: multiplication by a power of `x` preserves
  a.e.-strong measurability.
-/

public section

open Set MeasureTheory Complex ComplexConjugate

/-- The Mellin transform of a finite sum is the sum of the individual transforms, with
absolute convergence. -/
theorem HasMellin.finsetSum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : Finset ι} {f : ι → ℝ → E} {s : ℂ} {m : ι → E}
    (h : ∀ i ∈ t, HasMellin (f i) s (m i)) :
    HasMellin (fun x ↦ ∑ i ∈ t, f i x) s (∑ i ∈ t, m i) := by
  have hi i (hit : i ∈ t) := (h i hit).1
  refine ⟨?_, ?_⟩
  · simpa only [MellinConvergent, IntegrableOn, Finset.smul_sum] using integrable_finsetSum t hi
  · simp only [mellin, Finset.smul_sum, integral_finsetSum t hi]
    exact Finset.sum_congr rfl fun i hit ↦ (h i hit).2

/-- Substituting `t ^ a` for `t` with `a ≠ 0` transports an absolutely convergent Mellin
transform at `s / a` to one at `s`, with its value scaled by `|a|⁻¹`. -/
theorem HasMellin.comp_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {s : ℂ} {a : ℝ} {m : E} (h : HasMellin f (s / a) m) (ha : a ≠ 0) :
    HasMellin (fun t ↦ f (t ^ a)) s (|a|⁻¹ • m) :=
  ⟨(MellinConvergent.comp_rpow ha).mpr h.1, (mellin_comp_rpow f s a).trans (congrArg _ h.2)⟩

/-- Substituting `t ^ 2` for `t` transports an absolutely convergent Mellin transform at `s / 2`
to one at `s`, with its value halved. -/
theorem HasMellin.comp_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {s : ℂ} {m : E} (h : HasMellin f (s / 2) m) :
    HasMellin (fun t ↦ f (t ^ 2)) s ((2⁻¹ : ℝ) • m) := by
  have h2 : HasMellin f (s / ((2 : ℝ) : ℂ)) m := by rwa [ofReal_ofNat]
  simpa only [Real.rpow_two, abs_two] using h2.comp_rpow two_ne_zero

/-- Weighting a kernel by `t ^ a` shifts its absolutely convergent Mellin transform from
`s + a` to `s`, without changing its value. -/
theorem HasMellin.cpow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {s a : ℂ} {m : E} (h : HasMellin f (s + a) m) :
    HasMellin (fun t ↦ (t : ℂ) ^ a • f t) s m :=
  ⟨MellinConvergent.cpow_smul.mpr h.1, (mellin_cpow_smul f s a).trans h.2⟩

/-- **Fubini criterion on a vertical line.** If the Mellin transform of `φ` converges absolutely at
`s`, `g` is integrable and `w` is a measurable function with values on the vertical line through
`s`, then `(x, t) ↦ g(x) t^{w(x) - 1} φ(t)` is integrable on the product with `(0, ∞)`. -/
theorem MellinConvergent.integrable_smul_cpow_smul {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [MeasurableSpace X] {μ : Measure X} {φ : ℝ → E} {s : ℂ}
    (hφ : MellinConvergent φ s) {g : X → ℂ} (hg : Integrable g μ) {w : X → ℂ}
    (hw : Measurable w) (hre : ∀ x, (w x).re = s.re) :
    Integrable (fun p : X × ℝ ↦ g p.1 • (p.2 : ℂ) ^ (w p.1 - 1) • φ p.2)
      (μ.prod (volume.restrict (Ioi 0))) := by
  have hpos : ∀ᵐ p : X × ℝ ∂μ.prod (volume.restrict (Ioi 0)), 0 < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  -- the integrand is an integrable product times `t^{w(x) - s}`, which has norm `1`
  refine ((hg.smul_prod hφ).bdd_smul 1 (φ := fun p : X × ℝ ↦ (p.2 : ℂ) ^ (w p.1 - s))
    (by fun_prop : Measurable fun p : X × ℝ ↦ (p.2 : ℂ) ^ (w p.1 - s)).aestronglyMeasurable
    ?_).congr ?_
  · filter_upwards [hpos] with p hp
    simp [norm_cpow_eq_rpow_re_of_pos hp, hre]
  · filter_upwards [hpos] with p hp
    rw [Pi.smul_apply', smul_comm, ← sub_add_sub_cancel (w p.1) s 1,
      cpow_add _ _ (ofReal_ne_zero.2 hp.ne'), mul_smul]

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Mellin transform of the zero function vanishes at every exponent. -/
@[simp, to_fun (attr := simp) _root_.Complex.mellin_fun_zero]
theorem _root_.Complex.mellin_zero (s : ℂ) : mellin (0 : ℝ → E) s = 0 := by
  simp [mellin]

/-- Functions that agree almost everywhere on `(0, ∞)` have the same Mellin transform,
with the same convergence. -/
theorem hasMellin_congr_ae {f g : ℝ → E} (h : f =ᵐ[volume.restrict (Ioi 0)] g) {s : ℂ} {m : E} :
    HasMellin f s m ↔ HasMellin g s m := by
  have h' := h.mono fun t ht ↦ congrArg (fun z : E ↦ (t : ℂ) ^ (s - 1) • z) ht
  simp only [HasMellin, MellinConvergent, IntegrableOn, mellin,
    integrable_congr h', integral_congr_ae h']

/-- Convergence of the Mellin transform only depends on the values almost everywhere on
`(0, ∞)`. -/
theorem mellinConvergent_congr_ae {f g : ℝ → E} (h : f =ᵐ[volume.restrict (Ioi 0)] g) {s : ℂ} :
    MellinConvergent f s ↔ MellinConvergent g s :=
  ⟨fun hf ↦ ((hasMellin_congr_ae h).1 ⟨hf, rfl⟩).1, fun hg ↦ ((hasMellin_congr_ae h).2 ⟨hg, rfl⟩).1⟩

/-- Functions that agree on `(0, ∞)` have the same Mellin transform, with the same convergence. -/
theorem hasMellin_congr {f g : ℝ → E} (h : EqOn f g (Ioi 0)) {s : ℂ} {m : E} :
    HasMellin f s m ↔ HasMellin g s m :=
  hasMellin_congr_ae (h.eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioi))

/-- For a measurable `s ⊆ (0, ∞)`, the Mellin transform of `s.indicator f` converges exactly when
the Mellin integrand of `f` is integrable on `s`. -/
theorem mellinConvergent_indicator_iff_of_subset_Ioi {f : ℝ → E} {s : Set ℝ}
    (hs : MeasurableSet s) (hs0 : s ⊆ Ioi 0) {z : ℂ} :
    MellinConvergent (s.indicator f) z ↔ IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • f t) s := by
  simp_rw [MellinConvergent, ← indicator_smul, integrableOn_indicator_iff hs.nullMeasurableSet,
    inter_eq_left.mpr hs0]

/-- For a measurable `s ⊆ (0, ∞)`, the Mellin transform of `s.indicator f` is the Mellin integral
of `f` over `s`. -/
theorem mellin_indicator_of_subset_Ioi (f : ℝ → E) {s : Set ℝ} (hs : MeasurableSet s)
    (hs0 : s ⊆ Ioi 0) (z : ℂ) :
    mellin (s.indicator f) z = ∫ t : ℝ in s, (t : ℂ) ^ (z - 1) • f t := by
  simp_rw [mellin, ← indicator_smul, setIntegral_indicator hs, inter_eq_right.mpr hs0]

/-- For `0 ≤ a`, the Mellin transform of `(Ioi a).indicator f` converges at `s` exactly when the
upper Mellin integrand `u ^ (s - 1) • f u` is integrable on `Ioi a`. -/
theorem mellinConvergent_indicator_Ioi_iff {f : ℝ → E} {a : ℝ} (ha : 0 ≤ a) {s : ℂ} :
    MellinConvergent ((Ioi a).indicator f) s ↔
      IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • f u) (Ioi a) :=
  mellinConvergent_indicator_iff_of_subset_Ioi measurableSet_Ioi (Ioi_subset_Ioi ha)

/-- For `0 ≤ a`, the Mellin transform of `(Ioi a).indicator f` is the upper Mellin integral of
`f` over `Ioi a`. -/
theorem mellin_indicator_Ioi (f : ℝ → E) {a : ℝ} (ha : 0 ≤ a) (s : ℂ) :
    mellin ((Ioi a).indicator f) s = ∫ (u : ℝ) in Ioi a, (u : ℂ) ^ (s - 1) • f u :=
  mellin_indicator_of_subset_Ioi f measurableSet_Ioi (Ioi_subset_Ioi ha) s

/-- The Mellin transform of a power `t ^ a` restricted to `(1, ∞)`: for `Re s + Re a < 0` it
converges at `s`, with value `-1 / (s + a)`. The restriction to `(0, 1]` is Mathlib's
`hasMellin_cpow_Ioc`. -/
theorem _root_.Complex.hasMellin_cpow_Ioi (a : ℂ) {s : ℂ} (hs : s.re + a.re < 0) :
    HasMellin ((Ioi 1).indicator (fun t ↦ (t : ℂ) ^ a : ℝ → ℂ)) s (-1 / (s + a)) := by
  have hp : (s - 1 + a).re < -1 := by
    simp only [add_re, sub_re, one_re]
    linarith
  have heq : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1 + a))
      (fun t ↦ (t : ℂ) ^ (s - 1) • (t : ℂ) ^ a) (Ioi 1) := fun t (ht : 1 < t) ↦
    cpow_add _ _ (ofReal_ne_zero.2 (one_pos.trans ht).ne')
  refine ⟨(mellinConvergent_indicator_Ioi_iff zero_le_one).2
    ((integrableOn_Ioi_cpow_of_lt hp one_pos).congr_fun heq measurableSet_Ioi), ?_⟩
  rw [mellin_indicator_Ioi _ zero_le_one, ← setIntegral_congr_fun measurableSet_Ioi heq,
    integral_Ioi_cpow_of_lt hp one_pos, ofReal_one, one_cpow]
  congr 1
  ring

/-- The Mellin transform of the indicator of `[1, ∞)` converges absolutely at every `s` with
`s.re < 0`, with value `-1 / s`. -/
theorem hasMellin_one_Ici {s : ℂ} (hs : s.re < 0) :
    HasMellin ((Ici (1 : ℝ)).indicator (fun _ ↦ 1 : ℝ → ℂ)) s (-1 / s) := by
  have hs' : s.re + (0 : ℂ).re < 0 := by
    rw [zero_re, add_zero]; exact hs
  have hH := hasMellin_cpow_Ioi (0 : ℂ) hs'
  have hfun : (Ici (1 : ℝ)).indicator (fun _ ↦ 1 : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioi 0)] (Ioi (1 : ℝ)).indicator fun t ↦ (t : ℂ) ^ (0 : ℂ) := by
    simp only [Complex.cpow_zero]
    exact (indicator_ae_eq_of_ae_eq_set Ioi_ae_eq_Ici.symm).filter_mono ae_restrict_le
  exact (hasMellin_congr_ae hfun).2 (by simpa only [add_zero] using hH)

/-- The Mellin transform of the indicator of `[1, ∞)` converges absolutely at `s` exactly when
`s.re < 0`. -/
theorem mellinConvergent_one_Ici_iff {s : ℂ} :
    MellinConvergent ((Ici (1 : ℝ)).indicator (fun _ ↦ 1 : ℝ → ℂ)) s ↔ s.re < 0 := by
  refine ⟨fun h ↦ ?_, fun hs ↦ (hasMellin_one_Ici hs).1⟩
  by_contra hs
  rw [mellinConvergent_indicator_iff_of_subset_Ioi measurableSet_Ici
    (Ici_subset_Ioi.mpr zero_lt_one)] at h
  have hR : IntegrableOn (fun t : ℝ ↦ t ^ (s.re - 1)) (Ici 1) := by
    refine IntegrableOn.congr_fun (Integrable.norm h) (fun t ht ↦ ?_) measurableSet_Ici
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    simp only [smul_eq_mul, mul_one, norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re]
  have hIoi : IntegrableOn (fun t : ℝ ↦ t ^ (s.re - 1)) (Ioi 1) :=
    hR.congr_set_ae Ioi_ae_eq_Ici
  exact (not_lt.mpr (show -1 ≤ s.re - 1 by linarith [not_lt.mp hs]))
    ((integrableOn_Ioi_rpow_iff zero_lt_one).mp hIoi)

/-- On a measurable subset of the positive half-line the absolute moment at `Re s`
bounds the norm of the corresponding Mellin integral. -/
theorem norm_mellin_indicator_le_integral_rpow_mul_norm (f : ℝ → E) {u : Set ℝ}
    (hu : MeasurableSet u) (hu₀ : u ⊆ Ioi 0) (s : ℂ) :
    ‖mellin (u.indicator f) s‖ ≤ ∫ t in u, t ^ (s.re - 1) * ‖f t‖ := by
  rw [mellin_indicator_of_subset_Ioi _ hu hu₀]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun hu fun t ht ↦ ?_
  rw [norm_smul, norm_cpow_eq_rpow_re_of_pos (hu₀ ht), sub_re, one_re]

/-- Bound the norm of a truncated Mellin transform by the absolute moment at `Re s`.
On the imaginary axis this is the `dt / t` mass of the kernel's norm above the cutoff. -/
theorem norm_mellin_indicator_Ioi_le_integral_rpow_mul_norm (f : ℝ → E) {r : ℝ} (hr : 0 ≤ r)
    (s : ℂ) : ‖mellin ((Ioi r).indicator f) s‖ ≤ ∫ t in Ioi r, t ^ (s.re - 1) * ‖f t‖ :=
  norm_mellin_indicator_le_integral_rpow_mul_norm f measurableSet_Ioi (Ioi_subset_Ioi hr) s

/-- The Mellin transform of an upper closed-ray indicator equals the upper Mellin integral.
The boundary point has measure zero; the cutoff may be zero. -/
theorem mellin_indicator_Ici (f : ℝ → E) {a : ℝ} (ha : 0 ≤ a) (s : ℂ) :
    mellin ((Ici a).indicator f) s = ∫ (u : ℝ) in Ioi a, (u : ℂ) ^ (s - 1) • f u := by
  rw [← mellin_indicator_Ioi f ha s]
  simp only [mellin]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (indicator_ae_eq_of_ae_eq_set (f := f)
    (Ioi_ae_eq_Ici (a := a)))] with t ht
  rw [ht]

/-- The Mellin integral of `t ↦ f t⁻¹` converges absolutely at `s` exactly when that of `f`
converges absolutely at `-s`; this is the convergence companion of `mellin_comp_inv`. -/
theorem mellinConvergent_comp_inv_iff (f : ℝ → E) (s : ℂ) :
    MellinConvergent (fun t ↦ f t⁻¹) s ↔ MellinConvergent f (-s) := by
  have hs : s / ((-1 : ℝ) : ℂ) = -s := by push_cast; ring
  simpa only [Real.rpow_neg_one, hs] using
    MellinConvergent.comp_rpow (f := f) (s := s) (a := -1) (by norm_num)

/-- Restricting `t ↦ f t⁻¹` to `(1, ∞)` and substituting `t⁻¹` restricts `f` to `(0, 1)`. -/
private theorem indicator_Ioi_one_comp_inv {F : Type*} [Zero F] (f : ℝ → F) :
    (fun t : ℝ ↦ (Ioi 1).indicator (fun u ↦ f u⁻¹) t⁻¹) = (Ioo 0 1).indicator f := by
  ext t
  rcases lt_or_ge 0 t with ht | ht
  · simp only [indicator_apply, mem_Ioi, mem_Ioo, inv_inv, one_lt_inv₀ ht, ht, true_and]
  · rw [indicator_of_notMem fun h ↦ (inv_nonpos.mpr ht).not_gt (zero_lt_one.trans h),
      indicator_of_notMem fun (h : t ∈ Ioo 0 1) ↦ ht.not_gt h.1]

/-- The substitution `t ↦ t⁻¹` exchanges the Mellin integrals over `(0, 1]` and `(1, ∞)`:
`∫₀¹ t^{z-1} f(t) dt = ∫₁^∞ t^{-z-1} f(t⁻¹) dt`. -/
theorem integral_Ioc_cpow_smul_eq_integral_Ioi_comp_inv (f : ℝ → E) (z : ℂ) :
    ∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (z - 1) • f t = ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (-z - 1) • f t⁻¹ := by
  rw [integral_Ioc_eq_integral_Ioo, ← mellin_indicator_of_subset_Ioi f measurableSet_Ioo
    Ioo_subset_Ioi_self, ← indicator_Ioi_one_comp_inv, mellin_comp_inv,
    mellin_indicator_Ioi _ zero_le_one]

/-- The substitution `t ↦ t⁻¹` exchanges absolute convergence of the Mellin integrals over
`(0, 1]` and `(1, ∞)`. -/
theorem integrableOn_Ioc_cpow_smul_iff_integrableOn_Ioi_comp_inv (f : ℝ → E) (z : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • f t) (Ioc 0 1) ↔
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-z - 1) • f t⁻¹) (Ioi 1) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo, ← mellinConvergent_indicator_iff_of_subset_Ioi
    measurableSet_Ioo Ioo_subset_Ioi_self, ← indicator_Ioi_one_comp_inv,
    ← mellinConvergent_indicator_Ioi_iff zero_le_one, mellinConvergent_comp_inv_iff]

/-- For `0 < Re (z + w)`, the function `t ↦ t^{z-1} t^w c` is integrable on `(0, 1]`. -/
theorem integrableOn_Ioc_cpow_smul_cpow_smul {z w : ℂ} (hzw : 0 < (z + w).re) (c : E) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • ((t : ℂ) ^ w • c)) (Ioc 0 1) := by
  have h := ((mellinConvergent_indicator_iff_of_subset_Ioi measurableSet_Ioc
    Ioc_subset_Ioi_self).mp (hasMellin_cpow_Ioc w (by rwa [← add_re])).1).smul_const c
  simpa only [smul_assoc, IntegrableOn] using h

/-- For `0 < Re (z + w)`, `∫₀¹ t^{z-1} t^w c dt = c / (z + w)`. -/
theorem integral_Ioc_cpow_smul_cpow_smul [CompleteSpace E] {z w : ℂ}
    (hzw : 0 < (z + w).re) (c : E) :
    ∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (z - 1) • ((t : ℂ) ^ w • c) = (z + w)⁻¹ • c := by
  have h := (hasMellin_cpow_Ioc w (s := z) (by rwa [← add_re])).2
  rw [mellin_indicator_of_subset_Ioi _ measurableSet_Ioc Ioc_subset_Ioi_self] at h
  simp_rw [← smul_assoc]
  rw [integral_smul_const, h, one_div]

/-- On `(1, ∞)`, the product `t^{z-1} t^w c` is `t^{z-1+w} c`. -/
private theorem eqOn_Ioi_cpow_smul_cpow_smul (z w : ℂ) (c : E) :
    EqOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • ((t : ℂ) ^ w • c))
      (fun t : ℝ ↦ (t : ℂ) ^ (z - 1 + w) • c) (Ioi 1) := fun t (ht : 1 < t) ↦ by
  simp only [smul_smul, cpow_add _ _ (ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne')]

/-- For `Re (z + w) < 0`, the function `t ↦ t^{z-1} t^w c` is integrable on `(1, ∞)`. -/
theorem integrableOn_Ioi_cpow_smul_cpow_smul {z w : ℂ} (hzw : (z + w).re < 0) (c : E) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • ((t : ℂ) ^ w • c)) (Ioi 1) := by
  have hre : (z - 1 + w).re < -1 := by
    simp only [add_re, sub_re, one_re] at hzw ⊢
    linarith
  exact IntegrableOn.congr_fun ((integrableOn_Ioi_cpow_of_lt hre one_pos).smul_const c)
    (eqOn_Ioi_cpow_smul_cpow_smul z w c).symm measurableSet_Ioi

/-- For `Re (z + w) < 0`, `∫₁^∞ t^{z-1} t^w c dt = -c / (z + w)`. -/
theorem integral_Ioi_cpow_smul_cpow_smul [CompleteSpace E] {z w : ℂ}
    (hzw : (z + w).re < 0) (c : E) :
    ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (z - 1) • ((t : ℂ) ^ w • c) = -((z + w)⁻¹ • c) := by
  have hre : (z - 1 + w).re < -1 := by
    simp only [add_re, sub_re, one_re] at hzw ⊢
    linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (eqOn_Ioi_cpow_smul_cpow_smul z w c),
    integral_smul_const, integral_Ioi_cpow_of_lt hre one_pos, ← neg_smul]
  congr 1
  simp [show z - 1 + w + 1 = z + w by ring, neg_div]

/-- If `f` is integrable on `(0, 1]`, then so is `t ^ m f(t)`. -/
theorem _root_.MeasureTheory.IntegrableOn.pow_smul_Ioc {f : ℝ → E} (hf : IntegrableOn f (Ioc 0 1))
    (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ m • f t) (Ioc 0 1) := by
  refine hf.bdd_smul 1
    (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) ^ m).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_pow, norm_real, Real.norm_of_nonneg ht.1.le]
  exact pow_le_one₀ ht.1.le ht.2

/-- Near `0`, `t ^ m t ^ (-k-α) c` is integrable on `(0, 1]` for `k + α < m + 1`. -/
theorem integrableOn_Ioc_pow_smul_cpow_smul {α : ℝ} {m k : ℕ} (hkm : (k : ℝ) + α < m + 1)
    (c : E) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ m • ((t : ℂ) ^ (-((k : ℂ) + α)) • c)) (Ioc 0 1) := by
  refine (integrableOn_Ioc_cpow_smul_cpow_smul (z := (m : ℂ) + 1) (w := -((k : ℂ) + α))
    (by simp only [add_re, neg_re, natCast_re, ofReal_re, one_re]; linarith) c).congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioc
  simp only [add_sub_cancel_right, cpow_natCast]

/-- Near `0`, if `t ^ m f(t)` is integrable on `(0, 1]`, then so is `t ^ m` times the remainder
after `j` terms, `j + α < m + 2`. -/
theorem _root_.MeasureTheory.IntegrableOn.pow_smul_sub_sum_Ioc {α : ℝ} {f : ℝ → E} {a : ℕ → E}
    {m : ℕ}
    (h₀ : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ m • f t) (Ioc 0 1)) {j : ℕ}
    (hj : (j : ℝ) + α < m + 2) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ m •
      (f t - ∑ k ∈ Finset.range j, (t : ℂ) ^ (-((k : ℂ) + α)) • a k)) (Ioc 0 1) := by
  simp_rw [smul_sub, Finset.smul_sum]
  refine h₀.sub (integrable_finsetSum _ fun k hk ↦ integrableOn_Ioc_pow_smul_cpow_smul ?_ (a k))
  have hk : (k : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.mp hk
  linarith

/-- Near `0`, integrating `t ^ m` times the remainder after `j` terms, `j + α < m + 2`, over
`(0, 1]` subtracts from `∫₀¹ tᵐ f(t) dt` the principal parts `a_k / (m + 1 - k - α)`, `k < j`. -/
theorem integral_Ioc_pow_smul_sub_sum [CompleteSpace E] {α : ℝ} {f : ℝ → E} {a : ℕ → E}
    {m : ℕ}
    (h₀ : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ m • f t) (Ioc 0 1)) {j : ℕ}
    (hj : (j : ℝ) + α < m + 2) :
    ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ m •
        (f t - ∑ k ∈ Finset.range j, (t : ℂ) ^ (-((k : ℂ) + α)) • a k) =
      (∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ m • f t) -
        ∑ k ∈ Finset.range j, ((m : ℂ) + 1 - ((k : ℂ) + α))⁻¹ • a k := by
  have hk {k : ℕ} (hk : k ∈ Finset.range j) : (k : ℝ) + α < m + 1 := by
    have hk : (k : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.mp hk
    linarith
  have hint (k : ℕ) (hk' : k ∈ Finset.range j) :=
    integrableOn_Ioc_pow_smul_cpow_smul (hk hk') (a k)
  simp_rw [smul_sub (_ : ℂ) (f _), Finset.smul_sum]
  rw [integral_sub h₀ (integrable_finsetSum _ hint), integral_finsetSum _ hint]
  refine congrArg _ (Finset.sum_congr rfl fun k hk' ↦ ?_)
  -- each subtracted term integrates to its principal part
  have h := integral_Ioc_cpow_smul_cpow_smul (z := (m : ℂ) + 1) (w := -((k : ℂ) + α))
    (by simp only [add_re, neg_re, natCast_re, ofReal_re, one_re]; linarith [hk hk']) (a k)
  simpa only [add_sub_cancel_right, cpow_natCast, ← sub_eq_add_neg] using h

/-! ### Finite power sums and the split point -/

/-- The function `t ↦ ∑_{k<n} t^{w_k} c_k` is continuous on `(0, ∞)`. -/
theorem continuousOn_sum_cpow_smul (w : ℕ → ℂ) (c : ℕ → E) (n : ℕ) :
    ContinuousOn (fun t : ℝ ↦ ∑ k ∈ Finset.range n, (t : ℂ) ^ w k • c k) (Ioi 0) :=
  continuousOn_finsetSum _ fun _ _ _ ht ↦
    ((continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))).smul
      continuousAt_const).continuousWithinAt

/-- The function `t ↦ ∑_{k<n} t^{w_k} c_k` is locally integrable on `(0, ∞)`. -/
theorem locallyIntegrableOn_sum_cpow_smul (w : ℕ → ℂ) (c : ℕ → E) (n : ℕ) :
    LocallyIntegrableOn (fun t : ℝ ↦ ∑ k ∈ Finset.range n, (t : ℂ) ^ w k • c k) (Ioi 0) :=
  (continuousOn_sum_cpow_smul w c n).locallyIntegrableOn measurableSet_Ioi

/-- The function `t ↦ t^z • g t` is locally integrable on `(0, ∞)` when `g` is. -/
theorem locallyIntegrableOn_cpow_smul {g : ℝ → E} (hg : LocallyIntegrableOn g (Ioi 0))
    (z : ℂ) : LocallyIntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ z • g t) (Ioi 0) :=
  hg.continuousOn_smul isOpen_Ioi.isLocallyClosed fun _ ht ↦
    (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))).continuousWithinAt

/-- Moving the common endpoint of `∫_{(0,1]} F + ∫_{(1,∞)} G` from `1` to `R > 0` adds
`∫_1^R (F - G)`. -/
theorem integral_Ioc_add_integral_Ioi_eq {F G : ℝ → E}
    (hF : LocallyIntegrableOn F (Ioi 0)) (hG : LocallyIntegrableOn G (Ioi 0))
    (hF1 : IntegrableOn F (Ioc 0 1)) (hG1 : IntegrableOn G (Ioi 1)) {R : ℝ} (hR : 0 < R) :
    (∫ t in Ioc 0 R, F t) + ∫ t in Ioi R, G t =
      (∫ t in Ioc 0 1, F t) + (∫ t in Ioi 1, G t) + ∫ t in (1 : ℝ)..R, (F t - G t) := by
  have hsub : uIcc 1 R ⊆ Ioi 0 := fun t ht ↦
    (lt_min one_pos hR).trans_le (by simpa only [uIcc, mem_Icc] using ht.1)
  have hFi := (hF.integrableOn_compact_subset hsub isCompact_uIcc).intervalIntegrable
  have hGc := hG.integrableOn_compact_subset hsub isCompact_uIcc
  have hGR : IntegrableOn G (Ioi R) := (hGc.union hG1).mono_set fun t ht ↦ by
    by_cases h1 : 1 < t
    · exact Or.inr h1
    · exact Or.inl ⟨min_le_of_right_le (le_of_lt ht), le_max_of_le_left (not_lt.mp h1)⟩
  rw [← intervalIntegral.integral_of_le hR.le, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hF1) hFi,
    ← intervalIntegral.integral_interval_add_Ioi' hGc.intervalIntegrable hGR,
    intervalIntegral.integral_sub hFi hGc.intervalIntegrable]
  abel

/-- `∫_1^R t^{z-1} t^w c dt = (R^{z+w} - 1)/(z + w) c` for `R > 0` and `z + w ≠ 0`. -/
theorem intervalIntegral_cpow_smul_cpow_smul [CompleteSpace E] {z w : ℂ} (hzw : z + w ≠ 0)
    {R : ℝ} (hR : 0 < R) (c : E) :
    ∫ t in (1 : ℝ)..R, (t : ℂ) ^ (z - 1) • ((t : ℂ) ^ w • c) =
      ((z + w)⁻¹ * ((R : ℂ) ^ (z + w) - 1)) • c := by
  have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • ((t : ℂ) ^ w • c))
      (fun t : ℝ ↦ (t : ℂ) ^ (z + w - 1) • c) (uIcc 1 R) := fun t ht ↦ by
    have ht0 : (t : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (ne_of_mem_of_not_mem ht (notMem_uIcc_of_lt one_pos hR))
    simp only [smul_smul, ← cpow_add _ _ ht0]
    ring_nf
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul_const,
    integral_cpow (Or.inr ⟨fun h ↦ hzw (by linear_combination h), notMem_uIcc_of_lt one_pos hR⟩)]
  simp only [sub_add_cancel, ofReal_one, one_cpow]
  rw [div_eq_inv_mul]

/-- `∫_1^R t^{z-1} ∑_{k<n} t^{w_k} c_k dt = ∑_{k<n} (R^{z+w_k} - 1)/(z + w_k) c_k`. -/
theorem intervalIntegral_cpow_smul_sum [CompleteSpace E] {z : ℂ} {w : ℕ → ℂ} {n : ℕ}
    (hzw : ∀ k < n, z + w k ≠ 0) {R : ℝ} (hR : 0 < R) (c : ℕ → E) :
    ∫ t in (1 : ℝ)..R, (t : ℂ) ^ (z - 1) • ∑ k ∈ Finset.range n, (t : ℂ) ^ w k • c k =
      ∑ k ∈ Finset.range n, ((z + w k)⁻¹ * ((R : ℂ) ^ (z + w k) - 1)) • c k := by
  simp_rw [Finset.smul_sum]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ ?_]
  · exact Finset.sum_congr rfl fun k hk ↦
      intervalIntegral_cpow_smul_cpow_smul (hzw k (Finset.mem_range.mp hk)) hR (c k)
  · refine ((locallyIntegrableOn_cpow_smul (locallyIntegrableOn_cpow_smul
      (locallyIntegrableOn_const (c k)) (w k)) (z - 1)).integrableOn_compact_subset
      (fun t (ht : t ∈ uIcc 1 R) ↦ ?_) isCompact_uIcc).intervalIntegrable
    exact (lt_min one_pos hR).trans_le ht.1

/-- Rescaling the variable of a finite power sum: for `0 ≤ x`,
`∑_{k<n} t^{w_k} x^{w_k} c_k = ∑_{k<n} (x t)^{w_k} c_k`. -/
theorem sum_cpow_smul_cpow_smul_eq_sum_mul_cpow_smul {x : ℝ} (hx : 0 ≤ x) (w : ℕ → ℂ)
    (c : ℕ → E) (n : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range n, (t : ℂ) ^ w k • (x : ℂ) ^ w k • c k =
      ∑ k ∈ Finset.range n, ((x * t : ℝ) : ℂ) ^ w k • c k :=
  Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, ofReal_mul, ofReal_mul_cpow hx, mul_comm]

/-! ### Rescaling the variable -/

/-- **Mellin moments of a dilated kernel.** If the Mellin transform of `f` converges at `α s`
for each `s < N` and `x > 0`, then the dilated kernel `f(xt)` is integrable on `(0, ∞)` against
`∑_{s<N} c_s t^{α_s - 1}`, and the integral is `∑_{s<N} x^{-α_s} 𝓜f(α_s) c_s`.
Mellin convergence includes a.e. strong measurability of each weighted kernel. -/
theorem integrableOn_and_integral_kernel_mul_sum_cpow {f : ℝ → ℂ} {x : ℝ} {α c : ℕ → ℂ} {N : ℕ}
    (hM : ∀ s < N, MellinConvergent f (α s))
    (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => f (x * t) * ∑ s ∈ Finset.range N, c s * (t : ℂ) ^ (α s - 1))
      (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), f (x * t) * ∑ s ∈ Finset.range N, c s * (t : ℂ) ^ (α s - 1) =
        ∑ s ∈ Finset.range N, (x : ℂ) ^ (-α s) • (mellin f (α s) * c s) := by
  have hterm (s : ℕ) (hs : s ∈ Finset.range N) :
      IntegrableOn (fun t : ℝ => f (x * t) * (c s * (t : ℂ) ^ (α s - 1))) (Ioi 0) ∧
        ∫ t in Ioi (0 : ℝ), f (x * t) * (c s * (t : ℂ) ^ (α s - 1)) =
          (x : ℂ) ^ (-α s) • (mellin f (α s) * c s) := by
    have hM : MellinConvergent (fun t => f (x * t)) (α s) := (MellinConvergent.comp_mul_left hx).2
      (hM s (Finset.mem_range.1 hs))
    have heq : (fun t : ℝ => f (x * t) * (c s * (t : ℂ) ^ (α s - 1))) =
        fun t : ℝ => c s * ((t : ℂ) ^ (α s - 1) • f (x * t)) := by
      ext t
      rw [smul_eq_mul]
      ring
    rw [heq]
    refine ⟨hM.const_mul (c s), ?_⟩
    rw [integral_const_mul, ← mellin, mellin_comp_mul_left _ _ hx, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [Finset.mul_sum]
  refine ⟨integrable_finsetSum _ fun s hs => (hterm s hs).1, ?_⟩
  rw [integral_finsetSum _ fun s hs => (hterm s hs).1]
  exact Finset.sum_congr rfl fun s hs => (hterm s hs).2



/-- Rescaling the argument multiplies the Mellin integrand by a power: for `x > 0`,
`t^{z-1} g(xt) = (x^{-z} x) ((xt)^{z-1} g(xt))`. -/
private theorem cpow_smul_comp_mul_left (g : ℝ → E) (z : ℂ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (t : ℂ) ^ (z - 1) • g (x * t) =
      ((x : ℂ) ^ (-z) * x) • (((x * t : ℝ) : ℂ) ^ (z - 1) • g (x * t)) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have : (x : ℂ) ^ z ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hx0)
  rw [smul_smul, ofReal_mul, ofReal_mul_cpow hx.le, cpow_neg, cpow_sub _ _ hx0, cpow_one]
  congr 1
  field_simp

/-- The factor `x^{-z} x` of `cpow_smul_comp_mul_left` absorbs the Jacobian `x⁻¹` of the
substitution `u = x t`. -/
private theorem cpow_neg_mul_smul_inv_smul (z : ℂ) {x : ℝ} (hx : x ≠ 0) (v : E) :
    ((x : ℂ) ^ (-z) * x) • (x⁻¹ • v) = (x : ℂ) ^ (-z) • v := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  field_simp

/-- For `x > 0`, the Mellin integral over `(0, 1]` of `t ↦ g (x t)` is `x^{-z}` times the Mellin
integral of `g` over `(0, x]`. -/
theorem integral_Ioc_cpow_smul_comp_mul_left (g : ℝ → E) (z : ℂ) {x : ℝ} (hx : 0 < x) :
    ∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (z - 1) • g (x * t) =
      (x : ℂ) ^ (-z) • ∫ u : ℝ in Ioc 0 x, (u : ℂ) ^ (z - 1) • g u := by
  rw [setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ cpow_smul_comp_mul_left g z hx t,
    integral_smul, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ (u : ℂ) ^ (z - 1) • g u) hx.ne',
    mul_zero, mul_one, intervalIntegral.integral_of_le hx.le,
    cpow_neg_mul_smul_inv_smul z hx.ne']

/-- For `x > 0`, the Mellin integral over `(1, ∞)` of `t ↦ g (x t)` is `x^{-z}` times the Mellin
integral of `g` over `(x, ∞)`. -/
theorem integral_Ioi_cpow_smul_comp_mul_left (g : ℝ → E) (z : ℂ) {x : ℝ} (hx : 0 < x) :
    ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (z - 1) • g (x * t) =
      (x : ℂ) ^ (-z) • ∫ u : ℝ in Ioi x, (u : ℂ) ^ (z - 1) • g u := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ cpow_smul_comp_mul_left g z hx t,
    integral_smul, integral_comp_mul_left_Ioi (fun u : ℝ ↦ (u : ℂ) ^ (z - 1) • g u) 1 hx,
    mul_one, cpow_neg_mul_smul_inv_smul z hx.ne']

/-! ### Mellin integrals over `(0, 1]` and `(1, ∞)` from power bounds -/

section Truncated

open Filter Asymptotics
open scoped Topology

variable {g : ℝ → E}

omit [NormedSpace ℂ E] in
/-- The restriction of `g` to `(0, 1]` keeps the Mellin hypotheses of `g` at `0+` and has every
power decay at `+∞`. -/
private theorem indicator_Ioc_mellin_hyp (hg : LocallyIntegrableOn g (Ioi 0)) {b : ℝ}
    (hg0 : g =O[𝓝[>] 0] (· ^ (-b))) (a : ℝ) :
    LocallyIntegrableOn ((Ioc 0 1).indicator g) (Ioi 0) ∧
      (Ioc 0 1).indicator g =O[atTop] (· ^ (-a)) ∧
      (Ioc 0 1).indicator g =O[𝓝[>] 0] (· ^ (-b)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed] at hg ⊢
    exact fun k hk hkc ↦ (hg k hk hkc).indicator measurableSet_Ioc
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 1] with t ht
    exact (indicator_of_notMem (fun (h : t ∈ Ioc 0 1) ↦ ht.not_ge h.2) g).symm
  · refine hg0.congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (indicator_of_mem (Ioo_subset_Ioc_self ht) g).symm

omit [NormedSpace ℂ E] in
/-- The restriction of `g` to `(1, ∞)` keeps the Mellin hypotheses of `g` at `+∞` and has every
power bound at `0+`. -/
private theorem indicator_Ioi_mellin_hyp (hg : LocallyIntegrableOn g (Ioi 0)) {a : ℝ}
    (hg1 : g =O[atTop] (· ^ (-a))) (b : ℝ) :
    LocallyIntegrableOn ((Ioi 1).indicator g) (Ioi 0) ∧
      (Ioi 1).indicator g =O[atTop] (· ^ (-a)) ∧
      (Ioi 1).indicator g =O[𝓝[>] 0] (· ^ (-b)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed] at hg ⊢
    exact fun k hk hkc ↦ (hg k hk hkc).indicator measurableSet_Ioi
  · refine hg1.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 1] with t ht
    exact (indicator_of_mem ht g).symm
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (indicator_of_notMem (fun (h : 1 < t) ↦ ht.2.not_gt h) g).symm

/-- The Mellin integral over `(0, 1]` converges absolutely on `b < Re z` when the function is
locally integrable on `(0, ∞)` and `O(t^{-b})` as `t → 0+`. -/
theorem integrableOn_Ioc_cpow_smul_of_isBigO (hg : LocallyIntegrableOn g (Ioi 0)) {b : ℝ}
    (hg0 : g =O[𝓝[>] 0] (· ^ (-b))) {z : ℂ} (hz : b < z.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • g t) (Ioc 0 1) := by
  obtain ⟨h₁, h₂, h₃⟩ := indicator_Ioc_mellin_hyp hg hg0 (z.re + 1)
  exact (mellinConvergent_indicator_iff_of_subset_Ioi measurableSet_Ioc Ioc_subset_Ioi_self).mp
    (mellinConvergent_of_isBigO_rpow h₁ h₂ (lt_add_one _) h₃ hz)

/-- The Mellin integral over `(1, ∞)` converges absolutely on `Re z < a` when the function is
locally integrable on `(0, ∞)` and `O(t^{-a})` as `t → +∞`. -/
theorem integrableOn_Ioi_cpow_smul_of_isBigO (hg : LocallyIntegrableOn g (Ioi 0)) {a : ℝ}
    (hg1 : g =O[atTop] (· ^ (-a))) {z : ℂ} (hz : z.re < a) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • g t) (Ioi 1) := by
  obtain ⟨h₁, h₂, h₃⟩ := indicator_Ioi_mellin_hyp hg hg1 (z.re - 1)
  exact (mellinConvergent_indicator_iff_of_subset_Ioi measurableSet_Ioi
    (Ioi_subset_Ioi zero_le_one)).mp (mellinConvergent_of_isBigO_rpow h₁ h₂ hz h₃ (sub_one_lt _))

/-- **DLMF Table 2.5.1, first row.** If `f` is locally integrable on `(0, ∞)` and
`f(t) = O(t^α)` as `t → 0+`, the Mellin transform of the truncation `f₁ = (Ioc 0 1).indicator f`
converges absolutely on `Re z > -α`. -/
theorem mellinConvergent_indicator_Ioc_of_isBigO {f : ℝ → E} (hf : LocallyIntegrableOn f (Ioi 0))
    {α : ℝ} (hf0 : f =O[𝓝[>] 0] (· ^ α)) {z : ℂ} (hz : -α < z.re) :
    MellinConvergent ((Ioc 0 1).indicator f) z :=
  (mellinConvergent_indicator_iff_of_subset_Ioi measurableSet_Ioc Ioc_subset_Ioi_self).mpr
    (integrableOn_Ioc_cpow_smul_of_isBigO hf (by rwa [neg_neg]) hz)

/-- **DLMF Table 2.5.1, second row.** If `f` is locally integrable on `(0, ∞)` and
`f(t) = O(t^{-b})` as `t → +∞`, the Mellin transform of the truncation
`f₂ = (Ioi 1).indicator f` converges absolutely on `Re z < b`. -/
theorem mellinConvergent_indicator_Ioi_of_isBigO {f : ℝ → E} (hf : LocallyIntegrableOn f (Ioi 0))
    {b : ℝ} (hf1 : f =O[atTop] (· ^ (-b))) {z : ℂ} (hz : z.re < b) :
    MellinConvergent ((Ioi 1).indicator f) z :=
  (mellinConvergent_indicator_Ioi_iff zero_le_one).mpr
    (integrableOn_Ioi_cpow_smul_of_isBigO hf hf1 hz)

/-- The Mellin integral over `(0, 1]` is holomorphic on `b < Re z` when the function is locally
integrable on `(0, ∞)` and `O(t^{-b})` as `t → 0+`. -/
theorem differentiableAt_integral_Ioc_cpow_smul_of_isBigO (hg : LocallyIntegrableOn g (Ioi 0))
    {b : ℝ} (hg0 : g =O[𝓝[>] 0] (· ^ (-b))) {z : ℂ} (hz : b < z.re) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (w - 1) • g t) z := by
  obtain ⟨h₁, h₂, h₃⟩ := indicator_Ioc_mellin_hyp hg hg0 (z.re + 1)
  have h := mellin_differentiableAt_of_isBigO_rpow h₁ h₂ (lt_add_one _) h₃ hz
  rwa [show mellin ((Ioc 0 1).indicator g) = _ from
    funext (mellin_indicator_of_subset_Ioi g measurableSet_Ioc Ioc_subset_Ioi_self)] at h

/-- If `t ^ (σ - 1) g(t)` is integrable on `(0, 1]`, then `g` is a.e. strongly measurable there,
since the weight vanishes nowhere on `(0, 1]`, and for `σ ≤ Re z` the Mellin integrand at `z` is
dominated by `‖t ^ (σ - 1) g(t)‖`. -/
private theorem aestronglyMeasurable_and_norm_cpow_smul_le {σ : ℝ}
    (hσ : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((σ : ℂ) - 1) • g t) (Ioc 0 1)) :
    AEStronglyMeasurable g (volume.restrict (Ioc 0 1)) ∧
      ∀ z : ℂ, σ ≤ z.re → ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 1),
        ‖(t : ℂ) ^ (z - 1) • g t‖ ≤ ‖(t : ℂ) ^ ((σ : ℂ) - 1) • g t‖ := by
  refine ⟨(aestronglyMeasurable_fun_smul_iff₀ (by fun_prop : Measurable fun t : ℝ ↦
    (t : ℂ) ^ ((σ : ℂ) - 1)).aestronglyMeasurable ?_).mp hσ.aestronglyMeasurable, fun z hz ↦ ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr ht.1.ne'))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, ht1⟩
    rw [norm_smul, norm_smul, norm_cpow_eq_rpow_re_of_pos ht0,
      norm_cpow_eq_rpow_re_of_pos ht0, sub_re, sub_re, ofReal_re, one_re]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)) (norm_nonneg _)

/-- The Mellin integral over `(0, 1]` converges absolutely on the closed half-plane `σ ≤ Re z`
when it does at `σ`: there `‖t ^ (z - 1) g(t)‖ ≤ ‖t ^ (σ - 1) g(t)‖`. -/
theorem integrableOn_Ioc_cpow_smul_of_le {σ : ℝ}
    (hσ : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((σ : ℂ) - 1) • g t) (Ioc 0 1)) {z : ℂ}
    (hz : σ ≤ z.re) : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • g t) (Ioc 0 1) :=
  hσ.norm.mono' ((by fun_prop : Measurable fun t : ℝ ↦ (t : ℂ) ^ (z - 1)).aestronglyMeasurable.smul
    (aestronglyMeasurable_and_norm_cpow_smul_le hσ).1)
    ((aestronglyMeasurable_and_norm_cpow_smul_le hσ).2 z hz)

/-- The Mellin integral over `(0, 1]` is continuous on the closed half-plane `σ ≤ Re z` when
`t ^ (σ - 1) g(t)` is integrable on `(0, 1]`: there `‖t ^ (z - 1) g(t)‖ ≤ ‖t ^ (σ - 1) g(t)‖`. -/
theorem continuousOn_integral_Ioc_cpow_smul {σ : ℝ}
    (hσ : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((σ : ℂ) - 1) • g t) (Ioc 0 1)) :
    ContinuousOn (fun z : ℂ ↦ ∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (z - 1) • g t) {z | σ ≤ z.re} := by
  refine continuousOn_of_dominated (fun z hz ↦ (integrableOn_Ioc_cpow_smul_of_le hσ hz).1)
    (fun z hz ↦ (aestronglyMeasurable_and_norm_cpow_smul_le hσ).2 z hz) hσ.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact ((continuous_id.sub continuous_const).const_cpow
    (Or.inl (ofReal_ne_zero.mpr ht.1.ne'))).continuousOn.smul continuousOn_const

/-- The Mellin integral over `(1, ∞)` is holomorphic on `Re z < a` when the function is locally
integrable on `(0, ∞)` and `O(t^{-a})` as `t → +∞`. -/
theorem differentiableAt_integral_Ioi_cpow_smul_of_isBigO (hg : LocallyIntegrableOn g (Ioi 0))
    {a : ℝ} (hg1 : g =O[atTop] (· ^ (-a))) {z : ℂ} (hz : z.re < a) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (w - 1) • g t) z := by
  obtain ⟨h₁, h₂, h₃⟩ := indicator_Ioi_mellin_hyp hg hg1 (z.re - 1)
  have h := mellin_differentiableAt_of_isBigO_rpow h₁ h₂ hz h₃ (sub_one_lt _)
  rwa [show mellin ((Ioi 1).indicator g) = _ from
    funext (mellin_indicator_Ioi g zero_le_one)] at h

end Truncated

/-- For a real function `f`, the Mellin transform of `f` at `0` is the real integral
`∫_{(0,∞)} f(x) dx/x`. -/
theorem mellin_ofReal_zero (f : ℝ → ℝ) :
    mellin (fun x ↦ (f x : ℂ)) 0 = ((∫ x in Ioi 0, f x / x : ℝ) : ℂ) := by
  rw [mellin, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp [cpow_neg_one, div_eq_inv_mul]

/-- For a real function `f`, absolute convergence of the Mellin transform at `0` is
integrability of `x ↦ f x / x` on `(0, ∞)`. -/
theorem mellinConvergent_ofReal_zero_iff (f : ℝ → ℝ) :
    MellinConvergent (fun x ↦ (f x : ℂ)) 0 ↔ IntegrableOn (fun x ↦ f x / x) (Ioi 0) := by
  rw [MellinConvergent, integrableOn_congr_fun (g := fun x ↦ ((f x / x : ℝ) : ℂ))
    (fun x _ ↦ by simp [cpow_neg_one, div_eq_inv_mul]) measurableSet_Ioi]
  exact (Integrable.iff_ofReal (𝕜 := ℂ)).symm

private lemma exp_smul_cpow_smul_comp_neg (f : ℝ → E) (s : ℂ) (u : ℝ) :
    Real.exp (-1 * u) • ((Real.exp (-1 * u) : ℂ) ^ (s - 1) • f (Real.exp (-1 * u))) =
      cexp (-s * u) • f (Real.exp (-u)) := by
  rw [neg_one_mul, ← Complex.coe_smul, smul_smul, ofReal_exp,
    cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp (by simp [Real.pi_pos])
      (by simp [Real.pi_nonneg]), ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Under the substitution `t = e^{-u}`, absolute Mellin convergence of `f` at `s` is
integrability of `u ↦ e^{-su} f(e^{-u})` on the real line. -/
theorem mellinConvergent_iff_integrable_exp_smul (f : ℝ → E) (s : ℂ) :
    MellinConvergent f s ↔ Integrable (fun u : ℝ ↦ cexp (-s * u) • f (Real.exp (-u))) := by
  rw [MellinConvergent, ← integrable_comp_exp,
    ← integrable_comp_mul_left_iff _ (neg_ne_zero.mpr one_ne_zero)]
  simp only [exp_smul_cpow_smul_comp_neg]

/-- At a real parameter the logarithmic change of variables uses a real exponential weight. -/
theorem mellinConvergent_ofReal_iff_integrable_exp_smul (f : ℝ → E) (c : ℝ) :
    MellinConvergent f c ↔ Integrable (fun u : ℝ ↦ Real.exp (-c * u) • f (Real.exp (-u))) := by
  rw [mellinConvergent_iff_integrable_exp_smul]
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← ofReal_exp, Complex.coe_smul]

/-- Absolute Mellin convergence gives integrability of the power-weighted function
in logarithmic coordinates. -/
theorem _root_.MellinConvergent.integrable_exp_neg_rpow_smul {f : ℝ → E} {c : ℝ}
    (hf : MellinConvergent f c) :
    Integrable (fun u ↦ Real.exp (-u) ^ c • f (Real.exp (-u))) := by
  simpa only [← Real.exp_mul, neg_mul, mul_comm c] using
    (mellinConvergent_ofReal_iff_integrable_exp_smul f c).1 hf

/-- At a real parameter, absolute Mellin convergence of `f` at `c` is integrability of
`u ↦ e^{cu} f(e^u)` on the real line. -/
theorem mellinConvergent_ofReal_iff_integrable_exp_smul_comp_exp (f : ℝ → E) (c : ℝ) :
    MellinConvergent f c ↔ Integrable (fun u : ℝ ↦ Real.exp (c * u) • f (Real.exp u)) := by
  rw [mellinConvergent_ofReal_iff_integrable_exp_smul]
  exact ⟨fun h ↦ by simpa using h.comp_neg, fun h ↦ by simpa using h.comp_neg⟩

/-- The Mellin transform in logarithmic coordinates: `𝓜f(s) = ∫_ℝ e^{-su} f(e^{-u}) du`. -/
theorem mellin_eq_integral_exp_smul (f : ℝ → E) (s : ℂ) :
    mellin f s = ∫ u : ℝ, cexp (-s * u) • f (Real.exp (-u)) := by
  calc mellin f s = ∫ x : ℝ, Real.exp x • ((Real.exp x : ℂ) ^ (s - 1) • f (Real.exp x)) :=
        (integral_comp_exp _).symm
    _ = ∫ u : ℝ, Real.exp (-1 * u) •
          ((Real.exp (-1 * u) : ℂ) ^ (s - 1) • f (Real.exp (-1 * u))) := by
        have h := Measure.integral_comp_mul_left
          (fun x : ℝ ↦ Real.exp x • ((Real.exp x : ℂ) ^ (s - 1) • f (Real.exp x))) (-1)
        rw [inv_neg, inv_one, abs_neg, abs_one, one_smul] at h
        exact h.symm
    _ = _ := by simp only [exp_smul_cpow_smul_comp_neg]

/-- Under the substitution `t = e^v`, absolute Mellin convergence of `f` at `s` is
integrability of `v ↦ e^{sv} f(e^v)` on the real line. -/
theorem mellinConvergent_iff_integrable_exp_smul_comp_exp (f : ℝ → E) (s : ℂ) :
    MellinConvergent f s ↔ Integrable (fun v : ℝ ↦ cexp (s * v) • f (Real.exp v)) := by
  have hfun : (fun v : ℝ ↦ cexp (-s * ((-1 * v : ℝ) : ℂ)) • f (Real.exp (-(-1 * v)))) =
      fun v : ℝ ↦ cexp (s * v) • f (Real.exp v) := by
    funext v
    simp only [neg_neg, ofReal_neg, neg_mul, mul_neg, one_mul]
  rw [mellinConvergent_iff_integrable_exp_smul, ← hfun]
  exact (integrable_comp_mul_left_iff
    (fun u : ℝ ↦ cexp (-s * u) • f (Real.exp (-u))) (R := (-1 : ℝ)) (by norm_num)).symm

/-- The Mellin transform in logarithmic coordinates `t = e^v`:
`𝓜f(s) = ∫_ℝ e^{sv} f(e^v) dv`. -/
theorem mellin_eq_integral_exp_smul_comp_exp (f : ℝ → E) (s : ℂ) :
    mellin f s = ∫ v : ℝ, cexp (s * v) • f (Real.exp v) := by
  rw [mellin_eq_integral_exp_smul,
    ← integral_neg_eq_self (fun u : ℝ ↦ cexp (-s * u) • f (Real.exp (-u)))]
  have hfun : (fun v : ℝ ↦ cexp (-s * ((-v : ℝ) : ℂ)) • f (Real.exp (-(-v)))) =
      fun v : ℝ ↦ cexp (s * v) • f (Real.exp v) := by
    funext v
    simp only [neg_neg, ofReal_neg, neg_mul, mul_neg]
  rw [hfun]

/-- If the Mellin transform of `f` converges absolutely at `1 - s`, then that of
`t ↦ t⁻¹ f(t⁻¹)` converges absolutely at `s`. -/
theorem mellinConvergent_inv_smul_comp_inv {f : ℝ → E} {s : ℂ}
    (hf : MellinConvergent f (1 - s)) :
    MellinConvergent (fun t : ℝ ↦ (t : ℂ)⁻¹ • f t⁻¹) s := by
  have hi : MellinConvergent (fun t ↦ f t⁻¹) (s - 1) :=
    (mellinConvergent_comp_inv_iff f (s - 1)).mpr (by rwa [neg_sub])
  simpa only [cpow_neg_one] using
    (MellinConvergent.cpow_smul (f := fun t ↦ f t⁻¹) (s := s) (a := -1)).mpr
      (by rwa [← sub_eq_add_neg])

/-- The Mellin transform of `t ↦ t⁻¹ f(t⁻¹)` at `s` is the Mellin transform of `f` at
`1 - s`. -/
theorem mellin_inv_smul_comp_inv (f : ℝ → E) (s : ℂ) :
    mellin (fun t : ℝ ↦ (t : ℂ)⁻¹ • f t⁻¹) s = mellin f (1 - s) := by
  have h := mellin_cpow_smul (fun t ↦ f t⁻¹) s (-1)
  simp only [cpow_neg_one] at h
  rw [h, mellin_comp_inv, neg_add, neg_neg, ← sub_eq_neg_add]

/-- Substituting `t ↦ 1 / t` in a Mellin transform: if `f (1 / t) = (ε t^k) • g(t)` for `0 < t`,
then `mellin f (k - z) = ε • mellin g z`. No convergence hypothesis is needed. -/
theorem mellin_sub_eq_of_one_div {f g : ℝ → E} {ε : ℂ} {k : ℝ}
    (h : ∀ t : ℝ, 0 < t → f (1 / t) = (ε * ↑(t ^ k)) • g t) (z : ℂ) :
    mellin f (k - z) = ε • mellin g z := by
  have h' : mellin (fun t ↦ f t⁻¹) (-(k - z)) =
      mellin (fun t ↦ ε • ((t : ℂ) ^ (k : ℂ) • g t)) (-(k - z)) := by
    rw [mellin, mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [← one_div, h t ht, ofReal_cpow ht.le, mul_smul]
  rw [← neg_neg (k - z : ℂ), ← mellin_comp_inv, h', mellin_const_smul, mellin_cpow_smul,
    neg_sub, sub_add_cancel]

/-- On `(0, ∞)` the Mellin integrand of `t ↦ conj (f t)` at `s` is the conjugate of the Mellin
integrand of `f` at `conj s`. -/
private theorem cpow_sub_one_mul_conj {t : ℝ} (ht : 0 ≤ t) (f : ℝ → ℂ) (s : ℂ) :
    (t : ℂ) ^ (s - 1) • conj (f t) = conj ((t : ℂ) ^ (conj s - 1) • f t) := by
  rw [smul_eq_mul, smul_eq_mul, map_mul, ← ofReal_cpow_conj ht, map_sub, map_one, conj_conj]

/-- The Mellin integral of `t ↦ conj (f t)` converges absolutely at `s` exactly when that of `f`
converges absolutely at `conj s`. -/
theorem mellinConvergent_conj_iff (f : ℝ → ℂ) (s : ℂ) :
    MellinConvergent (fun t ↦ conj (f t)) s ↔ MellinConvergent f (conj s) := by
  rw [MellinConvergent, integrableOn_congr_fun (fun t ht ↦ cpow_sub_one_mul_conj
    (le_of_lt ht) f s) measurableSet_Ioi]
  exact LinearIsometryEquiv.integrable_comp_iff conjLIE

/-- The Mellin transform of `t ↦ conj (f t)` at `s` is the conjugate of the Mellin transform of
`f` at `conj s`. -/
theorem mellin_conj (f : ℝ → ℂ) (s : ℂ) :
    mellin (fun t ↦ conj (f t)) s = conj (mellin f (conj s)) := by
  rw [mellin, mellin, ← integral_conj]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ cpow_sub_one_mul_conj (le_of_lt ht) f s

/-- Logarithmic coordinates convert a finite Mellin integral to an exponentially weighted
integral. The identity holds in either orientation. -/
theorem intervalIntegral_mul_exp_comp_exp (f : ℝ → ℝ) (a b θ : ℝ) :
    (∫ u in a..b, f (Real.exp u) * Real.exp (-θ * u)) =
      ∫ y in Real.exp a..Real.exp b, f y * y ^ (-(θ + 1)) := by
  refine Eq.trans (intervalIntegral.integral_congr ?_) <|
    intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (g := fun y ↦ f y * y ^ (-(θ + 1))) Real.continuous_exp.continuousOn
      (fun u _ ↦ Real.hasDerivAt_exp u) (fun u _ ↦ (Real.exp_pos u).le)
  intro u _
  simp only [Function.comp_apply, smul_eq_mul, ← Real.exp_mul, mul_left_comm (Real.exp u),
    ← Real.exp_add]
  ring_nf

/-- If `g` is a.e.-strongly measurable, so is `x ↦ x^z • g x`, for every complex exponent `z` and
every measure on `ℝ`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.cpow_smul {g : ℝ → E} {μ : Measure ℝ}
    (hg : AEStronglyMeasurable g μ) (z : ℂ) :
    AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ z • g x) μ :=
  (by fun_prop : Measurable fun x : ℝ ↦ (x : ℂ) ^ z).aestronglyMeasurable.smul hg

end TauCeti

/-- A function vanishing on `(0, ∞)` off a compact interval `[a, b]` with `0 < a`, whose Mellin
transform converges absolutely at one exponent, converges absolutely at every exponent. -/
theorem MellinConvergent.of_support_inter_Ioi_subset_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {a b : ℝ} (ha : 0 < a)
    (hf : Function.support f ∩ Ioi 0 ⊆ Icc a b)
    {s₀ : ℂ} (h : MellinConvergent f s₀) (s : ℂ) : MellinConvergent f s := by
  have hc : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s - s₀)) (Icc a b) := fun t ht ↦
    (continuousAt_ofReal_cpow_const _ _ (Or.inr (ha.trans_le ht.1).ne')).continuousWithinAt
  have hsub : Icc a b ⊆ Ioi 0 := fun t ht ↦ ha.trans_le ht.1
  have hI := (IntegrableOn.mono_set h hsub).continuousOn_smul hc isCompact_Icc
  refine ((integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Icc).mp hI).of_forall_sdiff_eq_zero
    measurableSet_Ioi fun t ht ↦ ?_
  · rw [smul_smul, ← cpow_add _ _ (ofReal_ne_zero.mpr (ha.trans_le ht.1).ne'), sub_add_sub_cancel]
  · rw [Function.notMem_support.mp fun h ↦ ht.2 (hf ⟨h, ht.1⟩), smul_zero]

/-- A function locally integrable on `(0, ∞)` whose positive closed support `tsupport f ∩ Ioi 0`
is compact is Mellin convergent at every exponent. -/
theorem MeasureTheory.LocallyIntegrableOn.mellinConvergent_of_isCompact_tsupport_inter_Ioi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E}
    (hf : LocallyIntegrableOn f (Ioi 0)) (hc : IsCompact (tsupport f ∩ Ioi 0)) (s : ℂ) :
    MellinConvergent f s :=
  mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1) hf
    (hc.eventuallyEq_zero_atTop_of_tsupport_inter_Ioi.trans_isBigO
      (Asymptotics.isBigO_zero _ _)) (by linarith)
    (hc.eventuallyEq_zero_nhdsGT_of_tsupport_inter_Ioi.trans_isBigO
      (Asymptotics.isBigO_zero _ _)) (by linarith)

/-- A function whose Mellin transform converges at some exponent is locally integrable on
`(0, ∞)`. -/
theorem MellinConvergent.locallyIntegrableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {s : ℂ} (h : MellinConvergent f s) : LocallyIntegrableOn f (Ioi 0) :=
  (TauCeti.locallyIntegrableOn_cpow_smul (IntegrableOn.locallyIntegrableOn h) (1 - s)).congr <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ht)
    rw [← mul_smul, ← Complex.cpow_add _ _ this, show 1 - s + (s - 1) = 0 by ring,
      Complex.cpow_zero, one_smul]

/-- The integrals `∫_s t^{z-1} φ(t) dt`, for all `z` at once, are those of a function which is
locally integrable on `(0, ∞)` and equals `φ` or `0` at each point: if one of the integrals
converges then `s.indicator φ` is locally integrable on `(0, ∞)`. Otherwise all integrals vanish. -/
theorem TauCeti.exists_locallyIntegrableOn_setIntegral_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (φ : ℝ → E) {s : Set ℝ}
    (hs : MeasurableSet s) :
    ∃ ψ : ℝ → E, LocallyIntegrableOn ψ (Ioi 0) ∧ (∀ t, ‖ψ t‖ ≤ ‖φ t‖) ∧ (∀ t ∉ s, ψ t = 0) ∧
      ∀ z : ℂ, ∫ t in s, (t : ℂ) ^ (z - 1) • ψ t = ∫ t in s, (t : ℂ) ^ (z - 1) • φ t := by
  by_cases h : ∃ z : ℂ, IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • φ t) s
  · obtain ⟨z, hz⟩ := h
    refine ⟨s.indicator φ, ?_, norm_indicator_le_norm_self φ, fun t ht ↦ indicator_of_notMem ht φ,
      fun w ↦ setIntegral_congr_fun hs fun t ht ↦ by simp only [indicator_of_mem ht]⟩
    apply MellinConvergent.locallyIntegrableOn (s := z)
    simp_rw [MellinConvergent, ← indicator_smul]
    exact ((integrable_indicator_iff hs).mpr hz).integrableOn
  · refine ⟨0, locallyIntegrableOn_zero, by simp, by simp, fun z ↦ ?_⟩
    rw [integral_undef fun hz ↦ h ⟨z, hz⟩]
    simp

/-- The Mellin transform of a function with compact positive closed support is entire. If `f` is not
locally integrable on `(0, ∞)`, then no `t ↦ t ^ (s - 1) • f t` is integrable there, so the Mellin
transform is the zero function. -/
theorem IsCompact.differentiable_mellin_of_tsupport_inter_Ioi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E}
    (hc : IsCompact (tsupport f ∩ Ioi 0)) : Differentiable ℂ (mellin f) := by
  by_cases hf : LocallyIntegrableOn f (Ioi 0)
  · exact fun s ↦
      mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1) hf
        (hc.eventuallyEq_zero_atTop_of_tsupport_inter_Ioi.trans_isBigO
          (Asymptotics.isBigO_zero _ _)) (by linarith)
        (hc.eventuallyEq_zero_nhdsGT_of_tsupport_inter_Ioi.trans_isBigO
          (Asymptotics.isBigO_zero _ _)) (by linarith)
  · rw [show mellin f = 0 from funext fun s ↦ integral_undef fun h ↦
      hf (MellinConvergent.locallyIntegrableOn (s := s) h)]
    exact differentiable_const 0

/-- The Mellin transform of a function with compact positive closed support grows at most
exponentially in `|Re s|`, uniformly in `Im s`. The bound holds even when the defining integral
diverges, in which case its value is zero. -/
theorem IsCompact.exists_norm_mellin_le_mul_exp_of_tsupport_inter_Ioi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E}
    (hc : IsCompact (tsupport f ∩ Ioi 0)) :
    ∃ A C : ℝ, 0 ≤ A ∧ 1 ≤ C ∧ ∀ s : ℂ, ‖mellin f s‖ ≤ C * Real.exp (A * |s.re|) := by
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuousOn
    (Real.continuousOn_log.mono fun _ hx ↦ mem_compl_singleton_iff.mpr (mem_Ioi.mp hx.2).ne')
  let C := ∫ u : ℝ, ‖f (Real.exp (-u))‖
  refine ⟨|A|, max 1 C, abs_nonneg _, le_max_left _ _, fun s ↦ ?_⟩
  by_cases hi : MellinConvergent f s
  · have hi₀ := hi.locallyIntegrableOn.mellinConvergent_of_isCompact_tsupport_inter_Ioi hc 0
    have hint : Integrable (fun u : ℝ ↦ f (Real.exp (-u))) := by
      simpa using (TauCeti.mellinConvergent_iff_integrable_exp_smul f 0).mp hi₀
    rw [TauCeti.mellin_eq_integral_exp_smul]
    refine (norm_integral_smul_le_of_support_subset (K := Real.exp (|A| * |s.re|)) hint
      Subset.rfl fun u hu ↦ ?_).trans ?_
    · have hlog := hA _ ⟨subset_tsupport f (Function.mem_support.mpr hu),
        mem_Ioi.mpr (Real.exp_pos (-u))⟩
      rw [Real.log_exp, norm_neg, Real.norm_eq_abs] at hlog
      rw [Complex.norm_exp, re_mul_ofReal, neg_re]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hlog.trans (le_abs_self A)) (abs_nonneg _)
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.exp_pos _).le
  · rw [MellinConvergent, IntegrableOn] at hi
    rw [mellin, integral_undef hi, norm_zero]
    positivity

/-- A continuous linear map commutes with the Mellin transform of a function whose Mellin
transform converges. -/
theorem ContinuousLinearMap.map_mellin {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (L : E →L[ℂ] F)
    {f : ℝ → E}
    {s : ℂ} (hf : MellinConvergent f s) : L (mellin f s) = mellin (fun t ↦ L (f t)) s := by
  rw [mellin, mellin, ← L.integral_comp_comm hf]
  simp only [map_smul]

namespace TauCeti

/-- A real function vanishing on `(0, ∞)` off a compact interval `[a, b]` with `0 < a`, with
`x ↦ f x / x` integrable on `(0, ∞)`, is Mellin convergent at every exponent. -/
theorem mellinConvergent_ofReal_of_support_inter_Ioi_subset_Icc {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hf : Function.support f ∩ Ioi 0 ⊆ Icc a b)
    (hfi : IntegrableOn (fun x ↦ f x / x) (Ioi 0)) (s : ℂ) :
    MellinConvergent (fun x ↦ (f x : ℂ)) s :=
  ((mellinConvergent_ofReal_zero_iff f).mpr hfi).of_support_inter_Ioi_subset_Icc ha
    (by simpa only [Function.support, ne_eq, ofReal_eq_zero] using hf) s

end TauCeti
