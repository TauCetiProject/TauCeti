/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The integral Grönwall inequality with an integrable kernel

Let `β` be integrable and almost everywhere nonnegative on `[a, b]`, and let `u` satisfy
`u s ≤ α + ∫ₐˢ β u` at almost every `s ∈ [a, b]`, with `β u` integrable there. Then
`u t ≤ α exp (∫ₐᵗ β)` at every `t ∈ [a, b]` where the inequality itself holds
(`TauCeti.le_mul_exp_integral_of_le_add_integral_mul`); in particular at every `t ∈ [a, b]` if it
holds everywhere there. If moreover `0 ≤ α` and `∫ₐᵇ β ≤ B`, then `u t ≤ α exp B`
(`TauCeti.le_mul_exp_of_le_add_integral_mul`). The backward form, with `∫ₜᵇ` in place of `∫ₐᵗ`, is
`TauCeti.le_mul_exp_integral_of_le_add_integral_mul_rev`, and
`TauCeti.le_mul_exp_abs_integral_of_le_add_abs_integral_mul` combines the two on either side of a
base point. The kernel need not be bounded, nor `u` continuous.

For a function `v(t) = c - ∫ₐᵗ h` with `h ≤ Λ v` almost everywhere on `(a, b)` and a constant
rate `Λ` of either sign, `exp (Λ a) v(a) ≤ exp (Λ b) v(b)`
(`TauCeti.exp_mul_mul_le_exp_mul_mul_sub_integral`).

Energy estimates for evolution equations produce such a recurrence with a constant kernel
`K ≥ 0`. For an integrable `φ` with `φ s ≤ c + K ∫ₐˢ φ` at almost every `s ∈ [a, b]`, the bound
takes the closed form `φ t ≤ c exp (K (t - a))` (`TauCeti.le_mul_exp_of_le_add_mul_integral`).
This corollary asks `φ` itself to be integrable. The forward form needs only `K φ` integrable,
which is weaker when `K = 0`. For a curve `e r = e a + ∫ₐʳ g` in a normed space with
`‖g‖ ≤ c + K ‖e‖` almost everywhere, it gives `‖e s‖ ≤ (‖e a‖ + c (s - a)) exp (K (s - a))`
(`TauCeti.norm_le_add_mul_mul_exp_of_eq_add_integral`); this bounds the error of a linearization
along a solution of an integral equation.

In an energy estimate `y t + D t ≤ c + ∫ₐᵗ β y` with a nonnegative continuous dissipation term
`D`, the dissipation can be kept on the left: `y t + D t ≤ c exp (∫ₐᵗ β)` at almost every `t`
(`TauCeti.ae_add_le_mul_exp`).

The sign of the kernel matters: `u ≡ 1/2`, `β ≡ -1` and `α = 1` satisfy the hypothesis on
`[0, 1]`, yet `1/2 > e^{-1}`.

This is the estimate behind uniqueness and the bounds for linear Carathéodory systems.

## References

* E. A. Coddington, N. Levinson, *Theory of Ordinary Differential Equations*, Chapter 1.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Appendix B.2.
-/

public section

open Set MeasureTheory Real

namespace TauCeti

/-- **Grönwall's inequality with an integrable kernel.** Let `β` be integrable and almost
everywhere nonnegative on `[a, b]`, and let `u` be such that `β u` is integrable on `[a, b]`. If
`u s ≤ α + ∫ₐˢ β u` for almost every `s ∈ [a, b]`, then `u t ≤ α exp (∫ₐᵗ β)` at every
`t ∈ [a, b]` where `u t ≤ α + ∫ₐᵗ β u` holds; in particular at every `t ∈ [a, b]` if the hypothesis
holds everywhere there. -/
theorem le_mul_exp_integral_of_le_add_integral_mul {u β : ℝ → ℝ} {a b α t : ℝ}
    (hβ : IntegrableOn β (Icc a b)) (hβ₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβu : IntegrableOn (fun s ↦ β s * u s) (Icc a b))
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), u s ≤ α + ∫ r in a..s, β r * u r)
    (ht : t ∈ Icc a b) (hut : u t ≤ α + ∫ s in a..t, β s * u s) :
    u t ≤ α * exp (∫ s in a..t, β s) := by
  -- Integrating factor: with `v t = ∫ₐᵗ β u` and `B t = ∫ₐᵗ β`, the product `(α + v) e^{-B}` is
  -- absolutely continuous on `[a, t]` with derivative `β e^{-B} (u - α - v) ≤ 0` almost
  -- everywhere, so it is at most its value `α` at `a`.
  set B : ℝ → ℝ := fun x ↦ ∫ s in a..x, β s
  set v : ℝ → ℝ := fun x ↦ ∫ s in a..x, β s * u s
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hβi : IntervalIntegrable β volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (hβ.mono_set hsub)
  have hβui : IntervalIntegrable (fun s ↦ β s * u s) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (hβu.mono_set hsub)
  have hBAC : AbsolutelyContinuousOnInterval B a t :=
    hβi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hvAC : AbsolutelyContinuousOnInterval v a t :=
    hβui.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hEAC : AbsolutelyContinuousOnInterval (fun x ↦ exp (-B x)) a t :=
    hBAC.neg.comp_of_contDiffAt (φ := exp) fun _ _ ↦ contDiff_exp.contDiffAt
  have hgAC : AbsolutelyContinuousOnInterval (fun x ↦ (α + v x) * exp (-B x)) a t :=
    ((LipschitzWith.const α).lipschitzOnWith.absolutelyContinuousOnInterval.add hvAC).fun_mul
      hEAC
  -- Its derivative `β e^{-B} (u - α - v)` is almost everywhere nonpositive on `[a, t]`.
  have hderiv : (fun x ↦ deriv (fun x ↦ (α + v x) * exp (-B x)) x)
      ≤ᵐ[volume.restrict (Icc a t)] fun _ ↦ 0 := by
    filter_upwards [ae_restrict_of_ae hβi.ae_hasDerivAt_integral,
      ae_restrict_of_ae hβui.ae_hasDerivAt_integral,
      ae_restrict_of_ae_restrict_of_subset hsub (hβ₀.and h), ae_restrict_mem measurableSet_Icc]
      with x hB hv ⟨hx₀, hxu⟩ hx
    have hx' : x ∈ uIcc a t := by rwa [uIcc_of_le ht.1]
    have hd : HasDerivAt (fun y ↦ (α + v y) * exp (-B y))
        ((0 + β x * u x) * exp (-B x) + (α + v x) * (exp (-B x) * -β x)) x :=
      ((hasDerivAt_const x α).add (hv hx' a left_mem_uIcc)).mul
        (hB hx' a left_mem_uIcc).neg.exp
    have hxrec : u x ≤ α + v x := by simpa only [v] using hxu
    rw [hd.deriv]
    nlinarith [mul_nonneg (mul_nonneg hx₀ (exp_pos (-B x)).le) (sub_nonneg.2 hxrec)]
  have hle := intervalIntegral.integral_mono_ae_restrict ht.1 hgAC.intervalIntegrable_deriv
    intervalIntegrable_const hderiv
  rw [hgAC.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_zero] at hle
  simp only [B, v, intervalIntegral.integral_same, neg_zero, exp_zero, add_zero, mul_one,
    sub_nonpos] at hle hut ⊢
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at hle
  linarith

/-- **Grönwall's inequality with a bound on the kernel's integral.** Under the hypotheses of
`le_mul_exp_integral_of_le_add_integral_mul`, if moreover `0 ≤ α` and `∫ₐᵇ β ≤ B`, then
`u t ≤ α exp B`: the bound no longer depends on `t`. -/
theorem le_mul_exp_of_le_add_integral_mul {u β : ℝ → ℝ} {a b α B t : ℝ}
    (hβ : IntegrableOn β (Icc a b)) (hβ₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβu : IntegrableOn (fun s ↦ β s * u s) (Icc a b))
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), u s ≤ α + ∫ r in a..s, β r * u r)
    (hα : 0 ≤ α) (hβB : ∫ s in a..b, β s ≤ B)
    (ht : t ∈ Icc a b) (hut : u t ≤ α + ∫ s in a..t, β s * u s) :
    u t ≤ α * exp B := by
  refine (le_mul_exp_integral_of_le_add_integral_mul hβ hβ₀ hβu h ht hut).trans ?_
  gcongr
  -- `∫ₐᵗ β ≤ ∫ₐᵇ β` because `β ≥ 0` on `[t, b]`.
  exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hβ₀)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (ht.1.trans ht.2)).2 hβ)).trans hβB

/-- **Grönwall's inequality with an integrable kernel, backward form.** Let `β` be integrable and
almost everywhere nonnegative on `[a, b]`, and let `u` be such that `β u` is integrable on
`[a, b]`. If `u s ≤ α + ∫ₛᵇ β u` for almost every `s ∈ [a, b]`, then `u t ≤ α exp (∫ₜᵇ β)` at
every `t ∈ [a, b]` where `u t ≤ α + ∫ₜᵇ β u` holds; in particular at every `t ∈ [a, b]` if the
hypothesis holds everywhere there. -/
theorem le_mul_exp_integral_of_le_add_integral_mul_rev {u β : ℝ → ℝ} {a b α t : ℝ}
    (hβ : IntegrableOn β (Icc a b)) (hβ₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hβu : IntegrableOn (fun s ↦ β s * u s) (Icc a b))
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), u s ≤ α + ∫ r in s..b, β r * u r)
    (ht : t ∈ Icc a b) (hut : u t ≤ α + ∫ s in t..b, β s * u s) :
    u t ≤ α * exp (∫ s in t..b, β s) := by
  -- Reflect `[a, b]` to `[-b, -a]` and apply the forward form to `u ∘ neg` and `β ∘ neg`. One
  -- measure-preserving negation between the restricted measures transports both the
  -- integrability and the almost-everywhere hypotheses.
  have hpre : Neg.neg ⁻¹' Icc a b = Icc (-b) (-a) := by simp [neg_preimage, neg_Icc]
  have hmp : MeasurePreserving Neg.neg (volume.restrict (Icc (-b) (-a)))
      (volume.restrict (Icc a b)) := by
    rw [← hpre]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      measurableSet_Icc
  have key := le_mul_exp_integral_of_le_add_integral_mul (u := fun s ↦ u (-s))
    (β := fun s ↦ β (-s)) (α := α) ((hmp.integrable_comp_emb measurableEmbedding_neg).2 hβ)
    (hmp.quasiMeasurePreserving.ae hβ₀) ((hmp.integrable_comp_emb measurableEmbedding_neg).2 hβu)
    ((hmp.quasiMeasurePreserving.ae h).mono fun s hs ↦ by
      simpa [intervalIntegral.integral_comp_neg (fun s ↦ β s * u s)] using hs)
    ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
    (by simpa [intervalIntegral.integral_comp_neg (fun s ↦ β s * u s)] using hut)
  simpa [intervalIntegral.integral_comp_neg β] using key

/-- **Grönwall's inequality with a constant kernel.** Let `φ` be integrable on `[a, b]` and
`0 ≤ K`, with `φ s ≤ c + K ∫ₐˢ φ` for almost every `s ∈ [a, b]`. Then `φ t ≤ c exp (K (t - a))`
at every `t ∈ [a, b]` where `φ t ≤ c + K ∫ₐᵗ φ` holds; in particular at every `t ∈ [a, b]` if the
hypothesis holds everywhere there, and at almost every `t ∈ [a, b]` in general. -/
theorem le_mul_exp_of_le_add_mul_integral {φ : ℝ → ℝ} {a b c K t : ℝ}
    (hφ : IntegrableOn φ (Icc a b)) (hK : 0 ≤ K)
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), φ s ≤ c + K * ∫ r in a..s, φ r)
    (ht : t ∈ Icc a b) (hφt : φ t ≤ c + K * ∫ s in a..t, φ s) :
    φ t ≤ c * exp (K * (t - a)) := by
  -- Apply the integrable-kernel inequality to the constant kernel `K`, which integrates to
  -- `∫ₐᵗ K = (t - a) K`.
  have hgr := le_mul_exp_integral_of_le_add_integral_mul (integrableOn_const measure_Icc_lt_top.ne)
    (.of_forall fun _ ↦ hK) (hφ.const_mul K)
    (by simpa only [intervalIntegral.integral_const_mul] using h) ht
    (by rwa [intervalIntegral.integral_const_mul])
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - a)] at hgr

/-- **Grönwall's inequality for an integral equation.** Let `e` be continuous on `[a, b]` with
`e r = e a + ∫ q in a..r, g q` there, where `‖g r‖ ≤ c + K ‖e r‖` for almost every `r ∈ (a, b]`,
and `0 ≤ c`, `0 ≤ K`. Then `‖e s‖ ≤ (‖e a‖ + c (s - a)) exp (K (s - a))` for every `s ∈ [a, b]`. No
integrability of `g` is assumed. -/
theorem norm_le_add_mul_mul_exp_of_eq_add_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {e g : ℝ → E} {a b c K s : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (he : ContinuousOn e (Icc a b)) (heq : ∀ r ∈ Icc a b, e r = e a + ∫ q in a..r, g q)
    (hgb : ∀ᵐ r ∂volume.restrict (Ioc a b), ‖g r‖ ≤ c + K * ‖e r‖) (hs : s ∈ Icc a b) :
    ‖e s‖ ≤ (‖e a‖ + c * (s - a)) * exp (K * (s - a)) := by
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  have hφ : IntegrableOn (fun r ↦ ‖e r‖) (Icc a s) :=
    (he.mono hsub).norm.integrableOn_compact isCompact_Icc
  have key : ∀ r ∈ Icc a s, ‖e r‖ ≤ (‖e a‖ + c * (s - a)) + K * ∫ q in a..r, ‖e q‖ := by
    intro r hr
    have hr' : r ∈ Icc a b := hsub hr
    have hφr : IntervalIntegrable (fun q ↦ ‖e q‖) volume a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).2
        (hφ.mono_set (Icc_subset_Icc_right hr.2))
    have hint : ‖∫ q in a..r, g q‖ ≤ ∫ q in a..r, (c + K * ‖e q‖) :=
      intervalIntegral.norm_integral_le_of_norm_le hr.1
        ((ae_restrict_iff' measurableSet_Ioc).1
          (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hr'.2) hgb))
        (intervalIntegrable_const.add (hφr.const_mul K))
    rw [intervalIntegral.integral_add intervalIntegrable_const (hφr.const_mul K),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hint
    have hcr : (r - a) * c ≤ c * (s - a) := by nlinarith [hr.2]
    calc ‖e r‖ = ‖e a + ∫ q in a..r, g q‖ := congrArg norm (heq r hr')
      _ ≤ ‖e a‖ + ‖∫ q in a..r, g q‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  exact le_mul_exp_of_le_add_mul_integral hφ hK (ae_restrict_of_forall_mem measurableSet_Icc key)
    ⟨hs.1, le_rfl⟩ (key s ⟨hs.1, le_rfl⟩)

/-- **Grönwall's inequality on either side of the base point.** Let `β` be integrable and almost
everywhere nonnegative between `t₀` and `t`, and let `u` be nonnegative there with `β u`
integrable. If `u s ≤ α + |∫ r in t₀..s, β r * u r|` for every `s` between `t₀` and `t`, then
`u t ≤ α exp |∫ r in t₀..t, β r|`. This combines `le_mul_exp_integral_of_le_add_integral_mul` and
its backward form `le_mul_exp_integral_of_le_add_integral_mul_rev`. -/
theorem le_mul_exp_abs_integral_of_le_add_abs_integral_mul {u β : ℝ → ℝ} {t₀ t α : ℝ}
    (hβ : IntegrableOn β (uIcc t₀ t)) (hβ₀ : ∀ᵐ s ∂volume.restrict (uIcc t₀ t), 0 ≤ β s)
    (hβu : IntegrableOn (fun s ↦ β s * u s) (uIcc t₀ t)) (hu₀ : ∀ s ∈ uIcc t₀ t, 0 ≤ u s)
    (h : ∀ s ∈ uIcc t₀ t, u s ≤ α + |∫ r in t₀..s, β r * u r|) :
    u t ≤ α * exp |∫ r in t₀..t, β r| := by
  rcases le_total t₀ t with hle | hle
  · rw [uIcc_of_le hle] at hβ hβ₀ hβu hu₀ h
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg_of_ae_restrict hle hβ₀)]
    have h' : ∀ s ∈ Icc t₀ t, u s ≤ α + ∫ r in t₀..s, β r * u r := fun s hs ↦ by
      have hβu₀ : ∀ᵐ r ∂volume.restrict (Icc t₀ s), 0 ≤ β r * u r := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hβ₀,
          ae_restrict_mem measurableSet_Icc] with r hr hrI
        exact mul_nonneg hr (hu₀ r ⟨hrI.1, hrI.2.trans hs.2⟩)
      rw [← abs_of_nonneg (intervalIntegral.integral_nonneg_of_ae_restrict hs.1 hβu₀)]
      exact h s hs
    exact le_mul_exp_integral_of_le_add_integral_mul hβ hβ₀ hβu
      (ae_restrict_of_forall_mem measurableSet_Icc h') ⟨hle, le_rfl⟩ (h' t ⟨hle, le_rfl⟩)
  · rw [uIcc_of_ge hle] at hβ hβ₀ hβu hu₀ h
    rw [intervalIntegral.integral_symm, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg_of_ae_restrict hle hβ₀)]
    have h' : ∀ s ∈ Icc t t₀, u s ≤ α + ∫ r in s..t₀, β r * u r := fun s hs ↦ by
      have hβu₀ : ∀ᵐ r ∂volume.restrict (Icc s t₀), 0 ≤ β r * u r := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hs.1) hβ₀,
          ae_restrict_mem measurableSet_Icc] with r hr hrI
        exact mul_nonneg hr (hu₀ r ⟨hs.1.trans hrI.1, hrI.2⟩)
      rw [← abs_of_nonneg (intervalIntegral.integral_nonneg_of_ae_restrict hs.2 hβu₀), ← abs_neg,
        ← intervalIntegral.integral_symm]
      exact h s hs
    exact le_mul_exp_integral_of_le_add_integral_mul_rev hβ hβ₀ hβu
      (ae_restrict_of_forall_mem measurableSet_Icc h') ⟨le_rfl, hle⟩ (h' t ⟨le_rfl, hle⟩)

/-- **Grönwall's inequality with a nonnegative correction.** Let `β` be integrable and almost
everywhere nonnegative on `[a, b]` with `β y` integrable on `(a, b)`, and let `D` be continuous and
nonnegative on `[a, b]`. If `y t + D t ≤ c + ∫ₐᵗ β y` for almost every `t ∈ (a, b)`, then
`y t + D t ≤ c exp (∫ₐᵗ β)` for almost every `t ∈ (a, b)`. The correction `D`, for instance
a dissipation term in an energy estimate, need not appear under the integral. -/
theorem ae_add_le_mul_exp {a b c : ℝ} {y D β : ℝ → ℝ} (hab : a < b)
    (hβ₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s) (hβ : IntegrableOn β (Icc a b))
    (hβy : IntegrableOn (fun s ↦ β s * y s) (Ioo a b)) (hDc : ContinuousOn D (Icc a b))
    (hD₀ : ∀ t ∈ Icc a b, 0 ≤ D t)
    (h : ∀ᵐ t ∂volume.restrict (Ioo a b), y t + D t ≤ c + ∫ s in a..t, β s * y s) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), y t + D t ≤ c * Real.exp (∫ s in a..t, β s) := by
  have hβyI : IntegrableOn (fun s ↦ β s * y s) (Icc a b) := by
    rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  have hβy' : IntegrableOn (fun s ↦ β s * (y s + D s)) (Icc a b) :=
    (hβyI.add (hβ.mul_continuousOn hDc isCompact_Icc)).congr_fun
      (fun s _ ↦ by simp only [Pi.add_apply, mul_add]) measurableSet_Icc
  have h' : ∀ᵐ t ∂volume.restrict (Ioo a b), y t + D t ≤
      c + ∫ s in a..t, β s * (y s + D s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h] with t ht h
    refine h.trans (add_le_add le_rfl (intervalIntegral.integral_mono_ae_restrict ht.1.le
      (hβy.intervalIntegrable_of_mem_Icc (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self ht))
      ((hβy'.mono_set Ioo_subset_Icc_self).intervalIntegrable_of_mem_Icc
        (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self ht)) ?_))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2.le) hβ₀,
      ae_restrict_mem measurableSet_Icc] with s hs hsI
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (hD₀ s ⟨hsI.1, hsI.2.trans ht.2.le⟩)) hs
  filter_upwards [ae_restrict_mem measurableSet_Ioo, h'] with t ht h
  exact le_mul_exp_integral_of_le_add_integral_mul (u := fun s ↦ y s + D s) hβ hβ₀ hβy'
    (by rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact h') (Ioo_subset_Icc_self ht) h

/-- **Grönwall's inequality for a function given by its integral.** Let `h` be interval integrable
on `[a, b]` and `v(t) = c - ∫ₐᵗ h`. If `h t ≤ Λ v(t)` for almost every `t ∈ (a, b)`, then
`exp (Λ a) v(a) ≤ exp (Λ b) v(b)`: the function `t ↦ exp (Λ t) v(t)` has almost everywhere the
nonnegative derivative `exp (Λ t) (Λ v(t) - h t)`. No sign condition on `Λ` or `v` is needed. -/
theorem exp_mul_mul_le_exp_mul_mul_sub_integral {h : ℝ → ℝ} {a b c Λ : ℝ} (hab : a ≤ b)
    (hh : IntervalIntegrable h volume a b)
    (hle : ∀ᵐ t ∂volume.restrict (Ioo a b), h t ≤ Λ * (c - ∫ s in a..t, h s)) :
    exp (Λ * a) * c ≤ exp (Λ * b) * (c - ∫ s in a..b, h s) := by
  have hf : AbsolutelyContinuousOnInterval (fun t ↦ exp (Λ * t)) a b :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hg : AbsolutelyContinuousOnInterval (fun t ↦ c - ∫ s in a..t, h s) a b :=
    (ContDiffOn.absolutelyContinuousOnInterval (f := fun _ ↦ c) contDiffOn_const).fun_sub
      (hh.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hsub := hf.integral_deriv_mul_eq_sub hg
  have hnn : 0 ≤ ∫ t in a..b, deriv (fun t ↦ exp (Λ * t)) t * (c - ∫ s in a..t, h s) +
      exp (Λ * t) * deriv (fun t ↦ c - ∫ s in a..t, h s) t := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hle,
      ae_restrict_of_ae hh.ae_hasDerivAt_integral] with t ht hle hd
    have hd' := (hd (by rw [uIcc_of_le hab]; exact ⟨ht.1.le, ht.2.le⟩) a left_mem_uIcc).const_sub c
    have he : HasDerivAt (fun t ↦ exp (Λ * t)) (exp (Λ * t) * Λ) t := by
      simpa using ((hasDerivAt_id t).const_mul Λ).exp
    rw [hd'.deriv, he.deriv]
    have := mul_le_mul_of_nonneg_left hle (exp_nonneg (Λ * t))
    simp only [Pi.zero_apply]
    linarith
  simp only [intervalIntegral.integral_same, sub_zero] at hsub
  linarith

end TauCeti
