/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Watson.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Laplace's method by change of variables

Let `p : ℝ → ℝ` and let `q` take values in a real normed space, and consider the Laplace integral
`I(x) = ∫_a^∞ e^{-x p(t)} q(t) dt` as `x → +∞`. Suppose that `p` is continuous on `[a, b]` with
derivative `p′ > 0` on `(a, b)`, so that `v = p(t) - p(a)` is an increasing change of variables
from `(a, b)` onto `(0, p(b) - p(a))`, and that `p(t) ≥ p(a) + η` for `t ≥ b`, with `η > 0`.
Write the amplitude in the new variable as `f`, that is `q(t) = p′(t) f(p(t) - p(a))` on
`(a, b)`; equivalently `f(v) = q(t) dt/dv` (DLMF 2.3.14). Then

`e^{x p(a)} ∫_a^b e^{-x p(t)} q(t) dt = ∫_0^{p(b) - p(a)} e^{-x v} f(v) dv`,

a Laplace transform to which Watson's lemma applies, while `e^{x p(a)} ∫_b^∞ e^{-x p(t)} q(t) dt`
is `O(e^{-η x})` once `t ↦ e^{-x₀ p(t)} q(t)` is integrable. Consequently, for complex `q`, if
`f(v) ∼ ∑ c_s v^{α_s - 1}` as `v → 0+` with `Re α_s > 0`, then

`e^{x p(a)} I(x) ∼ ∑ Γ(α_s) c_s x^{-α_s}`   as `x → +∞`.

This is the reduction of Laplace's method to Watson's lemma in DLMF §2.3(iii). In the classical
setting `p(t) - p(a) ∼ ∑ p_s (t - a)^{s+μ}` and `q(t) ∼ ∑ q_s (t - a)^{s+λ-1}`, DLMF 2.3.16 gives
the transformed amplitude `f` such an expansion, with `α_s = (s + λ)/μ` and the coefficients
`Asymptotics.laplaceCoeff`; that expansion of `f` is not proved in this file.

## Main results

* `Asymptotics.exp_mul_smul_setIntegral_Ioo_eq`: the change of variables `v = p(t) - p(a)` on
  `(a, b)`, and `Asymptotics.integrableOn_Ioo_iff_of_eq_deriv_smul`, its integrability form.
* `Asymptotics.isBigO_exp_mul_smul_setIntegral_Ici`: the integral over `[b, ∞)`, where `p` stays
  above `p(a) + η`, is exponentially small after multiplication by `e^{x p(a)}`.
* `Asymptotics.hasAsymptoticExpansion_laplace_method_of_eq_deriv_smul`: Laplace's method for a
  phase whose transformed amplitude `f` has a Watson expansion at `0+`.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.3(iii),
  <https://dlmf.nist.gov/2.3#iii>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 3.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Asymptotics

variable {p p' : ℝ → ℝ} {a b : ℝ}

section ChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q f : ℝ → E}

/-- A function continuous on `[a, b]` with positive derivative on `(a, b)` is strictly
increasing on `[a, b]`. -/
private lemma strictMonoOn_Icc_of_hasDerivAt_pos (hpc : ContinuousOn p (Icc a b))
    (hpd : ∀ t ∈ Ioo a b, HasDerivAt p (p' t) t) (hpos : ∀ t ∈ Ioo a b, 0 < p' t) :
    StrictMonoOn p (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) hpc fun t ht => by
    rw [interior_Icc] at ht
    rw [(hpd t ht).deriv]
    exact hpos t ht

/-- The substitution `v = p(t) - p(a)` of Laplace's method: if `p` is continuous on `[a, b]`
with positive derivative on `(a, b)`, then `t ↦ p(t) - p(a)` maps `(a, b)` injectively onto
`(0, p(b) - p(a))`. -/
private lemma image_sub_Ioo_and_injOn (hab : a < b) (hpc : ContinuousOn p (Icc a b))
    (hpd : ∀ t ∈ Ioo a b, HasDerivAt p (p' t) t) (hpos : ∀ t ∈ Ioo a b, 0 < p' t) :
    (fun t => p t - p a) '' Ioo a b = Ioo 0 (p b - p a) ∧
      InjOn (fun t => p t - p a) (Ioo a b) := by
  have hmono := strictMonoOn_Icc_of_hasDerivAt_pos hpc hpd hpos
  refine ⟨?_, fun _ hs _ ht h =>
    hmono.injOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) (sub_left_inj.mp h)⟩
  have himage : (fun t => p t - p a) '' Ioo a b = (fun v => v - p a) '' (p '' Ioo a b) :=
    (image_image (fun v => v - p a) p (Ioo a b)).symm
  rw [himage, hpc.image_Ioo_of_strictMonoOn hab.le hmono, image_sub_const_Ioo, sub_self]

/-- Integrability is preserved by the change of variables of Laplace's method. If `p` is
continuous on `[a, b]` with derivative `p′ > 0` on `(a, b)`, and `q(t) = p′(t) f(p(t) - p(a))`
on `(a, b)`, then `f` is integrable on `(0, p(b) - p(a))` exactly when `q` is integrable on
`(a, b)`. -/
theorem integrableOn_Ioo_iff_of_eq_deriv_smul (hab : a < b) (hpc : ContinuousOn p (Icc a b))
    (hpd : ∀ t ∈ Ioo a b, HasDerivAt p (p' t) t) (hpos : ∀ t ∈ Ioo a b, 0 < p' t)
    (hqf : ∀ t ∈ Ioo a b, q t = p' t • f (p t - p a)) :
    IntegrableOn f (Ioo 0 (p b - p a)) ↔ IntegrableOn q (Ioo a b) := by
  obtain ⟨himage, hinj⟩ := image_sub_Ioo_and_injOn hab hpc hpd hpos
  rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t ht => ((hpd t ht).sub_const (p a)).hasDerivWithinAt) hinj]
  exact integrableOn_congr_fun (fun t ht => by rw [abs_of_pos (hpos t ht), hqf t ht])
    measurableSet_Ioo

/-- **The change of variables of Laplace's method** (DLMF 2.3.14). If `p` is continuous on
`[a, b]` with derivative `p′ > 0` on `(a, b)`, and `q(t) = p′(t) f(p(t) - p(a))` on `(a, b)`,
then for every `x`,
`e^{x p(a)} ∫_a^b e^{-x p(t)} q(t) dt = ∫_0^{p(b) - p(a)} e^{-x v} f(v) dv`. -/
theorem exp_mul_smul_setIntegral_Ioo_eq (hab : a < b) (hpc : ContinuousOn p (Icc a b))
    (hpd : ∀ t ∈ Ioo a b, HasDerivAt p (p' t) t) (hpos : ∀ t ∈ Ioo a b, 0 < p' t)
    (hqf : ∀ t ∈ Ioo a b, q t = p' t • f (p t - p a)) (x : ℝ) :
    Real.exp (x * p a) • ∫ t in Ioo a b, Real.exp (-x * p t) • q t =
      ∫ v in Ioo 0 (p b - p a), Real.exp (-x * v) • f v := by
  obtain ⟨himage, hinj⟩ := image_sub_Ioo_and_injOn hab hpc hpd hpos
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t ht => ((hpd t ht).sub_const (p a)).hasDerivWithinAt) hinj, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  simp only [abs_of_pos (hpos t ht), hqf t ht, smul_smul]
  rw [mul_comm (p' t), ← mul_assoc, ← Real.exp_add,
    show x * p a + -x * p t = -x * (p t - p a) by ring]

/-- If `t ↦ e^{-x₀ p(t)} q(t)` is integrable on `(a, ∞)` and `p` is continuous on `[a, b]`, then
`t ↦ e^{-x p(t)} q(t)` is integrable on `[a, b]` for every `x`. -/
private lemma integrableOn_Icc_exp_neg_mul_smul (hpc : ContinuousOn p (Icc a b)) {x₀ : ℝ}
    (hint : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) (Ioi a)) (x : ℝ) :
    IntegrableOn (fun t => Real.exp (-x * p t) • q t) (Icc a b) := by
  have h : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) (Icc a b) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).2 (hint.mono_set Ioc_subset_Ioi_self)
  have hc : ContinuousOn (fun t => Real.exp ((x₀ - x) * p t)) (Icc a b) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hpc)
  refine (h.continuousOn_smul hc isCompact_Icc).congr_fun (fun t _ => ?_) measurableSet_Icc
  simp only [smul_smul, ← Real.exp_add]
  rw [show (x₀ - x) * p t + -x₀ * p t = -x * p t by ring]

/-- **The tail of Laplace's method is exponentially small.** If `p(t) ≥ p(a) + η` for `t ≥ b`
and `t ↦ e^{-x₀ p(t)} q(t)` is integrable on `[b, ∞)`, then
`e^{x p(a)} ∫_b^∞ e^{-x p(t)} q(t) dt = O(e^{-η x})` as `x → +∞`. -/
theorem isBigO_exp_mul_smul_setIntegral_Ici {η x₀ : ℝ} (hpη : ∀ t ∈ Ici b, p a + η ≤ p t)
    (hint : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) (Ici b)) :
    (fun x => Real.exp (x * p a) • ∫ t in Ici b, Real.exp (-x * p t) • q t) =O[atTop]
      fun x => Real.exp (-η * x) := by
  set C := Real.exp (x₀ * (p a + η)) * ∫ t in Ici b, ‖Real.exp (-x₀ * p t) • q t‖
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop x₀] with x hx
  have hle : ∀ t ∈ Ici b, ‖Real.exp (x * p a) • (Real.exp (-x * p t) • q t)‖ ≤
      Real.exp (x₀ * (p a + η)) * Real.exp (-η * x) * ‖Real.exp (-x₀ * p t) • q t‖ := by
    intro t ht
    have hexp : Real.exp (x * p a) * Real.exp (-x * p t) ≤
        Real.exp (x₀ * (p a + η)) * Real.exp (-η * x) * Real.exp (-x₀ * p t) := by
      simp only [← Real.exp_add, Real.exp_le_exp]
      nlinarith [hpη t ht]
    simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  calc ‖Real.exp (x * p a) • ∫ t in Ici b, Real.exp (-x * p t) • q t‖
      = ‖∫ t in Ici b, Real.exp (x * p a) • (Real.exp (-x * p t) • q t)‖ := by
        rw [integral_smul]
    _ ≤ ∫ t in Ici b, Real.exp (x₀ * (p a + η)) * Real.exp (-η * x) *
          ‖Real.exp (-x₀ * p t) • q t‖ :=
        norm_integral_le_of_norm_le (hint.norm.const_mul _)
          (ae_restrict_of_forall_mem measurableSet_Ici hle)
    _ = C * ‖Real.exp (-η * x)‖ := by
        rw [integral_const_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        ring

/-- If `p(t) ≥ p(a) + η` for `t ≥ b`, `p` is almost everywhere measurable on `[b, ∞)` and
`t ↦ e^{-x₀ p(t)} q(t)` is integrable there, then so is `t ↦ e^{-x p(t)} q(t)` for `x ≥ x₀`. -/
private lemma integrableOn_Ici_exp_neg_mul_smul {η x₀ x : ℝ} (hpη : ∀ t ∈ Ici b, p a + η ≤ p t)
    (hpm : AEMeasurable p (volume.restrict (Ici b)))
    (hint : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) (Ici b)) (hx : x₀ ≤ x) :
    IntegrableOn (fun t => Real.exp (-x * p t) • q t) (Ici b) := by
  have hm : AEStronglyMeasurable (fun t => Real.exp (-((x - x₀) * p t)))
      (volume.restrict (Ici b)) :=
    (Real.measurable_exp.comp_aemeasurable (hpm.const_mul _).neg).aestronglyMeasurable
  have hbd : ∀ᵐ t ∂volume.restrict (Ici b),
      ‖Real.exp (-((x - x₀) * p t))‖ ≤ Real.exp (-((x - x₀) * (p a + η))) :=
    ae_restrict_of_forall_mem measurableSet_Ici fun t ht => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (hpη t ht) (sub_nonneg.2 hx)
  refine IntegrableOn.congr_fun (hint.bdd_smul _ hm hbd) (fun t _ => ?_) measurableSet_Ici
  simp only [Pi.smul_apply', smul_smul, ← Real.exp_add]
  rw [show -((x - x₀) * p t) + -x₀ * p t = -x * p t by ring]

end ChangeOfVariables

/-- **Laplace's method, reduced to Watson's lemma** (DLMF §2.3(iii)). Let `a < b` and `η > 0`.
Let `p : ℝ → ℝ` be continuous on `[a, b]` with derivative `p′ > 0` on `(a, b)`, almost
everywhere measurable on `[b, ∞)` with `p(t) ≥ p(a) + η` there, and let `q : ℝ → ℂ` have
`t ↦ e^{-x₀ p(t)} q(t)` integrable on `(a, ∞)` for some `x₀`. Let `f` be the amplitude in the
variable `v = p(t) - p(a)`, that is `q(t) = p′(t) f(p(t) - p(a))` on `(a, b)`, and suppose that
`f(v) - ∑_{s<N} c_s v^{α_s - 1} = O(v^{Re α_N - 1})` as `v → 0+` for every `N`, where
`Re α_s > 0`. Then

`e^{x p(a)} ∫_a^∞ e^{-x p(t)} q(t) dt ∼ ∑ Γ(α_s) c_s x^{-α_s}`   as `x → +∞`,

in the sense of `HasAsymptoticExpansion`: for every `N` the remainder after `N` terms is
`O(x^{-α_N})`. -/
theorem hasAsymptoticExpansion_laplace_method_of_eq_deriv_smul {q f : ℝ → ℂ} {α c : ℕ → ℂ}
    {η x₀ : ℝ}
    (hα : ∀ s, 0 < (α s).re) (hab : a < b) (hpc : ContinuousOn p (Icc a b))
    (hpd : ∀ t ∈ Ioo a b, HasDerivAt p (p' t) t) (hpos : ∀ t ∈ Ioo a b, 0 < p' t)
    (hqf : ∀ t ∈ Ioo a b, q t = p' t • f (p t - p a)) (hη : 0 < η)
    (hpη : ∀ t ∈ Ici b, p a + η ≤ p t) (hpm : AEMeasurable p (volume.restrict (Ici b)))
    (hint : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) (Ioi a))
    (hf : ∀ N, (fun v : ℝ => f v - ∑ s ∈ Finset.range N, c s * (v : ℂ) ^ (α s - 1))
      =O[𝓝[>] 0] fun v => v ^ ((α N).re - 1)) :
    HasAsymptoticExpansion atTop (fun s (x : ℝ) => (x : ℂ) ^ (-α s))
      (fun s => Complex.Gamma (α s) * c s)
      fun x => Real.exp (x * p a) • ∫ t in Ioi a, Real.exp (-x * p t) • q t := by
  have hd : 0 < p b - p a := sub_pos.2 <| strictMonoOn_Icc_of_hasDerivAt_pos hpc hpd hpos
    (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  have hintb : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) (Ici b) :=
    hint.mono_set (Ici_subset_Ioi.2 hab)
  -- The transformed amplitude is integrable on `(0, p(b) - p(a))`.
  have hfi : IntegrableOn f (Ioo 0 (p b - p a)) :=
    (integrableOn_Ioo_iff_of_eq_deriv_smul hab hpc hpd hpos hqf).2 <| by
      simpa using (integrableOn_Icc_exp_neg_mul_smul hpc hint 0).mono_set Ioo_subset_Icc_self
  -- Watson's lemma for the transformed amplitude, extended by zero beyond `p(b) - p(a)`.
  have hW := hasAsymptoticExpansion_laplace (σ := 0) (q := (Ioo 0 (p b - p a)).indicator f) hα
    (by simpa using ((integrable_indicator_iff measurableSet_Ioo).2 hfi).integrableOn)
    fun N => (hf N).congr' (by
      filter_upwards [Ioo_mem_nhdsGT hd] with v hv
      rw [indicator_of_mem hv]) EventuallyEq.rfl
  -- The tail over `[b, ∞)` has the zero expansion.
  have hT : HasAsymptoticExpansion atTop (fun s (x : ℝ) => (x : ℂ) ^ (-α s)) 0
      fun x => Real.exp (x * p a) • ∫ t in Ici b, Real.exp (-x * p t) • q t := by
    refine hasAsymptoticExpansion_zero_iff.2 fun N =>
      (isBigO_exp_mul_smul_setIntegral_Ici hpη hintb).trans <|
        (isLittleO_exp_neg_mul_rpow_atTop hη (-(α N).re)).isBigO.trans <| IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
      one_mul, Complex.neg_re]
  -- On `(0, ∞)` the integrand of Watson's lemma is that of the transformed integral, extended
  -- by zero.
  have hind (x : ℝ) : (fun v : ℝ => Complex.exp (-(x * v)) * (Ioo 0 (p b - p a)).indicator f v) =
      (Ioo 0 (p b - p a)).indicator fun v => Real.exp (-x * v) • f v := by
    ext v
    by_cases hv : v ∈ Ioo 0 (p b - p a)
    · simp [indicator_of_mem hv, Complex.real_smul, Complex.ofReal_exp]
    · simp [indicator_of_notMem hv]
  refine ((hW.add hT).congr_coeff fun s => by simp).congr' ?_
  filter_upwards [eventually_ge_atTop x₀] with x hx
  rw [Pi.add_apply, hind, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.2 Ioo_subset_Ioi_self, ← Ioo_union_Ici_eq_Ioi hab,
    setIntegral_union ((Iio_disjoint_Ici le_rfl).mono_left Ioo_subset_Iio_self) measurableSet_Ici
      ((integrableOn_Icc_exp_neg_mul_smul hpc hint x).mono_set Ioo_subset_Icc_self)
      (integrableOn_Ici_exp_neg_mul_smul hpη hpm hintb hx),
    smul_add, exp_mul_smul_setIntegral_Ioo_eq hab hpc hpd hpos hqf]

end Asymptotics
