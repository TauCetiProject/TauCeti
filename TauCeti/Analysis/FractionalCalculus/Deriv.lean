/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.MellinTransform.FractionalIntegral
import TauCeti.Analysis.FractionalCalculus.Continuity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds

/-!
# Derivatives of the Riemann–Liouville integral

For `μ > 0`, let `I^μ f(x) = Γ(μ)⁻¹ ∫₀^x (x - t)^(μ - 1) f(t) dt`
(`TauCeti.fractionalIntegral`). Raising the order by `1` gives a primitive, `(I^(μ + 1) f)' = I^μ f`
for continuous `f` (`TauCeti.hasStrictDerivAt_fractionalIntegral_add_one_of_continuousOn`), and by
integration by parts the derivative passes to the function up to a boundary term at `0`,
`(I^μ f)'(x) = I^μ f'(x) + x^(μ - 1) f(0) / Γ(μ)`. Hence `I^μ` maps functions of class `C^n` on
`[0, ∞)` to functions of class `C^n` on `(0, ∞)`, and `D^n I^μ f = I^μ f^(n)` when `f` and its
derivatives of order less than `n` vanish at `0`.

## Main results

* `TauCeti.fractionalIntegral_add_one_of_hasDerivAt`: integration by parts,
  `I^(μ + 1) g'(x) = I^μ g(x) - x^μ g(0) / Γ(μ + 1)`.
* `TauCeti.hasDerivAt_fractionalIntegral`: the derivative of `I^μ f` for `f` of class `C^1`.
* `TauCeti.contDiffOn_fractionalIntegral`: `I^μ` preserves the class `C^n`.
* `TauCeti.iteratedDeriv_fractionalIntegral`: `D^n I^μ f = I^μ f^(n)` for functions with vanishing
  derivatives at `0`.

## References

* K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics
  2004, Springer, Berlin, 2010, §§2.1–2.2.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integration by parts** in the fractional integral: for `μ > 0` and `g` continuous between `0`
and `x` with integrable derivative `g'`, `I^(μ + 1) g'(x) = I^μ g(x) - x^μ g(0) / Γ(μ + 1)`. -/
theorem fractionalIntegral_add_one_of_hasDerivAt [CompleteSpace E] {μ x : ℝ} (hμ : 0 < μ)
    {g g' : ℝ → E} (hg : ContinuousOn g (uIcc 0 x))
    (hd : ∀ t ∈ Ioo (min 0 x) (max 0 x), HasDerivAt g (g' t) t)
    (hi : IntervalIntegrable g' volume 0 x) :
    fractionalIntegral (μ + 1) g' x =
      fractionalIntegral μ g x - ((Real.Gamma (μ + 1))⁻¹ * x ^ μ) • g 0 := by
  have hk : IntervalIntegrable (fun t ↦ -(μ * (x - t) ^ (μ - 1))) volume 0 x := by
    simpa [Pi.neg_def] using ((intervalIntegrable_sub_rpow_smul hμ
      (continuousOn_const (c := (1 : ℝ)))).const_mul μ).neg
  have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (u := fun t ↦ (x - t) ^ μ) (u' := fun t ↦ -(μ * (x - t) ^ (μ - 1)))
    (by fun_prop (disch := positivity)) hg (fun t ht ↦ ?_) hd hk hi
  · -- the coefficient identity `μ / Γ(μ + 1) = 1 / Γ(μ)`
    have hΓ : (Real.Gamma (μ + 1))⁻¹ * μ = (Real.Gamma μ)⁻¹ := by
      rw [Real.Gamma_add_one hμ.ne']
      field_simp [(Real.Gamma_pos_of_pos hμ).ne']
    simp only [sub_self, Real.zero_rpow hμ.ne', zero_smul, sub_zero, zero_sub, neg_smul,
      intervalIntegral.integral_neg, mul_smul, intervalIntegral.integral_smul, sub_neg_eq_add] at h
    rw [fractionalIntegral_def, fractionalIntegral_def, add_sub_cancel_right, h, ← hΓ]
    simp only [smul_add, smul_neg, mul_smul]
    abel
  · have hne : x - t ≠ 0 := by
      rintro h0
      obtain rfl : x = t := sub_eq_zero.1 h0
      rcases le_total 0 x with h | h <;> simp [h] at ht
    simpa [mul_comm, mul_assoc] using
      ((hasDerivAt_id t).const_sub x).rpow_const (p := μ) (Or.inl hne)

/-- Integration by parts in the fractional integral at `x ∈ [0, T]`, for a function continuous on
`[0, T]` whose derivative on `(0, T)` is continuous on `[0, T]`. -/
private theorem fractionalIntegral_add_one_of_mem_Icc [CompleteSpace E] {μ T x : ℝ} (hμ : 0 < μ)
    {g g' : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc 0 T)) (hx : x ∈ Icc 0 T) :
    fractionalIntegral (μ + 1) g' x =
      fractionalIntegral μ g x - ((Real.Gamma (μ + 1))⁻¹ * x ^ μ) • g 0 := by
  have hsub : uIcc 0 x ⊆ Icc 0 T := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  refine fractionalIntegral_add_one_of_hasDerivAt hμ (hg.mono hsub) (fun t ht ↦ ?_)
    (hg'.mono hsub).intervalIntegrable
  rw [min_eq_left hx.1, max_eq_right hx.1] at ht
  exact hd t (Ioo_subset_Ioo_right hx.2 ht)

/-- The derivative of the fractional integral of order `μ ≥ 0`: for `g` continuous on `[0, T]` with
a derivative `g'` on `(0, T)` that is continuous on `[0, T]`,
`(I^μ g)'(x) = I^μ g'(x) + x^(μ - 1) g(0) / Γ(μ)` at every `x ∈ (0, T)`. For `μ = 0` all terms are
`0`, through `Γ(0)⁻¹ = 0`. -/
theorem hasDerivAt_fractionalIntegral [CompleteSpace E] {μ T x : ℝ} (hμ : 0 ≤ μ) {g g' : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc 0 T)) (hx : x ∈ Ioo 0 T) :
    HasDerivAt (fractionalIntegral μ g)
      (fractionalIntegral μ g' x + ((Real.Gamma μ)⁻¹ * x ^ (μ - 1)) • g 0) x := by
  rcases hμ.eq_or_lt with rfl | hμ
  · simpa [funext (fractionalIntegral_zero g)] using hasDerivAt_const x (0 : E)
  have hpow := (((Real.hasDerivAt_rpow_const (p := μ) (Or.inl hx.1.ne')).const_mul
    (Real.Gamma (μ + 1))⁻¹).smul_const (g 0))
  refine (((hasStrictDerivAt_fractionalIntegral_add_one_of_continuousOn hμ hg' hx).hasDerivAt.add
    hpow).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [Pi.add_apply, fractionalIntegral_add_one_of_mem_Icc hμ hg hd hg'
      (Ioo_subset_Icc_self hy), sub_add_cancel]
  · congr 2
    rw [Real.Gamma_add_one hμ.ne']
    field_simp

/-- The derivative of the fractional integral of a function of class `C^1` on `[0, ∞)`. -/
private theorem hasDerivAt_fractionalIntegral_of_contDiffOn_one [CompleteSpace E] {μ x : ℝ}
    (hμ : 0 ≤ μ) {f : ℝ → E} (hf : ContDiffOn ℝ 1 f (Ici 0)) (hx : 0 < x) :
    HasDerivAt (fractionalIntegral μ f) (fractionalIntegral μ (derivWithin f (Ici 0)) x +
      ((Real.Gamma μ)⁻¹ * x ^ (μ - 1)) • f 0) x :=
  hasDerivAt_fractionalIntegral (T := x + 1) hμ (hf.continuousOn.mono Icc_subset_Ici_self)
    (fun t ht ↦ (hf.differentiableOn one_ne_zero t ht.1.le).hasDerivWithinAt.hasDerivAt
      (Ici_mem_nhds ht.1))
    ((hf.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono Icc_subset_Ici_self)
    ⟨hx, lt_add_one x⟩

/-- For `μ ≥ 0` the fractional integral of a function of class `C^n` on `[0, ∞)` is of class `C^n`
on `(0, ∞)`. At `0` it need not be differentiable, as `I^μ 1 = x^μ / Γ(μ + 1)` for `0 < μ < 1`
shows. -/
theorem contDiffOn_fractionalIntegral {μ : ℝ} (hμ : 0 ≤ μ) {n : ℕ∞} {f : ℝ → E}
    (hf : ContDiffOn ℝ n f (Ici 0)) : ContDiffOn ℝ n (fractionalIntegral μ f) (Ioi 0) := by
  by_cases hE : CompleteSpace E
  swap
  · rw [fractionalIntegral_of_not_completeSpace hE]
    exact contDiff_zero_fun.contDiffOn
  refine contDiffOn_iff_forall_nat_le.2 fun m hm ↦ ?_
  replace hf : ContDiffOn ℝ m f (Ici 0) := hf.of_le (mod_cast hm)
  clear hm
  induction m generalizing f with
  | zero =>
    refine contDiffOn_zero.2 fun x hx ↦ ContinuousAt.continuousWithinAt ?_
    exact (continuousOn_fractionalIntegral (T := x + 1) hμ
      (hf.continuousOn.mono Icc_subset_Ici_self)).continuousAt (Icc_mem_nhds hx (lt_add_one x))
  | succ m ih =>
    have hd := fun x (hx : x ∈ Ioi (0 : ℝ)) ↦
      hasDerivAt_fractionalIntegral_of_contDiffOn_one hμ (hf.of_le (mod_cast m.succ_pos)) hx
    refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).2
      ⟨fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt,
        fun h ↦ absurd h (WithTop.natCast_ne_top m), ?_⟩
    refine ((ih (hf.derivWithin (uniqueDiffOn_Ici 0) (by norm_cast))).add
      ((contDiffOn_const.mul fun x hx ↦
        (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt).smul
          contDiffOn_const)).congr fun x hx ↦ (hd x hx).deriv

/-- The derivative of order `n` passes through the fractional integral: for `μ ≥ 0` and `f` of class
`C^n` on `[0, ∞)` whose derivatives of order less than `n` vanish at `0`,
`D^n I^μ f(x) = I^μ f^(n)(x)` at every `x > 0`, with one-sided derivatives of `f` at `0`. -/
theorem iteratedDeriv_fractionalIntegral {μ : ℝ} (hμ : 0 ≤ μ) {n : ℕ} {f : ℝ → E}
    (hf : ContDiffOn ℝ n f (Ici 0)) (h0 : ∀ k < n, iteratedDerivWithin k f (Ici 0) 0 = 0) {x : ℝ}
    (hx : 0 < x) :
    iteratedDeriv n (fractionalIntegral μ f) x =
      fractionalIntegral μ (iteratedDerivWithin n f (Ici 0)) x := by
  by_cases hE : CompleteSpace E
  swap
  · simp [fractionalIntegral_of_not_completeSpace hE, Pi.zero_def]
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hd : EqOn (deriv (fractionalIntegral μ f))
        (fractionalIntegral μ (derivWithin f (Ici 0))) (Ioi 0) := fun y hy ↦ by
      have h := hasDerivAt_fractionalIntegral_of_contDiffOn_one hμ
        (hf.of_le (mod_cast n.succ_pos)) hy
      have hf0 : f 0 = 0 := by simpa using h0 0 n.succ_pos
      simpa [hf0] using h.deriv
    rw [iteratedDeriv_succ', hd.iteratedDeriv_of_isOpen isOpen_Ioi n hx,
      ih (hf.derivWithin (uniqueDiffOn_Ici 0) (by simp)) (fun k hk ↦ by
        rw [← iteratedDerivWithin_succ']
        exact h0 (k + 1) (Nat.succ_lt_succ hk)), ← iteratedDerivWithin_succ']

end TauCeti
