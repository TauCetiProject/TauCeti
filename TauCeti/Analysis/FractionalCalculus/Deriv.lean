/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.MellinTransform.FractionalIntegral
import TauCeti.Analysis.FractionalCalculus.RiemannLiouville.Continuity
import TauCeti.Analysis.FractionalCalculus.Semigroup
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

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

* `TauCeti.fractionalIntegral_eq_of_integral_eq_sub`: the boundary term for a primitive.
* `TauCeti.hasDerivAt_fractionalIntegral`: the derivative of `I^μ g` when `I^μ g'` is continuous
  at the evaluation point, in particular for `g` of class `C^1`.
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

/-- If `g - g 0` is the integral of `g'`, then `I^α g` splits into the contribution from
the initial value and `I^(α + 1) g'`. -/
theorem fractionalIntegral_eq_of_integral_eq_sub [CompleteSpace E] {α x : ℝ} (hα₀ : 0 < α)
    (hx : 0 ≤ x) {g g' : ℝ → E} (hi : IntegrableOn g' (Ioc 0 x))
    (h : ∀ t ∈ Ioc 0 x, ∫ s in 0..t, g' s = g t - g 0) :
    fractionalIntegral α g x = (x ^ α / Real.Gamma (α + 1)) • g 0 +
      fractionalIntegral (α + 1) g' x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [fractionalIntegral_def, Real.zero_rpow hα₀.ne']
  have hgI : EqOn (fun t ↦ g t - g 0) (fractionalIntegral 1 g') (Ioc 0 x) := fun t ht ↦ by
    rw [fractionalIntegral_one, h t ht]
  have hg : ContinuousOn g (uIcc 0 x) := by
    rw [uIcc_of_le hx.le]
    refine ((continuousOn_fractionalIntegral_of_one_le le_rfl hi).add
      (continuousOn_const (c := g 0))).congr fun t ht ↦ ?_
    rcases ht.1.eq_or_lt with rfl | ht₀
    · simp [fractionalIntegral_one]
    rw [Pi.add_apply, ← hgI ⟨ht₀, ht.2⟩, sub_add_cancel]
  -- the integrals defining `I^α g(x)` and the integral of the constant function converge
  have hk := intervalIntegrable_sub_rpow (by linarith : -1 < α - 1) 0 x
  have h₁ : IntervalIntegrable (fun t ↦ (x - t) ^ (α - 1) • g t) volume 0 x :=
    hk.smul_continuousOn hg
  have h₂ : IntervalIntegrable (fun t ↦ (x - t) ^ (α - 1) • g 0) volume 0 x :=
    hk.smul_continuousOn continuousOn_const
  -- `I^α` of the constant `g(0)` is `x^α / Γ(α + 1) • g(0)`
  have hconst : fractionalIntegral α (fun _ ↦ g 0) x = (x ^ α / Real.Gamma (α + 1)) • g 0 := by
    have h := fractionalIntegral_smul_const α (fun t ↦ t ^ (0 : ℝ)) (g 0) x
    rw [fractionalIntegral_rpow hα₀ (by norm_num) hx] at h
    simpa [div_eq_inv_mul] using h
  calc fractionalIntegral α g x
      = fractionalIntegral α (fun _ ↦ g 0) x + fractionalIntegral α (fun t ↦ g t - g 0) x := by
        rw [fractionalIntegral_sub (g₂ := fun _ ↦ g 0) h₁ h₂, add_sub_cancel]
    _ = _ := by
        rw [hconst, fractionalIntegral_congr hx.le hgI,
          fractionalIntegral_fractionalIntegral hα₀ one_pos hi (Or.inl (by linarith))
            (right_mem_Ioc.2 hx)]

/-- The derivative of the fractional integral of order `μ ≥ 0` for a primitive `g` of an integrable
function `g'` on `(0, T]`, at points where `I^μ g'` is continuous.
For `μ = 0` all terms vanish through `Γ(0)⁻¹ = 0`. -/
theorem hasDerivAt_fractionalIntegral [CompleteSpace E] {μ T x : ℝ} (hμ : 0 ≤ μ) {g g' : ℝ → E}
    (hi : IntegrableOn g' (Ioc 0 T)) (h : ∀ t ∈ Ioc 0 T, ∫ s in 0..t, g' s = g t - g 0)
    (hc : ContinuousAt (fractionalIntegral μ g') x) (hx : x ∈ Ioo 0 T) :
    HasDerivAt (fractionalIntegral μ g)
      (fractionalIntegral μ g' x + ((Real.Gamma μ)⁻¹ * x ^ (μ - 1)) • g 0) x := by
  rcases hμ.eq_or_lt with rfl | hμ
  · simpa [funext (fractionalIntegral_zero g)] using hasDerivAt_const x (0 : E)
  have hpow := (((Real.hasDerivAt_rpow_const (p := μ) (Or.inl hx.1.ne')).const_mul
    (Real.Gamma (μ + 1))⁻¹).smul_const (g 0))
  have hdI := (hasStrictDerivAt_fractionalIntegral_add_one hμ hi hx hc).hasDerivAt
  refine ((hpow.add hdI).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [fractionalIntegral_eq_of_integral_eq_sub hμ hy.1.le
      (hi.mono_set (Ioc_subset_Ioc_right hy.2.le))
      (fun t ht ↦ h t (Ioc_subset_Ioc_right hy.2.le ht)), Pi.add_apply, div_eq_inv_mul]
  · rw [add_comm]
    congr 2
    rw [Real.Gamma_add_one hμ.ne']
    field_simp

/-- The derivative formula for `I^μ g` when `g'` is continuous on `[0, T]`. -/
theorem hasDerivAt_fractionalIntegral_of_continuousOn
    [CompleteSpace E] {μ T x : ℝ} (hμ : 0 ≤ μ) {g g' : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc 0 T)) (hx : x ∈ Ioo 0 T) :
    HasDerivAt (fractionalIntegral μ g)
      (fractionalIntegral μ g' x + ((Real.Gamma μ)⁻¹ * x ^ (μ - 1)) • g 0) x := by
  have hi : IntegrableOn g' (Ioc 0 T) := hg'.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine hasDerivAt_fractionalIntegral hμ hi ?_
    ((continuousOn_fractionalIntegral hμ hg').continuousAt (Icc_mem_nhds hx.1 hx.2)) hx
  intro t ht
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
    (hg.mono (Icc_subset_Icc_right ht.2)) (fun z hz ↦ hd z (Ioo_subset_Ioo_right ht.2 hz))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2
      (hi.mono_set (Ioc_subset_Ioc_right ht.2)))

/-- The derivative of the fractional integral of a function of class `C^1` on `[0, ∞)`. -/
private theorem hasDerivAt_fractionalIntegral_of_contDiffOn_one [CompleteSpace E] {μ x : ℝ}
    (hμ : 0 ≤ μ) {f : ℝ → E} (hf : ContDiffOn ℝ 1 f (Ici 0)) (hx : 0 < x) :
    HasDerivAt (fractionalIntegral μ f) (fractionalIntegral μ (derivWithin f (Ici 0)) x +
      ((Real.Gamma μ)⁻¹ * x ^ (μ - 1)) • f 0) x :=
  hasDerivAt_fractionalIntegral_of_continuousOn (T := x + 1) hμ
    (hf.continuousOn.mono Icc_subset_Ici_self)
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
