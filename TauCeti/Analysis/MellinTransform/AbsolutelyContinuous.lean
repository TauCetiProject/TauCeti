/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Mellin transforms of derivatives and primitives

For a function `f` which is absolutely continuous on every compact subinterval of `(0, ∞)`, and for
which the Mellin transforms of `f` and of `x f'(x)` converge absolutely at `s`,
`𝓜(x f')(s) = -s 𝓜f(s)`. No condition on `f` at `0` or at `∞` is needed: the function
`g(x) = x ^ s f(x)` has the integrable derivative `g'(x) = x ^ (s - 1) (s f(x) + x f'(x))`, hence a
limit at `0` and at `∞`, and both limits vanish because `g(x) / x` is integrable.

Iteration gives the transform of the derivative of order `n`, and Fubini's theorem gives the
transform of the primitive `∫₀ˣ f` for `Re s < 0`. The case of `C¹` functions with compact support
in `(0, ∞)` is in `TauCeti.Analysis.MellinTransform.Deriv`.

## Main results

* `TauCeti.mellin_smul_of_ae_hasDerivAt`: the rule for `x f'(x)` in a complex normed space, for a
  derivative supplied almost everywhere.
* `TauCeti.mellin_smul_deriv_of_absolutelyContinuous`: the rule for `x f'(x)` in finite dimension,
  where `f` is differentiable almost everywhere;
  `TauCeti.mellin_mul_deriv_of_absolutelyContinuous` is the case of complex values.
* `TauCeti.mellin_deriv_of_absolutelyContinuous`: `𝓜(f')(s) = -(s - 1) 𝓜f(s - 1)`.
* `TauCeti.mellin_iteratedDeriv_smul`:
  `𝓜(f⁽ⁿ⁾)(s) = (-1) ^ n (s - 1) ⋯ (s - n) 𝓜f(s - n)`, and `TauCeti.mellin_iteratedDeriv` for
  complex values.
* `TauCeti.hasMellin_integral_zero_left_smul`: for `Re s < 0`,
  `𝓜(∫₀ˣ f)(s) = -𝓜f(s + 1) / s`, with absolute convergence, and
  `TauCeti.hasMellin_integral_zero_left` for complex values.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, (3.1.7)–(3.1.9), p. 81.
* C. Bardaro, P. L. Butzer, I. Mantellini and G. Schmeisser, *Mellin Analysis, Transform Theory, and
  Applications*, Birkhäuser, 2025, Proposition 6.8, pp. 129–130, and Theorem 6.10, p. 130.

Adapted from B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>),
`SFIT/Mellin/Operational.lean`, where the limits of `x ^ s f(x)` are hypotheses.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Boundary terms -/

/-- If `x⁻¹ • g x` is integrable near the filter `l`, and `x⁻¹` is not, the only possible limit of
`g` along `l` is `0`. -/
private theorem eq_zero_of_integrableAtFilter_inv_smul {g : ℝ → E} {l : Filter ℝ} {L : E}
    (hl : ¬ IntegrableAtFilter (fun x : ℝ => x⁻¹) l) (hg : Tendsto g l (𝓝 L))
    (hi : IntegrableAtFilter (fun x => x⁻¹ • g x) l) : L = 0 := by
  by_contra hL
  have hL' : 0 < ‖L‖ := norm_pos_iff.2 hL
  obtain ⟨u, hu, hi⟩ := hi
  have ht := hg.norm.eventually_const_lt (half_lt_self hL')
  refine hl ⟨_, inter_mem hu ht, ?_⟩
  have hi' := hi.mono_set (inter_subset_left (t := {x | ‖L‖ / 2 < ‖g x‖}))
  refine Integrable.mono' (hi'.norm.const_mul (2 / ‖L‖)) (by fun_prop) ?_
  refine (ae_restrict_iff₀ (nullMeasurableSet_le (by fun_prop)
    (hi'.norm.const_mul (2 / ‖L‖)).aestronglyMeasurable.aemeasurable)).2
    (ae_of_all _ fun x hx => ?_)
  have : 1 ≤ 2 / ‖L‖ * ‖g x‖ := by
    rw [div_mul_eq_mul_div, one_le_div hL']
    linarith [hx.2.out]
  rw [norm_smul]
  nlinarith [norm_nonneg x⁻¹]

/-- The function `x⁻¹` is not integrable near `0` on the right. -/
private theorem not_integrableAtFilter_inv_nhdsGT_zero :
    ¬ IntegrableAtFilter (fun x : ℝ => x⁻¹) (𝓝[>] 0) := by
  rintro ⟨s, hs, hi⟩
  obtain ⟨b, hb, hbs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hs
  have := (intervalIntegrable_iff_integrableOn_Ioc_of_le (mem_Ioi.1 hb).le).2 (hi.mono_set hbs)
  simp [(mem_Ioi.1 hb).ne] at this

/-- The function `x⁻¹` is not integrable near `∞`. -/
private theorem not_integrableAtFilter_inv_atTop :
    ¬ IntegrableAtFilter (fun x : ℝ => x⁻¹) atTop := by
  rintro ⟨s, hs, hi⟩
  obtain ⟨b, hb⟩ := mem_atTop_sets.1 hs
  exact not_integrableOn_Ici_inv (hi.mono_set fun x hx => hb x hx)

/-- If `g` is absolutely continuous on the compact subintervals of `(0, ∞)`, and `x⁻¹ • g x` is
integrable on `(0, ∞)`, then the integral of its derivative is `0` (by convention if the
derivative is not integrable). -/
private theorem integral_Ioi_eq_zero_of_integrableOn_inv_smul {g g' : ℝ → E}
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval g a b)
    (hd : ∀ᵐ x, 0 < x → HasDerivAt g (g' x) x)
    (hg : IntegrableOn (fun x => x⁻¹ • g x) (Ioi 0)) :
    ∫ x in Ioi 0, g' x = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  by_cases hg' : IntegrableOn g' (Ioi 0)
  swap
  · exact integral_undef hg'
  have hftc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ∫ x in a..b, g' x = g b - g a := by
    refine (hac a b ha hab).integral_eq_sub_of_ae_hasDerivAt_of_intervalIntegrable ?_
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
        (hg'.mono_set fun x hx => ha.trans hx.1))
    filter_upwards [hd] with x hx hmem
    rw [uIoc_of_le hab] at hmem
    exact hx (ha.trans hmem.1)
  have h₁ : IntegrableOn g' (Ioi 1) := hg'.mono_set (Ioi_subset_Ioi zero_le_one)
  have htop : Tendsto g atTop (𝓝 (g 1 + ∫ x in Ioi 1, g' x)) := by
    refine ((intervalIntegral_tendsto_integral_Ioi 1 h₁ tendsto_id).const_add (g 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [id, hftc one_pos hx, add_sub_cancel]
  have hbot : Tendsto g (𝓝[>] 0) (𝓝 (g 1 - ∫ x in (0 : ℝ)..1, g' x)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval_left (f := g') (μ := volume)
      (a := 0) (b := 1) (by
        rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
        exact hg'.mono_set fun x hx => hx.1)
    have hc₀ := (hc 0 left_mem_uIcc).tendsto.mono_left (nhdsWithin_mono 0
      (uIcc_of_le (zero_le_one (α := ℝ)) ▸ Ioc_subset_Icc_self))
    rw [nhdsWithin_Ioc_eq_nhdsGT one_pos] at hc₀
    refine (hc₀.const_sub (g 1)).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with x hx
    rw [hftc hx.1 hx.2, sub_sub_cancel]
  have h0 := eq_zero_of_integrableAtFilter_inv_smul not_integrableAtFilter_inv_nhdsGT_zero hbot
    ⟨_, self_mem_nhdsWithin, hg⟩
  have hinf := eq_zero_of_integrableAtFilter_inv_smul not_integrableAtFilter_inv_atTop htop
    ⟨_, Ioi_mem_atTop 0, hg⟩
  rw [← intervalIntegral.integral_interval_add_Ioi hg' h₁, ← sub_eq_zero.1 h0, hinf]

/-! ### Derivatives -/

/-- **Mellin transform of `x f'(x)`**, for a derivative supplied almost everywhere. Let `f` be
absolutely continuous on every compact subinterval of `(0, ∞)`, with derivative `f' x` at almost
every `x > 0`. If the Mellin transforms of `f` and of `x f'(x)` converge absolutely at `s`, then
`𝓜(x f')(s) = -s 𝓜f(s)`. -/
theorem mellin_smul_of_ae_hasDerivAt {f f' : ℝ → E} {s : ℂ}
    (hf : MellinConvergent f s) (hf' : MellinConvergent (fun x => (x : ℂ) • f' x) s)
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ x, 0 < x → HasDerivAt f (f' x) x) :
    mellin (fun x => (x : ℂ) • f' x) s = -s • mellin f s := by
  have hpow {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x := by
    simpa using ((hasDerivAt_id (x : ℂ)).cpow_const (c := s)
      (Complex.ofReal_mem_slitPlane.2 hx)).comp_ofReal
  have hmul {x : ℝ} (hx : 0 < x) : (x : ℂ) ^ s = (x : ℂ) ^ (s - 1) * x := by
    conv_rhs => rw [← cpow_add_one_of_ne_zero (ofReal_ne_zero.2 hx.ne'), sub_add_cancel]
  have hzero := integral_Ioi_eq_zero_of_integrableOn_inv_smul
    (g := fun x => (x : ℂ) ^ s • f x)
    (g' := fun x => s • (x : ℂ) ^ (s - 1) • f x + (x : ℂ) ^ (s - 1) • (x : ℂ) • f' x) ?_ ?_ ?_
  · rw [integral_add (by exact hf.smul s) hf', integral_smul] at hzero
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right hzero
  · intro a b ha hab
    refine AbsolutelyContinuousOnInterval.smul
      (ContDiffOn.absolutelyContinuousOnInterval fun x hx => ?_) (hac a b ha hab)
    rw [uIcc_of_le hab] at hx
    have hx₀ : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (ha.trans_le hx.1)
    exact (((analyticAt_id.cpow analyticAt_const hx₀).contDiffAt.restrict_scalars ℝ).comp x
      ofRealCLM.contDiff.contDiffAt).contDiffWithinAt
  · filter_upwards [hd] with x hx hx₀
    convert (hpow hx₀).smul (hx hx₀) using 1
    rw [hmul hx₀, smul_smul, smul_smul, add_comm]
  · refine IntegrableOn.congr_fun hf (fun x hx => ?_) measurableSet_Ioi
    have hx₀ : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 (mem_Ioi.1 hx).ne'
    rw [hmul hx, ← Complex.coe_smul, smul_smul, ofReal_inv, mul_comm _ (x : ℂ),
      inv_mul_cancel_left₀ hx₀]

/-- **Mellin transform of `x f'(x)`** in finite dimension. If `f` is absolutely continuous on every
compact subinterval of `(0, ∞)`, and the Mellin transforms of `f` and of `x f'(x)` converge
absolutely at `s`, then `𝓜(x f')(s) = -s 𝓜f(s)`. -/
theorem mellin_smul_deriv_of_absolutelyContinuous [FiniteDimensional ℂ E] {f : ℝ → E} {s : ℂ}
    (hf : MellinConvergent f s) (hf' : MellinConvergent (fun x => (x : ℂ) • deriv f x) s)
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b) :
    mellin (fun x => (x : ℂ) • deriv f x) s = -s • mellin f s := by
  have := FiniteDimensional.trans ℝ ℂ E
  refine mellin_smul_of_ae_hasDerivAt hf hf' hac ?_
  have h (n : ℕ) : ∀ᵐ x, x ∈ uIcc ((n + 1 : ℝ)⁻¹) (n + 1) → DifferentiableAt ℝ f x :=
    (hac _ _ (by positivity) ((inv_le_one_of_one_le₀ (by simp)).trans
      (by simp))).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [ae_all_iff.2 h] with x hx hx₀
  obtain ⟨n, hn⟩ := exists_nat_ge (max x x⁻¹)
  have hn' : max x x⁻¹ ≤ n + 1 := hn.trans (by simp)
  exact (hx n (Icc_subset_uIcc ⟨inv_le_of_inv_le₀ hx₀ ((le_max_right _ _).trans hn'),
    (le_max_left _ _).trans hn'⟩)).hasDerivAt

/-- **Mellin transform of `x f'(x)`.** If `f` is absolutely continuous on every compact subinterval
of `(0, ∞)`, and the Mellin transforms of `f` and of `x f'(x)` converge absolutely at `s`, then
`𝓜(x f')(s) = -s 𝓜f(s)`. The boundary terms vanish without a further hypothesis. -/
theorem mellin_mul_deriv_of_absolutelyContinuous {f : ℝ → ℂ} {s : ℂ}
    (hf : MellinConvergent f s) (hf' : MellinConvergent (fun x => (x : ℂ) * deriv f x) s)
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b) :
    mellin (fun x => (x : ℂ) * deriv f x) s = -s * mellin f s :=
  mellin_smul_deriv_of_absolutelyContinuous hf hf' hac

/-- **Mellin transform of a derivative.** If `f` is absolutely continuous on every compact
subinterval of `(0, ∞)`, and the Mellin transforms of `f` at `s - 1` and of `f'` at `s` converge
absolutely, then `𝓜(f')(s) = -(s - 1) 𝓜f(s - 1)`. -/
theorem mellin_deriv_of_absolutelyContinuous [FiniteDimensional ℂ E] {f : ℝ → E} {s : ℂ}
    (hf : MellinConvergent f (s - 1)) (hf' : MellinConvergent (deriv f) s)
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b) :
    mellin (deriv f) s = -(s - 1) • mellin f (s - 1) := by
  have hc := MellinConvergent.cpow_smul (f := deriv f) (s := s - 1) (a := 1)
  have hm := mellin_cpow_smul (deriv f) (s - 1) 1
  simp only [cpow_one, sub_add_cancel] at hc hm
  rw [← hm, mellin_smul_deriv_of_absolutelyContinuous hf (hc.2 hf') hac]

/-- **Mellin transform of the derivative of order `n`** in finite dimension. Let `f` be `C^(n - 1)`
on `(0, ∞)` with `f⁽ⁿ⁻¹⁾` absolutely continuous on every compact subinterval of `(0, ∞)`. If the
Mellin transform of `f⁽ᵏ⁾` converges absolutely at `s - n + k` for every `k ≤ n`, then
`𝓜(f⁽ⁿ⁾)(s) = (-1) ^ n (s - 1) ⋯ (s - n) 𝓜f(s - n)`. -/
theorem mellin_iteratedDeriv_smul [FiniteDimensional ℂ E] {f : ℝ → E} {n : ℕ} {s : ℂ}
    (hf : ContDiffOn ℝ (n - 1 : ℕ) f (Ioi 0))
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b →
      AbsolutelyContinuousOnInterval (iteratedDeriv (n - 1) f) a b)
    (hconv : ∀ k ≤ n, MellinConvergent (iteratedDeriv k f) (s - n + k)) :
    mellin (iteratedDeriv n f) s =
      ((-1) ^ n * ∏ j ∈ Finset.range n, (s - (j + 1))) • mellin f (s - n) := by
  have hac' {k : ℕ} (hk : k < n) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      AbsolutelyContinuousOnInterval (iteratedDeriv k f) a b := by
    obtain rfl | hk := (Nat.le_sub_one_of_lt hk).eq_or_lt
    · exact hac a b ha hab
    · refine ContDiffOn.absolutelyContinuousOnInterval fun x hx => ?_
      rw [uIcc_of_le hab] at hx
      have hx₀ := isOpen_Ioi.mem_nhds (mem_Ioi.2 (ha.trans_le hx.1))
      have h := (hf.contDiffAt hx₀).iteratedFDeriv_right (m := 1) (i := k)
        (by exact_mod_cast (by omega : 1 + k ≤ n - 1))
      rw [iteratedDeriv_eq_equiv_comp]
      exact ((LinearIsometryEquiv.contDiff _).contDiffAt.comp x h).contDiffWithinAt
  have key (k : ℕ) (hk : k ≤ n) : mellin (iteratedDeriv k f) (s - n + k) =
      (∏ j ∈ Finset.range k, -(s - n + j)) • mellin f (s - n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsub : s - n + (k + 1 : ℕ) - 1 = s - n + k := by
        push_cast
        ring
      have hk' := hconv (k + 1) hk
      rw [iteratedDeriv_succ] at hk' ⊢
      rw [mellin_deriv_of_absolutelyContinuous (hsub ▸ hconv k (by omega)) hk' (hac' hk), hsub,
        ih (by omega), smul_smul, Finset.prod_range_succ, mul_comm]
  have h := key n le_rfl
  rw [sub_add_cancel] at h
  rw [h, ← Finset.prod_range_reflect, Finset.prod_neg, Finset.card_range]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [Nat.sub_sub, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **Mellin transform of the derivative of order `n`.** Let `f` be `C^(n - 1)` on `(0, ∞)` with
`f⁽ⁿ⁻¹⁾` absolutely continuous on every compact subinterval of `(0, ∞)`. If the Mellin transform of
`f⁽ᵏ⁾` converges absolutely at `s - n + k` for every `k ≤ n`, then
`𝓜(f⁽ⁿ⁾)(s) = (-1) ^ n (s - 1) ⋯ (s - n) 𝓜f(s - n)`. -/
theorem mellin_iteratedDeriv {f : ℝ → ℂ} {n : ℕ} {s : ℂ}
    (hf : ContDiffOn ℝ (n - 1 : ℕ) f (Ioi 0))
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b →
      AbsolutelyContinuousOnInterval (iteratedDeriv (n - 1) f) a b)
    (hconv : ∀ k ≤ n, MellinConvergent (iteratedDeriv k f) (s - n + k)) :
    mellin (iteratedDeriv n f) s =
      (-1) ^ n * (∏ j ∈ Finset.range n, (s - (j + 1))) * mellin f (s - n) :=
  mellin_iteratedDeriv_smul hf hac hconv

/-! ### Primitives -/

/-- The kernel `x ^ (s - 1) f(t)` on the triangle `t < x`. -/
private noncomputable def primitiveKernel (f : ℝ → E) (s : ℂ) (x t : ℝ) : E :=
  (Ioi t).indicator (fun y : ℝ => (y : ℂ) ^ (s - 1)) x • f t

/-- For `Re s < 0` and `f` with absolutely convergent Mellin transform at `s + 1`, the kernel
`x ^ (s - 1) f(t)` on the triangle `0 < t < x` is integrable. -/
private theorem integrable_primitiveKernel {f : ℝ → E} {s : ℂ} (hs : s.re < 0)
    (hf : MellinConvergent f (s + 1)) :
    Integrable (Function.uncurry (primitiveKernel f s))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hs' : (s - 1).re < -1 := by rw [sub_re, one_re]; linarith
  have hmeas : AEStronglyMeasurable (Function.uncurry (primitiveKernel f s))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have hpow : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s - 1) := by fun_prop
    exact (hpow.indicator hset).aestronglyMeasurable.smul
      (hf.locallyIntegrableOn.aestronglyMeasurable (s := Ioi 0)).comp_snd
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact ((integrableOn_Ioi_cpow_of_lt hs' ht).integrable_indicator
      measurableSet_Ioi).integrableOn.smul_const (f t)
  · refine (hf.norm.const_mul (-s.re)⁻¹).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnorm (x : ℝ) : ‖Function.uncurry (primitiveKernel f s) (x, t)‖ =
        (Ioi t).indicator (fun y => ‖(y : ℂ) ^ (s - 1)‖) x * ‖f t‖ := by
      rw [Function.uncurry_apply_pair, primitiveKernel, norm_smul, norm_indicator_eq_indicator_norm]
    have hpow : ∫ x in Ioi t, ‖(x : ℂ) ^ (s - 1)‖ = (-s.re)⁻¹ * t ^ s.re := by
      rw [setIntegral_congr_fun (g := fun x : ℝ => x ^ (s.re - 1)) measurableSet_Ioi fun x hx => by
        simpa using norm_cpow_eq_rpow_re_of_pos (ht.trans hx) (s - 1),
        integral_Ioi_rpow_of_lt (by linarith) ht, sub_add_cancel, neg_div, ← div_neg,
        div_eq_inv_mul]
    simp only [hnorm]
    rw [integral_mul_const, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.2 (Ioi_subset_Ioi (mem_Ioi.1 ht).le), hpow, norm_smul, add_sub_cancel_right,
      norm_cpow_eq_rpow_re_of_pos ht, mul_assoc]

/-- **Mellin transform of a primitive.** If `Re s < 0` and the Mellin transform of `f` converges
absolutely at `s + 1`, then that of `x ↦ ∫₀ˣ f` converges absolutely at `s`, and
`𝓜(∫₀ˣ f)(s) = -s⁻¹ 𝓜f(s + 1)`. -/
theorem hasMellin_integral_zero_left_smul {f : ℝ → E} {s : ℂ} (hs : s.re < 0)
    (hf : MellinConvergent f (s + 1)) :
    HasMellin (fun x => ∫ t in (0 : ℝ)..x, f t) s (-s⁻¹ • mellin f (s + 1)) := by
  have hint := integrable_primitiveKernel hs hf
  have hs' : (s - 1).re < -1 := by rw [sub_re, one_re]; linarith
  have hleft : (fun x => ∫ t in Ioi 0, primitiveKernel f s x t) =ᵐ[volume.restrict (Ioi 0)]
      fun x => (x : ℂ) ^ (s - 1) • ∫ t in (0 : ℝ)..x, f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hK (t : ℝ) : primitiveKernel f s x t =
        (Iio x).indicator (fun t => (x : ℂ) ^ (s - 1) • f t) t := by
      by_cases h : t < x <;> simp [primitiveKernel, h]
    simp only [hK]
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_smul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (mem_Ioi.1 hx).le]
  refine ⟨hint.integral_prod_left.congr hleft, ?_⟩
  by_cases hE : CompleteSpace E
  swap
  · simp [mellin, integral_of_not_completeSpace hE]
  have hright : (fun t => ∫ x in Ioi 0, primitiveKernel f s x t) =ᵐ[volume.restrict (Ioi 0)]
      fun t => -s⁻¹ • (t : ℂ) ^ (s + 1 - 1) • f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [primitiveKernel]
    rw [integral_smul_const, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.2 (Ioi_subset_Ioi (mem_Ioi.1 ht).le), integral_Ioi_cpow_of_lt hs' ht,
      smul_smul, sub_add_cancel, add_sub_cancel_right, neg_div, div_eq_inv_mul, neg_mul]
  rw [mellin, ← integral_congr_ae hleft, integral_integral_swap hint, integral_congr_ae hright,
    integral_smul, mellin]

/-- **Mellin transform of a primitive**, for complex values: if `Re s < 0` and the Mellin transform
of `f` converges absolutely at `s + 1`, then that of `x ↦ ∫₀ˣ f` converges absolutely at `s`, and
`𝓜(∫₀ˣ f)(s) = -𝓜f(s + 1) / s`. -/
theorem hasMellin_integral_zero_left {f : ℝ → ℂ} {s : ℂ} (hs : s.re < 0)
    (hf : MellinConvergent f (s + 1)) :
    HasMellin (fun x => ∫ t in (0 : ℝ)..x, f t) s (-mellin f (s + 1) / s) := by
  convert hasMellin_integral_zero_left_smul hs hf using 1
  rw [smul_eq_mul, neg_div, div_eq_inv_mul, neg_mul]

end TauCeti
